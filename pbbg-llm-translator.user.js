// ==UserScript==
// @name         PBBG 网页游戏大模型汉化插件
// @namespace    https://pbbg-llm-translator.local/
// @version      2.1.5
// @description  专为英文文字网页游戏（Torn、NationStates、Fallen London、Cartel Empire 等）打造的四级省钱大模型汉化插件：按根域名分桶词典、本地零成本引擎、纯文本块合并、Shadow DOM/iframe 穿透、本域名累计计费、日志导出。
// @author       PBBG Translator
// @license      MIT
// @match        *://*/*
// @run-at       document-start
// @grant        GM_xmlhttpRequest
// @grant        GM_getValue
// @grant        GM_setValue
// @grant        GM_registerMenuCommand
// @connect      api.deepseek.com
// @connect      open.bigmodel.cn
// @connect      api.xiaomimimo.com
// @connect      api.openai.com
// @connect      *
// @updateURL    https://raw.githubusercontent.com/ReeBenZaku/tampermonkey-scripts/main/pbbg-llm-translator.user.js
// @downloadURL  https://raw.githubusercontent.com/ReeBenZaku/tampermonkey-scripts/main/pbbg-llm-translator.user.js
// ==/UserScript==

(function () {
  'use strict';

  if (window.top !== window.self) return;

  // =========================================================================
  // 0. 常量与服务商配置
  // =========================================================================
  const SCRIPT_VERSION = '2.1.5';
  const CFG_KEY = 'pbbg_tr_cfg_v2';
  const LOG_KEY = 'pbbg_tr_logs_v2';
  const DOMAIN_STATS_KEY = 'pbbg_tr_domain_stats_v2';
  const DICT_PREFIX = 'pbbg_tr_dict_site_';
  const DICT_INDEX_KEY = 'pbbg_tr_dict_domains_v2';

  const MAX_DICT_ENTRY_LEN = 1200;
  const MAX_LOG_ENTRIES = 300;
  const BATCH_DEBOUNCE_MS = 0;
  const SCROLL_DEBOUNCE_MS = 0;
  const MAX_BATCH_ITEMS = 25;
  const MAX_BATCH_CHARS = 1200;
  const MAX_CONCURRENCY = 3;
  const DICT_FLUSH_MS = 2500;

  const PROVIDERS = {
    deepseek: {
      name: 'DeepSeek (推荐)',
      endpoint: 'https://api.deepseek.com/chat/completions',
      defaultModel: 'deepseek-chat',
      models: ['deepseek-chat', 'deepseek-reasoner'],
      concurrency: 3,
      // 人民币 / 1M tokens (标准价参考)
      pricing: { cacheHit: 0.04, cacheMiss: 2.0, output: 8.0 }
    },
    glm: {
      name: '智谱 GLM (免费)',
      endpoint: 'https://open.bigmodel.cn/api/paas/v4/chat/completions',
      defaultModel: 'glm-4.7-flash',
      models: ['glm-4.7-flash', 'glm-4-flash-250414', 'glm-4.5-flash', 'glm-4-air'],
      concurrency: 1,
      disableThinking: true,
      pricing: { cacheHit: 0.0, cacheMiss: 0.0, output: 0.0 }
    },
    mimo: {
      name: '小米 MiMo',
      endpoint: 'https://api.xiaomimimo.com/v1/chat/completions',
      defaultModel: 'mimo-v2.6-flash',
      models: ['mimo-v2.6-flash'],
      concurrency: 3,
      pricing: { cacheHit: 0.1, cacheMiss: 0.5, output: 2.0 }
    },
    chatgpt: {
      name: 'OpenAI ChatGPT',
      endpoint: 'https://api.openai.com/v1/chat/completions',
      defaultModel: 'gpt-4o-mini',
      models: ['gpt-4o-mini', 'gpt-4.1-mini', 'gpt-4.1-nano'],
      concurrency: 3,
      pricing: { cacheHit: 0.54, cacheMiss: 1.08, output: 4.32 }
    }
  };

  const DEFAULT_CFG = {
    provider: 'deepseek',
    keys: { deepseek: '', glm: '', mimo: '', chatgpt: '' },
    models: { deepseek: '', glm: '', mimo: '', chatgpt: '' },
    translateName: false,
    translateChat: false,
    translatePost: false,
    translateHidden: false,
    viewportOnly: true,
    pierceShadow: true,
    mergeBlocks: true,
    translateAttrs: true,
    translateTitleAttr: false,
    localFastTranslate: true,
    scopeMode: 'domain', // 'domain' | 'page' | 'all'
    autoAll: false,
    autoDomains: {},
    autoPages: {},
    btnPos: { right: 14, bottom: 140 }
  };

  // 拦截 closed Shadow DOM（需在 document-start 注入）
  const shadowRoots = new WeakSet();
  const closedShadowMap = new WeakMap();
  const origAttachShadow = Element.prototype.attachShadow;
  if (origAttachShadow) {
    Element.prototype.attachShadow = function (init) {
      const root = origAttachShadow.call(this, init);
      try {
        closedShadowMap.set(this, root);
        shadowRoots.add(root);
      } catch (_) {}
      return root;
    };
  }

  // =========================================================================
  // 1. 根域名与存储工具
  // =========================================================================
  function getRootDomain(hostname) {
    const h = (hostname || location.hostname || 'local').toLowerCase();
    if (/^\d+\.\d+\.\d+\.\d+$/.test(h) || h === 'localhost') return h;
    const parts = h.split('.').filter(Boolean);
    if (parts.length <= 2) return h;
    const multiTlds = new Set(['co.uk', 'org.uk', 'ac.uk', 'com.cn', 'net.cn', 'org.cn', 'com.au', 'co.jp', 'com.hk', 'com.tw']);
    const last2 = parts.slice(-2).join('.');
    if (multiTlds.has(last2) && parts.length >= 3) {
      return parts.slice(-3).join('.');
    }
    return last2;
  }

  const ROOT_DOMAIN = getRootDomain(location.hostname);
  const CURRENT_HOST = location.hostname.toLowerCase();
  const CURRENT_PAGE_KEY = location.origin + location.pathname;

  function loadCfg() {
    const saved = GM_getValue(CFG_KEY, null);
    if (!saved || typeof saved !== 'object') return JSON.parse(JSON.stringify(DEFAULT_CFG));
    return {
      ...DEFAULT_CFG,
      ...saved,
      keys: { ...DEFAULT_CFG.keys, ...(saved.keys || {}) },
      models: { ...DEFAULT_CFG.models, ...(saved.models || {}) },
      autoDomains: { ...(saved.autoDomains || {}) },
      autoPages: { ...(saved.autoPages || {}) },
      btnPos: { ...DEFAULT_CFG.btnPos, ...(saved.btnPos || {}) }
    };
  }

  let cfg = loadCfg();

  function maskKey(k) {
    if (!k) return '(空)';
    if (k.length <= 8) return '***';
    return k.slice(0, 4) + '...' + k.slice(-4);
  }

  function snapshotCfg(c) {
    return {
      ...c,
      keys: {
        deepseek: maskKey(c.keys.deepseek),
        glm: maskKey(c.keys.glm),
        mimo: maskKey(c.keys.mimo),
        chatgpt: maskKey(c.keys.chatgpt)
      }
    };
  }

  function saveCfg(newCfg, logDiff = true) {
    const prev = snapshotCfg(cfg);
    cfg = newCfg;
    GM_setValue(CFG_KEY, cfg);
    if (logDiff) {
      const next = snapshotCfg(cfg);
      const changes = {};
      for (const k of Object.keys(next)) {
        if (k === 'btnPos' || k === 'autoDomains' || k === 'autoPages') continue;
        if (JSON.stringify(prev[k]) !== JSON.stringify(next[k])) {
          changes[k] = { from: prev[k], to: next[k] };
        }
      }
      if (Object.keys(changes).length > 0) {
        appendLog({
          ts: new Date().toISOString(),
          domain: ROOT_DOMAIN,
          url: location.href,
          type: 'settings_change',
          changes
        });
      }
    }
  }

  // =========================================================================
  // 2. 日志系统（最多保留 300 条）
  // =========================================================================
  function appendLog(entry) {
    try {
      const logs = GM_getValue(LOG_KEY, []);
      const arr = Array.isArray(logs) ? logs : [];
      arr.push(entry);
      if (arr.length > MAX_LOG_ENTRIES) {
        arr.splice(0, arr.length - MAX_LOG_ENTRIES);
      }
      GM_setValue(LOG_KEY, arr);
    } catch (_) {}
  }

  function exportLogs() {
    const logs = GM_getValue(LOG_KEY, []);
    const payload = {
      scriptVersion: SCRIPT_VERSION,
      exportedAt: new Date().toISOString(),
      currentConfigSnapshot: snapshotCfg(cfg),
      domainStats: GM_getValue(DOMAIN_STATS_KEY, {}),
      logCount: Array.isArray(logs) ? logs.length : 0,
      logs: Array.isArray(logs) ? logs : []
    };
    const dateStr = new Date().toISOString().slice(0, 10);
    downloadJson(payload, `pbbg-tr-logs-${dateStr}.json`);
  }

  function clearLogs() {
    GM_setValue(LOG_KEY, []);
  }

  function downloadJson(obj, filename) {
    const blob = new Blob([JSON.stringify(obj, null, 2)], { type: 'application/json;charset=utf-8' });
    const url = URL.createObjectURL(blob);
    const a = document.createElement('a');
    a.href = url;
    a.download = filename;
    document.body.appendChild(a);
    a.click();
    setTimeout(() => {
      a.remove();
      URL.revokeObjectURL(url);
    }, 300);
  }

  // =========================================================================
  // 3. 按根域名累计计费统计（跨标签页增量安全合并）
  // =========================================================================
  function getDomainStats(domain = ROOT_DOMAIN) {
    const all = GM_getValue(DOMAIN_STATS_KEY, {});
    const s = (all && all[domain]) || {};
    return {
      reqs: s.reqs || 0,
      promptTokens: s.promptTokens || 0,
      completionTokens: s.completionTokens || 0,
      totalTokens: s.totalTokens || 0,
      costRmb: s.costRmb || 0,
      updatedAt: s.updatedAt || null
    };
  }

  function addDomainStats(delta, domain = ROOT_DOMAIN) {
    try {
      const all = GM_getValue(DOMAIN_STATS_KEY, {});
      const map = (all && typeof all === 'object') ? { ...all } : {};
      const cur = map[domain] || { reqs: 0, promptTokens: 0, completionTokens: 0, totalTokens: 0, costRmb: 0 };
      map[domain] = {
        reqs: (cur.reqs || 0) + (delta.reqs || 0),
        promptTokens: (cur.promptTokens || 0) + (delta.promptTokens || 0),
        completionTokens: (cur.completionTokens || 0) + (delta.completionTokens || 0),
        totalTokens: (cur.totalTokens || 0) + (delta.totalTokens || 0),
        costRmb: Number(((cur.costRmb || 0) + (delta.costRmb || 0)).toFixed(6)),
        updatedAt: new Date().toISOString()
      };
      GM_setValue(DOMAIN_STATS_KEY, map);
      return map[domain];
    } catch (_) {
      return getDomainStats(domain);
    }
  }

  function clearDomainStats(domain = ROOT_DOMAIN) {
    const all = GM_getValue(DOMAIN_STATS_KEY, {});
    const map = (all && typeof all === 'object') ? { ...all } : {};
    delete map[domain];
    GM_setValue(DOMAIN_STATS_KEY, map);
  }

  function formatRmb(val) {
    if (!val || val <= 0) return '¥0.0000';
    if (val < 0.01) return `¥${val.toFixed(4)}`;
    return `¥${val.toFixed(3)}`;
  }

  // =========================================================================
  // 4. 分域名离线词典（增量合并 + 2.5s 节流落盘）
  // =========================================================================
  function getDictKey(domain = ROOT_DOMAIN) {
    return DICT_PREFIX + domain;
  }

  function registerDictDomain(domain = ROOT_DOMAIN) {
    const list = GM_getValue(DICT_INDEX_KEY, []);
    const arr = Array.isArray(list) ? list : [];
    if (!arr.includes(domain)) {
      arr.push(domain);
      GM_setValue(DICT_INDEX_KEY, arr);
    }
  }

  let siteDict = (() => {
    const d = GM_getValue(getDictKey(ROOT_DOMAIN), {});
    return (d && typeof d === 'object') ? d : {};
  })();

  let pendingDictDelta = {};
  let pendingDictDeletes = new Set();
  let dictFlushTimer = null;

  function flushDictNow() {
    if (dictFlushTimer) {
      clearTimeout(dictFlushTimer);
      dictFlushTimer = null;
    }
    const hasDelta = Object.keys(pendingDictDelta).length > 0;
    const hasDel = pendingDictDeletes.size > 0;
    if (!hasDelta && !hasDel) return;

    const latest = GM_getValue(getDictKey(ROOT_DOMAIN), {});
    const merged = (latest && typeof latest === 'object') ? { ...latest } : {};
    for (const [k, v] of Object.entries(pendingDictDelta)) {
      merged[k] = v;
    }
    for (const k of pendingDictDeletes) {
      delete merged[k];
    }
    GM_setValue(getDictKey(ROOT_DOMAIN), merged);
    registerDictDomain(ROOT_DOMAIN);
    siteDict = merged;
    pendingDictDelta = {};
    pendingDictDeletes.clear();
  }

  function scheduleDictFlush() {
    if (dictFlushTimer) return;
    dictFlushTimer = setTimeout(flushDictNow, DICT_FLUSH_MS);
  }

  function dictSet(key, val) {
    siteDict[key] = val;
    pendingDictDelta[key] = val;
    pendingDictDeletes.delete(key);
    scheduleDictFlush();
  }

  function dictDelete(key) {
    delete siteDict[key];
    delete pendingDictDelta[key];
    pendingDictDeletes.add(key);
    scheduleDictFlush();
  }

  window.addEventListener('beforeunload', flushDictNow);

  // =========================================================================
  // 5. 本地零成本引擎（高频 PBBG 词表 + 正则模板）
  // =========================================================================
  const LOCAL_TERMS = {
    'home': '主页', 'city': '城市', 'items': '物品', 'inventory': '背包', 'gym': '健身房',
    'crimes': '犯罪', 'crime': '犯罪', 'missions': '任务', 'mission': '任务', 'jobs': '工作',
    'job': '工作', 'education': '教育', 'properties': '房产', 'property': '房产', 'bank': '银行',
    'market': '市场', 'item market': '物品市场', 'auction': '拍卖行', 'casino': '赌场',
    'hospital': '医院', 'jail': '监狱', 'travel': '旅行', 'faction': '帮派', 'factions': '帮派',
    'company': '公司', 'companies': '公司', 'forum': '论坛', 'forums': '论坛', 'newspaper': '报纸',
    'events': '事件', 'messages': '消息', 'mail': '邮件', 'settings': '设置', 'preferences': '偏好设置',
    'profile': '个人资料', 'stats': '属性', 'status': '状态', 'energy': '体力', 'nerve': '胆量',
    'happy': '心情', 'happiness': '心情', 'life': '生命', 'health': '生命值', 'mana': '法力',
    'stamina': '耐力', 'money': '金钱', 'cash': '现金', 'points': '点数', 'level': '等级',
    'rank': '段位', 'experience': '经验', 'strength': '力量', 'defense': '防御', 'speed': '速度',
    'dexterity': '敏捷', 'attack': '攻击', 'defend': '防御', 'escape': '逃跑', 'leave': '离开',
    'mug': '抢劫', 'hospitalize': '送医', 'buy': '购买', 'sell': '出售', 'use': '使用',
    'equip': '装备', 'unequip': '卸下', 'send': '发送', 'trade': '交易', 'bazaar': '集市',
    'deposit': '存入', 'withdraw': '取出', 'transfer': '转账', 'upgrade': '升级', 'train': '训练',
    'search': '搜索', 'filter': '筛选', 'sort': '排序', 'refresh': '刷新', 'reload': '重新加载',
    'save': '保存', 'cancel': '取消', 'confirm': '确认', 'close': '关闭', 'back': '返回',
    'next': '下一页', 'previous': '上一页', 'prev': '上一页', 'submit': '提交', 'apply': '应用',
    'accept': '接受', 'decline': '拒绝', 'reject': '拒绝', 'delete': '删除', 'remove': '移除',
    'edit': '编辑', 'view': '查看', 'details': '详情', 'info': '信息', 'help': '帮助',
    'rules': '规则', 'logout': '退出登录', 'log out': '退出登录', 'login': '登录', 'log in': '登录',
    'sign in': '登录', 'sign up': '注册', 'register': '注册', 'online': '在线', 'offline': '离线',
    'idle': '空闲', 'active': '活跃', 'inactive': '不活跃', 'yes': '是', 'no': '否',
    'ok': '确定', 'all': '全部', 'none': '无', 'total': '总计', 'average': '平均',
    'price': '价格', 'cost': '花费', 'reward': '奖励', 'rewards': '奖励', 'bonus': '加成',
    'time': '时间', 'date': '日期', 'today': '今天', 'yesterday': '昨天', 'tomorrow': '明天',
    'now': '现在', 'loading...': '加载中...', 'loading': '加载中', 'error': '错误', 'success': '成功',
    'warning': '警告', 'notice': '通知', 'notices': '通知', 'issues': '议题', 'issue': '议题',
    'telegrams': '电报', 'telegram': '电报', 'world': '世界', 'region': '地区', 'nation': '国家',
    'nations': '国家', 'overview': '概览', 'people': '人民', 'government': '政府', 'economy': '经济',
    'policies': '政策', 'rankings': '排名', 'factbooks': '资料集', 'dossier': '档案', 'cards': '卡牌',
    'world assembly': '世界大会', 'dismiss': '忽略', 'continue': '继续', 'start': '开始', 'stop': '停止'
  };

  const MONTH_MAP = {
    jan: '1月', january: '1月', feb: '2月', february: '2月', mar: '3月', march: '3月',
    apr: '4月', april: '4月', may: '5月', jun: '6月', june: '6月', jul: '7月', july: '7月',
    aug: '8月', august: '8月', sep: '9月', sept: '9月', september: '9月', oct: '10月', october: '10月',
    nov: '11月', november: '11月', dec: '12月', december: '12月'
  };

  const WEEKDAY_MAP = {
    monday: '星期一', tuesday: '星期二', wednesday: '星期三', thursday: '星期四',
    friday: '星期五', saturday: '星期六', sunday: '星期日'
  };

  const UNIT_MAP = {
    second: '秒', seconds: '秒', sec: '秒', secs: '秒', s: '秒',
    minute: '分钟', minutes: '分钟', min: '分钟', mins: '分钟', m: '分',
    hour: '小时', hours: '小时', hr: '小时', hrs: '小时', h: '小时',
    day: '天', days: '天', d: '天',
    week: '周', weeks: '周', w: '周',
    month: '个月', months: '个月',
    year: '年', years: '年', y: '年'
  };

  function tryLocalTranslate(raw) {
    if (!cfg.localFastTranslate) return null;
    const s = raw.trim();
    if (!s) return null;
    const lower = s.toLowerCase();

    // 1. 精确高频词表
    if (LOCAL_TERMS[lower]) return LOCAL_TERMS[lower];

    // 2. 相对时间: "3 hours ago" / "1 minute ago"
    let m = lower.match(/^(\d+)\s+(seconds?|secs?|minutes?|mins?|hours?|hrs?|days?|weeks?|months?|years?)\s+ago$/);
    if (m) return `${m[1]} ${UNIT_MAP[m[2]] || m[2]}前`;

    // 3. 未来相对时间: "in 5 minutes"
    m = lower.match(/^in\s+(\d+)\s+(seconds?|secs?|minutes?|mins?|hours?|hrs?|days?|weeks?|months?|years?)$/);
    if (m) return `${m[1]} ${UNIT_MAP[m[2]] || m[2]}后`;

    // 4. 紧凑时长: "2d 4h 15m 30s"
    if (/^(?:\d+\s*[dhms]\s*){1,4}$/i.test(s)) {
      return s.replace(/(\d+)\s*([dhms])/gi, (_, n, u) => `${n}${UNIT_MAP[u.toLowerCase()] || u}`);
    }

    // 5. 等级: "Level 42" / "Lv. 42"
    m = lower.match(/^(?:level|lv\.?)\s*(\d+)$/);
    if (m) return `等级 ${m[1]}`;

    // 6. 英文日期: "Tuesday December 15, 2026" 或 "Dec 15, 2026"
    m = lower.match(/^(?:(monday|tuesday|wednesday|thursday|friday|saturday|sunday)[,\s]+)?(jan(?:uary)?|feb(?:ruary)?|mar(?:ch)?|apr(?:il)?|may|jun(?:e)?|jul(?:y)?|aug(?:ust)?|sep(?:t|tember)?|oct(?:ober)?|nov(?:ember)?|dec(?:ember)?)\s+(\d{1,2})(?:st|nd|rd|th)?(?:[,\s]+(\d{4}))?$/);
    if (m) {
      const wd = m[1] ? WEEKDAY_MAP[m[1]] + ' ' : '';
      const mo = MONTH_MAP[m[2]];
      const day = m[3] + '日';
      const yr = m[4] ? m[4] + '年' : '';
      return `${yr}${mo}${day}${wd ? ' ' + wd.trim() : ''}`;
    }

    return null;
  }

  // =========================================================================
  // 6. 文本规范化、数字掩码与噪点过滤
  // =========================================================================
  function normalizeWs(s) {
    return s.replace(/\s+/g, ' ').trim();
  }

  function maskNumbers(text) {
    const nums = [];
    const masked = text.replace(/[$€£¥]?\d[\d,]*(?:\.\d+)?%?/g, (m) => {
      const idx = nums.length;
      nums.push(m);
      return `{${idx}}`;
    });
    return { masked, nums };
  }

  function unmaskNumbers(text, nums) {
    if (!nums || !nums.length) return text;
    return text.replace(/\{(\d+)\}/g, (m, i) => {
      const idx = Number(i);
      return idx >= 0 && idx < nums.length ? nums[idx] : m;
    });
  }

  const NOISE_FRAGMENTS = new Set([
    'th', 'st', 'nd', 'rd', 'in', 'of', 'to', 'by', 'at', 'on', 'or', 'an', 'as', 'is', 'be',
    'am', 'pm', 'gmt', 'utc', 'est', 'pst', 'cst', 'vs', 'id', 'hp', 'mp', 'xp', 'lv', 'ok'
  ]);

  function shouldSkipText(raw) {
    const s = normalizeWs(raw);
    if (!s || s.length < 2) return true;

    // 必须包含英文字母
    const enChars = (s.match(/[A-Za-z]/g) || []).length;
    if (enChars < 2) return true;

    // 防自翻译：如果中文字符已经占比显著（比如插件自己的“本次 X 次请求 · tokens”），直接跳过
    const cjkChars = (s.match(/[\u4e00-\u9fff]/g) || []).length;
    if (cjkChars >= 3 && cjkChars >= enChars * 0.4) return true;
    if (cjkChars >= 8 && enChars < 12) return true;

    // URL / 域名路径 / 邮箱
    if (/^(?:https?:\/\/|www\.|mailto:)/i.test(s)) return true;
    if (/^[^\s@]+@[^\s@]+\.[^\s@]+$/.test(s)) return true;
    // 无空格且像域名路径: nationstates.net/ashesford
    if (!/\s/.test(s) && /[a-z0-9-]+\.(?:com|net|org|io|gg|online|city|uk|cn|jp|de|fr)\//i.test(s)) return true;

    // 版本号 / 纯代码 / 短全大写缩写
    if (/^v?\d+(?:\.\d+){1,3}(?:-[a-z0-9]+)?$/i.test(s)) return true;
    if (/^[A-Z0-9_\-/:.#]+$/.test(s) && s.length <= 5) return true;

    // 纯日期时间戳含时区: "12/15/2026 GMT+8 16:11"
    if (/^[\d/\-:\s]+(?:GMT|UTC)[+-]?\d*(?:\s+[\d:]+)?$/i.test(s)) return true;

    // 单个极短连接词/序数词碎片
    if (NOISE_FRAGMENTS.has(s.toLowerCase())) return true;

    return false;
  }

  // 识别元素所属类别：name / chat / post / normal
  function getCategory(el, text) {
    if (!el || el.nodeType !== 1) return 'normal';

    // NationStates 侧边栏/页脚论坛帖标题模式：`"Title" (123 posts)` 或 `Title… (123)`
    if (/^".+"\s*\(\d[\d,]*\s+posts?\)$/i.test(text) || /…\s*\(\d[\d,]*\)$/.test(text)) {
      return 'post';
    }

    let cur = el;
    for (let depth = 0; cur && depth < 6; depth++, cur = cur.parentElement) {
      const tag = cur.tagName;
      if (tag === 'A') {
        const href = (cur.getAttribute('href') || '').toLowerCase();
        if (href.includes('forum.nationstates.net') || href.includes('/viewtopic.php') || href.includes('page=rmb')) {
          return 'post';
        }
        if (href.includes('profiles.php') || href.includes('/profile/') || href.includes('/user/')) {
          return 'name';
        }
      }
      const cls = (typeof cur.className === 'string' ? cur.className : '').toLowerCase();
      const id = (cur.id || '').toLowerCase();
      const combined = cls + ' ' + id;

      if (/(?:^|[\s_-])(chat|shoutbox|message-list|chat-box|chatbox|rmbpost|rmb-post)(?:$|[\s_-])/.test(combined)) {
        return 'chat';
      }
      if (/(?:^|[\s_-])(forum-post|post-body|post-content|comment-body|thread-title|forum-topic)(?:$|[\s_-])/.test(combined)) {
        return 'post';
      }
      if (/(?:^|[\s_-])(username|user-name|player-name|author-name|nick|nickname)(?:$|[\s_-])/.test(combined)) {
        return 'name';
      }
    }
    return 'normal';
  }

  function isCategoryAllowed(cat) {
    if (cat === 'name') return !!cfg.translateName;
    if (cat === 'chat') return !!cfg.translateChat;
    if (cat === 'post') return !!cfg.translatePost;
    return true;
  }

  function canCacheToDict(masked, cat) {
    if (cat !== 'normal') return false; // Name/Chat/Post 永不进词典
    if (!masked || masked.length > MAX_DICT_ENTRY_LEN) return false;
    // 纯占位符不进词典
    const stripped = masked.replace(/\{\d+\}/g, '').replace(/[^A-Za-z]/g, '');
    if (stripped.length < 2) return false;
    return true;
  }

  // =========================================================================
  // 7. DOM 可见性、视口预加载与纯文本块合并
  // =========================================================================
  const SKIP_TAGS = new Set([
    'SCRIPT', 'STYLE', 'NOSCRIPT', 'TEXTAREA', 'CODE', 'PRE', 'KBD', 'SAMP',
    'SVG', 'MATH', 'CANVAS', 'VIDEO', 'AUDIO', 'IFRAME', 'OBJECT', 'EMBED', 'HEAD', 'TITLE', 'META', 'LINK'
  ]);

  const INLINE_MERGE_TAGS = new Set(['SPAN', 'B', 'STRONG', 'I', 'EM', 'U', 'SMALL', 'MARK', 'SUB', 'SUP', 'FONT', 'ABBR']);
  const BLOCK_CANDIDATE_TAGS = new Set(['P', 'DIV', 'LI', 'TD', 'TH', 'DD', 'DT', 'BLOCKQUOTE', 'H1', 'H2', 'H3', 'H4', 'H5', 'H6', 'FIGCAPTION', 'LABEL']);

  function isInsidePluginUI(node) {
    const el = node.nodeType === 1 ? node : node.parentElement;
    if (!el || !el.closest) return false;
    return !!el.closest('[data-pbbg-ui="1"]');
  }

  function isElementVisible(el) {
    if (!el || el.nodeType !== 1) return false;
    if (el === document.body || el === document.documentElement) return true;
    if (el.hidden) return false;
    try {
      const st = window.getComputedStyle(el);
      if (!st) return true;
      if (st.display === 'none' || st.visibility === 'hidden' || st.visibility === 'collapse') return false;
    } catch (_) {}
    return true;
  }

  function isInViewportZone(el) {
    if (!cfg.viewportOnly) return true;
    if (!el || el.nodeType !== 1) return true;
    if (el === document.body || el === document.documentElement) return true;
    try {
      const st = window.getComputedStyle(el);
      if (st && st.display === 'contents') return true;
      const rect = el.getBoundingClientRect();
      if (rect.width === 0 && rect.height === 0) return true;
      const vh = window.innerHeight || 800;
      const topBound = -400;
      const bottomBound = vh + Math.max(1200, Math.round(vh * 1.8));
      return rect.bottom >= topBound && rect.top <= bottomBound;
    } catch (_) {
      return true;
    }
  }

  // 检查容器是否适合“纯文本块合并”（解决 Torn OC 等内联 <span>/<b> 拆词问题，且不破坏 <a>/<button> 等交互节点）
  function canMergePureTextBlock(el) {
    if (!cfg.mergeBlocks) return false;
    if (!el || !BLOCK_CANDIDATE_TAGS.has(el.tagName)) return false;
    if (el.isContentEditable) return false;

    let textNodeCount = 0;
    let hasInlineTag = false;
    const textNodes = [];

    const stack = Array.from(el.childNodes);
    while (stack.length) {
      const n = stack.shift();
      if (n.nodeType === 3) {
        if (n.nodeValue && n.nodeValue.trim()) {
          textNodeCount++;
          textNodes.push(n);
        }
      } else if (n.nodeType === 1) {
        if (n.hasAttribute && n.hasAttribute('data-pbbg-ui')) return false;
        if (!INLINE_MERGE_TAGS.has(n.tagName)) return false; // 遇到 <a>/<button>/<img>/<input>/块级子元素则放弃合并
        hasInlineTag = true;
        for (const c of n.childNodes) stack.push(c);
      }
    }

    if (!hasInlineTag || textNodeCount < 2) return false;
    const fullText = normalizeWs(el.textContent || '');
    if (fullText.length < 10 || fullText.length > MAX_DICT_ENTRY_LEN) return false;
    return true;
  }

  function collectLeafTextNodes(el) {
    const nodes = [];
    const walker = document.createTreeWalker(el, NodeFilter.SHOW_TEXT, null);
    let n;
    while ((n = walker.nextNode())) {
      if (n.nodeValue && n.nodeValue.trim()) nodes.push(n);
    }
    return nodes;
  }

  // =========================================================================
  // 8. 翻译状态与无损还原映射
  // =========================================================================
  let isEnabled = false;
  let currentRunId = 0;

  // 文本节点原值/已应用值
  const originalTextMap = new WeakMap();
  const appliedTextMap = new WeakMap();
  const translatedTextNodes = new Set();

  // 合并块原值/已应用值
  const mergedBlockOrigins = new WeakMap(); // el -> Map<TextNode, origStr>
  const appliedBlockMap = new WeakMap(); // el -> appliedStr
  const translatedBlocks = new Set();

  // 属性原值/已应用值
  const originalAttrMap = new WeakMap(); // el -> { attr: orig }
  const appliedAttrMap = new WeakMap(); // el -> { attr: applied }
  const translatedAttrEls = new Set();

  // 已被 API 处理过的 key（仅在 API 成功返回后写入，失败不锁死）
  const processedKeys = new Set();

  // 本页会话统计（仅用于显示“本次 +¥X”）
  let sessionLocalHits = 0;
  const countedLocalEls = new WeakSet();
  let sessionReqs = 0;
  let sessionTokens = 0;
  let sessionCost = 0;

  function applyTextNode(node, translated) {
    if (!originalTextMap.has(node)) {
      originalTextMap.set(node, node.nodeValue);
    }
    const orig = originalTextMap.get(node);
    const lead = (orig.match(/^\s*/) || [''])[0];
    const trail = (orig.match(/\s*$/) || [''])[0];
    const finalStr = lead + translated + trail;
    if (node.nodeValue !== finalStr) {
      node.nodeValue = finalStr;
    }
    appliedTextMap.set(node, finalStr);
    translatedTextNodes.add(node);
  }

  function applyMergedBlock(el, translated) {
    const leafNodes = collectLeafTextNodes(el);
    if (!leafNodes.length) return;
    if (!mergedBlockOrigins.has(el)) {
      const map = new Map();
      for (const n of leafNodes) map.set(n, n.nodeValue);
      mergedBlockOrigins.set(el, map);
    }
    // 将完整译文写入第一个有效文本节点，清空其余兄弟碎片，保留所有 DOM 元素结构与事件
    leafNodes[0].nodeValue = translated;
    for (let i = 1; i < leafNodes.length; i++) {
      leafNodes[i].nodeValue = '';
    }
    appliedBlockMap.set(el, translated);
    translatedBlocks.add(el);
  }

  function applyAttr(el, attr, translated) {
    let origObj = originalAttrMap.get(el);
    if (!origObj) {
      origObj = {};
      originalAttrMap.set(el, origObj);
    }
    if (!(attr in origObj)) {
      origObj[attr] = el.getAttribute(attr);
    }
    if (el.getAttribute(attr) !== translated) {
      el.setAttribute(attr, translated);
    }
    let appObj = appliedAttrMap.get(el);
    if (!appObj) {
      appObj = {};
      appliedAttrMap.set(el, appObj);
    }
    appObj[attr] = translated;
    translatedAttrEls.add(el);
  }

  function restoreAllOriginal() {
    for (const node of translatedTextNodes) {
      try {
        if (originalTextMap.has(node)) {
          node.nodeValue = originalTextMap.get(node);
        }
        appliedTextMap.delete(node);
      } catch (_) {}
    }
    translatedTextNodes.clear();

    for (const el of translatedBlocks) {
      try {
        const map = mergedBlockOrigins.get(el);
        if (map) {
          for (const [n, orig] of map.entries()) {
            n.nodeValue = orig;
          }
        }
        appliedBlockMap.delete(el);
      } catch (_) {}
    }
    translatedBlocks.clear();

    for (const el of translatedAttrEls) {
      try {
        const origObj = originalAttrMap.get(el);
        if (origObj) {
          for (const [attr, val] of Object.entries(origObj)) {
            if (val === null) el.removeAttribute(attr);
            else el.setAttribute(attr, val);
          }
        }
        appliedAttrMap.delete(el);
      } catch (_) {}
    }
    translatedAttrEls.clear();
  }

  // =========================================================================
  // 9. 扫描与四级省钱漏斗
  // =========================================================================
  let pendingQueue = new Map(); // maskedKey -> { masked, cat, targets: [] }
  const inFlightMap = new Map(); // maskedKey -> item (在途去重，合并新增目标)
  let batchTimer = null;
  let activeRequests = 0;
  let totalQueuedBatches = 0;
  let completedBatches = 0;

  function enqueueUnit(rawText, el, applyFn) {
    const norm = normalizeWs(rawText);
    if (shouldSkipText(norm)) return;

    const cat = getCategory(el, norm);
    if (!isCategoryAllowed(cat)) return;

    // 第 2 级：本地零成本引擎
    const localHit = tryLocalTranslate(norm);
    if (localHit) {
      applyFn(localHit);
      if (el && !countedLocalEls.has(el)) {
        countedLocalEls.add(el);
        sessionLocalHits++;
      }
      return;
    }

    // 第 3 级：按根域名分桶的离线词典（带数字掩码）
    const { masked, nums } = maskNumbers(norm);
    if (siteDict[masked]) {
      applyFn(unmaskNumbers(siteDict[masked], nums));
      if (el && !countedLocalEls.has(el)) {
        countedLocalEls.add(el);
        sessionLocalHits++;
      }
      return;
    }

    // 已经在本页被 API 成功处理过（如模型选择保留原文），不再重发
    if (processedKeys.has(masked)) return;

    // 已在途请求去重：挂载回调目标，待返回时一并写入，避免并发重发
    const inFlightItem = inFlightMap.get(masked);
    if (inFlightItem) {
      inFlightItem.targets.push({ nums, applyFn });
      return;
    }

    // 第 4 级：进入待发 AI 批次队列
    let item = pendingQueue.get(masked);
    if (!item) {
      item = { masked, cat, targets: [] };
      pendingQueue.set(masked, item);
    }
    item.targets.push({ nums, applyFn });
  }

  function scanRoot(root) {
    if (!root || !isEnabled) return;
    const visitedRoots = new Set();

    function walk(node) {
      if (!node || visitedRoots.has(node)) return;
      if (node.nodeType === 1) {
        if (SKIP_TAGS.has(node.tagName)) return;
        if (node.hasAttribute && node.hasAttribute('data-pbbg-ui')) return;
        if (node.isContentEditable) return;
        if (!cfg.translateHidden && !isElementVisible(node)) return;

        // Shadow DOM 穿透
        if (cfg.pierceShadow) {
          const sr = node.shadowRoot || closedShadowMap.get(node);
          if (sr && !visitedRoots.has(sr)) {
            visitedRoots.add(sr);
            for (const c of sr.childNodes) walk(c);
          }
        }

        // 属性翻译（placeholder / button value / 可选 title）
        if (cfg.translateAttrs && isInViewportZone(node)) {
          const attrsToCheck = [];
          if (node.hasAttribute('placeholder')) attrsToCheck.push('placeholder');
          if (node.tagName === 'INPUT') {
            const tp = (node.getAttribute('type') || 'text').toLowerCase();
            if ((tp === 'submit' || tp === 'button' || tp === 'reset') && node.hasAttribute('value')) {
              attrsToCheck.push('value');
            }
          }
          if (cfg.translateTitleAttr && node.hasAttribute('title')) {
            attrsToCheck.push('title');
          }
          for (const attr of attrsToCheck) {
            const curVal = node.getAttribute(attr);
            if (!curVal) continue;
            const appObj = appliedAttrMap.get(node);
            if (appObj && appObj[attr] === curVal) continue;
            enqueueUnit(curVal, node, (tr) => applyAttr(node, attr, tr));
          }
        }

        // 纯文本块合并（解决 <span>/<b> 拆词）
        if (canMergePureTextBlock(node)) {
          if (!isInViewportZone(node)) return;
          const curFull = normalizeWs(node.textContent || '');
          if (appliedBlockMap.get(node) === curFull) return;
          enqueueUnit(curFull, node, (tr) => applyMergedBlock(node, tr));
          return;
        }

        // 递归子节点
        for (let c = node.firstChild; c; c = c.nextSibling) {
          walk(c);
        }
      } else if (node.nodeType === 3) {
        const parent = node.parentElement;
        if (!parent || SKIP_TAGS.has(parent.tagName)) return;
        if (isInsidePluginUI(parent)) return;
        if (!isInViewportZone(parent)) return;

        const curVal = node.nodeValue;
        if (!curVal || !curVal.trim()) return;
        if (appliedTextMap.get(node) === curVal) return;

        enqueueUnit(curVal, parent, (tr) => applyTextNode(node, tr));
      } else if (node.nodeType === 11 || node.nodeType === 9) {
        // DocumentFragment / ShadowRoot / Document
        for (let c = node.firstChild; c; c = c.nextSibling) {
          walk(c);
        }
      }
    }

    walk(root);

    // 同源 iframe 穿透
    if (root === document.body || root === document) {
      const iframes = document.querySelectorAll('iframe');
      for (const ifr of iframes) {
        try {
          if (ifr.contentDocument && ifr.contentDocument.body) {
            walk(ifr.contentDocument.body);
          }
        } catch (_) {}
      }
    }
  }

  // =========================================================================
  // 10. 极简行协议 AI 调用与调度
  // =========================================================================
  const SYSTEM_PROMPT =
    '你是英文网页游戏(PBBG)中文化引擎。将每行 "id|英文" 译为自然地道的简体中文，严格输出 "id|中文"，不要解释、不要Markdown、不要遗漏或合并行。严格保留 {0} {1} 等占位符原样。专有名词/代码/无需翻译的内容可保留英文或音译。';

  function estimateCost(providerKey, usage) {
    const p = PROVIDERS[providerKey] || PROVIDERS.deepseek;
    const pr = p.pricing || { cacheHit: 0, cacheMiss: 0, output: 0 };
    const hit = usage.cacheHitTokens || 0;
    const miss = Math.max(0, (usage.promptTokens || 0) - hit);
    const out = usage.completionTokens || 0;
    return (hit * pr.cacheHit + miss * pr.cacheMiss + out * pr.output) / 1e6;
  }

  function callLLM(items, runId) {
    return new Promise((resolve) => {
      const providerKey = cfg.provider || 'deepseek';
      const p = PROVIDERS[providerKey] || PROVIDERS.deepseek;
      const apiKey = (cfg.keys[providerKey] || '').trim();
      const model = (cfg.models[providerKey] || '').trim() || p.defaultModel;

      if (!apiKey) {
        resolve({ ok: false, noKey: true, error: `未配置 ${p.name} 的 API Key，当前仅使用本地/词典离线翻译` });
        return;
      }

      const inputLines = items.map((it, idx) => `${idx}|${it.masked.replace(/\r?\n/g, ' ')}`).join('\n');
      const startTime = Date.now();

      const reqBody = {
        model,
        temperature: 0.2,
        messages: [
          { role: 'system', content: SYSTEM_PROMPT },
          { role: 'user', content: inputLines }
        ]
      };
      if (p.disableThinking && !/z1/i.test(model)) {
        reqBody.thinking = { type: 'disabled' };
      }

      GM_xmlhttpRequest({
        method: 'POST',
        url: p.endpoint,
        headers: {
          'Content-Type': 'application/json',
          'Authorization': `Bearer ${apiKey}`
        },
        data: JSON.stringify(reqBody),
        timeout: 45000,
        onload: (res) => {
          const durationMs = Date.now() - startTime;
          if (runId !== currentRunId || !isEnabled) {
            resolve({ ok: false, aborted: true });
            return;
          }
          if (res.status < 200 || res.status >= 300) {
            const errMsg = `HTTP ${res.status}: ${(res.responseText || '').slice(0, 160)}`;
            appendLog({
              ts: new Date().toISOString(),
              domain: ROOT_DOMAIN,
              url: location.href,
              type: 'api_error',
              provider: providerKey,
              model,
              durationMs,
              itemCount: items.length,
              error: errMsg,
              input: inputLines
            });
            resolve({ ok: false, error: errMsg });
            return;
          }

          try {
            const json = JSON.parse(res.responseText);
            const content = (json.choices && json.choices[0] && json.choices[0].message && json.choices[0].message.content) || '';
            const rawUsage = json.usage || {};
            const promptTokens = rawUsage.prompt_tokens || 0;
            const cacheHitTokens = rawUsage.prompt_cache_hit_tokens || (rawUsage.prompt_tokens_details && rawUsage.prompt_tokens_details.cached_tokens) || 0;
            const cacheMissTokens = Math.max(0, promptTokens - cacheHitTokens);
            const completionTokens = rawUsage.completion_tokens || 0;
            const totalTokens = rawUsage.total_tokens || (promptTokens + completionTokens);
            const costRmb = estimateCost(providerKey, { promptTokens, cacheHitTokens, completionTokens });

            const parsedMap = new Map();
            const lines = content.split(/\r?\n/);
            for (const line of lines) {
              const m = line.match(/^\s*(\d+)\s*\|\s*(.+)$/);
              if (!m) continue;
              const idx = Number(m[1]);
              if (idx >= 0 && idx < items.length) {
                parsedMap.set(idx, m[2].trim());
              }
            }

            appendLog({
              ts: new Date().toISOString(),
              domain: ROOT_DOMAIN,
              url: location.href,
              type: 'api_call',
              provider: providerKey,
              model,
              durationMs,
              itemCount: items.length,
              parsedCount: parsedMap.size,
              usage: { promptTokens, cacheHitTokens, cacheMissTokens, completionTokens, totalTokens, costRmb: Number(costRmb.toFixed(6)) },
              input: inputLines,
              output: content.trim()
            });

            resolve({
              ok: true,
              parsedMap,
              usage: { promptTokens, cacheHitTokens, cacheMissTokens, completionTokens, totalTokens, costRmb }
            });
          } catch (e) {
            const errMsg = `解析响应失败: ${e.message}`;
            appendLog({
              ts: new Date().toISOString(),
              domain: ROOT_DOMAIN,
              url: location.href,
              type: 'api_error',
              provider: providerKey,
              model,
              durationMs,
              itemCount: items.length,
              error: errMsg,
              input: inputLines
            });
            resolve({ ok: false, error: errMsg });
          }
        },
        onerror: () => {
          resolve({ ok: false, error: '网络请求失败（请检查接口连通性或代理）' });
        },
        ontimeout: () => {
          resolve({ ok: false, error: '请求超时（45s）' });
        }
      });
    });
  }

  let batchList = [];
  let noKeyWarned = false;

  function scheduleBatchFlush(delay = BATCH_DEBOUNCE_MS) {
    if (batchTimer) {
      clearTimeout(batchTimer);
      batchTimer = null;
    }
    if (delay <= 0) {
      flushPendingToBatches();
    } else {
      batchTimer = setTimeout(flushPendingToBatches, delay);
    }
  }

  function flushPendingToBatches() {
    batchTimer = null;
    if (!isEnabled || pendingQueue.size === 0) {
      updateTopBar();
      return;
    }

    const allItems = Array.from(pendingQueue.values());
    pendingQueue.clear();
    for (const it of allItems) {
      inFlightMap.set(it.masked, it);
    }

    // 切分成批次（最多 25 条 或 1200 字符）
    let curBatch = [];
    let curChars = 0;
    for (const it of allItems) {
      const len = it.masked.length + 6;
      if (curBatch.length >= MAX_BATCH_ITEMS || (curBatch.length > 0 && curChars + len > MAX_BATCH_CHARS)) {
        batchList.push(curBatch);
        totalQueuedBatches++;
        curBatch = [];
        curChars = 0;
      }
      curBatch.push(it);
      curChars += len;
    }
    if (curBatch.length > 0) {
      batchList.push(curBatch);
      totalQueuedBatches++;
    }

    pumpBatches();
  }

  function pumpBatches() {
    if (!isEnabled) return;
    const providerCfg = PROVIDERS[cfg.provider] || PROVIDERS.deepseek;
    const maxConc = providerCfg.concurrency || MAX_CONCURRENCY;
    while (activeRequests < maxConc && batchList.length > 0) {
      const batch = batchList.shift();
      const runId = currentRunId;
      activeRequests++;
      updateTopBar();

      callLLM(batch, runId).then((res) => {
        activeRequests--;
        completedBatches++;
        for (const item of batch) {
          if (inFlightMap.get(item.masked) === item) {
            inFlightMap.delete(item.masked);
          }
        }

        if (runId !== currentRunId || !isEnabled) return;

        if (res.ok) {
          sessionReqs++;
          sessionTokens += res.usage.totalTokens;
          sessionCost += res.usage.costRmb;

          addDomainStats({
            reqs: 1,
            promptTokens: res.usage.promptTokens,
            completionTokens: res.usage.completionTokens,
            totalTokens: res.usage.totalTokens,
            costRmb: res.usage.costRmb
          });

          for (let i = 0; i < batch.length; i++) {
            const item = batch[i];
            const translated = res.parsedMap.get(i);
            if (translated !== undefined && translated !== '') {
              processedKeys.add(item.masked);
              if (canCacheToDict(item.masked, item.cat)) {
                dictSet(item.masked, translated);
              }
              for (const t of item.targets) {
                try {
                  t.applyFn(unmaskNumbers(translated, t.nums));
                } catch (_) {}
              }
            }
          }
        } else if (res.noKey) {
          if (!noKeyWarned) {
            noKeyWarned = true;
            showToast(res.error, false);
          }
          for (const b of batchList) {
            for (const item of b) {
              if (inFlightMap.get(item.masked) === item) inFlightMap.delete(item.masked);
            }
          }
          batchList = [];
        } else if (!res.aborted && res.error) {
          showToast(`翻译接口报错：${res.error}`, true);
        }

        updateTopBar();
        pumpBatches();
      });
    }
    updateTopBar();
  }

  // =========================================================================
  // 11. 增量监听（MutationObserver 父子去重 + 滚动防抖）
  // =========================================================================
  let scanQueue = new Set();
  let scanTimer = null;
  let observer = null;

  function enqueueScanNode(node) {
    if (!isEnabled || !node) return;
    if (isInsidePluginUI(node)) return;
    scanQueue.add(node);
    if (!scanTimer) {
      scanTimer = setTimeout(() => {
        scanTimer = null;
        if (!isEnabled) return;
        const nodes = Array.from(scanQueue);
        scanQueue.clear();
        // 父子去重：若父节点已在队列里，跳过子节点
        const prevHits = sessionLocalHits;
        const roots = nodes.filter((n) => !nodes.some((other) => other !== n && other.contains && other.contains(n)));
        for (const r of roots) scanRoot(r);
        if (pendingQueue.size > 0) scheduleBatchFlush(BATCH_DEBOUNCE_MS);
        else if (sessionLocalHits > prevHits) updateTopBar();
      }, 60);
    }
  }

  let scrollTimer = null;
  function onScroll() {
    if (!isEnabled || !cfg.viewportOnly) return;
    if (scrollTimer) clearTimeout(scrollTimer);
    scrollTimer = setTimeout(() => {
      if (!isEnabled) return;
      scanRoot(document.body);
      if (pendingQueue.size > 0) scheduleBatchFlush(SCROLL_DEBOUNCE_MS);
    }, 120);
  }

  function startObserver() {
    if (observer || !document.body) return;
    observer = new MutationObserver((mutations) => {
      if (!isEnabled) return;
      for (const m of mutations) {
        if (m.type === 'childList') {
          for (const n of m.addedNodes) {
            if (n.nodeType === 1 || n.nodeType === 3) enqueueScanNode(n);
          }
        } else if (m.type === 'characterData' && m.target) {
          if (appliedTextMap.get(m.target) !== m.target.nodeValue) {
            enqueueScanNode(m.target);
          }
        }
      }
    });
    observer.observe(document.body, { childList: true, subtree: true, characterData: true });
    window.addEventListener('scroll', onScroll, { passive: true });
  }

  function stopObserver() {
    if (observer) {
      observer.disconnect();
      observer = null;
    }
    window.removeEventListener('scroll', onScroll);
  }

  // =========================================================================
  // 12. 开关控制与强制重扫
  // =========================================================================
  function isAutoEnabledHere() {
    if (cfg.autoAll) return true;
    if (cfg.autoPages[CURRENT_PAGE_KEY]) return true;
    if (cfg.autoDomains[CURRENT_HOST] || cfg.autoDomains[ROOT_DOMAIN]) return true;
    return false;
  }

  function setAutoScope(on) {
    const next = JSON.parse(JSON.stringify(cfg));
    if (cfg.scopeMode === 'all') {
      next.autoAll = on;
    } else if (cfg.scopeMode === 'page') {
      if (on) next.autoPages[CURRENT_PAGE_KEY] = true;
      else delete next.autoPages[CURRENT_PAGE_KEY];
    } else {
      if (on) next.autoDomains[ROOT_DOMAIN] = true;
      else {
        delete next.autoDomains[ROOT_DOMAIN];
        delete next.autoDomains[CURRENT_HOST];
      }
    }
    saveCfg(next, false);
  }

  function enableTranslation(isManual = false) {
    if (isEnabled) return;
    isEnabled = true;
    currentRunId++;
    noKeyWarned = false;
    totalQueuedBatches = 0;
    completedBatches = 0;
    updateCapsuleUI();
    startObserver();
    scanRoot(document.body);
    if (pendingQueue.size > 0) {
      scheduleBatchFlush(0);
    } else if (isManual) {
      const ds = getDomainStats();
      showToast(`已扫描：本地/词典命中 ${sessionLocalHits} 条 · 本域名累计 ${formatRmb(ds.costRmb)}`, false);
    }
  }

  function disableTranslation() {
    if (!isEnabled) return;
    isEnabled = false;
    currentRunId++;
    if (batchTimer) {
      clearTimeout(batchTimer);
      batchTimer = null;
    }
    pendingQueue.clear();
    inFlightMap.clear();
    batchList = [];
    stopObserver();
    restoreAllOriginal();
    hideTopBar();
    updateCapsuleUI();
  }

  function forceRescan() {
    if (!isEnabled) {
      enableTranslation(true);
      return;
    }
    processedKeys.clear();
    noKeyWarned = false;
    scanRoot(document.body);
    if (pendingQueue.size > 0) {
      scheduleBatchFlush(0);
    } else {
      showToast('已重新扫描：当前可见区域暂无新的未翻译英文', false);
    }
  }

  // =========================================================================
  // 13. UI 组件：悬浮胶囊、顶部计费条、Toast、设置与词典弹窗
  // =========================================================================
  let uiInjected = false;
  let capsuleEl, mainBtnEl, rescanBtnEl, topBarEl, toastEl, modalEl;
  let topBarHideTimer = null;
  let toastTimer = null;

  function injectStyles() {
    if (document.getElementById('pbbg-tr-style')) return;
    const style = document.createElement('style');
    style.id = 'pbbg-tr-style';
    style.setAttribute('data-pbbg-ui', '1');
    style.textContent = `
      #pbbg-tr-capsule {
        position: fixed; z-index: 2147483645; display: flex; align-items: center; gap: 6px;
        background: rgba(24, 24, 28, 0.88); backdrop-filter: blur(8px);
        padding: 4px; border-radius: 999px; box-shadow: 0 4px 16px rgba(0,0,0,0.35);
        user-select: none; touch-action: none; font-family: -apple-system, BlinkMacSystemFont, "Segoe UI", sans-serif;
      }
      #pbbg-tr-main-btn {
        width: 38px; height: 38px; border-radius: 50%; border: none; cursor: pointer;
        font-size: 16px; font-weight: 700; color: #fff; background: #4b5563;
        display: flex; align-items: center; justify-content: center; transition: background 0.2s;
      }
      #pbbg-tr-main-btn.active { background: #10b981; }
      #pbbg-tr-rescan-btn {
        width: 32px; height: 32px; border-radius: 50%; border: none; cursor: pointer;
        font-size: 15px; color: #e5e7eb; background: rgba(255,255,255,0.12);
        display: none; align-items: center; justify-content: center;
      }
      #pbbg-tr-rescan-btn.show { display: flex; }
      #pbbg-tr-bar {
        position: fixed; top: 8px; left: 50%; transform: translateX(-50%);
        z-index: 2147483646; background: rgba(17, 24, 39, 0.92); color: #f9fafb;
        padding: 6px 14px; border-radius: 999px; font-size: 12px; line-height: 1.4;
        box-shadow: 0 4px 14px rgba(0,0,0,0.3); max-width: 92vw; text-align: center;
        display: none; pointer-events: none; font-family: -apple-system, BlinkMacSystemFont, "Segoe UI", sans-serif;
      }
      #pbbg-tr-toast {
        position: fixed; top: 48px; left: 50%; transform: translateX(-50%);
        z-index: 2147483647; background: rgba(31, 41, 55, 0.95); color: #fff;
        padding: 8px 14px; border-radius: 10px; font-size: 13px; max-width: 88vw;
        box-shadow: 0 4px 14px rgba(0,0,0,0.35); display: none; text-align: center;
        font-family: -apple-system, BlinkMacSystemFont, "Segoe UI", sans-serif;
      }
      #pbbg-tr-toast.error { background: rgba(220, 38, 38, 0.95); }
      #pbbg-tr-modal {
        position: fixed; inset: 0; z-index: 2147483647; background: rgba(0,0,0,0.55);
        display: none; align-items: center; justify-content: center; padding: 12px;
        font-family: -apple-system, BlinkMacSystemFont, "Segoe UI", sans-serif;
      }
      #pbbg-tr-modal.open { display: flex; }
      .pbbg-card {
        background: #18181b; color: #f4f4f5; width: 100%; max-width: 440px; max-height: 86vh;
        border-radius: 14px; display: flex; flex-direction: column; overflow: hidden;
        box-shadow: 0 12px 32px rgba(0,0,0,0.5); border: 1px solid #27272a;
      }
      .pbbg-hdr {
        display: flex; align-items: center; justify-content: space-between;
        padding: 12px 16px; border-bottom: 1px solid #27272a; font-size: 15px; font-weight: 700;
      }
      .pbbg-close { background: none; border: none; color: #a1a1aa; font-size: 20px; cursor: pointer; }
      .pbbg-tabs { display: flex; border-bottom: 1px solid #27272a; }
      .pbbg-tab {
        flex: 1; padding: 10px 0; text-align: center; font-size: 13px; cursor: pointer;
        background: none; border: none; color: #a1a1aa; border-bottom: 2px solid transparent;
      }
      .pbbg-tab.active { color: #10b981; border-bottom-color: #10b981; font-weight: 600; }
      .pbbg-body { padding: 14px 16px; overflow-y: auto; flex: 1; font-size: 13px; }
      .pbbg-row { margin-bottom: 12px; }
      .pbbg-label { display: block; font-size: 12px; color: #a1a1aa; margin-bottom: 4px; }
      .pbbg-input, .pbbg-select {
        width: 100%; box-sizing: border-box; background: #27272a; color: #f4f4f5;
        border: 1px solid #3f3f46; border-radius: 8px; padding: 8px 10px; font-size: 13px;
      }
      .pbbg-check {
        display: flex; align-items: center; justify-content: space-between;
        padding: 7px 0; border-bottom: 1px solid #27272a; gap: 10px;
      }
      .pbbg-check span { flex: 1; font-size: 13px; }
      .pbbg-check small { display: block; color: #a1a1aa; font-size: 11px; }
      .pbbg-btn {
        padding: 8px 12px; border-radius: 8px; border: none; cursor: pointer;
        font-size: 13px; font-weight: 600; color: #fff; background: #10b981;
      }
      .pbbg-btn.sec { background: #3f3f46; color: #f4f4f5; }
      .pbbg-btn.danger { background: #dc2626; }
      .pbbg-btn-row { display: flex; gap: 8px; flex-wrap: wrap; margin-top: 8px; }
      .pbbg-stat-box {
        background: #27272a; border-radius: 10px; padding: 10px 12px; margin-bottom: 12px;
        font-size: 12px; line-height: 1.6;
      }
      .pbbg-dict-item {
        background: #27272a; border-radius: 8px; padding: 8px; margin-bottom: 8px;
      }
      .pbbg-dict-en { font-size: 11px; color: #a1a1aa; word-break: break-word; margin-bottom: 4px; }
      .pbbg-dict-actions { display: flex; gap: 6px; margin-top: 6px; }
    `;
    (document.head || document.documentElement).appendChild(style);
  }

  function showToast(msg, isError = false) {
    if (!toastEl) return;
    toastEl.textContent = msg;
    toastEl.className = isError ? 'error' : '';
    toastEl.style.display = 'block';
    if (toastTimer) clearTimeout(toastTimer);
    toastTimer = setTimeout(() => {
      if (toastEl) toastEl.style.display = 'none';
    }, isError ? 4500 : 3000);
  }

  function hideTopBar() {
    if (topBarHideTimer) clearTimeout(topBarHideTimer);
    if (topBarEl) topBarEl.style.display = 'none';
  }

  function updateTopBar() {
    if (!topBarEl || !isEnabled) return;
    if (topBarHideTimer) {
      clearTimeout(topBarHideTimer);
      topBarHideTimer = null;
    }

    const ds = getDomainStats();
    const isWorking = activeRequests > 0 || batchList.length > 0 || pendingQueue.size > 0;

    if (isWorking) {
      topBarEl.textContent = `翻译中 (${completedBatches}/${Math.max(1, totalQueuedBatches)}) · 本地命中 ${sessionLocalHits} · 本域名累计 ${formatRmb(ds.costRmb)}（${ds.reqs}次）`;
      topBarEl.style.display = 'block';
    } else if (sessionReqs > 0 || sessionLocalHits > 0) {
      const diffStr = (sessionCost > 0 && ds.costRmb > sessionCost + 0.00005) ? ` · 本页 +${formatRmb(sessionCost)}` : '';
      topBarEl.textContent = `已完成 · 本地命中 ${sessionLocalHits} · 本域名累计 ${formatRmb(ds.costRmb)}（${ds.reqs}次/${ds.totalTokens} tok${diffStr}）`;
      topBarEl.style.display = 'block';
      topBarHideTimer = setTimeout(() => {
        if (topBarEl) topBarEl.style.display = 'none';
      }, 4000);
    }
  }

  function updateCapsuleUI() {
    if (!mainBtnEl || !rescanBtnEl) return;
    mainBtnEl.textContent = isEnabled ? '中' : '译';
    mainBtnEl.classList.toggle('active', isEnabled);
    rescanBtnEl.classList.toggle('show', isEnabled);
  }

  function buildModalContent(activeTab = 'settings') {
    const card = modalEl.querySelector('.pbbg-card');
    const ds = getDomainStats();
    const dictCount = Object.keys(siteDict).length;
    const logCount = (GM_getValue(LOG_KEY, []) || []).length;

    card.innerHTML = `
      <div class="pbbg-hdr">
        <span>PBBG 大模型汉化 v${SCRIPT_VERSION}</span>
        <button class="pbbg-close" id="pbbg-close-btn">×</button>
      </div>
      <div class="pbbg-tabs">
        <button class="pbbg-tab ${activeTab === 'settings' ? 'active' : ''}" data-tab="settings">接口与过滤</button>
        <button class="pbbg-tab ${activeTab === 'dict' ? 'active' : ''}" data-tab="dict">本域词典 (${dictCount})</button>
        <button class="pbbg-tab ${activeTab === 'logs' ? 'active' : ''}" data-tab="logs">计费与日志 (${logCount})</button>
      </div>
      <div class="pbbg-body" id="pbbg-tab-body"></div>
    `;

    card.querySelector('#pbbg-close-btn').onclick = () => modalEl.classList.remove('open');
    card.querySelectorAll('.pbbg-tab').forEach((btn) => {
      btn.onclick = () => buildModalContent(btn.dataset.tab);
    });

    const body = card.querySelector('#pbbg-tab-body');

    if (activeTab === 'settings') {
      const p = PROVIDERS[cfg.provider] || PROVIDERS.deepseek;
      body.innerHTML = `
        <div class="pbbg-row">
          <label class="pbbg-label">大模型服务商</label>
          <select class="pbbg-select" id="pbbg-provider">
            ${Object.entries(PROVIDERS).map(([k, v]) => `<option value="${k}" ${cfg.provider === k ? 'selected' : ''}>${v.name}</option>`).join('')}
          </select>
        </div>
        <div class="pbbg-row">
          <label class="pbbg-label">API Key（各服务商独立保存）</label>
          <input class="pbbg-input" id="pbbg-apikey" type="password" placeholder="粘贴 ${p.name} API Key（留空则纯离线词典模式）" value="${(cfg.keys[cfg.provider] || '').replace(/"/g, '&quot;')}">
        </div>
        <div class="pbbg-row">
          <label class="pbbg-label" id="pbbg-model-label">自定义模型（留空默认：${p.defaultModel}）</label>
          <input class="pbbg-input" id="pbbg-model" type="text" placeholder="${p.defaultModel}" value="${(cfg.models[cfg.provider] || '').replace(/"/g, '&quot;')}">
        </div>
        <div class="pbbg-row">
          <label class="pbbg-label">自动翻译生效范围（当前根域：${ROOT_DOMAIN}）</label>
          <select class="pbbg-select" id="pbbg-scope">
            <option value="domain" ${cfg.scopeMode === 'domain' ? 'selected' : ''}>当前域名自动生效（推荐）</option>
            <option value="page" ${cfg.scopeMode === 'page' ? 'selected' : ''}>仅当前页面</option>
            <option value="all" ${cfg.scopeMode === 'all' ? 'selected' : ''}>所有网站全局生效</option>
          </select>
        </div>

        <div class="pbbg-check">
          <span>本地零成本引擎<small>内置高频词表 + 时间/日期/等级正则秒翻</small></span>
          <input type="checkbox" id="pbbg-localFast" ${cfg.localFastTranslate ? 'checked' : ''}>
        </div>
        <div class="pbbg-check">
          <span>仅翻译可见视口及下方 1.8 屏<small>关闭则一次性全页扫描；开启可防超长页浪费</small></span>
          <input type="checkbox" id="pbbg-viewportOnly" ${cfg.viewportOnly ? 'checked' : ''}>
        </div>
        <div class="pbbg-check">
          <span>纯文本内联块合并<small>修复 Torn OC 等 span/b 拆词问题</small></span>
          <input type="checkbox" id="pbbg-mergeBlocks" ${cfg.mergeBlocks ? 'checked' : ''}>
        </div>
        <div class="pbbg-check">
          <span>Shadow DOM 穿透<small>支持现代框架组件内部文本</small></span>
          <input type="checkbox" id="pbbg-pierceShadow" ${cfg.pierceShadow ? 'checked' : ''}>
        </div>
        <div class="pbbg-check">
          <span>翻译按钮与输入框提示<small>placeholder 与 input[type=submit/button]</small></span>
          <input type="checkbox" id="pbbg-translateAttrs" ${cfg.translateAttrs ? 'checked' : ''}>
        </div>
        <div class="pbbg-check">
          <span>翻译 title 悬停提示<small>手机端无悬停，建议关闭防重复扣费</small></span>
          <input type="checkbox" id="pbbg-translateTitleAttr" ${cfg.translateTitleAttr ? 'checked' : ''}>
        </div>
        <div class="pbbg-check">
          <span>翻译隐藏 DOM<small>默认关闭，仅遇到隐藏菜单未翻时临时开启</small></span>
          <input type="checkbox" id="pbbg-translateHidden" ${cfg.translateHidden ? 'checked' : ''}>
        </div>
        <div class="pbbg-check">
          <span>翻译玩家名/链接名（永不进词典）</span>
          <input type="checkbox" id="pbbg-translateName" ${cfg.translateName ? 'checked' : ''}>
        </div>
        <div class="pbbg-check">
          <span>翻译聊天区（永不进词典）</span>
          <input type="checkbox" id="pbbg-translateChat" ${cfg.translateChat ? 'checked' : ''}>
        </div>
        <div class="pbbg-check">
          <span>翻译论坛帖/侧边帖（永不进词典）</span>
          <input type="checkbox" id="pbbg-translatePost" ${cfg.translatePost ? 'checked' : ''}>
        </div>

        <div class="pbbg-btn-row">
          <button class="pbbg-btn" id="pbbg-save-btn">保存设置</button>
        </div>
      `;

      const provSel = body.querySelector('#pbbg-provider');
      const keyInp = body.querySelector('#pbbg-apikey');
      const modInp = body.querySelector('#pbbg-model');
      let editingKeys = { ...cfg.keys };
      let editingModels = { ...cfg.models };
      let curProv = cfg.provider;

      provSel.onchange = () => {
        editingKeys[curProv] = keyInp.value.trim();
        editingModels[curProv] = modInp.value.trim();
        curProv = provSel.value;
        const np = PROVIDERS[curProv];
        keyInp.value = editingKeys[curProv] || '';
        keyInp.placeholder = `粘贴 ${np.name} API Key（留空则纯离线词典模式）`;
        modInp.value = editingModels[curProv] || '';
        modInp.placeholder = np.defaultModel;
        const modLbl = body.querySelector('#pbbg-model-label');
        if (modLbl) modLbl.textContent = `自定义模型（留空默认：${np.defaultModel}）`;
      };

      body.querySelector('#pbbg-save-btn').onclick = () => {
        editingKeys[curProv] = keyInp.value.trim();
        editingModels[curProv] = modInp.value.trim();
        const next = {
          ...cfg,
          provider: curProv,
          keys: editingKeys,
          models: editingModels,
          scopeMode: body.querySelector('#pbbg-scope').value,
          localFastTranslate: body.querySelector('#pbbg-localFast').checked,
          viewportOnly: body.querySelector('#pbbg-viewportOnly').checked,
          mergeBlocks: body.querySelector('#pbbg-mergeBlocks').checked,
          pierceShadow: body.querySelector('#pbbg-pierceShadow').checked,
          translateAttrs: body.querySelector('#pbbg-translateAttrs').checked,
          translateTitleAttr: body.querySelector('#pbbg-translateTitleAttr').checked,
          translateHidden: body.querySelector('#pbbg-translateHidden').checked,
          translateName: body.querySelector('#pbbg-translateName').checked,
          translateChat: body.querySelector('#pbbg-translateChat').checked,
          translatePost: body.querySelector('#pbbg-translatePost').checked
        };
        saveCfg(next, true);
        modalEl.classList.remove('open');
        showToast('设置已保存', false);
        if (isEnabled) forceRescan();
      };
    } else if (activeTab === 'dict') {
      body.innerHTML = `
        <div class="pbbg-row">
          <input class="pbbg-input" id="pbbg-dict-search" placeholder="搜索当前域名 (${ROOT_DOMAIN}) 词典...">
        </div>
        <div class="pbbg-btn-row" style="margin-bottom:10px;">
          <button class="pbbg-btn sec" id="pbbg-exp-site">导出本域词典</button>
          <button class="pbbg-btn sec" id="pbbg-exp-all">导出全部站点</button>
          <button class="pbbg-btn sec" id="pbbg-imp-dict">导入 JSON</button>
          <input type="file" id="pbbg-imp-file" accept=".json" style="display:none;">
        </div>
        <div id="pbbg-dict-list"></div>
      `;

      const listEl = body.querySelector('#pbbg-dict-list');
      const searchEl = body.querySelector('#pbbg-dict-search');

      function renderDictList(q = '') {
        const kw = q.trim().toLowerCase();
        const entries = Object.entries(siteDict).filter(([k, v]) =>
          !kw || k.toLowerCase().includes(kw) || String(v).toLowerCase().includes(kw)
        );
        const sliced = entries.slice(0, 60);
        if (!sliced.length) {
          listEl.innerHTML = '<div style="color:#a1a1aa;text-align:center;padding:20px 0;">暂无匹配词条</div>';
          return;
        }
        listEl.innerHTML = '';
        for (const [k, v] of sliced) {
          const div = document.createElement('div');
          div.className = 'pbbg-dict-item';
          div.innerHTML = `
            <div class="pbbg-dict-en"></div>
            <input class="pbbg-input" value="">
            <div class="pbbg-dict-actions">
              <button class="pbbg-btn sec" style="padding:4px 10px;font-size:12px;">保存修改</button>
              <button class="pbbg-btn danger" style="padding:4px 10px;font-size:12px;">删除</button>
            </div>
          `;
          div.querySelector('.pbbg-dict-en').textContent = k;
          const inp = div.querySelector('input');
          inp.value = v;
          const [saveB, delB] = div.querySelectorAll('button');
          saveB.onclick = () => {
            dictSet(k, inp.value.trim());
            flushDictNow();
            showToast('词条已更新', false);
          };
          delB.onclick = () => {
            dictDelete(k);
            flushDictNow();
            renderDictList(searchEl.value);
          };
          listEl.appendChild(div);
        }
        if (entries.length > 60) {
          const tip = document.createElement('div');
          tip.style.cssText = 'color:#a1a1aa;font-size:11px;text-align:center;padding:6px;';
          tip.textContent = `仅展示前 60 条（共 ${entries.length} 条），请输入关键词精确搜索`;
          listEl.appendChild(tip);
        }
      }

      searchEl.oninput = () => renderDictList(searchEl.value);
      renderDictList();

      body.querySelector('#pbbg-exp-site').onclick = () => {
        flushDictNow();
        downloadJson({ version: 2, domain: ROOT_DOMAIN, dict: siteDict }, `pbbg-dict-${ROOT_DOMAIN}.json`);
      };
      body.querySelector('#pbbg-exp-all').onclick = () => {
        flushDictNow();
        const domains = GM_getValue(DICT_INDEX_KEY, [ROOT_DOMAIN]);
        const sites = {};
        for (const d of domains) {
          sites[d] = GM_getValue(getDictKey(d), {});
        }
        downloadJson({ version: 2, allSites: sites }, `pbbg-dict-all-${new Date().toISOString().slice(0, 10)}.json`);
      };
      const fileInp = body.querySelector('#pbbg-imp-file');
      body.querySelector('#pbbg-imp-dict').onclick = () => fileInp.click();
      fileInp.onchange = (e) => {
        const file = e.target.files && e.target.files[0];
        if (!file) return;
        const reader = new FileReader();
        reader.onload = () => {
          try {
            const obj = JSON.parse(reader.result);
            if (obj.allSites && typeof obj.allSites === 'object') {
              for (const [d, dictObj] of Object.entries(obj.allSites)) {
                const cur = GM_getValue(getDictKey(d), {});
                GM_setValue(getDictKey(d), { ...cur, ...dictObj });
                registerDictDomain(d);
              }
              siteDict = GM_getValue(getDictKey(ROOT_DOMAIN), {});
            } else {
              const incoming = (obj.dict && typeof obj.dict === 'object') ? obj.dict : obj;
              for (const [k, v] of Object.entries(incoming)) {
                if (typeof v === 'string') dictSet(k, v);
              }
              flushDictNow();
            }
            showToast('词典导入并合并成功', false);
            buildModalContent('dict');
          } catch (err) {
            showToast('导入失败：JSON 格式错误', true);
          }
        };
        reader.readAsText(file);
      };
    } else if (activeTab === 'logs') {
      body.innerHTML = `
        <div class="pbbg-stat-box">
          <div><strong>当前根域名：</strong>${ROOT_DOMAIN}</div>
          <div><strong>本域名累计请求：</strong>${ds.reqs} 次</div>
          <div><strong>本域名累计 Tokens：</strong>${ds.totalTokens}（输入 ${ds.promptTokens} / 输出 ${ds.completionTokens}）</div>
          <div><strong>本域名累计预估消耗：</strong><span style="color:#34d399;font-weight:700;">${formatRmb(ds.costRmb)}</span></div>
          <div style="color:#a1a1aa;margin-top:4px;">本页本次会话：${sessionReqs} 次请求 · ${sessionTokens} tokens · +${formatRmb(sessionCost)}</div>
        </div>
        <div class="pbbg-btn-row">
          <button class="pbbg-btn" id="pbbg-exp-logs">导出诊断日志 JSON</button>
          <button class="pbbg-btn sec" id="pbbg-clr-stats">清空本域名统计</button>
          <button class="pbbg-btn danger" id="pbbg-clr-logs">清空日志</button>
        </div>
        <p style="color:#a1a1aa;font-size:12px;margin-top:12px;line-height:1.5;">
          日志自动记录最近 ${MAX_LOG_ENTRIES} 条 API 调用（含完整输入/输出/耗时/费用）及设置变更记录，API Key 已自动脱敏。
        </p>
      `;

      body.querySelector('#pbbg-exp-logs').onclick = () => {
        exportLogs();
        showToast('日志已导出', false);
      };
      body.querySelector('#pbbg-clr-stats').onclick = () => {
        clearDomainStats(ROOT_DOMAIN);
        sessionReqs = 0;
        sessionTokens = 0;
        sessionCost = 0;
        showToast(`已清空 ${ROOT_DOMAIN} 的累计计费`, false);
        buildModalContent('logs');
      };
      body.querySelector('#pbbg-clr-logs').onclick = () => {
        clearLogs();
        showToast('诊断日志已清空', false);
        buildModalContent('logs');
      };
    }
  }

  function openSettingsModal() {
    if (!modalEl) return;
    buildModalContent('settings');
    modalEl.classList.add('open');
  }

  function mountUI() {
    if (uiInjected || !document.body) return;
    uiInjected = true;
    injectStyles();

    // 1. 悬浮胶囊
    capsuleEl = document.createElement('div');
    capsuleEl.id = 'pbbg-tr-capsule';
    capsuleEl.setAttribute('data-pbbg-ui', '1');
    const initR = Math.max(4, Math.min(Math.max(4, window.innerWidth - 60), cfg.btnPos.right ?? 14));
    const initB = Math.max(4, Math.min(Math.max(4, window.innerHeight - 60), cfg.btnPos.bottom ?? 140));
    capsuleEl.style.right = `${initR}px`;
    capsuleEl.style.bottom = `${initB}px`;

    mainBtnEl = document.createElement('button');
    mainBtnEl.id = 'pbbg-tr-main-btn';
    mainBtnEl.textContent = '译';
    mainBtnEl.title = '短按开关翻译，长按打开设置';

    rescanBtnEl = document.createElement('button');
    rescanBtnEl.id = 'pbbg-tr-rescan-btn';
    rescanBtnEl.textContent = '↻';
    rescanBtnEl.title = '强制重新扫描当前页面';
    rescanBtnEl.onclick = (e) => {
      e.stopPropagation();
      forceRescan();
    };

    capsuleEl.appendChild(mainBtnEl);
    capsuleEl.appendChild(rescanBtnEl);
    document.body.appendChild(capsuleEl);

    // 拖拽 + 短按开关 + 长按 500ms 打开设置
    let dragStartX = 0, dragStartY = 0, startRight = 0, startBottom = 0;
    let isDragging = false, longPressFired = false, pressTimer = null;

    function onPointerDown(e) {
      if (e.target === rescanBtnEl) return;
      isDragging = false;
      longPressFired = false;
      dragStartX = e.clientX;
      dragStartY = e.clientY;
      startRight = parseFloat(capsuleEl.style.right) || 14;
      startBottom = parseFloat(capsuleEl.style.bottom) || 140;

      pressTimer = setTimeout(() => {
        if (!isDragging) {
          longPressFired = true;
          openSettingsModal();
        }
      }, 500);

      try { mainBtnEl.setPointerCapture && mainBtnEl.setPointerCapture(e.pointerId); } catch (_) {}
    }

    function onPointerMove(e) {
      if (!pressTimer && !isDragging) return;
      const dx = e.clientX - dragStartX;
      const dy = e.clientY - dragStartY;
      if (!isDragging && Math.hypot(dx, dy) > 8) {
        isDragging = true;
        clearTimeout(pressTimer);
        pressTimer = null;
      }
      if (isDragging) {
        const nr = Math.max(4, Math.min(window.innerWidth - 60, startRight - dx));
        const nb = Math.max(4, Math.min(window.innerHeight - 60, startBottom - dy));
        capsuleEl.style.right = `${Math.round(nr)}px`;
        capsuleEl.style.bottom = `${Math.round(nb)}px`;
      }
    }

    function onPointerUp(e) {
      try { if (e && mainBtnEl.releasePointerCapture) mainBtnEl.releasePointerCapture(e.pointerId); } catch (_) {}
      if (pressTimer) {
        clearTimeout(pressTimer);
        pressTimer = null;
      }
      if (isDragging) {
        const next = {
          ...cfg,
          btnPos: {
            right: parseInt(capsuleEl.style.right, 10) || 14,
            bottom: parseInt(capsuleEl.style.bottom, 10) || 140
          }
        };
        saveCfg(next, false);
        isDragging = false;
        return;
      }
      if (!longPressFired) {
        if (isEnabled) {
          setAutoScope(false);
          disableTranslation();
          showToast('已关闭翻译并还原原文', false);
        } else {
          setAutoScope(true);
          enableTranslation(true);
        }
      }
    }

    mainBtnEl.addEventListener('contextmenu', (e) => e.preventDefault());
    mainBtnEl.addEventListener('pointerdown', onPointerDown);
    mainBtnEl.addEventListener('pointermove', onPointerMove);
    mainBtnEl.addEventListener('pointerup', onPointerUp);
    mainBtnEl.addEventListener('pointercancel', () => {
      if (pressTimer) clearTimeout(pressTimer);
      pressTimer = null;
      isDragging = false;
    });

    // 2. 顶部进度与计费栏
    topBarEl = document.createElement('div');
    topBarEl.id = 'pbbg-tr-bar';
    topBarEl.setAttribute('data-pbbg-ui', '1');
    document.body.appendChild(topBarEl);

    // 3. Toast
    toastEl = document.createElement('div');
    toastEl.id = 'pbbg-tr-toast';
    toastEl.setAttribute('data-pbbg-ui', '1');
    document.body.appendChild(toastEl);

    // 4. 设置与词典弹窗
    modalEl = document.createElement('div');
    modalEl.id = 'pbbg-tr-modal';
    modalEl.setAttribute('data-pbbg-ui', '1');
    modalEl.innerHTML = '<div class="pbbg-card"></div>';
    modalEl.onclick = (e) => {
      if (e.target === modalEl) modalEl.classList.remove('open');
    };
    document.body.appendChild(modalEl);

    updateCapsuleUI();

    if (isAutoEnabledHere()) {
      setTimeout(() => enableTranslation(false), 60);
    }
  }

  // 注册油猴菜单入口
  if (typeof GM_registerMenuCommand === 'function') {
    GM_registerMenuCommand('⚙️ 打开 PBBG 汉化设置', openSettingsModal);
    GM_registerMenuCommand('📤 导出诊断日志 JSON', exportLogs);
  }

  if (document.readyState === 'loading') {
    document.addEventListener('DOMContentLoaded', mountUI, { once: true });
  } else {
    mountUI();
  }
})();