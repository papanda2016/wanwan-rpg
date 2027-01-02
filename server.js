const express = require('express');
const http = require('http');
const WebSocket = require('ws');
const fs = require('fs');
const path = require('path');
const crypto = require('crypto');
const zlib = require('zlib');

const app = express();
const server = http.createServer(app);
// 弾幕が激しいときの敵・弾の同期データも受け取れる大きさ（小さすぎると接続が切れる）
const MAX_PAYLOAD = 256 * 1024;
// 通信量を節約：送るデータを圧縮する（前に送った内容との差が小さいほど、よく縮む）
const wss = new WebSocket.Server({
  server,
  maxPayload: MAX_PAYLOAD,
  perMessageDeflate: {
    threshold: 100,
    serverMaxWindowBits: 13,
    zlibDeflateOptions: { level: 3, memLevel: 6 },
    concurrencyLimit: 8,
  },
});

// server.js と同じフォルダにある wanwan-rpg-lan.html を配信
const HTML_PATH = path.join(__dirname, 'wanwan-rpg-lan.html');

let pageTime = 0, pageRaw, pageGz;
app.get('/', (req, res) => {
  if (!fs.existsSync(HTML_PATH)) {
    res
      .status(500)
      .send('ゲームHTMLを読み込めません。server.jsとwanwan-rpg-lan.htmlを同じフォルダに置いてください。');
    return;
  }
  // ゲーム本体も圧縮して送る。前と同じなら「変わっていない」とだけ返す
  const mtime = fs.statSync(HTML_PATH).mtimeMs;
  if (mtime !== pageTime) {
    const raw = fs.readFileSync(HTML_PATH);
    pageRaw = raw;
    pageGz = zlib.gzipSync(raw, { level: 9 });
    pageTime = mtime;
  }
  res.type('html').set({ 'Cache-Control': 'no-cache', Vary: 'Accept-Encoding' });
  if (req.acceptsEncodings('gzip') === 'gzip') res.set('Content-Encoding', 'gzip').send(pageGz);
  else res.send(pageRaw);
});

// server.js などのソースは公開しない（HTMLだけを配信）

// プレイヤー管理: ws -> { ws, id, name, lv, room, z, dg, ins, ... }
const clients = new Map();
// 部屋ごとの敵・弾管理: roomKey -> { hostWs, enemies: Map, bullets: Map }
const rooms = new Map();
// パーティー管理: partyId -> { id, leader, members: [{ id, name }] }
const parties = new Map();
// プレイヤーID -> partyId
const playerParty = new Map();
// プレゼント申請: token -> { fromId, toId, itemId, fromName, timer }
const pendingGifts = new Map();
// フレンド申請: 相手ID -> 申請者IDのSet（フレンド一覧そのものは各ブラウザに保存）
const pendingFriendRequests = new Map();
const pendingFriendRemovals = new Map();
const GIFTABLE_ITEMS = new Set(['b1','b2','b3','b4','m1','m2','m3','c1','c2','c3','ms','xp','gr','sm','hu','hd','rs','cr','sr','sb','sg','sw','sk','bk','sp','dg','gs','bm']);

// レイド: エリア番号 -> 開催する曜日（0=日 … 6=土）。時間は日本時間の8:00〜20:00
const RAID_DAYS = {
  43: [0,1,2,3,4,5,6], 56: [0,1,2,3,4,5,6], // ネオマシンレイド
  0: [0,1,2,3,4,5,6], 4: [3,5], 6: [1,2,3], 8: [3,6], 10: [1,4], 12: [6,0], 13: [4,5],
  15: [3,6], 17: [1,0], 18: [3,0], 20: [5,6], 22: [1,5], 23: [1,4], 32: [1,6],
  // スーパーボスレイド（エリア番号×100＋50。いつでも開催）
  650: [0,1,2,3,4,5,6], 1350: [0,1,2,3,4,5,6], 2350: [0,1,2,3,4,5,6], 4950: [0,1,2,3,4,5,6], 6150: [0,1,2,3,4,5,6],
  5901: [0,1,2,3,4,5,6], 5902: [0,1,2,3,4,5,6], 5903: [0,1,2,3,4,5,6],
};
const raidArea = (k) => (k > 100 ? Math.floor(k / 100) : k);
// プレゼントできるアクセサリ：acc:◯◯（アクセサリ）、hat:番号（ぼうし）
const GIFT_ACC = /^(acc:[A-Za-z0-9]{1,12}|hat:\d{1,2})$/;
// プレゼントは、おたがいにフレンド登録している相手だけ
const mutualFriends = (a, b) => !!(a.id && b.id && a.friends?.has(b.id) && b.friends?.has(a.id));
const raidQueues = new Map(); // エリア番号 -> 待機中のwsのSet

const SUPER_RAIDS = new Set([650, 1350, 2350, 4950, 6150]);

function raidOpen(z) {
  if (SUPER_RAIDS.has(z)) return true;
  const jst = new Date(Date.now() + 9 * 3600 * 1000);
  const h = jst.getUTCHours();
  return !!RAID_DAYS[z]?.includes(jst.getUTCDay()) && h >= 8 && h < 20;
}

function leaveRaidQueues(ws) {
  for (const [z, q] of raidQueues) {
    if (q.delete(ws)) for (const w of q) safeSend(w, { type: 'raid_wait', n: q.size });
  }
}

function startRaid(members, z) {
  const id = crypto.randomBytes(8).toString('hex');
  for (const w of members) {
    leaveRaidQueues(w);
    clients.get(w).raid = id;
    safeSend(w, { type: 'raid_start', id, z });
  }
}

function joinRaid(ws, info, z) {
  if (!info.id || !RAID_DAYS[z] || info.room !== `${raidArea(z)}:0`) return;
  const note = (text) => safeSend(ws, { type: 'raid_note', text });
  if (!raidOpen(z)) return note('今はレイドが開催していません。');
  const party = parties.get(playerParty.get(info.id));
  if (party) {
    if (party.leader !== info.id) return note('パーティーを解除しないと入れません。');
    startRaid(party.members.map((m) => findClientById(m.id)?.ws).filter(Boolean), z);
    return;
  }
  if (!raidQueues.has(z)) raidQueues.set(z, new Set());
  const q = raidQueues.get(z);
  q.add(ws);
  // 移動した人・切断した人・パーティーに入った人は待機から外す
  for (const w of q) {
    const c = clients.get(w);
    if (!c || c.room !== `${raidArea(z)}:0` || playerParty.has(c.id) || w.readyState !== WebSocket.OPEN) q.delete(w);
  }
  if (q.size >= 3) startRaid([...q].slice(0, 3), z);
  else for (const w of q) safeSend(w, { type: 'raid_wait', n: q.size });
}

// ===== プレイヤー名の登録（重複チェックなし：常にOKを返す） =====
function handleName(ws, msg) {
  const name = typeof msg.name === 'string' ? msg.name.slice(0, 24) : '';
  if (!name) return;
  safeSend(ws, { type: 'name_result', name, ok: true });
}

// ===== 不適切な言葉のフィルター（言葉を足すときは NG_WORDS に「|ことば」を追加） =====
// ひらがな・カタカナ・全角半角・あいだの空白や記号の違いは、そろえてから調べる
const NG_WORDS = /死ね|氏ね|^しね|(お前|おまえ|てめえ|あんた|きみ|君|はやく|早く)は?しね|しねしね|殺す|ころすぞ|ぶっころ|しんで(くれ|ほし)|死んで(くれ|ほし)|消えろ|きえろ|自殺しろ|じさつしろ|ばか(?!り)|馬鹿|あほ(?!うどり)|阿呆|くそ|糞|かすが|きもい|きしょい|うざい|うぜえ|ぶさいく|(?<!つ)ぶす|でぶ|くず(?!もち|れ|し)|ごみ(人間|野郎)|がいじ|池沼|きちがい|基地外|せっくす|sex|ちんこ|ちんぽ|まんこ|おっぱい|えろい|えろ画像|れいぷ|fuck|shit|bitch|住所(を)?おしえ|住所(を)?教え|じゅうしょおしえ|電話番号|でんわばんごう|らいんid|lineid|裸|はだか(の)?(写真|画像)/;
function isBadText(value) {
  const t = String(value).normalize('NFKC').toLowerCase()
    .replace(/[ァ-ヶ]/g, (c) => String.fromCharCode(c.charCodeAt(0) - 96));
  // 個人情報（メールアドレス・URL・電話番号）
  if (/[\w.+-]+@[\w-]+\.\w+|https?:|www\./.test(t)) return true;
  if (/(?<!\d)0\d{1,4}[-\s.]?\d{1,4}[-\s.]?\d{4}(?!\d)/.test(t)) return true;
  return NG_WORDS.test(t.replace(/[\s・.,。、_\-ー〜~*!！?？'"]/g, ''));
}
const NG_NOTE = '不適切な言葉や個人情報がふくまれているので送れません';

// ===== フレンドのオンライン通知（Webプッシュ） =====
let webpush = null;
try { webpush = require('web-push'); } catch (_) { console.warn('web-push が未インストールのため通知は使えません'); }
const VAPID_PUBLIC = (process.env.VAPID_PUBLIC_KEY || '').trim();
const VAPID_PRIVATE = (process.env.VAPID_PRIVATE_KEY || '').trim();
const pushReady = !!(webpush && VAPID_PUBLIC && VAPID_PRIVATE);
const tokenKey = crypto.createHash('sha256').update('push:' + VAPID_PRIVATE).digest();
const pushSentAt = new Map(); // 同じ人の通知は10分に1回まで
const PUSH_HOSTS = /(^|\.)(fcm\.googleapis\.com|push\.services\.mozilla\.com|push\.apple\.com|notify\.windows\.com)$/;

// 通知の宛先は暗号化して相手の端末に預ける（サーバーが再起動しても使えるように）
function sealToken(data) {
  const iv = crypto.randomBytes(12);
  const c = crypto.createCipheriv('aes-256-gcm', tokenKey, iv);
  const body = Buffer.concat([c.update(JSON.stringify(data), 'utf8'), c.final()]);
  return Buffer.concat([iv, c.getAuthTag(), body]).toString('base64url');
}
function openToken(token) {
  try {
    const b = Buffer.from(token, 'base64url');
    const d = crypto.createDecipheriv('aes-256-gcm', tokenKey, b.subarray(0, 12));
    d.setAuthTag(b.subarray(12, 28));
    return JSON.parse(Buffer.concat([d.update(b.subarray(28)), d.final()]).toString('utf8'));
  } catch (_) { return null; }
}
function notifyOnline(ws, info, ownerId) {
  const data = openToken(info.tokens?.get(ownerId) || '');
  if (!pushReady || info.quiet || !info.id || !info.name || !data || data.o !== ownerId || !info.friends?.has(ownerId)) return;
  const key = ownerId + '<' + info.id;
  if (Date.now() - (pushSentAt.get(key) || 0) < 10 * 60 * 1000) return;
  pushSentAt.set(key, Date.now());
  const payload = JSON.stringify({ from: info.id, body: `フレンドの${info.name}さんがオンラインです！` });
  webpush.sendNotification(data.s, payload, {
    TTL: 300,
    vapidDetails: { subject: 'https://github.com', publicKey: VAPID_PUBLIC, privateKey: VAPID_PRIVATE },
  }).catch((e) => {
    if (e.statusCode === 404 || e.statusCode === 410) safeSend(ws, { type: 'friend_token_gone', id: ownerId });
    else console.warn('通知の送信に失敗', e.statusCode || e.message);
  });
}
function handlePush(ws, info, msg) {
  if (msg.type === 'push_register') {
    const s = msg.sub;
    let url = null;
    try { url = new URL(s.endpoint); } catch (_) {}
    if (!pushReady || !info.id || url?.protocol !== 'https:' || !PUSH_HOSTS.test(url.hostname)
      || typeof s.keys?.p256dh !== 'string' || typeof s.keys?.auth !== 'string') {
      return safeSend(ws, { type: 'push_token', token: null });
    }
    const sub = { endpoint: s.endpoint, keys: { p256dh: s.keys.p256dh.slice(0, 200), auth: s.keys.auth.slice(0, 100) } };
    return safeSend(ws, { type: 'push_token', token: sealToken({ o: info.id, s: sub }) });
  }
  if (typeof msg.token !== 'string' || msg.token.length > 4000) return;
  if (msg.type === 'push_share') {
    // おたがいにフレンドで、いまオンラインの相手にだけ宛先を預ける
    if (!info.id || openToken(msg.token)?.o !== info.id) return;
    for (const [w, c] of clients) {
      if (c.id && info.friends?.has(c.id) && c.friends?.has(info.id)) safeSend(w, { type: 'friend_token', id: info.id, token: msg.token });
    }
    return;
  }
  if (msg.type === 'push_friend' && typeof msg.id === 'string') {
    info.tokens = info.tokens || new Map();
    if (info.tokens.size < 200) info.tokens.set(msg.id, msg.token);
    notifyOnline(ws, info, msg.id);
  }
}
app.get('/push-key', (req, res) => res.json({
  key: pushReady ? VAPID_PUBLIC : null,
  reason: !webpush ? 'package.jsonを差し替えて再デプロイしてください' : !pushReady ? 'RenderのEnvironmentに通知の鍵を2つ追加してください' : '',
}));
app.get('/sw.js', (req, res) => res.type('application/javascript').set('Cache-Control', 'no-cache').send(`
// ゲーム画面を端末に保存して、サーバーが休んでいる間は保存した画面で始める（Renderの起動待ち画面を出さない）
const CACHE = 'wanwan-page-v1';
// 本物のゲームだけを保存する（Renderの起動待ち画面やエラー画面は保存しない）
async function fetchGame() {
  const res = await fetch('/', { cache: 'no-cache' });
  if (!res.ok || !(await res.clone().text()).includes('<title>ワンワンRPG</title>')) return { res, game: false };
  await (await caches.open(CACHE)).put('/', res.clone());
  return { res, game: true };
}
self.addEventListener('install', (e) => {
  self.skipWaiting();
  e.waitUntil(fetchGame().catch(() => {}));
});
self.addEventListener('activate', (e) => e.waitUntil(clients.claim()));
self.addEventListener('fetch', (e) => {
  const url = new URL(e.request.url);
  if (e.request.mode !== 'navigate' || url.origin !== self.location.origin || url.pathname !== '/') return;
  const net = fetchGame();
  e.waitUntil(net.catch(() => {}));
  e.respondWith((async () => {
    const saved = await (await caches.open(CACHE)).match('/');
    if (!saved) return (await net).res;
    // 起きているサーバーからは最新版を使う。4秒で来なければ保存した画面
    const late = new Promise((ok) => setTimeout(ok, 4000));
    const got = await Promise.race([net.catch(() => null), late]);
    return got && got.game ? got.res : saved;
  })());
});
self.addEventListener('push', (e) => {
  const d = e.data ? e.data.json() : {};
  e.waitUntil(self.registration.showNotification('ワンワンRPG', { body: d.body || '', tag: 'friend-' + d.from }));
});
self.addEventListener('notificationclick', (e) => {
  e.notification.close();
  e.waitUntil(clients.matchAll({ type: 'window' }).then((l) => (l[0] ? l[0].focus() : clients.openWindow('/'))));
});
`));
app.get('/manifest.json', (req, res) => res.json({ name: 'ワンワンRPG', short_name: 'ワンワンRPG', start_url: '/', display: 'standalone' }));

// ===== 花壇の外のガーデニング（全員で共有） =====
const DECO_KEYS = new Set(['t_r', 't_y', 't_w', 't_p', 'r_r', 'r_y', 'r_p', 'r_k', 'r_g', 'st', 'h_b', 'h_p', 'a_b', 'a_r', 'sun', 'nano', 'tanpo']);
const DECO_FILE = path.join(__dirname, 'garden-deco.json');
const DECO_MAX = 10; // 1か所の本数。こえたら古い順に消える
// 古い順に並べて、重複を除き、新しい DECO_MAX 本だけ残す（前の形式の1本だけの保存も読める）
function cleanDeco(...values) {
  const map = new Map();
  for (const d of values.flat()) {
    if (!d || !DECO_KEYS.has(d.k) || !Number.isFinite(d.t)) continue;
    const t = Math.min(d.t, Date.now());
    map.set(`${t}:${d.k}`, { k: d.k, t });
  }
  return [...map.values()].sort((a, b) => a.t - b.t).slice(-DECO_MAX);
}
let sharedDeco = Array.from({ length: 6 }, () => []);
try {
  const saved = JSON.parse(fs.readFileSync(DECO_FILE, 'utf8'));
  if (Array.isArray(saved)) sharedDeco = sharedDeco.map((_, i) => cleanDeco(saved[i]));
} catch (_) {}
function sendDeco() {
  for (const w of clients.keys()) safeSend(w, { type: 'deco_state', deco: sharedDeco });
}
function saveSharedDeco() {
  fs.writeFile(DECO_FILE, JSON.stringify(sharedDeco), () => {});
}
function handleDeco(ws, msg) {
  if (msg.type === 'deco_set') {
    if (!Number.isInteger(msg.i) || msg.i < 0 || msg.i > 5 || !DECO_KEYS.has(msg.k)) return;
    // 同じ瞬間の花が1本にまとまらないように、時刻は必ず前より後にする
    const last = sharedDeco[msg.i].at(-1);
    sharedDeco[msg.i] = [...sharedDeco[msg.i], { k: msg.k, t: Math.max(Date.now(), (last?.t || 0) + 1) }].slice(-DECO_MAX);
    saveSharedDeco();
    return sendDeco();
  }
  // サーバーが再起動して消えた分は、プレイヤーの端末に残っている新しい方で戻す
  let changed = false;
  for (let i = 0; i < 6; i++) {
    const merged = cleanDeco(sharedDeco[i], Array.isArray(msg.deco) ? msg.deco[i] : null);
    if (JSON.stringify(merged) !== JSON.stringify(sharedDeco[i])) { sharedDeco[i] = merged; changed = true; }
  }
  if (changed) { saveSharedDeco(); return sendDeco(); }
  safeSend(ws, { type: 'deco_state', deco: sharedDeco });
}

// いちご狩り体験の自己ベスト
const berryRecords = new Map(); // id -> { name, best, friends }
function handleBerry(ws, info, msg) {
  if (!info.id) return;
  const best = Math.max(0, Math.min(999, Math.floor(Number(msg.best) || 0)));
  const friends = new Set(Array.isArray(msg.friends) ? msg.friends.filter((v) => typeof v === 'string').slice(0, 200) : []);
  const game = msg.game === 'train' ? 'train' : 'berry';
  const key = `${game}:${info.id}`;
  const old = berryRecords.get(key);
  berryRecords.set(key, { name: info.name, best: Math.max(best, old?.best || 0), friends });
  const party = parties.get(playerParty.get(info.id));
  const inParty = new Set((party?.members || []).map((m) => m.id));
  const list = [];
  for (const [k, r] of berryRecords) {
    const id = k.slice(game.length + 1);
    if (!k.startsWith(`${game}:`) || id === info.id || !r.best) continue;
    if (inParty.has(id) || (friends.has(id) && r.friends.has(info.id))) list.push({ name: r.name, best: r.best });
  }
  safeSend(ws, { type: 'berry_rank', game, list: list.sort((a, b) => b.best - a.best).slice(0, 50) });
}

// ===== 案内掲示板（ランキング・付箋）と草むしり =====
const BOARD_FILE = path.join(__dirname, 'board.json');
let board = { scores: {}, notes: [], seen: {} };
try { board = { ...board, ...JSON.parse(fs.readFileSync(BOARD_FILE, 'utf8')) }; } catch (_) {}
let boardTimer = null;
function saveBoard() {
  if (boardTimer) return;
  boardTimer = setTimeout(() => { boardTimer = null; fs.writeFile(BOARD_FILE, JSON.stringify(board), () => {}); }, 2000);
}
const monthNow = () => new Date(Date.now() + 9 * 3600 * 1000).toISOString().slice(0, 7);
const NOTE_LIFE = 72 * 3600 * 1000;
// 書いた人が72時間ログインしていない付箋は消す
function cleanNotes() {
  const before = board.notes.length;
  board.notes = board.notes.filter((n) => Date.now() - (board.seen[n.owner] || 0) < NOTE_LIFE);
  if (board.notes.length !== before) saveBoard();
}
const sendNotes = (w) => safeSend(w, { type: 'board_notes', notes: board.notes });
function handleBoard(ws, info, msg) {
  if (!info.id) return;
  board.seen[info.id] = Date.now();
  if (msg.type === 'board_sync') {
    const num = (v) => Math.max(0, Math.min(9999, Math.floor(Number(v) || 0)));
    const friends = Array.isArray(msg.friends) ? msg.friends.filter((v) => typeof v === 'string').slice(0, 200) : [];
    const mine = board.scores[info.id] || { berry: {}, train: {} };
    for (const game of ['berry', 'train']) {
      const v = msg.scores?.[game] || {};
      const old = mine[game] || {};
      const monthBest = Math.max(old.month === monthNow() ? old.mbest || 0 : 0, v.month === monthNow() ? num(v.mbest) : 0);
      mine[game] = { best: Math.max(old.best || 0, num(v.best), monthBest), month: monthNow(), mbest: monthBest };
    }
    board.scores[info.id] = { ...mine, name: info.name, friends };
    // 記録が見えるのは、自分・フレンド（おたがいに登録）・パーティーだけ
    const party = parties.get(playerParty.get(info.id));
    const inParty = new Set((party?.members || []).map((m) => m.id));
    const visible = Object.entries(board.scores).filter(([id, r]) => id === info.id || inParty.has(id) || (friends.includes(id) && r.friends.includes(info.id)));
    const rank = {};
    for (const game of ['berry', 'train']) {
      const top = (pick) => visible.map(([, r]) => ({ name: r.name, score: pick(r[game] || {}) })).filter((r) => r.score > 0).sort((a, b) => b.score - a.score).slice(0, 5);
      rank[`${game}Month`] = top((g) => (g.month === monthNow() ? g.mbest : 0));
      rank[`${game}All`] = top((g) => g.best);
    }
    saveBoard();
    cleanNotes();
    safeSend(ws, { type: 'board_rank', rank });
    return sendNotes(ws);
  }
  if (msg.type === 'note_add') {
    const n = msg.note || {};
    if (typeof n.id !== 'string' || typeof n.img !== 'string' || !/^data:image\/jpeg;base64,[A-Za-z0-9+/=]+$/.test(n.img) || n.img.length > 14000) return;
    const id = n.id.slice(0, 40);
    if (board.notes.some((q) => q.id === id)) return;
    if (board.notes.filter((q) => q.owner === info.id).length >= 10) return safeSend(ws, { type: 'dm_note', text: '付箋は1人10まいまでです' });
    const clamp = (v) => Math.max(0, Math.min(1, Number(v) || 0));
    board.notes.push({ id, owner: info.id, name: info.name, x: clamp(n.x), y: clamp(n.y), img: n.img });
    if (board.notes.length > 120) board.notes.shift();
  } else {
    board.notes = board.notes.filter((q) => !(q.id === msg.id && q.owner === info.id));
  }
  saveBoard();
  for (const w of clients.keys()) sendNotes(w);
}
function handleGrass(ws, msg) {
  if (![0, 49].includes(msg.z) || !Number.isInteger(msg.i) || msg.i < 0 || msg.i >= 80) return;
  for (const w of clients.keys()) if (w !== ws) safeSend(w, { type: 'grass', z: msg.z, i: msg.i });
}

// ===== 自宅の公開と訪問（公開中の家の情報は、持ち主がつながっている間だけサーバーが覚える） =====
const HOME_AUD = new Set(['friends', 'party', 'fp', 'world']);
const HOME_GUEST_MAX = 8;
const inRange = (v, lo, hi) => Math.max(lo, Math.min(hi, Math.round(Number(v) || 0)));
// 受け取った模様替えは、決まった形だけを残す
function cleanHome(d) {
  if (!d || typeof d !== 'object') return null;
  const list = (a) => (Array.isArray(a) ? a.slice(0, 4).map((v) => inRange(v, 0, 30)) : []);
  const put = {};
  for (const n of [1, 2, 3, 4]) {
    put[n] = (Array.isArray(d.put?.[n]) ? d.put[n] : []).slice(0, 60)
      .filter((q) => Array.isArray(q) && typeof q[0] === 'string' && /^\w{1,16}$/.test(q[0]))
      .map((q) => {
        let x2 = 0;
        if (q[0] === 'hook') x2 = { c: q[7]?.c && Object.keys(q[7].c).length ? { x: 1 } : {} };
        else if (Number.isFinite(q[7]?.sw)) x2 = { sw: inRange(q[7].sw, 8, 256), sh: inRange(q[7].sh, 8, 136) };
        else if (typeof q[7]?.tr === 'string' && /^[.hvabcd]{24}$/.test(q[7].tr)) x2 = { tr: q[7].tr };
        else if (Array.isArray(q[7]?.words)) x2 = { words: q[7].words.slice(0, 30).filter((w) => typeof w === 'string').map((w) => w.slice(0, 20)).filter((w) => !isBadText(w)) };
        else if (Number.isFinite(q[7]?.w)) x2 = { w: q[7].w };
        return [q[0], inRange(q[1], 0, 320), inRange(q[2], 0, 240), inRange(q[3], 0, 3), q[4] ? 1 : 0, inRange(q[5], 0, 99), q[6] ? 1 : 0, x2];
      });
  }
  return { fl: inRange(d.fl, 2, 4), w: list(d.w), f: list(d.f), put };
}
function canVisit(host, guest) {
  if (!host.homePub || !host.id || !guest.id || host.id === guest.id) return false;
  const aud = host.homePub.aud;
  if (aud === 'world') return true;
  const friend = mutualFriends(host, guest);
  const party = playerParty.has(host.id) && playerParty.get(host.id) === playerParty.get(guest.id);
  return (aud === 'friends' && friend) || (aud === 'party' && party) || (aud === 'fp' && (friend || party));
}
const guestsOf = (hostId) => [...clients.values()].filter((c) => c.homeAt === hostId);
// 同じ家にいる人（持ち主とお客さん）にだけ送る
function sendHome(hostId, obj, except) {
  for (const c of clients.values()) if (c !== except && (c.homeAt === hostId || c.id === hostId)) safeSend(c.ws, obj);
}
function kickGuest(c, text) {
  const hostId = c.homeAt;
  c.homeAt = null;
  safeSend(c.ws, { type: 'home_kick', text });
  sendHome(hostId, { type: 'home_gone', id: c.id }, c);
}
function leaveHome(info) {
  if (info.homeAt) {
    sendHome(info.homeAt, { type: 'home_gone', id: info.id }, info);
    info.homeAt = null;
  } else if (info.id) {
    for (const c of guestsOf(info.id)) safeSend(c.ws, { type: 'home_gone', id: info.id });
  }
}
function handleHome(ws, info, msg) {
  if (msg.type === 'home_publish') {
    const data = HOME_AUD.has(msg.aud) ? cleanHome(msg.data) : null;
    info.homePub = data ? { aud: msg.aud, data } : null;
    if (!info.id) return;
    for (const c of guestsOf(info.id)) {
      if (!canVisit(info, c)) kickGuest(c, '家の公開が変わったので、外に出たよ');
      else safeSend(c.ws, { type: 'home_data', id: info.id, data });
    }
    return;
  }
  if (!info.id) return;
  if (msg.type === 'home_list') {
    const byId = new Map();
    for (const c of clients.values()) if (c.id && c.ws.readyState === WebSocket.OPEN && canVisit(c, info)) byId.set(c.id, c);
    const list = [...byId.values()].slice(0, 60).map((c) => ({ id: c.id, name: c.name, lv: c.lv, aud: c.homePub.aud, n: guestsOf(c.id).length }));
    return safeSend(ws, { type: 'home_list', list });
  }
  if (msg.type === 'home_visit') {
    const host = findClientById(typeof msg.to === 'string' ? msg.to.slice(0, 64) : '')?.info;
    if (!host || !canVisit(host, info)) return safeSend(ws, { type: 'home_deny', text: 'その家には いま入れないよ' });
    if (guestsOf(host.id).length >= HOME_GUEST_MAX) return safeSend(ws, { type: 'home_deny', text: 'お客さんがいっぱいだよ' });
    leaveHome(info);
    info.homeAt = host.id;
    safeSend(ws, { type: 'home_enter', id: host.id, name: host.name, data: host.homePub.data });
    // 同じ人が出たり入ったりをくり返しても、通知は1分に1回まで
    const key = `${host.id}<${info.id}`;
    if (Date.now() - (guestToldAt.get(key) || 0) > 60 * 1000) {
      guestToldAt.set(key, Date.now());
      safeSend(host.ws, { type: 'home_guest', id: info.id, name: info.name });
    }
    return;
  }
  if (msg.type === 'home_leave') return leaveHome(info);
  // home_pos：家の中での位置
  const hostId = msg.own ? info.id : info.homeAt;
  if (!hostId) return;
  if (!msg.own) {
    const host = findClientById(hostId)?.info;
    if (!host || !canVisit(host, info)) return kickGuest(info, 'この家には いられなくなったよ');
  } else if (info.homeAt) {
    leaveHome(info);
  }
  const acc = {};
  if (msg.acc && typeof msg.acc === 'object') {
    for (const [k, v] of Object.entries(msg.acc).slice(0, 14)) acc[k] = typeof v === 'number' ? v : String(v).slice(0, 8);
  }
  sendHome(hostId, {
    type: 'home_pos', hm: hostId, id: info.id, name: info.name,
    fl: inRange(msg.fl, 1, 4), x: inRange(msg.x, 0, 320), y: inRange(msg.y, 0, 240), d: inRange(msg.d, 0, 3),
    an: inRange(msg.an, 0, 1e9), k: typeof msg.k === 'number' ? msg.k : String(msg.k).slice(0, 12),
    hat: inRange(msg.hat, -1, 99), col: inRange(msg.col, 0, 9), acc, sit: msg.sit ? 1 : 0,
  }, info);
}
const guestToldAt = new Map();

// 一斉凍結状態
let globalFreezeUntil = 0;

// 作者コマンド用パスワード（Renderの環境変数で設定。未設定なら作者コマンドは無効）
const ADMIN_PASSWORD = process.env.ADMIN_PASSWORD || '';
const PARTY_PFX_HEAD = '§PARTY§';
let adminFails = 0;
let adminFailSince = 0;

const sha256 = (s) => crypto.createHash('sha256').update(String(s)).digest();

// 10分間に20回まちがえると、しばらく受け付けない
function checkAdmin(ws, password) {
  const now = Date.now();
  if (now - adminFailSince > 10 * 60 * 1000) {
    adminFails = 0;
    adminFailSince = now;
  }
  const ok =
    !!ADMIN_PASSWORD &&
    adminFails < 20 &&
    typeof password === 'string' &&
    crypto.timingSafeEqual(sha256(password), sha256(ADMIN_PASSWORD));
  if (!ok) {
    adminFails++;
    safeSend(ws, { type: 'admin_denied' });
  }
  return ok;
}

function getRoom(roomKey) {
  if (!rooms.has(roomKey)) {
    rooms.set(roomKey, {
      hostWs: null,
      snapAt: Date.now(), // 敵管理役から最後にデータが届いた時刻
      enemies: new Map(),
      bullets: new Map(),
    });
  }
  return rooms.get(roomKey);
}

function safeSend(ws, obj) {
  if (ws && ws.readyState === WebSocket.OPEN) {
    ws.send(JSON.stringify(obj));
  }
}

function broadcastAll(obj, excludeWs = null) {
  const data = JSON.stringify(obj);
  wss.clients.forEach((client) => {
    if (client !== excludeWs && client.readyState === WebSocket.OPEN) {
      client.send(data);
    }
  });
}

function broadcastRoom(roomKey, obj, excludeWs = null) {
  const data = JSON.stringify(obj);
  clients.forEach((info, ws) => {
    if (info.room === roomKey && ws !== excludeWs && ws.readyState === WebSocket.OPEN) {
      ws.send(data);
    }
  });
}

function findClientById(playerId) {
  // 再読み込みの直後は、切れかけの古い接続が残っていることがあるので、新しい方を使う
  let found = null;
  for (const [ws, info] of clients.entries()) {
    if (info.id === playerId && ws.readyState === WebSocket.OPEN) found = { ws, info };
  }
  return found;
}

// オンライン人数：同じ人の接続が2つ残っていても1人と数える
function onlineCount() {
  return new Set([...clients.values()].map((c) => c.id).filter(Boolean)).size;
}

// 同じIDの古い接続に返事があるか確かめて、なければ切る（別のタブで本当に遊んでいる場合は残す）
function dropStale(newWs, playerId) {
  for (const [ws, info] of clients) {
    if (ws === newWs || info.id !== playerId) continue;
    ws.isAlive = false;
    try { ws.ping(); } catch (_) {}
    setTimeout(() => { if (!ws.isAlive) ws.terminate(); }, 4000);
  }
}

function broadcastOnlineCount() {
  broadcastAll({ type: 'online_count', n: onlineCount() });
}

function electRoomHost(roomKey) {
  const room = rooms.get(roomKey);
  if (!room) return;

  const members = [...clients.entries()].filter(
    ([ws, info]) => info.room === roomKey && ws.readyState === WebSocket.OPEN
  );

  if (members.length === 0) {
    rooms.delete(roomKey);
    return;
  }

  // 今のホストがまだこの部屋にいればそのまま維持
  if (room.hostWs && clients.get(room.hostWs)?.room === roomKey && room.hostWs.readyState === WebSocket.OPEN) {
    return;
  }

  // 先頭のプレイヤーを新しい敵管理役（ホスト）にする
  // （メニュー中・家の中などの人より、動ける人を優先する）
  const [newHostWs] = members.find(([, info]) => !info.busy) || members[0];
  setRoomHost(roomKey, room, newHostWs, members);
}

function setRoomHost(roomKey, room, hostWs, members) {
  room.hostWs = hostWs;
  room.snapAt = Date.now();
  for (const [ws] of members) {
    safeSend(ws, { type: 'net_role', host: ws === hostWs, room: roomKey, max: MAX_PAYLOAD });
  }
}

// 敵管理役がメニュー中・家の中・画面オフなどで止まると、みんなの敵が固まってしまう。
// 2.5秒データが来なければ、同じエリアで動いている別の人に交代する
setInterval(() => {
  const now = Date.now();
  for (const [roomKey, room] of rooms) {
    if (now - room.snapAt < 2500) continue;
    const members = [...clients.entries()].filter(
      ([ws, info]) => info.room === roomKey && ws.readyState === WebSocket.OPEN
    );
    const next = members
      .filter(([ws, info]) => ws !== room.hostWs && !info.busy && now - (info.posAt || 0) < 2000)
      .sort((a, b) => (a[1].hostedAt || 0) - (b[1].hostedAt || 0))[0];
    if (!next) continue;
    next[1].hostedAt = now;
    setRoomHost(roomKey, room, next[0], members);
  }
}, 1000);

function sendPartyState(partyId) {
  const party = parties.get(partyId);
  if (!party) return;

  const membersView = party.members.map((m) => ({
    id: m.id,
    name: m.name,
    off: !findClientById(m.id),
  }));

  for (const m of party.members) {
    const target = findClientById(m.id);
    if (target) {
      safeSend(target.ws, {
        type: 'party_state',
        party: {
          leader: party.leader,
          members: membersView,
        },
      });
    }
  }
}

function leaveParty(playerId) {
  const partyId = playerParty.get(playerId);
  if (!partyId) return;
  const party = parties.get(partyId);
  playerParty.delete(playerId);

  const leaving = findClientById(playerId);
  if (leaving) {
    safeSend(leaving.ws, { type: 'party_state', party: null });
  }

  if (!party) return;
  party.members = party.members.filter((m) => m.id !== playerId);

  if (party.members.length <= 1) {
    for (const m of party.members) {
      playerParty.delete(m.id);
      const t = findClientById(m.id);
      if (t) {
        safeSend(t.ws, { type: 'party_state', party: null });
        safeSend(t.ws, { type: 'party_note', text: 'パーティーが解散されました' });
      }
    }
    parties.delete(partyId);
    return;
  }

  if (party.leader === playerId) {
    party.leader = party.members[0].id;
  }
  sendPartyState(partyId);
}

function formatTimeHHMM(ts) {
  // Renderのサーバー時刻はUTCなので、日本時間を指定して表示する
  return new Date(ts).toLocaleTimeString('ja-JP', {
    timeZone: 'Asia/Tokyo',
    hour: '2-digit',
    minute: '2-digit',
    hourCycle: 'h23',
  });
}

wss.on('connection', (ws) => {
  safeSend(ws, { type: 'online_count', n: onlineCount() });
  ws.isAlive = true;
  ws.on('pong', () => {
    ws.isAlive = true;
  });
  ws.on('error', (err) => console.error('WebSocketエラー:', err.message));

  clients.set(ws, {
    ws,
    id: null,
    name: 'ゆうしゃ',
    lv: 1,
    room: null,
    z: 0,
    dg: 0,
  });

  // 一斉凍結中なら通知
  if (globalFreezeUntil > Date.now()) {
    safeSend(ws, {
      type: 'global_freeze',
      until: globalFreezeUntil,
      time: formatTimeHHMM(globalFreezeUntil),
    });
  }

  ws.on('message', (raw) => {
    let msg;
    try {
      msg = JSON.parse(raw);
    } catch {
      return;
    }
    if (!msg || !msg.type) return;

    const info = clients.get(ws);
    if (!info) return;

    if (msg.type === 'name_claim') return handleName(ws, msg);
    if (String(msg.type).startsWith('home_')) return handleHome(ws, info, msg);

    // 駅の行き先を選んだ運転手から、同乗者をその場に残して自動で降ろす。
    if (msg.type === 'ride_dismount_all') {
      if (!info.id || !info.room) return;
      clients.forEach((passenger, passengerWs) => {
        if (passengerWs === ws || passenger.room !== info.room || passenger.ridingWith !== info.id || passengerWs.readyState !== WebSocket.OPEN) return;
        passenger.ridingWith = null;
        passenger.x = (Number(info.x) || 0) + 20;
        passenger.y = Number(info.y) || 0;
        passenger.d = Number(info.d) || 0;
        passenger.an = Number(info.an) || 0;
        safeSend(passengerWs, {
          type: 'ride_dismount', id: info.id,
          x: passenger.x, y: passenger.y, d: passenger.d, an: passenger.an,
        });
      });
      return;
    }

    // 1. プレイヤー位置同期・部屋管理
    if (msg.type === 'pos') {
      info.posAt = Date.now();
      info.busy = !!msg.bz;
      const firstJoin = !info.id && !!msg.id;
      if (msg.id && typeof msg.id === 'string') info.id = msg.id.slice(0, 32);
      if (typeof msg.name === 'string') {
        const newName = msg.name.slice(0, 24);
        if (newName !== info.name) {
          info.name = newName;
          // パーティー内の表示名も更新する
          const partyId = playerParty.get(info.id);
          const member = parties.get(partyId)?.members.find((m) => m.id === info.id);
          if (member) {
            member.name = newName;
            sendPartyState(partyId);
          }
        }
      }
      if (typeof msg.lv === 'number' && Number.isFinite(msg.lv)) info.lv = Math.max(1, Math.min(9999, Math.floor(msg.lv)));
      info.z = Number.isFinite(Number(msg.z)) ? Math.max(0, Math.min(999, Math.floor(Number(msg.z)))) : 0;
      info.dg = msg.dg ? 1 : 0;
      info.acc = msg.acc && typeof msg.acc === 'object' ? { face: String(msg.acc.face || '').slice(0, 8), neck: String(msg.acc.neck || '').slice(0, 8), back: String(msg.acc.back || '').slice(0, 8), head: String(msg.acc.head || '').slice(0, 8), hand: String(msg.acc.hand || '').slice(0, 8), body: String(msg.acc.body || '').slice(0, 8), mark: String(msg.acc.mark || '').slice(0, 8), seat: String(msg.acc.seat || '').slice(0, 3), bal: String(msg.acc.bal || '').slice(0, 2), balf: Number(msg.acc.balf) || 0, pen: Number(msg.acc.pen) || 0 } : null;
      info.col = Math.max(0, Math.min(9, Math.floor(Number(msg.col) || 0)));
      if (info.id) board.seen[info.id] = Date.now();
      if (firstJoin) for (const owner of info.tokens?.keys() || []) setImmediate(notifyOnline, ws, info, owner);

      // 部屋キーはサーバー側で決定し、クライアント申告の room は信用しない。
      // レイド中は、サーバーが決めたメンバーだけの専用部屋にする。
      if (info.room?.startsWith('raid:') && msg.rd !== info.raid) info.raid = null;
      const nextRoom = info.raid && msg.rd === info.raid ? `raid:${info.raid}` : `${info.z}:${info.dg}`;
      const oldRoom = info.room;
      const roomChanged = oldRoom !== nextRoom;

      if (roomChanged) {
        if (oldRoom) {
          // 同乗者には先に運転手の移動先を通知し、同乗状態のまま新エリアへ移す。
          clients.forEach((passenger, passengerWs) => {
            if (passengerWs !== ws && passenger.room === oldRoom && passenger.ridingWith === info.id && passengerWs.readyState === WebSocket.OPEN) {
              safeSend(passengerWs, {
                type: 'ride_transfer', id: info.id, name: info.name, lv: info.lv,
                x: Number(msg.x) || 0, y: Number(msg.y) || 0, d: Number(msg.d) || 0,
                an: Number(msg.an) || 0, z: info.z, dg: info.dg,
                ins: !!msg.ins, ride: msg.ride || null, col: info.col, acc: info.acc, room: nextRoom,
              });
            }
          });
          // エリア移動を旧エリアだけに通知し、旧エリアの表示から即時削除。
          broadcastRoom(oldRoom, { type: 'peer_left', id: info.id, room: oldRoom }, ws);
          const old = rooms.get(oldRoom);
          if (old && old.hostWs === ws) old.hostWs = null;
        }

        info.room = nextRoom;
        const room = getRoom(nextRoom);
        electRoomHost(nextRoom);

        // 新エリアにいる既存プレイヤーを、参加者本人にだけ送る。
        clients.forEach((other, otherWs) => {
          if (otherWs !== ws && other.room === nextRoom && other.id && otherWs.readyState === WebSocket.OPEN) {
            safeSend(ws, {
              type: 'pos', id: other.id, name: other.name, lv: other.lv,
              x: other.x || 0, y: other.y || 0, d: other.d || 0, an: other.an || 0,
              z: other.z, dg: other.dg, ins: !!other.ins, tr: !!other.tr,
              jh: other.jh || 0, dd: !!other.dd, em: other.em || '', ei: other.ei || 0,
              ride: other.ride || null, col: other.col || 0, acc: other.acc || null, ridingWith: other.ridingWith || null,
              room: nextRoom,
            });
          }
        });

        // ホスト役・協力プレイヤー表示を通知（ホスト本人にも送る）。
        const currentRoom = rooms.get(nextRoom);
        safeSend(ws, { type: 'net_role', host: currentRoom.hostWs === ws, room: nextRoom, max: MAX_PAYLOAD });
        if (currentRoom.hostWs !== ws) {
          safeSend(ws, {
            type: 'enemy_world', room: nextRoom,
            enemies: [...currentRoom.enemies.values()],
            bullets: [...currentRoom.bullets.values()],
          });
        }
      }

      // 同期対象の値を保持し、新規参加者への初期同期に使う。
      for (const key of ['x', 'y', 'd', 'an', 'jh', 'ei']) {
        if (typeof msg[key] === 'number' && Number.isFinite(msg[key])) info[key] = msg[key];
      }
      info.ins = !!msg.ins;
      info.tr = !!msg.tr;
      info.dd = !!msg.dd;
      info.em = typeof msg.em === 'string' ? msg.em.slice(0, 24) : '';
      info.ride = msg.ride && typeof msg.ride === 'string' ? msg.ride.slice(0, 24) : null;
      info.ridingWith = msg.ridingWith && typeof msg.ridingWith === 'string' ? msg.ridingWith.slice(0, 32) : null;

      if (firstJoin) {
        dropStale(ws, info.id);
        broadcastOnlineCount();
        const removed = pendingFriendRemovals.get(info.id);
        if (removed && removed.size) {
          for (const friendId of removed) safeSend(ws, { type: 'friend_removed', friendId, friendName: 'フレンド' });
          pendingFriendRemovals.delete(info.id);
        }
      }

      // 位置情報は同じエリア（部屋）のプレイヤーにだけ配信する。
      broadcastRoom(nextRoom, { ...msg, room: nextRoom }, ws);
      return;
    }

    // 2. チャット・ニュース（右上フィード）
    if (msg.type === 'feed') {
      // パーティー開催の通知は作者だけが送れる
      if (String(msg.text).startsWith(PARTY_PFX_HEAD) && !checkAdmin(ws, msg.password)) return;

      if (!String(msg.text).startsWith(PARTY_PFX_HEAD) && isBadText(msg.text)) {
        if (msg.chat) safeSend(ws, { type: 'dm_note', text: NG_NOTE });
        return;
      }

      broadcastAll(
        {
          type: 'feed',
          id: msg.id || info.id,
          text: msg.text,
          chat: !!msg.chat,
        },
        ws
      );
      return;
    }

    // 3. 敵管理役（ホスト）からのワールド同期
    if (msg.type === 'world_snapshot') {
      const roomKey = msg.rk || info.room;
      if (!roomKey) return;
      const room = getRoom(roomKey);
      if (room.hostWs !== ws) return;
      room.snapAt = Date.now();

      const enemies = Array.isArray(msg.enemies) ? msg.enemies : [];
      const bullets = Array.isArray(msg.bullets) ? msg.bullets : [];

      room.enemies.clear();
      for (const e of enemies) {
        if (e && e.id) room.enemies.set(e.id, e);
      }
      room.bullets.clear();
      for (const b of bullets) {
        if (b && b.id) room.bullets.set(b.id, b);
      }

      broadcastRoom(
        roomKey,
        {
          type: 'enemy_world',
          room: roomKey,
          enemies,
          bullets,
        },
        ws
      );
      return;
    }

    // 4. 敵への攻撃共有
    if (msg.type === 'enemy_hit') {
      const roomKey = info.room;
      if (!roomKey || !rooms.has(roomKey)) return;
      const room = rooms.get(roomKey);
      const enemy = room.enemies.get(msg.enemyId);
      if (!enemy) return;

      const dmg = Math.max(1, Number(msg.damage) || 1);
      enemy.hp = (Number(enemy.hp) || 0) - dmg;

      // ノックバック（簡易）
      const dirs = [
        [0, -1],
        [0, 1],
        [-1, 0],
        [1, 0],
      ];
      const v = dirs[msg.direction] || [0, 0];
      enemy.x = (Number(enemy.x) || 0) + v[0] * 5;
      enemy.y = (Number(enemy.y) || 0) + v[1] * 5;

      if (enemy.hp <= 0) {
        room.enemies.delete(enemy.id);
        broadcastRoom(roomKey, {
          type: 'enemy_removed',
          room: roomKey,
          enemy,
          killer: info.id,
        });
        // 通常エリアのボスは撃破から30秒後に同じ場所へ復活
        if (roomKey.startsWith('raid:') && enemy.raid) broadcastRoom(roomKey, { type: 'raid_clear', room: roomKey });
        if (!roomKey.startsWith('raid:') && enemy.b && !enemy.gb && !enemy.ch && !enemy.arena) {
          const bossCopy = JSON.parse(JSON.stringify(enemy));
          const area = Number(String(roomKey).split(':')[0]);
          setTimeout(() => {
            const currentRoom = rooms.get(roomKey);
            if (!currentRoom) return;
            const alreadyAlive = [...currentRoom.enemies.values()].some((e) => e && e.b && e.bn === bossCopy.bn);
            if (alreadyAlive) return;
            bossCopy.hp = Number(bossCopy.mh) || Number(bossCopy.hp) || 1;
            currentRoom.enemies.set(bossCopy.id, bossCopy);
            broadcastRoom(roomKey, {
              type: 'boss_respawn',
              room: roomKey,
              area,
              enemy: bossCopy,
            });
          }, 30000);
        }
      } else {
        room.enemies.set(enemy.id, enemy);
        broadcastRoom(roomKey, {
          type: 'enemy_state',
          room: roomKey,
          enemy,
          fz: msg.fz ? 1 : 0, // 氷の紋章：1秒動けなくする
        });
      }
      return;
    }

    // 5. 敵の弾に当たったときの消去共有
    if (msg.type === 'bullet_hit') {
      const roomKey = info.room;
      if (!roomKey || !rooms.has(roomKey)) return;
      const room = rooms.get(roomKey);
      if (msg.bulletId && room.bullets.has(msg.bulletId)) {
        room.bullets.delete(msg.bulletId);
        broadcastRoom(roomKey, {
          type: 'bullet_removed',
          room: roomKey,
          bulletId: msg.bulletId,
        });
      }
      return;
    }

    // 5. アイテムプレゼント（受け取り承認後に両者へ確定通知）
    if (msg.type === 'gift_send') {
      const itemId = typeof msg.itemId === 'string' ? msg.itemId : '';
      const targetId = typeof msg.to === 'string' ? msg.to : '';
      if (!info.id || !targetId || targetId === info.id || !(GIFTABLE_ITEMS.has(itemId) || GIFT_ACC.test(itemId))) {
        safeSend(ws, { type: 'gift_result', clientGiftId: typeof msg.clientGiftId === 'string' ? msg.clientGiftId.slice(0, 80) : '', reason: 'このプレゼントは送れません' });
        return;
      }
      const target = findClientById(targetId);
      if (!target || !info.room || target.info.room !== info.room) {
        safeSend(ws, { type: 'gift_result', clientGiftId: typeof msg.clientGiftId === 'string' ? msg.clientGiftId.slice(0, 80) : '', reason: '相手が見つからないか、同じエリアにいません' });
        return;
      }
      if (!mutualFriends(info, target.info)) {
        safeSend(ws, { type: 'gift_result', clientGiftId: typeof msg.clientGiftId === 'string' ? msg.clientGiftId.slice(0, 80) : '', reason: 'プレゼントは、おたがいにフレンドの人にだけ送れるよ' });
        return;
      }
      const alreadyPending = [...pendingGifts.values()].some((g) => g.fromId === info.id && g.toId === targetId);
      if (alreadyPending) {
        safeSend(ws, { type: 'gift_result', clientGiftId: typeof msg.clientGiftId === 'string' ? msg.clientGiftId.slice(0, 80) : '', reason: 'その人へのプレゼント確認を待っているよ' });
        return;
      }
      const token = crypto.randomBytes(12).toString('hex');
      const clientGiftId = typeof msg.clientGiftId === 'string' ? msg.clientGiftId.slice(0, 80) : '';
      if (!clientGiftId) { safeSend(ws, { type: 'gift_note', text: 'プレゼント情報が正しくありません' }); return; }
      const gift = { fromId: info.id, toId: targetId, itemId, fromName: info.name, clientGiftId };
      gift.timer = setTimeout(() => {
        if (!pendingGifts.has(token)) return;
        pendingGifts.delete(token);
        const sender = findClientById(gift.fromId);
        if (sender) safeSend(sender.ws, { type: 'gift_result', clientGiftId: gift.clientGiftId, reason: 'プレゼントの返事がなかったよ' });
        const receiver = findClientById(gift.toId);
        if (receiver) safeSend(receiver.ws, { type: 'gift_note', text: 'プレゼントの受け取り期限がすぎたよ' });
      }, 60000);
      pendingGifts.set(token, gift);
      safeSend(target.ws, { type: 'gift_offer', token, itemId, fromId: info.id, fromName: info.name });
      safeSend(ws, { type: 'gift_note', text: `${target.info.name}さんにプレゼントを申しこんだよ！` });
      return;
    }

    if (msg.type === 'gift_reply') {
      const token = typeof msg.token === 'string' ? msg.token : '';
      const gift = pendingGifts.get(token);
      if (!gift || gift.toId !== info.id) return;
      clearTimeout(gift.timer);
      pendingGifts.delete(token);
      const sender = findClientById(gift.fromId);
      if (!msg.accept) {
        if (sender) safeSend(sender.ws, { type: 'gift_result', clientGiftId: gift.clientGiftId, reason: msg.have ? `${info.name}さんは、もうそれを持っているよ` : `${info.name}さんにプレゼントをことわられたよ` });
        return;
      }
      if (!sender || !sender.info.room || sender.info.room !== info.room) {
        safeSend(ws, { type: 'gift_note', text: '送り主が同じエリアにいないため、プレゼントはキャンセルされたよ' });
        if (sender) safeSend(sender.ws, { type: 'gift_result', clientGiftId: gift.clientGiftId, reason: '相手とエリアが離れたためキャンセルされたよ' });
        return;
      }
      safeSend(sender.ws, { type: 'gift_complete', clientGiftId: gift.clientGiftId, itemId: gift.itemId, toId: info.id, name: info.name });
      safeSend(ws, { type: 'gift_deliver', itemId: gift.itemId, fromId: gift.fromId, fromName: gift.fromName });
      return;
    }

    // 6. フレンド機能（フレンドID一覧は各ブラウザのlocalStorageに保存）
    if (msg.type === 'friend_request') {
      const targetId = typeof msg.to === 'string' ? msg.to.slice(0, 64) : '';
      if (!info.id || !targetId || targetId === info.id) return;
      const target = findClientById(targetId);
      if (!target) {
        safeSend(ws, { type: 'friend_note', text: '相手がオンラインではありません' });
        return;
      }
      let requests = pendingFriendRequests.get(targetId);
      if (!requests) { requests = new Set(); pendingFriendRequests.set(targetId, requests); }
      if (requests.has(info.id)) {
        safeSend(ws, { type: 'friend_note', text: 'フレンド申請は送信済みだよ' });
        return;
      }
      requests.add(info.id);
      safeSend(target.ws, { type: 'friend_request', from: info.id, name: info.name });
      safeSend(ws, { type: 'friend_note', text: target.info.name + 'さんにフレンド申請を送ったよ！' });
      return;
    }

    if (msg.type === 'friend_reply') {
      const fromId = typeof msg.from === 'string' ? msg.from.slice(0, 64) : '';
      const requests = pendingFriendRequests.get(info.id);
      if (!fromId || !requests || !requests.has(fromId)) return;
      requests.delete(fromId);
      if (!requests.size) pendingFriendRequests.delete(info.id);
      const requester = findClientById(fromId);
      if (!msg.accept) {
        if (requester) safeSend(requester.ws, { type: 'friend_note', text: info.name + 'さんは申請をことわったよ' });
        return;
      }
      if (!requester) {
        safeSend(ws, { type: 'friend_note', text: '申請した人がオフラインになったよ' });
        return;
      }
      safeSend(requester.ws, { type: 'friend_added', friendId: info.id, friendName: info.name });
      safeSend(ws, { type: 'friend_added', friendId: requester.info.id, friendName: requester.info.name });
      return;
    }

    if (msg.type === 'friend_remove') {
      const targetId = typeof msg.to === 'string' ? msg.to.slice(0, 64) : '';
      if (!info.id || !targetId || targetId === info.id) return;
      const target = findClientById(targetId);
      if (target) {
        safeSend(target.ws, { type: 'friend_removed', friendId: info.id, friendName: info.name });
      } else {
        let removed = pendingFriendRemovals.get(targetId);
        if (!removed) { removed = new Set(); pendingFriendRemovals.set(targetId, removed); }
        removed.add(info.id);
      }
      return;
    }

    // DM：指定した相手ひとりにだけ届ける
    if (msg.type === 'dm') {
      const targetId = typeof msg.to === 'string' ? msg.to.slice(0, 64) : '';
      const text = typeof msg.text === 'string' ? msg.text.trim().slice(0, 60) : '';
      if (!info.id || !targetId || targetId === info.id || !text) return;
      if (isBadText(text)) return safeSend(ws, { type: 'dm_note', text: NG_NOTE });
      if (Date.now() - (info.lastDm || 0) < 1000) return safeSend(ws, { type: 'dm_note', text: '少し待ってから送ってね' });
      const target = findClientById(targetId);
      if (!target) return safeSend(ws, { type: 'dm_note', text: '相手がオンラインではありません' });
      info.lastDm = Date.now();
      safeSend(target.ws, { type: 'dm', from: info.id, name: info.name, text });
      safeSend(ws, { type: 'dm_sent', to: targetId, name: target.info?.name ?? '', text });
      return;
    }

    if (msg.type === 'online_list') {
      const players = [...new Map([...clients.values()].filter((c) => !!c.id).map((c) => [c.id, c])).values()]
        .map((c) => ({ name: c.name, lv: c.lv, z: parseInt(c.room, 10), me: c.id === info.id }));
      safeSend(ws, { type: 'online_list', players });
      return;
    }
    if (msg.type === 'push_register' || msg.type === 'push_share' || msg.type === 'push_friend') return handlePush(ws, info, msg);

    if (msg.type === 'deco_set' || msg.type === 'deco_sync') return handleDeco(ws, msg);

    if (msg.type === 'berry_best') return handleBerry(ws, info, msg);

    if (msg.type === 'board_sync' || msg.type === 'note_add' || msg.type === 'note_remove') return handleBoard(ws, info, msg);
    if (msg.type === 'grass_pull') return handleGrass(ws, msg);

    if (msg.type === 'raid_join') return joinRaid(ws, info, Number(msg.z));
    if (msg.type === 'raid_cancel') return leaveRaidQueues(ws);

    // フレンドの位置。おたがいにフレンド登録している相手だけを返す
    if (msg.type === 'friend_sync' || msg.type === 'friend_locate') {
      const ids = Array.isArray(msg.friends) ? msg.friends.filter((v) => typeof v === 'string').slice(0, 200) : [];
      info.friends = new Set(ids);
      if (msg.type === 'friend_sync') info.quiet = !!msg.quiet;
      if (msg.type === 'friend_sync' || !info.id) return;
      const list = [];
      for (const other of clients.values()) {
        if (!other.id || !other.room || !info.friends.has(other.id) || !other.friends?.has(info.id)) continue;
        list.push({ id: other.id, name: other.name, lv: other.lv, z: other.z, dg: other.dg,
          x: other.x || 0, y: other.y || 0, ins: !!other.ins, tr: !!other.tr });
      }
      safeSend(ws, { type: 'friend_locations', list });
      return;
    }

    // 7. パーティー機能
    if (msg.type === 'party_invite') {
      if (!info.id || !msg.to) return;
      if (playerParty.has(info.id)) {
        const pid = playerParty.get(info.id);
        const party = parties.get(pid);
        if (!party || party.members.length >= 4) {
          safeSend(ws, { type: 'party_note', text: 'パーティーは4人までだよ' });
          return;
        }
      }
      const target = findClientById(msg.to);
      if (!target) {
        safeSend(ws, { type: 'party_note', text: '相手が見つかりません' });
        return;
      }
      if (playerParty.has(msg.to)) {
        safeSend(ws, { type: 'party_note', text: '相手はすでにパーティーに入っています' });
        return;
      }
      safeSend(target.ws, {
        type: 'party_invite',
        from: info.id,
        name: info.name,
      });
      safeSend(ws, { type: 'party_note', text: `${target.info.name}さんをさそったよ！` });
      return;
    }

    if (msg.type === 'party_reply') {
      const inviter = findClientById(msg.from);
      if (!msg.accept) {
        if (inviter) {
          safeSend(inviter.ws, { type: 'party_note', text: `${info.name}さんにことわられました` });
        }
        return;
      }
      if (!inviter || !info.id) return;

      let partyId = playerParty.get(inviter.info.id);
      if (!partyId) {
        partyId = 'p-' + Math.random().toString(36).slice(2, 9);
        parties.set(partyId, {
          id: partyId,
          leader: inviter.info.id,
          members: [{ id: inviter.info.id, name: inviter.info.name }],
        });
        playerParty.set(inviter.info.id, partyId);
      }

      const party = parties.get(partyId);
      if (party.members.length >= 4) {
        safeSend(ws, { type: 'party_note', text: 'パーティーがいっぱいです' });
        return;
      }
      if (!party.members.some((m) => m.id === info.id)) {
        party.members.push({ id: info.id, name: info.name });
        playerParty.set(info.id, partyId);
      }
      sendPartyState(partyId);
      return;
    }

    if (msg.type === 'party_leave') {
      if (info.id) leaveParty(info.id);
      return;
    }

    if (msg.type === 'party_leader') {
      const partyId = playerParty.get(info.id);
      if (!partyId) return;
      const party = parties.get(partyId);
      if (!party || party.leader !== info.id) return;
      if (party.members.some((m) => m.id === msg.to)) {
        party.leader = msg.to;
        sendPartyState(partyId);
      }
      return;
    }

    if (msg.type === 'party_kick') {
      const partyId = playerParty.get(info.id);
      if (!partyId) return;
      const party = parties.get(partyId);
      if (!party || party.leader !== info.id || msg.to === info.id) return;
      leaveParty(msg.to);
      return;
    }

    // 8. 作者コマンド（凍結・敵消滅・一斉凍結）
    if (String(msg.type).startsWith('admin_') && !checkAdmin(ws, msg.password)) return;

    if (msg.type === 'admin_list_players') {
      const list = [...new Map([...clients.values()].filter((c) => !!c.id).map((c) => [c.id, c])).values()]
        .map((c) => ({ id: c.id, name: c.name, lv: c.lv }));
      safeSend(ws, { type: 'admin_player_list', players: list });
      return;
    }

    if (msg.type === 'admin_freeze_player') {
      const target = findClientById(msg.targetId);
      if (target) {
        safeSend(target.ws, { type: 'forced_freeze' });
      }
      return;
    }

    if (msg.type === 'admin_clear_enemies') {
      const roomKey = msg.room || info.room;
      if (roomKey && rooms.has(roomKey)) {
        const room = rooms.get(roomKey);
        room.enemies.clear();
        room.bullets.clear();
        broadcastRoom(roomKey, { type: 'admin_clear_done', room: roomKey });
      }
      return;
    }

    if (msg.type === 'admin_lockdown') {
      const until = Number(msg.until) || 0;
      if (until > Date.now()) {
        globalFreezeUntil = until;
        broadcastAll({
          type: 'global_freeze',
          until: globalFreezeUntil,
          time: formatTimeHHMM(globalFreezeUntil),
        });
        setTimeout(() => {
          if (globalFreezeUntil === until && Date.now() >= globalFreezeUntil) {
            globalFreezeUntil = 0;
            broadcastAll({ type: 'global_unfreeze' });
          }
        }, Math.max(500, until - Date.now() + 500));
      }
      return;
    }
  });

  ws.on('close', () => {
    const info = clients.get(ws);
    clients.delete(ws);
    leaveRaidQueues(ws);

    if (info) {
      // 同じ人の新しい接続があるときは、パーティーなどを片付けない（再読み込みで古い接続が切れただけ）
      const rejoined = [...clients.values()].some((c) => c.id === info.id);
      if (info.id && !rejoined) {
        // 切断したプレイヤーが関係する未処理のフレンド申請を片付ける。
        pendingFriendRequests.delete(info.id);
        for (const [targetId, requests] of pendingFriendRequests) {
          requests.delete(info.id);
          if (!requests.size) pendingFriendRequests.delete(targetId);
        }
        for (const [token, gift] of pendingGifts) {
          if (gift.fromId === info.id || gift.toId === info.id) {
            clearTimeout(gift.timer);
            pendingGifts.delete(token);
            const otherId = gift.fromId === info.id ? gift.toId : gift.fromId;
            const other = findClientById(otherId);
            if (other) { if (gift.fromId === otherId) safeSend(other.ws, { type: 'gift_result', clientGiftId: gift.clientGiftId, reason: '相手がログアウトしたためプレゼントはキャンセルされたよ' }); else safeSend(other.ws, { type: 'gift_note', text: '送り主がログアウトしたためプレゼントはキャンセルされたよ' }); }
          }
        }
        if (info.room) broadcastRoom(info.room, { type: 'peer_left', id: info.id, room: info.room }, ws);
        leaveParty(info.id);
        // 持ち主がいなくなった家のお客さんは外へ
        for (const c of guestsOf(info.id)) kickGuest(c, '持ち主がゲームをやめたので、外に出たよ');
        leaveHome(info);
      }
      if (info.room && rooms.has(info.room)) {
        const room = rooms.get(info.room);
        if (room.hostWs === ws) room.hostWs = null;
        electRoomHost(info.room);
      }
    }
    broadcastOnlineCount();
  });
});

// 切れた接続を30秒ごとに片付ける
setInterval(() => {
  wss.clients.forEach((ws) => {
    if (!ws.isAlive) return ws.terminate();
    ws.isAlive = false;
    ws.ping();
  });
}, 30000);

const PORT = process.env.PORT || 3000;
server.listen(PORT, '0.0.0.0', () => {
  console.log(`ワンワンRPGサーバーが起動しました (port ${PORT})`);
});
