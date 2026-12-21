'use strict';

const http = require('http');
const fs = require('fs');
const path = require('path');
const WebSocket = require('ws');

const PORT = Number(process.env.PORT || 3000);
const GAME_FILE = path.join(__dirname, 'wanwan-rpg-lan.html');
const rooms = new Map();
const clients = new Set();
let lockdownUntil = 0, lockdownTimer = null;
function lockTimeText(ts){const d=new Date(ts);return String(d.getHours()).padStart(2,'0')+':'+String(d.getMinutes()).padStart(2,'0')}
function setLockdown(until){lockdownUntil=Number(until)||0;if(lockdownTimer)clearTimeout(lockdownTimer);const now=Date.now();if(lockdownUntil<=now){lockdownUntil=0;for(const c of clients)send(c,{type:'global_unfreeze'});return}for(const c of clients)send(c,{type:'global_freeze',until:lockdownUntil,time:lockTimeText(lockdownUntil)});lockdownTimer=setTimeout(()=>{if(lockdownUntil&&Date.now()>=lockdownUntil){lockdownUntil=0;for(const c of clients)send(c,{type:'global_unfreeze'});}},Math.min(2147483000,lockdownUntil-now));}

function send(ws, data) {
  if (ws.readyState === WebSocket.OPEN) ws.send(JSON.stringify(data));
}
function roomKey(player) {
  return `${Number(player.z) || 0}:${player.dg ? 1 : 0}`;
}
function getRoom(key) {
  if (!rooms.has(key)) rooms.set(key, { key, players: new Set(), host: null, enemies: new Map(), bullets: [], deadBullets: new Set(), bossRespawns: new Map() });
  return rooms.get(key);
}
function roomBroadcast(room, data, except = null) {
  for (const client of room.players) if (client !== except) send(client, data);
}
function worldMessage(room) {
  return {
    type: 'enemy_world',
    room: room.key,
    enemies: [...room.enemies.values()],
    bullets: room.bullets
  };
}
function broadcastOnline() {
  // ゲーム内（位置情報を送ってきた）プレイヤーの人数を全員に知らせる
  let n = 0;
  for (const c of clients) if (c.player) n++;
  for (const c of clients) send(c, { type: 'online_count', n });
}
function leaveRoom(ws) {
  const key = ws.roomKey;
  if (!key) return;
  const room = rooms.get(key);
  ws.roomKey = null;
  if (!room) return;
  room.players.delete(ws);
  if (room.host === ws) {
    room.host = room.players.values().next().value || null;
    if (room.host) {
      send(room.host, { type: 'net_role', host: true, room: room.key });
      send(room.host, worldMessage(room));
    }
  }
  if (room.players.size === 0) {
    for (const timer of room.bossRespawns.values()) clearTimeout(timer);
    rooms.delete(key);
  }
}
function enterRoom(ws, player) {
  const key = roomKey(player);
  if (ws.roomKey === key) return;
  leaveRoom(ws);
  const room = getRoom(key);
  ws.roomKey = key;
  room.players.add(ws);
  if (!room.host) room.host = ws;
  send(ws, { type: 'net_role', host: room.host === ws, room: key });
  send(ws, worldMessage(room));
  for (const other of room.players) {
    if (other !== ws && other.player) {
      send(ws, { type: 'pos', ...other.player });
      if (ws.player) send(other, { type: 'pos', ...ws.player });
    }
  }
}

// ===== パーティー（最大4人・リーダー制）=====
const parties = new Map();   // partyId -> { id, leader, members: [playerId] }
const partyOf = new Map();   // playerId -> party
const invites = new Map();   // "from>to" -> 招待した時刻
const PARTY_MAX = 4;
const RECONNECT_GRACE_MS = 10000;   // 切断してもこの時間内に戻ればパーティーに復帰できる
const pendingLeave = new Map();     // playerId -> 解除タイマー
const lastName = new Map();         // playerId -> 最後に分かっている名前
function nameOf(id) { return findClient(id)?.player?.name || lastName.get(id) || '？'; }
let partySeq = 1;
function findClient(id) {
  for (const c of clients) if (c.player && c.player.id === id) return c;
  return null;
}
function partyState(p) {
  if (!p) return null;
  return { leader: p.leader, members: p.members.map(id => ({ id, name: nameOf(id), off: !findClient(id) })) };
}
function sendParty(p) {
  const st = partyState(p);
  for (const id of p.members) { const c = findClient(id); if (c) send(c, { type: 'party_state', party: st }); }
}
function partyNote(ws, text) { if (ws) send(ws, { type: 'party_note', text }); }
function removeFromParty(id, kicked = false) {
  const p = partyOf.get(id);
  if (!p) return;
  partyOf.delete(id);
  p.members = p.members.filter(m => m !== id);
  const gone = findClient(id);
  if (gone) { send(gone, { type: 'party_state', party: null }); if (kicked) partyNote(gone, 'パーティーから ついほうされたよ'); }
  if (p.members.length <= 1) {
    for (const m of p.members) {
      partyOf.delete(m);
      const c = findClient(m);
      if (c) { send(c, { type: 'party_state', party: null }); partyNote(c, 'パーティーがかいさんしたよ'); }
    }
    parties.delete(p.id);
    return;
  }
  if (p.leader === id) p.leader = p.members[0];
  sendParty(p);
  for (const m of p.members) partyNote(findClient(m), nameOf(id) + (kicked ? 'が ついほうされたよ' : 'がパーティーをぬけたよ'));
}
function handleParty(ws, msg) {
  const me = ws.player;
  if (!me) return;
  if (msg.type === 'party_invite') {
    const to = String(msg.to || '');
    const target = findClient(to);
    if (!target || target === ws) return;
    const mp = partyOf.get(me.id);
    if (mp && mp.leader !== me.id) return partyNote(ws, 'パーティーのリーダーだけがさそえるよ');
    if (mp && mp.members.length >= PARTY_MAX) return partyNote(ws, 'パーティーは ' + PARTY_MAX + 'にんまでだよ');
    if (partyOf.has(to)) return partyNote(ws, target.player.name + 'は すでにパーティーにいるよ');
    const now = Date.now();
    for (const [k, t] of invites) if (now - t > 60000) invites.delete(k);
    invites.set(me.id + '>' + to, now);
    send(target, { type: 'party_invite', from: me.id, name: me.name });
    partyNote(ws, target.player.name + 'を パーティーにさそったよ');
    return;
  }
  if (msg.type === 'party_reply') {
    const from = String(msg.from || '');
    const key = from + '>' + me.id;
    const t = invites.get(key);
    invites.delete(key);
    const inviter = findClient(from);
    if (!t || Date.now() - t > 35000) return partyNote(ws, 'しょうたいの じかんがきれたよ');
    if (!msg.accept) return partyNote(inviter, me.name + 'は ことわったよ');
    if (!inviter || !inviter.player) return partyNote(ws, 'しょうたいした人がいないよ');
    if (partyOf.has(me.id)) return;
    let p = partyOf.get(from);
    if (p && p.members.length >= PARTY_MAX) { partyNote(ws, 'パーティーが まんいんだよ'); return partyNote(inviter, 'パーティーが まんいんだよ'); }
    if (!p) {
      p = { id: partySeq++, leader: from, members: [from] };
      parties.set(p.id, p);
      partyOf.set(from, p);
    }
    p.members.push(me.id);
    partyOf.set(me.id, p);
    sendParty(p);
    for (const m of p.members) partyNote(findClient(m), me.name + 'が パーティーにはいったよ');
    return;
  }
  if (msg.type === 'party_leave') { removeFromParty(me.id); return; }
  if (msg.type === 'party_kick') {
    const p = partyOf.get(me.id);
    const to = String(msg.to || '');
    if (!p || p.leader !== me.id || to === me.id || !p.members.includes(to)) return;
    removeFromParty(to, true);
    return;
  }
  if (msg.type === 'party_leader') {
    const p = partyOf.get(me.id);
    const to = String(msg.to || '');
    if (!p || p.leader !== me.id || to === me.id || !p.members.includes(to)) return;
    p.leader = to;
    sendParty(p);
    for (const m of p.members) partyNote(findClient(m), nameOf(to) + 'が あたらしいリーダーだよ');
  }
}

const server = http.createServer((req, res) => {
  const pathname = new URL(req.url, `http://${req.headers.host || 'localhost'}`).pathname;
  if (pathname === '/' || pathname === '/wanwan-rpg-lan.html') {
    fs.readFile(GAME_FILE, (err, data) => {
      if (err) {
        res.writeHead(500, { 'Content-Type': 'text/plain; charset=utf-8' });
        res.end('ゲームHTMLを読み込めません。server.jsとwanwan-rpg-lan.htmlを同じフォルダに置いてください。');
        return;
      }
      res.writeHead(200, { 'Content-Type': 'text/html; charset=utf-8', 'Cache-Control': 'no-store' });
      res.end(data);
    });
    return;
  }
  res.writeHead(404, { 'Content-Type': 'text/plain; charset=utf-8' });
  res.end('Not Found');
});

const wss = new WebSocket.Server({ server });
wss.on('connection', (ws) => {
  if(lockdownUntil>Date.now()){send(ws,{type:'global_freeze',until:lockdownUntil,time:lockTimeText(lockdownUntil)});setTimeout(()=>{try{ws.close(4001,'game temporarily closed')}catch{}},250);return}
  if(lockdownUntil)lockdownUntil=0;
  clients.add(ws);
  ws.on('message', (raw) => {
    let msg;
    try { msg = JSON.parse(raw.toString()); } catch { return; }
    if (!msg || typeof msg.type !== 'string') return;

    if (msg.type === 'admin_list_players') {
      const players=[...clients].filter(c=>c.player&&c.readyState===WebSocket.OPEN).map(c=>({id:c.player.id,name:c.player.name,lv:c.player.lv}));
      send(ws,{type:'admin_player_list',players});return;
    }
    if (msg.type === 'admin_freeze_player') {
      const target=String(msg.targetId||'');if(!target||!ws.player||target===ws.player.id)return;
      const victim=[...clients].find(c=>c!==ws&&c.player&&c.player.id===target);if(victim){send(victim,{type:'forced_freeze'});setTimeout(()=>{try{victim.close(4002,'removed once by author')}catch{}},350);}return;
    }
    if (msg.type === 'admin_clear_enemies') {
      const key=ws.roomKey;if(!key)return;const room=rooms.get(key);if(!room)return;room.enemies.clear();room.bullets=[];room.deadBullets.clear();roomBroadcast(room,{type:'enemy_world',room:room.key,enemies:[],bullets:[],clearAll:true});send(ws,{type:'admin_clear_done'});return;
    }
    if (msg.type === 'admin_lockdown') {setLockdown(msg.until);return;}

    if (msg.type === 'pos') {
      const ride = ['c1', 'c2', 'c3'].includes(msg.ride) ? msg.ride : null;
      const ridingWith = msg.ridingWith ? String(msg.ridingWith).slice(0, 16) : null;
      const player = {
        id: String(msg.id || ''),
        name: String(msg.name || 'プレイヤー').slice(0, 8),
        k: Math.max(0, Math.min(3, Number(msg.k) || 0)),
        x: Number(msg.x) || 0,
        y: Number(msg.y) || 0,
        d: Number(msg.d) || 0,
        an: Number(msg.an) || 0,
        z: Number(msg.z) || 0,
        dg: !!msg.dg,
        ins: !!msg.ins,
        lv: Math.max(1, Number(msg.lv) || 1),
        ride,
        ridingWith,
        tr: !!msg.tr,
        dd: !!msg.dd,
        em: [1, 2, 3, 4, 5, 6, 7, 8, 9].includes(msg.em) ? msg.em : 0,
        ei: Number(msg.ei) || 0
      };
      // 同じIDの古い接続が残っていたら切り離す（再接続時）
      for (const c of clients) if (c !== ws && c.player && c.player.id === player.id) { c.player = null; c.terminate(); }
      const firstPos = !ws.player;
      ws.player = player;
      lastName.set(player.id, player.name);
      if (firstPos) {
        // 切断から10秒以内に戻ってきたら、パーティーに復帰させる
        const timer = pendingLeave.get(player.id);
        if (timer) { clearTimeout(timer); pendingLeave.delete(player.id); }
        const pp = partyOf.get(player.id);
        if (pp) { sendParty(pp); partyNote(ws, 'パーティーに ふっきしたよ'); }
        broadcastOnline();
      }
      enterRoom(ws, player);
      const room = rooms.get(ws.roomKey);
      roomBroadcast(room, { type: 'pos', ...player }, ws);
      // 同乗者は運転手が別エリア（別の部屋）へ移動しても位置を受け取り、追従できるようにする
      for (const c of clients) {
        if (c !== ws && c.player && c.player.ridingWith === player.id && c.roomKey !== ws.roomKey) send(c, { type: 'pos', ...player });
      }
      return;
    }

    if (msg.type.startsWith('party_')) { handleParty(ws, msg); return; }

    const room = ws.roomKey && rooms.get(ws.roomKey);
    if (!room) return;

    if (msg.type === 'world_snapshot' && ws === room.host) {
      // 部屋移動直後の古いスナップショット（別エリアの敵）を受け取らない
      if (msg.rk !== room.key) return;
      if (Array.isArray(msg.enemies)) {
        for (const incoming of msg.enemies) {
          if (!incoming || !incoming.id || !Number.isFinite(Number(incoming.x)) || !Number.isFinite(Number(incoming.y))) continue;
          const id = String(incoming.id);
          const previous = room.enemies.get(id);
          const clean = { ...incoming };
          // HP is owned by the server once an enemy has been registered.
          if (previous) clean.hp = previous.hp;
          clean.hp = Math.max(0, Math.min(Number(clean.mh) || 1, Number(clean.hp) || 0));
          room.enemies.set(id, clean);
        }
      }
      if (Array.isArray(msg.bullets)) {
        room.bullets = msg.bullets.slice(0, 300).filter(b => b && b.id && !room.deadBullets.has(String(b.id)) && Number.isFinite(Number(b.x)) && Number.isFinite(Number(b.y))).map(b => ({ ...b }));
      }
      roomBroadcast(room, worldMessage(room), ws);
      return;
    }

    if (msg.type === 'bullet_hit') {
      const bulletId = String(msg.bulletId || '');
      if (!bulletId) return;
      room.deadBullets.add(bulletId);
      room.bullets = room.bullets.filter(b => b.id !== bulletId);
      roomBroadcast(room, { type: 'bullet_removed', bulletId, room: room.key });
      return;
    }

    if (msg.type === 'enemy_hit') {
      const id = String(msg.enemyId || '');
      const enemy = room.enemies.get(id);
      if (!enemy) return;
      const damage = Math.max(1, Math.min(100000000, Math.round(Number(msg.damage) || 1)));
      enemy.hp = Math.max(0, Number(enemy.hp) - damage);
      if (enemy.hp <= 0) {
        room.enemies.delete(id);
        roomBroadcast(room, { type: 'enemy_removed', room: room.key, enemy, killer: ws.player?.id || '' });

        // BOSSだけは撃破から60秒後に復活させる。
        // 現在の敵管理役に復活を依頼し、通常のworld_snapshotで全員に同期する。
        if (enemy.b) {
          const oldTimer = room.bossRespawns.get(id);
          if (oldTimer) clearTimeout(oldTimer);
          const timer = setTimeout(() => {
            room.bossRespawns.delete(id);
            if (rooms.get(room.key) !== room || room.players.size === 0 || !room.host) return;
            send(room.host, { type: 'boss_respawn', room: room.key, enemy: { ...enemy, hp: Number(enemy.mh) || Number(enemy.hp) || 1 } });
          }, 60_000);
          room.bossRespawns.set(id, timer);
        }
      } else {
        roomBroadcast(room, { type: 'enemy_state', room: room.key, enemy });
      }
      return;
    }

    if (msg.type === 'feed') {
      const text = String(msg.text || '').slice(0, 120);
      roomBroadcast(room, { type: 'feed', text, chat: !!msg.chat }, ws);
    }
  });

  ws.on('close', () => {
    const room = ws.roomKey && rooms.get(ws.roomKey);
    if (room && ws.player) roomBroadcast(room, { type: 'peer_left', id: ws.player.id }, ws);
    const leftId = ws.player ? ws.player.id : null;
    leaveRoom(ws);
    clients.delete(ws);
    if (leftId && partyOf.has(leftId)) {
      // すぐには解除せず、10秒だけ復帰を待つ
      sendParty(partyOf.get(leftId));
      const old = pendingLeave.get(leftId);
      if (old) clearTimeout(old);
      pendingLeave.set(leftId, setTimeout(() => {
        pendingLeave.delete(leftId);
        if (!findClient(leftId)) removeFromParty(leftId);
      }, RECONNECT_GRACE_MS));
    }
    broadcastOnline();
  });
});

server.listen(PORT, '0.0.0.0', () => {
  console.log(`ワンワンRPGサーバー起動: http://localhost:${PORT}`);
  console.log('同じWi-Fiの友達には、MacのローカルIPアドレスとポート3000を伝えてください。');
});
