// Mafia: an in-person party game where everyone plays on their own phone.
// Run it:  node mafia.js           (Node 18 or newer, nothing to install)
// PORT sets the port. PUBLIC_URL sets the address used in invites, if it can't be guessed.
'use strict';
const http = require('http'), os = require('os'), crypto = require('crypto');

let PORT = +process.env.PORT || 3000;
const MIN = 4, MAX = 30, IDLE = 6 * 3600e3, HOST_GONE = 60e3, REVEAL = 20e3, SHOW = 7e3, VOTES = 6e3, PLEA = 30e3;
const games = new Map();
const rnd = n => crypto.randomInt(n);
const pickOne = a => a[rnd(a.length)];

/* ---------- Game rules ---------- */

function newGame() {
  let code;
  do code = Array.from({ length: 4 }, () => pickOne('ABCDEFGHJKMNPQRSTUVWXYZ')).join(''); while (games.has(code));
  const g = { code, phase: 'lobby', round: 0, players: [], next: 1, mafia: 0, minutes: 2, outs: 1, officer: true, ends: 0, tie: 0, tied: [], speaker: 0, slots: 0, gone: [], last: null, winner: null, touched: Date.now() };
  games.set(code, g);
  return g;
}
const inGame = g => g.players.filter(p => p.playing);
const living = g => g.players.filter(p => p.playing && p.alive);
const maxMafia = n => Math.max(1, Math.ceil(n / 2) - 1);
const maxOuts = n => Math.max(1, Math.floor(n / 4));
const outCount = g => Math.min(g.outs, maxOuts(g.players.length));
const mafiaCount = g => Math.min(g.mafia || Math.max(1, Math.round(g.players.length / 4)), maxMafia(g.players.length));
const fail = msg => { throw Object.assign(new Error(msg), { user: true }); };

function clearPicks(g) { for (const p of g.players) p.pick = null; }

function deal(g) {
  const n = g.players.length;
  if (n < MIN) fail(`You need at least ${MIN} players.`);
  const roles = Array(mafiaCount(g)).fill('mafia');
  if (g.officer) roles.push('officer');
  while (roles.length < n) roles.push('civilian');
  for (let i = n - 1; i > 0; i--) { const j = rnd(i + 1); [roles[i], roles[j]] = [roles[j], roles[i]]; }
  g.players.forEach((p, i) => Object.assign(p, { role: roles[i], alive: true, playing: true, ready: false, pick: null }));
  Object.assign(g, { phase: 'cards', round: 1, last: null, winner: null, tie: 0, tied: [], ends: 0 });
}

function talk(g) { g.phase = 'talk'; g.ends = Date.now() + g.minutes * 60e3; }
function openVote(g) { clearPicks(g); g.phase = 'vote'; g.ends = 0; }
function firstVote(g) { Object.assign(g, { tie: 0, tied: [], slots: outCount(g), gone: [] }); openVote(g); }
// After a tie, only the players who are not tied vote. If everyone is tied, everyone votes.
function voters(g) {
  if (g.phase === 'decide') return living(g); // everyone taps, so nobody can tell who the officer is
  const a = living(g), rest = a.filter(p => !g.tied.includes(p.id));
  return rest.length ? rest : a;
}

// Voted-out players only watch, so a host who is out hands over to someone still in.
function passHost(g) {
  const h = g.players.find(p => p.host), a = living(g);
  if (!h || h.alive || !a.length) return;
  const here = a.filter(p => Date.now() - p.seen < 10e3);
  h.host = false;
  (here[0] || a[0]).host = true;
}

function checkWin(g) {
  const a = living(g), m = a.filter(p => p.role === 'mafia').length;
  if (m === 0) g.winner = 'civilian'; else if (m >= a.length - m) g.winner = 'mafia'; else { passHost(g); return false; }
  g.phase = 'over';
  return true;
}

// The most-voted people are out, up to the number the host chose. Players tied for the last places
// get 30 seconds each to plead, then the others vote between them, until the places are filled.
// If that ties again and the police officer is alive, the officer decides in secret. If not, they plead again.
function countVotes(g) {
  const cast = voters(g).filter(p => p.pick !== null), n = new Map();
  for (const p of cast) n.set(p.pick, (n.get(p.pick) || 0) + 1);
  const rank = [...n].sort((a, b) => b[1] - a[1]), k = g.slots;
  const line = rank.length > k && rank[k][1] === rank[k - 1][1] ? rank[k][1] : 0;
  const out = rank.slice(0, k).filter(r => r[1] > line).map(r => r[0]);
  const tied = line ? rank.filter(r => r[1] === line).map(r => r[0]) : [];
  for (const p of g.players) if (out.includes(p.id)) p.alive = false;
  g.gone.push(...out);
  g.slots -= out.length;
  g.last = { byCop: false, votes: cast.map(p => ({ from: p.id, to: p.pick })) };
  clearPicks(g);
  if (checkWin(g)) return;
  if (!tied.length || !g.slots) return endRound(g, out.length * SHOW + VOTES);
  const decide = g.tie && living(g).some(p => p.role === 'officer');
  Object.assign(g, { phase: decide ? 'decide' : 'plead', tie: g.tie + 1, tied, speaker: 0, ends: decide ? 0 : Date.now() + PLEA + out.length * SHOW + VOTES });
}
function officerDecides(g) {
  const id = living(g).find(p => p.role === 'officer')?.pick;
  if (!id) fail('The police officer hasn’t chosen yet.');
  g.players.find(p => p.id === id).alive = false;
  g.gone.push(id);
  g.slots--;
  g.tied = g.tied.filter(x => x !== id);
  g.last.byCop = true;
  clearPicks(g);
  if (checkWin(g)) return;
  // More places to fill: the officer goes on, unless they are out themselves.
  if (g.slots) g.speaker++; else endRound(g, SHOW);
}
function endRound(g, extra = 0) { // extra: time for the votes and reveals on screen
  Object.assign(g, { phase: 'result', tie: 0, tied: [], ends: Date.now() + REVEAL + extra });
}
function nextSpeaker(g) {
  if (++g.speaker < g.tied.length) g.ends = Date.now() + PLEA; else openVote(g);
}

function nextRound(g) { g.round++; talk(g); }

function autoAdvance(g) {
  const a = living(g), late = g.ends && Date.now() >= g.ends;
  if (g.phase === 'cards' && a.every(p => p.ready)) talk(g);
  else if (g.phase === 'talk' && late) firstVote(g);
  else if (g.phase === 'plead' && late) nextSpeaker(g);
  else if (g.phase === 'vote' && voters(g).every(p => p.pick !== null)) countVotes(g);
  else if (g.phase === 'decide' && a.every(p => p.pick !== null)) officerDecides(g);
  else if (g.phase === 'result' && late) nextRound(g);
}

/* ---------- What each player may do ---------- */

const stage = g => [g.phase, g.round, g.tie, ['plead', 'decide'].includes(g.phase) ? g.speaker : ''].join('-');

function act(g, me, b) {
  const host = () => me.host || fail('Only the host can do that.');
  // A tap meant for a phase that has just ended is ignored.
  if (b.at && b.at !== stage(g)) return;
  switch (b.do) {
    case 'settings':
      host();
      if (g.phase !== 'lobby') return;
      if (Number.isInteger(b.mafia)) g.mafia = Math.min(Math.max(1, b.mafia), maxMafia(g.players.length));
      if (Number.isInteger(b.minutes)) g.minutes = Math.min(Math.max(1, b.minutes), 30);
      if (typeof b.officer === 'boolean') g.officer = b.officer;
      if (Number.isInteger(b.outs)) g.outs = Math.min(Math.max(1, b.outs), maxOuts(g.players.length));
      return;
    case 'deal': host(); if (g.phase === 'lobby' || g.phase === 'over') deal(g); return;
    case 'ready': me.ready = true; break;
    case 'pick': {
      if (!me.playing || !me.alive || !['vote', 'decide'].includes(g.phase) || !voters(g).includes(me)) return;
      const t = g.players.find(p => p.id === b.id && p.playing && p.alive);
      if (!t || t === me || (g.tie && !g.tied.includes(t.id))) return;
      me.pick = t.id;
      break;
    }
    case 'next':
      host();
      if (g.phase === 'cards') talk(g);
      else if (g.phase === 'talk') firstVote(g);
      else if (g.phase === 'plead') nextSpeaker(g);
      else if (g.phase === 'decide') officerDecides(g);
      else if (g.phase === 'vote') { if (voters(g).every(p => p.pick === null)) fail('Nobody has voted yet.'); countVotes(g); }
      else if (g.phase === 'result') nextRound(g);
      return;
    case 'stop': host(); if (g.tie > 1 && g.phase !== 'decide') endRound(g); return; // a tie that won't break
    case 'more': host(); if (g.phase === 'talk') g.ends += 60e3; return;
    case 'lobby':
      host();
      g.phase = 'lobby'; g.winner = g.last = null; g.tie = g.ends = 0; g.tied = [];
      for (const p of g.players) p.playing = false;
      return;
    case 'leave': case 'remove': {
      const p = b.do === 'leave' ? me : (host(), g.players.find(x => x.id === b.id));
      if (!p) return;
      if (p.playing && g.phase !== 'lobby' && g.phase !== 'over') fail('Finish or end the game first.');
      g.players = g.players.filter(x => x !== p);
      if (p.host && g.players[0]) g.players[0].host = true;
      if (!g.players.length) games.delete(g.code);
      return;
    }
  }
  autoAdvance(g);
}

function join(g, name) {
  name = String(name || '').replace(/\s+/g, ' ').trim().slice(0, 16);
  if (!name) fail('Type your name first.');
  if (g.players.some(p => p.name.toLowerCase() === name.toLowerCase())) fail('That name is taken in this game.');
  if (g.players.length >= MAX) fail('This game is full.');
  const p = { id: g.next++, token: crypto.randomBytes(16).toString('hex'), name, host: !g.players.length, playing: false, alive: false, role: null, ready: false, pick: null, seen: Date.now() };
  g.players.push(p);
  return p;
}

// The only thing a phone ever receives. Secrets of other players never leave the server.
function view(g, me) {
  const over = g.phase === 'over', mafia = me.playing && me.role === 'mafia', a = living(g);
  return {
    code: g.code, phase: g.phase, round: g.round, last: g.last, winner: g.winner, min: MIN,
    mafia: mafiaCount(g), maxMafia: maxMafia(g.players.length), minutes: g.minutes, outs: outCount(g), maxOuts: maxOuts(g.players.length), officer: g.officer,
    tie: g.tie, tied: g.tied, speaker: g.phase === 'plead' ? g.tied[g.speaker] : 0, slots: g.slots, gone: g.gone,
    voters: ['vote', 'decide'].includes(g.phase) ? voters(g).length : 0, canVote: ['vote', 'decide'].includes(g.phase) && voters(g).includes(me),
    stage: stage(g), left: g.ends ? Math.max(0, g.ends - Date.now()) : 0, total: g.phase === 'result' ? REVEAL : g.phase === 'plead' ? PLEA : g.minutes * 60e3,
    done: ['vote', 'decide'].includes(g.phase) ? voters(g).filter(p => p.pick !== null).length : g.phase === 'cards' ? a.filter(p => p.ready).length : 0,
    players: g.players.map(p => ({
      id: p.id, name: p.name, host: p.host, playing: p.playing, alive: p.alive,
      role: p.playing && g.phase !== 'lobby' && (over || !p.alive) ? (over || p.role !== 'officer' ? p.role : 'civilian') : undefined,
      voted: ['vote', 'decide'].includes(g.phase) && voters(g).includes(p) ? p.pick !== null : undefined
    })),
    me: { id: me.id, name: me.name, host: me.host, playing: me.playing, alive: me.alive, role: me.role, ready: me.ready, pick: me.pick },
    team: mafia ? inGame(g).filter(p => p.role === 'mafia' && p !== me).map(p => ({ id: p.id })) : []
  };
}

/* ---------- Web server ---------- */

function lanAddress() {
  const all = Object.entries(os.networkInterfaces()).flatMap(([n, l]) => l.map(i => ({ n, ...i })))
    .filter(i => i.family === 'IPv4' && !i.internal && !/docker|veth|vmnet|vbox|virtual|wsl|utun|tun|br-/i.test(i.n));
  return (all.find(i => i.address.startsWith('192.168.')) || all[0] || { address: 'localhost' }).address;
}
function baseUrl(req) {
  if (process.env.PUBLIC_URL) return process.env.PUBLIC_URL.replace(/\/$/, '');
  const host = String(req.headers.host || '');
  if (!/^[\w.:\-[\]]+$/.test(host) || /^(localhost|127\.|\[::1)/.test(host)) return `http://${lanAddress()}:${PORT}`;
  return `${req.headers['x-forwarded-proto'] === 'https' ? 'https' : 'http'}://${host}`;
}

const server = http.createServer((req, res) => {
  const send = (status, type, body) => { res.writeHead(status, { 'content-type': type, 'cache-control': 'no-store', 'x-content-type-options': 'nosniff', 'referrer-policy': 'no-referrer' }); res.end(body); };
  const path = req.url.split('?')[0];
  if (req.method === 'GET') {
    const qr = path.match(/^\/qr\/([A-Z]{4})$/);
    if (qr) {
      const q = qrcode(0, 'M');
      q.addData(`${baseUrl(req)}/${qr[1]}`); q.make();
      return send(200, 'image/svg+xml', q.createSvgTag({ cellSize: 8, margin: 16, scalable: true }));
    }
    if (path === '/' || /^\/[A-Za-z]{4}$/.test(path)) return send(200, 'text/html; charset=utf-8', PAGE);
    return send(404, 'text/plain', 'Not found');
  }
  if (req.method !== 'POST' || path !== '/api') return send(405, 'text/plain', 'Not allowed');
  let raw = '';
  req.on('data', d => { raw += d; if (raw.length > 4000) req.destroy(); });
  req.on('end', () => {
    const json = o => send(200, 'application/json', JSON.stringify(o));
    try {
      const b = JSON.parse(raw) || {};
      if (b.do === 'create') {
        if (games.size >= 5000) fail('Too many games right now. Try again later.');
        const g = newGame();
        try { return json({ token: join(g, b.name).token, code: g.code }); } catch (e) { games.delete(g.code); throw e; }
      }
      const g = games.get(String(b.code || '').toUpperCase());
      if (!g) return json({ gone: true, error: 'No game with that code. Check it with your host.' });
      if (b.do === 'join') return json({ token: join(g, b.name).token, code: g.code });
      const me = g.players.find(p => p.token === b.token);
      if (!me) return json({ gone: true, error: 'You are no longer in that game.' });
      me.seen = g.touched = Date.now();
      // If the host's phone has been away a while, someone who is here takes over.
      const h = g.players.find(p => p.host);
      const running = !['lobby', 'over'].includes(g.phase);
      if (h !== me && Date.now() - h.seen > HOST_GONE && (!running || (me.playing && me.alive))) { h.host = false; me.host = true; }
      let error;
      try { act(g, me, b); } catch (e) { if (!e.user) throw e; error = e.message; }
      if (!g.players.includes(me)) return json({ gone: true });
      json({ error, url: `${baseUrl(req)}/${g.code}`, state: view(g, me) });
    } catch (e) {
      if (e.user) return json({ error: e.message });
      if (!(e instanceof SyntaxError)) console.error(e);
      send(400, 'application/json', '{"error":"Something went wrong. Try again."}');
    }
  });
});
setInterval(() => { for (const [c, g] of games) if (Date.now() - g.touched > IDLE) games.delete(c); }, 600e3).unref();
server.on('error', e => {
  if (e.code === 'EADDRINUSE' && !process.env.PORT && PORT < 3020) return server.listen(++PORT);
  console.error(e.message); process.exit(1);
});
server.on('listening', () => console.log(`\n  Mafia is running.\n\n  On this computer:        http://localhost:${PORT}\n  Phones on the same WiFi: http://${lanAddress()}:${PORT}\n\n  Leave this window open while you play. Ctrl+C stops it.\n`));

/* ---------- The page ---------- */

const CSS = `
:root{--bg:#1d060c;--glow:#6b1730;--ink:#fdeee2;--soft:#dcaea1;--gold:#eec79b;--hair:#eec79b55;--panel:#fdeee20f;color-scheme:dark}
body[data-t=vote],body[data-t=decide]{--glow:#9a1a30}body[data-t=talk],body[data-t=plead]{--glow:#8a3226}
*{box-sizing:border-box;min-width:0}
html{-webkit-text-size-adjust:100%;background:#1d060c}
body{margin:0;min-height:100dvh;background:radial-gradient(120% 62% at 50% 0,var(--glow),#0000) no-repeat,var(--bg);color:var(--ink);font:17px/1.45 Figtree,system-ui,sans-serif}
#app{max-width:460px;margin:auto;min-height:100dvh;padding:14px 20px calc(24px + env(safe-area-inset-bottom));display:flex;flex-direction:column;gap:16px}
h1,h2,.big{font-family:Marcellus,Georgia,serif;font-weight:400;line-height:1.08;margin:0;text-wrap:balance;overflow-wrap:anywhere}
h1{font-size:38px}h2{font-size:22px;color:var(--gold)}p{margin:0;text-wrap:pretty}.soft{color:var(--soft)}
.logo{font:400 62px/1 Limelight,Georgia,serif;text-align:center;color:var(--gold)}
button,input{font:inherit;color:inherit}
button{min-height:52px;border:1px solid var(--hair);border-radius:12px;padding:10px 18px;background:var(--panel);font-weight:600;cursor:pointer;touch-action:manipulation}
button:active:not(:disabled,.card){transform:translateY(1px)}
button.go{background:linear-gradient(#ffd9b0,#e9ae7c);color:#2b0710;border-color:#ffe9d2;font-size:19px;font-weight:700;width:100%;box-shadow:0 10px 24px -10px #000a}
button:disabled{opacity:.42;cursor:default;box-shadow:none}
button.link{background:none;border:0;color:var(--soft);min-height:44px;padding:6px;text-decoration:underline;text-underline-offset:3px;font-weight:500}
:focus-visible{outline:3px solid var(--ink);outline-offset:2px}
input{width:100%;height:56px;border:1px solid var(--hair);border-radius:12px;background:#0003;padding:0 16px;font-size:19px}
label{display:grid;gap:6px;font-weight:600}
#code{font-family:Marcellus,Georgia,serif;font-size:28px;text-transform:uppercase;letter-spacing:.2em;text-align:center}
.hero{width:min(80%,280px);margin:0 auto -18px;display:block}
.or{display:flex;align-items:center;gap:12px;color:var(--soft)}.or::before,.or::after{content:'';flex:1;height:1px;background:var(--hair)}
.invite{position:relative;background:linear-gradient(150deg,#fff6ec,#f3d6bf);color:#3b0b18;border-radius:16px;padding:22px;display:grid;grid-template-columns:minmax(0,1fr) minmax(0,1fr);gap:14px 16px;align-items:center;box-shadow:0 18px 40px -18px #000c}
.invite::before{content:'';position:absolute;inset:8px;border:1px solid #a3243d66;border-radius:10px;pointer-events:none}
.invite img{width:100%;aspect-ratio:1;display:block;mix-blend-mode:multiply}.invite .big{font-size:40px;letter-spacing:.05em}
.invite button{background:#8e1c33;border:0;color:#fff1ea;width:100%;margin-top:10px;padding:8px}
.url{font-size:14px;overflow-wrap:anywhere}
.names{display:flex;flex-wrap:wrap;gap:8px;list-style:none;margin:0;padding:0}
.names li{background:var(--panel);border:1px solid var(--hair);border-radius:99px;padding:6px 15px;display:flex;gap:8px;align-items:center;min-height:42px;font-weight:600}
.names small{color:var(--gold);font-weight:500}
.names button{min-height:44px;width:44px;margin:-6px -14px -6px -8px;padding:0;background:none;border:0;font-size:20px;color:var(--soft)}
.names .out{background:none;border-style:dashed;color:var(--soft)}.names .out span{text-decoration:line-through}
.sets{border:1px solid var(--hair);border-radius:16px;background:var(--panel);padding:2px 16px}
.set{display:flex;align-items:center;justify-content:space-between;gap:12px;font-weight:600;width:100%;text-align:left;padding:10px 0;border:0;border-radius:0;background:none}
.set+.set{border-top:1px solid var(--hair)}.set small{display:block;color:var(--soft);font-weight:400;font-size:15px}
.step{display:flex;align-items:center;gap:4px}.step button{width:46px;min-height:46px;padding:0;font-size:22px;border-radius:50%}.step b{width:62px;text-align:center;font-size:19px}
.sw{flex:none;width:54px;height:32px;border-radius:99px;background:#0005;border:1px solid var(--hair);padding:3px}.sw i{display:block;width:24px;height:24px;border-radius:50%;background:#fff1ea;transition:translate .15s}
[aria-checked=true] .sw{background:#d9583d}[aria-checked=true] .sw i{translate:22px}
.card{position:relative;flex:1;width:100%;min-height:360px;max-height:520px;padding:0;border:0;border-radius:20px;overflow:hidden;background:#8e1c33;-webkit-user-select:none;user-select:none;-webkit-touch-callout:none;touch-action:none;box-shadow:0 24px 50px -20px #000d}
.face,.back{position:absolute;inset:0;display:flex;flex-direction:column;align-items:center;justify-content:center;gap:10px;padding:26px 24px;text-align:center}
.face{visibility:hidden}.held .face{visibility:visible}.held .back{visibility:hidden}
.back{color:#fff1ea;background:repeating-conic-gradient(from 0deg at 50% 46%,#8e1c33 0 7.500deg,#a3243d 0 15deg)}
.back::before,.face::before{content:'';position:absolute;inset:10px;border:1px solid var(--gold);outline:1px solid #eec79b66;outline-offset:-6px;border-radius:12px;pointer-events:none}
.back svg{width:min(56%,190px)}.back b{background:#5d1022;padding:6px 14px;border-radius:99px;position:relative}
.face svg{width:min(66%,210px)}.face .big{font-size:38px}.face p{font-weight:500;max-width:30ch}
.face{background:linear-gradient(#fff6ec,#f1d3bb);color:#3b0b18}.face.mafia{background:radial-gradient(circle at 50% 35%,#5a1023,#12030a 75%);color:#fff1ea}.face.officer{background:linear-gradient(#e9eefb,#b9c6e6);color:#141c3a}
.mini{min-height:56px;height:56px;flex:none;border-radius:12px;max-height:none;box-shadow:none}.mini.held{height:350px}.mini .back{flex-direction:row;padding:0;background:#8e1c33}.mini .back svg{width:36px}.mini .back b{background:none;padding:0}.mini .back::before{inset:4px;outline:0;border-radius:9px}
.mini .face svg{width:130px}
.list{display:grid;gap:9px}
.opt{display:flex;align-items:center;width:100%;min-height:58px;text-align:left;font-size:19px}
.opt::after{content:'';margin-left:auto;width:22px;height:22px;border-radius:50%;border:1px solid var(--gold);flex:none}
.opt[aria-pressed=true]{background:linear-gradient(#ffd9b0,#e9ae7c);color:#2b0710}.opt[aria-pressed=true]::after{border:7px solid #8e1c33;background:#fff1ea}
.ballot{background:var(--panel);border:1px solid var(--hair);border-radius:14px;padding:12px 14px;display:grid;gap:10px;text-align:left}
.ballot>b{display:flex;justify-content:space-between;align-items:center;gap:12px;font:400 25px/1.1 Marcellus,Georgia,serif}.ballot span{overflow-wrap:anywhere}
.ballot .n{flex:none;min-width:40px;height:40px;border-radius:99px;display:grid;place-items:center;background:#d9402f;color:#fff;font:700 20px/1 Figtree,system-ui,sans-serif}
.ballot ul{display:flex;flex-wrap:wrap;gap:7px;list-style:none;margin:0;padding:0}
.ballot li{background:linear-gradient(#ffd9b0,#e9ae7c);color:#2b0710;border-radius:99px;padding:5px 14px;font-weight:700;font-size:17px}.ballot li.you{background:#fff6ec}
.watch{border:1px dashed var(--hair);border-radius:12px;padding:10px 14px;color:var(--gold);font-weight:600;text-align:center}
#reveal.votes{justify-content:safe center;overflow-y:auto}#reveal.votes .rays{position:fixed}#reveal.votes .who{font-size:clamp(32px,9vw,46px);color:var(--gold)}
.ballots{width:100%;max-width:440px;display:grid;gap:10px}.ballots .ballot{background:#2b0a14e6}.ballots li{animation:pop .3s both cubic-bezier(.2,1.600,.5,1)}
@keyframes pop{from{opacity:0;transform:scale(.4)}}
#clock{align-self:center;width:min(84%,310px);position:relative;display:grid;place-items:center;filter:drop-shadow(0 18px 22px #0007)}
#clock svg{width:100%;display:block}#clock b{position:absolute;top:56%;translate:0 -50%;font:600 64px/1 Figtree,system-ui,sans-serif;letter-spacing:-.02em;font-variant-numeric:tabular-nums;color:#3b0b18}
#clock .arc{fill:none;stroke:#c2324d;stroke-width:9;stroke-dasharray:1;stroke-dashoffset:calc(1 - var(--p,1))}
#clock .hand{transform-origin:120px 142px;transform:rotate(calc(var(--p,1)*360deg))}
#clock.low b{color:#c2182f}
.two{display:grid;grid-template-columns:minmax(0,1fr) minmax(0,1fr);gap:10px}
.verdict{display:grid;gap:10px}.verdict div{display:flex;align-items:center;gap:16px;background:linear-gradient(#fff6ec,#f1d3bb);color:#3b0b18;border-radius:16px;padding:10px 18px}
.verdict .mafia{background:linear-gradient(120deg,#5a1023,#12030a);color:#fff1ea;box-shadow:inset 0 0 0 1px var(--hair)}.verdict svg{width:92px;flex:none}.verdict .big{font-size:28px}
.push{margin-top:auto;display:grid;gap:8px}
.top{display:flex;justify-content:space-between;align-items:center;color:var(--soft);font-weight:600;font-size:15px;border-bottom:1px solid var(--hair);padding-bottom:4px}
.top button{border:0;background:none;padding:0;min-height:44px;width:44px;display:grid;place-items:center;color:var(--gold)}.top svg{width:24px}
#msg{position:fixed;z-index:9;left:16px;right:16px;top:calc(12px + env(safe-area-inset-top));margin:auto;max-width:420px;pointer-events:none;background:#fff1ea;color:#3b0b18;padding:14px 18px;border-radius:12px;font-weight:600;text-align:center;box-shadow:0 12px 30px #000a}
#msg:empty,#reveal:empty{display:none}
#reveal{position:fixed;inset:0;z-index:8;overflow:hidden;background:#12030a;color:#fff1ea;display:flex;flex-direction:column;align-items:center;justify-content:center;gap:clamp(10px,2.200vh,20px);padding:20px;text-align:center;cursor:pointer}
#reveal>*{position:relative}
#reveal .rays{position:absolute;left:50%;top:42%;width:240vmax;height:240vmax;translate:-50% -50%;border-radius:50%;background:repeating-conic-gradient(#5a1023 0 7.500deg,#3a0a17 0 15deg);opacity:.5;animation:turn 60s linear infinite}
#reveal.open.mafia .rays{background:repeating-conic-gradient(#c2182f 0 7.500deg,#8e1024 0 15deg);opacity:1}
#reveal.open.civilian{color:#2b0710}#reveal.open.civilian .rays{background:repeating-conic-gradient(#ffe9d2 0 7.500deg,#f3c39c 0 15deg);opacity:1}
#reveal .lead{font-size:20px;font-weight:600}
#reveal .who{font:400 clamp(38px,12vw,64px)/1.05 Marcellus,Georgia,serif;overflow-wrap:anywhere}
.flip{height:min(44vh,390px);aspect-ratio:.72;perspective:1100px;animation:shake .5s ease-in-out 4}
.flip div{position:relative;height:100%;transform-style:preserve-3d;transition:transform .7s cubic-bezier(.3,1.300,.5,1)}
.open .flip div{transform:rotateY(180deg)}
.flip span{position:absolute;inset:0;border-radius:20px;overflow:hidden;visibility:visible;backface-visibility:hidden;-webkit-backface-visibility:hidden;box-shadow:0 24px 50px -12px #000c}
.flip .face{transform:rotateY(180deg);padding:14px}.flip .face svg{width:88%}
#reveal .verd{font:400 clamp(44px,15vw,92px)/1 Limelight,Georgia,serif;opacity:0;transform:scale(1.700)}
#reveal.open .verd{opacity:1;transform:none;transition:transform .35s .25s cubic-bezier(.2,1.600,.5,1),opacity .15s .25s}
#reveal .line{font-size:19px;font-weight:600;opacity:0}#reveal.open .line{opacity:1;transition:opacity .4s .7s}
@keyframes turn{to{rotate:360deg}}
@keyframes shake{25%{transform:rotate(-2.500deg)}75%{transform:rotate(2.500deg)}}
@media(max-height:640px){.logo{font-size:48px}.hero{width:200px}}
@media(prefers-reduced-motion:reduce){*,*::before,*::after{transition:none!important;animation:none!important}}
`;

// This function is sent to the phones as is; it does not run on the server.
function client() {
  const $ = s => document.querySelector(s), app = $('#app');
  const esc = s => String(s).replace(/[&<>"']/g, c => `&#${c.charCodeAt(0)};`);
  const store = { get: k => { try { return localStorage.getItem(k); } catch { return null; } }, set: (k, v) => { try { v === null ? localStorage.removeItem(k) : localStorage.setItem(k, v); } catch {} } };
  let code = location.pathname.slice(1).toUpperCase(), token = code && store.get('mafia:' + code);
  let S = null, url = '', shown = '', peeked = false, asked = '', msgT, seq = 0, applied = 0, endsAt = 0;

  // Drawings. Light comes from the left; each shape has a darker plane on its right.
  const halo = c => `<circle cx="100" cy="100" r="94" fill="${c}"/><circle cx="100" cy="100" r="88" fill="none" stroke="#eec79b" stroke-width="1.500"/>`;
  const pic = (inner, box = '0 0 200 200') => `<svg viewBox="${box}" aria-hidden="true">${inner}</svg>`;
  const bust = 'M14 200q2-36 34-44l34-10h36l34 10q32 8 34 44z', half = 'M100 146h18l34 10q32 8 34 44h-86z';
  const art = {
    back: pic('<path d="M52 72c3-34 13-52 27-52 9 0 13 8 21 8s12-8 21-8c14 0 24 18 27 52z" fill="#2b0710"/><path d="M121 20c14 0 24 18 27 52h-30c6-20 6-36 3-52z" fill="#12030a"/><path d="M50 62q50 14 100 0l2 18q-52 14-104 0z" fill="#eec79b"/><path d="M12 80q38 10 88 10t88-10c2 16-34 30-88 30S10 96 12 80z" fill="#2b0710"/><path d="M12 80q38 10 88 10t88-10" fill="none" stroke="#ffe9d2" stroke-width="1.500"/>', '0 12 200 104'),
    mafia: pic(`${halo('#a01c33')}<path d="${bust}" fill="#1a050c"/><path d="${half}" fill="#0c0206"/>
      <path d="M34 164l4 36M52 156l6 44M148 156l-6 44M166 164l-4 36" stroke="#6b2a3a" stroke-width="1.500"/>
      <path d="M78 146l22 40 22-40-8-10H86z" fill="#fff1ea"/><path d="M100 186l22-40-8-10h-14z" fill="#e3c6b8"/>
      <path d="M93 152h14l-3 10 6 38H90l6-38z" fill="#d9402f"/><path d="M78 145l-14 9 10 12-6 6 30 28zM122 145l14 9-10 12 6 6-30 28z" fill="#33101b"/>
      <circle cx="142" cy="172" r="7" fill="#d9402f"/><path d="M138 172q4-6 8 0-4 6-8 0" fill="#ff8a70"/>
      <path d="M84 126h32v20q-16 14-32 0z" fill="#b06a4c"/>
      <path d="M64 78h72l-2 34q-2 22-20 32-14 7-28 0-18-10-20-32z" fill="#e8ae8a"/><path d="M102 78h34l-2 34q-2 22-20 32-7 4-14 4 8-34 2-70z" fill="#b8684c"/>
      <path d="M62 78h76v18q-38 14-76 0z" fill="#3b0b18"/><path d="M76 91h14M110 91h14" stroke="#fff1ea" stroke-width="3.500" stroke-linecap="round"/>
      <path d="M100 96l-5 18 9 2" fill="none" stroke="#8a4632" stroke-width="3" stroke-linecap="round" stroke-linejoin="round"/>
      <path d="M84 124q12-8 24-1 6 2 9 0-3 8-12 6-10-3-21-5z" fill="#2b0710"/><path d="M90 133h18" stroke="#7a2f2a" stroke-width="3" stroke-linecap="round"/>
      <path d="M108 133l26 7" stroke="#6b3a22" stroke-width="7" stroke-linecap="round"/><path d="M134 140l3 1" stroke="#ff8a50" stroke-width="7" stroke-linecap="round"/><path d="M141 136q10-8 2-16t4-16" fill="none" stroke="#fff1ea" stroke-width="2" opacity=".6" stroke-linecap="round"/>
      <path d="M58 66c2-32 12-48 24-48 8 0 12 8 19 8s11-8 19-8c12 0 20 16 22 48z" fill="#33101b"/><path d="M120 18c12 0 20 16 22 48h-28c7-18 8-34 6-48z" fill="#1a050c"/>
      <path d="M57 56q43 12 86 0l1 16q-44 12-88 0z" fill="#d9402f"/><path d="M116 60q14-1 27-4l1 16q-14 4-28 5z" fill="#a3243d"/>
      <path d="M22 70q34 10 78 10t78-10c2 15-30 27-78 27S20 85 22 70z" fill="#33101b"/><path d="M22 70q34 10 78 10t78-10" fill="none" stroke="#eec79b" stroke-width="1.500"/>`),
    civilian: pic(`${halo('#f0a77f')}<path d="M52 92q-6-62 48-64 56 2 50 66 10 30-4 52H56q-14-22-4-54z" fill="#6b2f22"/>
      <path d="${bust}" fill="#fff6ec"/><path d="${half}" fill="#ecd0bd"/><path d="M82 146l18 22 18-22-3-8H85z" fill="#c2324d"/><path d="M100 168l18-22-3-8h-15z" fill="#8e1c33"/>
      <path d="M100 168v32" stroke="#c9a48f" stroke-width="2"/><circle cx="106" cy="180" r="2.500" fill="#8e1c33"/><circle cx="106" cy="192" r="2.500" fill="#8e1c33"/>
      <path d="M86 122h28v22q-14 12-28 0z" fill="#b97355"/>
      <path d="M66 78q34-20 68 0v28q-2 28-34 34-32-6-34-34z" fill="#f2bd98"/><path d="M102 70q18 0 32 8v28q-2 28-34 34 10-36 2-70z" fill="#d18c6a"/>
      <path d="M60 92q0-42 42-44 38 2 38 44-14-4-22-20-24 16-58 20z" fill="#8a4030"/><path d="M118 72q8 16 22 20 0-30-20-40z" fill="#6b2f22"/>
      <circle cx="83" cy="100" r="11" fill="#fff6ec" fill-opacity=".55" stroke="#3b0b18" stroke-width="3"/><circle cx="117" cy="100" r="11" fill="#fff6ec" fill-opacity=".45" stroke="#3b0b18" stroke-width="3"/><path d="M94 99q6-4 12 0" fill="none" stroke="#3b0b18" stroke-width="3"/>
      <circle cx="84" cy="101" r="3.500" fill="#3b0b18"/><circle cx="116" cy="101" r="3.500" fill="#3b0b18"/><path d="M100 106l-3 10 6 1" fill="none" stroke="#a8644a" stroke-width="2.500" stroke-linecap="round" stroke-linejoin="round"/>
      <path d="M90 125q10 7 20 0" fill="none" stroke="#7a2f2a" stroke-width="3.500" stroke-linecap="round"/>`),
    officer: pic(`${halo('#5b72b8')}<path d="${bust}" fill="#22305f"/><path d="${half}" fill="#172146"/>
      <path d="M80 146l20 24 20-24-6-9H86z" fill="#dfe7fb"/><path d="M95 156h10l4 44H91z" fill="#0d142e"/><path d="M80 145l-10 9 28 30zM120 145l10 9-28 30z" fill="#31427d"/>
      <path d="M140 164l5 9 10 2-7 7 1 10-9-5-9 5 1-10-7-7 10-2z" fill="#eec79b"/>
      <path d="M86 124h28v22q-14 12-28 0z" fill="#8a5238"/><path d="M66 78h68v26q-2 28-34 36-32-8-34-36z" fill="#c98a63"/><path d="M102 78h32v26q-2 28-34 36 10-32 2-62z" fill="#9c6143"/>
      <path d="M78 101q6-4 12 0M110 101q6-4 12 0" stroke="#141c3a" stroke-width="4" fill="none" stroke-linecap="round"/><path d="M100 102l-3 13 6 1" fill="none" stroke="#6d3f2a" stroke-width="2.500" stroke-linecap="round" stroke-linejoin="round"/><path d="M89 126q12 5 22-1" fill="none" stroke="#5a2418" stroke-width="3.500" stroke-linecap="round"/>
      <path d="M40 56q2-32 60-36 58 4 60 36l-24 18H64z" fill="#31427d"/><path d="M100 20q58 4 60 36l-24 18h-34z" fill="#22305f"/><path d="M62 70h76v14H62z" fill="#0d142e"/><path d="M60 84q40-10 80 0-10 14-40 14T60 84z" fill="#0d142e"/><path d="M64 85q36-8 72 0" stroke="#8fa4e0" stroke-width="1.500" fill="none"/>
      <path d="M100 32l6 12 13 2-9 9 2 13-12-6-12 6 2-13-9-9 13-2z" fill="#eec79b"/>`)
  };
  const R = {
    mafia: ['Mafia', 'Blend in. Get the civilians voted out, and don’t get caught.'],
    civilian: ['Civilian', 'You don’t know who the mafia are. Find them and vote them out.'],
    officer: ['Police officer', 'You are a civilian. If a vote stays tied, you secretly decide who goes. Nobody else knows you’re the officer.']
  };
  const P = id => S.players.find(p => p.id === id) || { name: 'Someone who left' };
  const N = id => esc(P(id).name);
  const and = a => a.length < 2 ? a.join('') : a.slice(0, -1).join(', ') + ' and ' + a.at(-1);
  const plural = (n, w) => `${n} ${w}${n === 1 ? '' : 's'}`;
  const btn = (act, label, cls = 'go', extra = '') => `<button class="${cls}" data-act="${act}" ${extra}>${label}</button>`;

  function say(t, ms = 3500) { $('#msg').textContent = t || ''; clearTimeout(msgT); if (t) msgT = setTimeout(() => $('#msg').textContent = '', ms); }

  /* Sound: made on the phone, no audio files. Phones only allow it after a tap. */
  let ctx, out, muted = store.get('mafia-mute') === '1', rang = '', ticked = 0, wake;
  function unlock() {
    try {
      if (!ctx) {
        ctx = new (window.AudioContext || window.webkitAudioContext)();
        out = ctx.createDynamicsCompressor(); out.connect(ctx.destination);
      }
      if (ctx.state !== 'running') ctx.resume();
    } catch {}
    // Keep the screen on during a game, so the alarm can sound.
    if (token && !wake && navigator.wakeLock) navigator.wakeLock.request('screen').then(w => { wake = w; w.addEventListener('release', () => { wake = null; }); }, () => {});
  }
  function env(at, len, vol, attack = .01) {
    const g = ctx.createGain(), t = ctx.currentTime + at;
    g.gain.setValueAtTime(.0001, t); g.gain.exponentialRampToValueAtTime(vol, t + attack); g.gain.exponentialRampToValueAtTime(.0001, t + len);
    g.connect(out); return g;
  }
  function tone(f, at, len, vol = .3, type = 'triangle', to = f, attack) {
    const o = ctx.createOscillator(), t = ctx.currentTime + at;
    o.type = type; o.frequency.setValueAtTime(f, t); o.frequency.exponentialRampToValueAtTime(to, t + len);
    if (type === 'sawtooth') { const l = ctx.createBiquadFilter(); l.frequency.value = 1500; o.connect(l); l.connect(env(at, len, vol, attack)); } else o.connect(env(at, len, vol, attack));
    o.start(t); o.stop(t + len);
  }
  let hiss;
  function thud(at, len, vol, freq) {
    if (!hiss) { hiss = ctx.createBuffer(1, ctx.sampleRate, ctx.sampleRate); const d = hiss.getChannelData(0); for (let i = 0; i < d.length; i++) d[i] = Math.random() * 2 - 1; }
    const s = ctx.createBufferSource(), l = ctx.createBiquadFilter(), t = ctx.currentTime + at;
    s.buffer = hiss; l.frequency.value = freq; s.connect(l); l.connect(env(at, len, vol, .004)); s.start(t); s.stop(t + len);
  }
  const sounds = {
    alarm() { for (const r of [0, 1.1, 2.2]) for (let i = 0; i < 14; i++) { tone(i % 2 ? 1480 : 1865, r + i * .055, .07, .5, 'square'); tone(i % 2 ? 2960 : 3730, r + i * .055, .06, .15); } },
    tick() { tone(1900, 0, .04, .25, 'square'); thud(0, .03, .3, 5000); },
    roll() { for (let i = 0; i < 46; i++) thud(i * .05, .09, .12 + i * .014, 500 + i * 14); },
    mafia() { thud(0, .7, 1, 900); tone(65, 0, 1.4, .8, 'sine', 40); [262, 330, 392, 523].forEach(f => tone(f, .02, 1, .2, 'sawtooth')); [349, 440, 523, 698].forEach(f => tone(f, .55, 2, .22, 'sawtooth', f, .03)); [1047, 1319, 1568, 2093].forEach((f, i) => tone(f, .9 + i * .09, .7, .16)); },
    civilian() { thud(0, 1, .9, 400); tone(98, 0, 3.4, .7, 'sine', 92); tone(147, 0, 2.6, .3, 'sine', 139); [[392, .3], [370, .85], [349, 1.4], [294, 1.95]].forEach(([f, t], i) => { tone(f, t, i === 3 ? 1.6 : .6, .26, 'sawtooth', i === 3 ? f * .94 : f, .04); tone(f * 1.19, t, i === 3 ? 1.6 : .6, .14, 'sawtooth', i === 3 ? f * 1.12 : f * 1.19, .04); }); },
    winCivilian() { [[523, 0], [523, .16], [523, .32], [698, .48], [880, .8], [1047, 1.1]].forEach(([f, t]) => { tone(f, t, t > 1 ? 1.8 : .32, .24, 'sawtooth', f, .02); tone(f / 2, t, t > 1 ? 1.8 : .32, .2, 'sawtooth', f / 2, .02); }); },
    winMafia() { [[110, 0], [131, .5], [165, 1], [156, 1.5], [110, 2]].forEach(([f, t]) => { tone(f, t, t > 1.9 ? 2.4 : .7, .4, 'sawtooth', f, .03); tone(f * 3, t, t > 1.9 ? 2.4 : .6, .12, 'triangle', f * 3, .03); thud(t, .25, .5, 300); }); }
  };
  function play(name) { if (!muted && ctx && ctx.state === 'running') try { sounds[name](); } catch {} }
  const buzz = p => { try { navigator.vibrate?.(p); } catch {} };
  function ring(stage) { if (rang === stage) return; rang = stage; play('alarm'); buzz([400, 200, 400, 200, 400]); }

  /* The big reveal when someone is voted out */
  const box = $('#reveal');
  let queue = [], timers = [], last = null, crowned = false;
  const later = (f, ms) => timers.push(setTimeout(f, ms));
  function reveal() {
    timers.forEach(clearTimeout); timers = [];
    const p = queue.shift();
    if (p === 'votes') return showVotes();
    if (!p) { box.innerHTML = ''; box.className = ''; if (crowned) { crowned = false; say('The host is out, so you’re the host now.', 7000); } if (last) { play(last === 'mafia' ? 'winMafia' : 'winCivilian'); last = null; } return; }
    const mafia = p.role === 'mafia', cop = p.role === 'officer', you = p.id === S.me.id;
    box.className = '';
    box.innerHTML = `<i class="rays"></i><p class="lead">The votes are in</p><div class="who">${you ? 'You' : esc(p.name)}</div><div class="flip"><div><span class="back">${art.back}</span><span class="face ${p.role}">${art[p.role]}</span></div></div><div class="verd">&nbsp;</div><p class="line">&nbsp;</p>`;
    play('roll');
    later(() => {
      box.querySelector('.lead').textContent = you ? 'are out. You were' : 'is out, and was';
      box.querySelector('.lead').before(box.querySelector('.who'));
      box.querySelector('.verd').textContent = mafia ? 'Mafia' : cop ? 'Police' : 'Civilian';
      box.querySelector('.line').textContent = mafia ? 'Got one. Good work, civilians.' : cop ? 'The police officer was a civilian too.' : 'An innocent person is out.';
      box.className = `open ${mafia ? 'mafia' : 'civilian'}`;
      play(mafia ? 'mafia' : 'civilian'); buzz(mafia ? [120, 60, 120, 60, 500] : [900]);
    }, 2400);
    later(reveal, 6800);
  }
  box.addEventListener('click', () => { if (box.matches('.open,.votes')) reveal(); });
  function showVotes() {
    box.className = 'votes';
    box.innerHTML = `<i class="rays"></i><h2 class="who">Who voted for whom</h2><div class="ballots">${ballots()}</div>`;
    [...box.querySelectorAll('.ballots li')].forEach((li, i) => { li.style.animationDelay = `${.25 + i * .12}s`; });
    play('tick');
    later(reveal, 6000);
  }
  function effects(was, wasEnd) {
    if (S.me.host && !was.me.host && !['lobby', 'over'].includes(S.phase)) crowned = true;
    if (was.stage !== S.stage && ['talk', 'plead'].includes(was.phase) && wasEnd - Date.now() < 1500) ring(was.stage);
    const gone = S.players.filter(p => p.playing && !p.alive && was.players.some(q => q.id === p.id && q.playing && q.alive));
    if (S.winner && !was.winner) last = S.winner;
    const show = [...(was.phase === 'vote' && S.stage !== was.stage && S.last?.votes.length && S.phase !== 'lobby' ? ['votes'] : []), ...gone];
    if (show.length) { const idle = !box.innerHTML; queue.push(...show); if (idle) reveal(); }
    else if (crowned && !box.innerHTML) reveal();
  }

  async function call(b) {
    const n = ++seq;
    try {
      const r = await (await fetch('/api', { method: 'POST', body: JSON.stringify({ code, token, ...b }) })).json();
      if (b.do === 'create' || b.do === 'join') {
        if (r.error) return say(r.error);
        code = r.code; token = r.token;
        store.set('mafia:' + code, token); store.set('mafia-name', b.name);
        history.replaceState(null, '', '/' + code);
        return call({});
      }
      if (r.error) say(r.error);
      if (r.gone) { store.set('mafia:' + code, null); token = null; S = null; queue = []; last = null; reveal(); if (b.do === 'leave') { code = ''; history.replaceState(null, '', '/'); } return draw(); }
      if (n < applied) return; // an older answer arrived late
      if (r.state) {
        applied = n;
        const was = S, wasEnd = endsAt;
        S = r.state; url = r.url; endsAt = Date.now() + S.left;
        if (was) effects(was, wasEnd);
        draw();
      }
    } catch { say('Lost connection. Trying again…'); }
  }

  function card(mini) {
    const [name, line] = R[S.me.role];
    const team = S.me.role !== 'mafia' ? '' : S.team.length ? `<p>With you: <b>${and(S.team.map(t => N(t.id)))}</b></p>` : '<p>You are the only one.</p>';
    return `<button class="card${mini ? ' mini' : ''}" id="card" aria-label="Your card. Hold to look."><span class="back">${art.back}<b>${mini ? 'Hold to see your card' : 'Press and hold to look'}</b></span><span class="face ${S.me.role}">${art[S.me.role]}<span class="big">${name}</span><p>${line}</p>${team}</span></button>`;
  }
  const myCard = () => S.me.playing ? card(true) : '';

  function home() {
    const invited = code.length === 4;
    return `${art.mafia.replace('<svg', '<svg class="hero"')}<div class="logo" role="heading" aria-level="1">Mafia</div>
      <form id="f"><div style="display:grid;gap:14px"><label for="name">Your name<input id="name" maxlength="16" autocomplete="off" value="${esc(store.get('mafia-name') || '')}"></label>
      ${invited ? '' : btn('create', 'Start a new game', 'go', 'type="button"') + '<div class="or">or join your friends</div>'}
      <label for="code">Game code<input id="code" maxlength="4" autocomplete="off" autocapitalize="characters" spellcheck="false" placeholder="ABCD" value="${esc(code)}"></label>
      <button class="${invited ? 'go' : ''}">Join game</button></div></form>
      ${invited ? btn('home', 'Start my own game instead', 'link') : ''}`;
  }

  const step = (a, b, k, v, max, unit = '') => `<div class="set"><span>${a}<small>${b}</small></span><span class="step"><button data-act="less" data-id="${k}" aria-label="${a}: less" ${v <= 1 ? 'disabled' : ''}>−</button><b>${v}${unit}</b><button data-act="more" data-id="${k}" aria-label="${a}: more" ${v >= max ? 'disabled' : ''}>+</button></span></div>`;

  const bar = (a, b) => `<div class="top"><span>${esc(a)}</span><button data-act="mute" aria-pressed="${muted}" aria-label="${muted ? 'Sound is off' : 'Sound is on'}"><svg viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="1.800" stroke-linecap="round" stroke-linejoin="round"><path d="M4 9.500v5h3.500L12 18.500v-13L7.500 9.500z" fill="currentColor"/>${muted ? '<path d="M16 9.500l5 5M21 9.500l-5 5"/>' : '<path d="M15.500 9a4.200 4.200 0 0 1 0 6M18 6.500a7.800 7.800 0 0 1 0 11"/>'}</svg></button><span>${esc(b)}</span></div>`;

  function lobby() {
    const n = S.players.length, h = S.me.host;
    return `${bar('Mafia', S.me.name)}<div class="invite"><img src="/qr/${S.code}" alt="QR code to join this game"><div><p>Game code</p><div class="big">${S.code}</div>${btn('copy', 'Copy invite', '')}</div><p class="url" style="grid-column:1/-1">Scan it, or open ${esc(url.replace(/^https?:\/\//, ''))}</p></div>
      <h2>${plural(n, 'player')} in</h2>
      <ul class="names">${S.players.map(p => `<li>${esc(p.name)}${p.host ? ' <small>host</small>' : ''}${h && p.id !== S.me.id ? `<button data-act="remove" data-id="${p.id}" aria-label="Remove ${esc(p.name)}">×</button>` : ''}</li>`).join('')}</ul>
      ${h ? `<div class="sets">${step('Mafia', `${n - S.mafia} civilian${n - S.mafia === 1 ? '' : 's'}`, 'mafia', S.mafia, S.maxMafia) + step('Talk time', 'Before each vote', 'minutes', S.minutes, 30, ' min') + step('Voted out', 'People out per vote', 'outs', S.outs, S.maxOuts)}${`<button class="set tog" role="switch" aria-checked="${S.officer}" data-act="officer"><span>Police officer<small>A secret civilian who breaks ties</small></span><span class="sw"><i></i></span></button>`}</div>`
      : `<p class="soft">${S.mafia} mafia, ${plural(Math.max(0, n - S.mafia), 'civilian')}. ${plural(S.minutes, 'minute')} to talk before each vote, ${S.outs} out each time.${S.officer ? ' One civilian is a police officer who breaks ties.' : ''}</p>`}
      <div class="push">${h ? btn('deal', n < S.min ? `Need ${S.min - n} more to start` : 'Deal the cards', 'go', n < S.min ? 'disabled' : '') : '<p>Waiting for the host to deal the cards.</p>'}${btn('leave', 'Leave game', 'link')}</div>`;
  }

  function cards() {
    const n = S.players.filter(p => p.playing).length;
    return `<h1>Your card</h1><p>Keep your screen to yourself. Let go to hide it.</p>${card(false)}
      <div class="push">${S.me.ready ? `<p>${S.done} of ${n} are ready. The clock starts when everyone is.</p>` : btn('ready', 'I know who I am', 'go', peeked ? '' : 'disabled')}
      ${S.me.host && S.me.ready ? btn('next', 'Start without waiting', 'link') : ''}</div>`;
  }

  const roster = () => `<ul class="names">${S.players.filter(p => p.playing).map(p => `<li class="${p.alive ? '' : 'out'}"><span>${esc(p.name)}</span>${p.role ? ` <small>${p.role === 'officer' ? 'police' : p.role}</small>` : p.host ? ' <small>host</small>' : ''}</li>`).join('')}</ul>`;
  const spokes = (n, a, b) => Array.from({ length: n }, (_, i) => { const t = i / n * Math.PI * 2, p = r => (120 + r * Math.sin(t)).toFixed(1) + ' ' + (142 - r * Math.cos(t)).toFixed(1); return `M${p(a)}L${p(b)}`; }).join('');
  const clock = `<div id="clock" role="timer"><svg viewBox="0 0 240 262" aria-hidden="true"><circle cx="120" cy="17" r="13" fill="none" stroke="#b9834f" stroke-width="6"/><path d="M108 24h24v16h-24z" fill="#eec79b"/><path d="M120 24h12v16h-12z" fill="#b9834f"/><circle cx="120" cy="142" r="110" fill="#eec79b"/><path d="M120 32a110 110 0 0 1 0 220z" fill="#b9834f"/><circle cx="120" cy="142" r="100" fill="#7c4a2b"/><circle cx="120" cy="142" r="98" fill="#fff6ec"/><circle cx="120" cy="142" r="90" fill="none" stroke="#f1d3bb" stroke-width="9"/><circle class="arc" cx="120" cy="142" r="90" pathLength="1" transform="rotate(-90 120 142)"/><path d="${spokes(60, 79, 82)}" stroke="#8a5a48" stroke-width="1"/><path d="${spokes(12, 74, 82)}" stroke="#3b0b18" stroke-width="2.500"/><path class="hand" d="M120 72l5 -14 -5 -10 -5 10z" fill="#3b0b18"/></svg><b></b></div>`;

  function talk() {
    return `<h1>Who is mafia?</h1><p>${S.me.alive ? 'Argue it out. The vote opens when the time is up.' : 'Listen in, but give nothing away.'}</p>${clock}${roster()}
      ${S.me.host ? `<div class="push two">${btn('longer', 'Add 1 minute', '')}${btn('next', 'Vote now', '')}</div>` : ''}${tally('Last vote')}`;
  }

  const stop = () => S.me.host && S.tie > 1 ? btn('stop', 'Stop here, nobody else is out', 'link') : '';
  function plead() {
    const you = S.speaker === S.me.id;
    return `<h1>${you ? 'Plead your case' : `${N(S.speaker)} is pleading`}</h1><p>${and(S.tied.map(N))} are tied. Each gets 30 seconds, then everyone else votes.</p>${clock}${S.gone.length ? verdict() : ''}${tally()}
      <div class="push">${S.me.host ? btn('next', S.speaker === S.tied.at(-1) ? 'Vote now' : 'Next person', '') : ''}${stop()}</div>`;
  }

  function vote() {
    const wait = S.players.filter(p => p.voted === false).map(p => esc(p.name)), tied = S.tie && S.tied.includes(S.me.id);
    const names = S.players.filter(p => p.playing && p.alive && p.id !== S.me.id && (!S.tie || S.tied.includes(p.id)));
    return `<h1>${S.tie ? 'Break the tie' : 'Vote'}</h1><p>${S.tie ? `Between ${and(S.tied.map(N))}. ` : ''}${S.slots > 1 ? `The ${S.slots} people with the most votes are out.` : 'The person with the most votes is out.'}</p>
      ${S.canVote ? `<div class="list">${names.map(p => `<button class="opt" data-act="pick" data-id="${p.id}" aria-pressed="${S.me.pick === p.id}">${esc(p.name)}</button>`).join('')}</div>` : tied ? '<p><b>You’re in the tie, so you can’t vote this time.</b></p>' : roster()}
      <div class="push"><p><b>${S.done} of ${S.voters} voted.</b> ${wait.length <= 3 ? `Waiting for ${and(wait)}.` : S.me.pick ? 'You can still change yours.' : ''}</p>${S.me.host ? btn('next', 'Count the votes now', 'link') : ''}${stop()}</div>`;
  }

  function decide() {
    const wait = S.players.filter(p => p.voted === false).map(p => esc(p.name)), cop = S.me.role === 'officer';
    return `<h1>Still tied</h1><p>The police officer is secretly deciding. Everyone taps a name, so nobody can tell who the officer is.</p>
      ${S.me.alive ? `<p><b>${cop ? 'Your choice decides who is out.' : 'Your tap here doesn’t count.'}</b></p><div class="list">${S.tied.filter(id => id !== S.me.id).map(id => `<button class="opt" data-act="pick" data-id="${id}" aria-pressed="${S.me.pick === id}">${N(id)}</button>`).join('')}</div>` : ''}${tally()}
      <div class="push"><p><b>${S.done} of ${S.voters} tapped.</b> ${wait.length <= 3 ? `Waiting for ${and(wait)}.` : ''}</p>${S.me.host ? btn('next', 'Go on without waiting', 'link') : ''}</div>`;
  }

  // One block per person who got votes, with everyone who voted for them.
  function ballots() {
    const by = {};
    for (const v of S.last.votes) (by[v.to] ||= []).push(v.from);
    return Object.entries(by).sort((a, b) => b[1].length - a[1].length).map(([to, f]) => `<div class="ballot"><b><span>${N(+to)}</span><span class="n">${f.length}</span></b><ul>${f.map(id => `<li${id === S.me.id ? ' class="you"' : ''}>${id === S.me.id ? 'You' : N(id)}</li>`).join('')}</ul></div>`).join('');
  }
  function tally(title = 'Who voted for whom') {
    if (!S.last?.votes.length) return '';
    return `<h2>${title}</h2>${S.last.byCop ? '<p>It stayed tied, so the police officer secretly decided.</p>' : ''}<div class="list">${ballots()}</div>`;
  }
  const verdict = () => `<div class="verdict">${S.gone.map(P).map(p => `<div class="${p.role}">${art[p.role]}<span><span class="big">${esc(p.name)}</span><br><b>${p.role === 'mafia' ? 'was mafia' : p.role === 'officer' ? 'was the police officer' : 'was a civilian'}</b></span></div>`).join('')}</div>`;

  function result() {
    return `<h1>${S.gone.length ? 'Voted out' : 'Nobody is out'}</h1>${S.gone.length ? verdict() : '<p>The tie was never broken.</p>'}${tally()}
      <div class="push"><p>Next round in <b id="secs"></b></p>${S.me.host ? btn('next', `Start round ${S.round + 1}`) : ''}</div>`;
  }

  function over() {
    const list = S.players.filter(p => p.playing), m = list.filter(p => p.alive && p.role === 'mafia').length, c = list.filter(p => p.alive && p.role !== 'mafia').length;
    const row = (t, a) => `<h2>${t}</h2><ul class="names">${a.map(p => `<li class="${p.alive ? '' : 'out'}"><span>${esc(p.name)}</span>${p.role === 'officer' ? ' <small>police</small>' : ''}</li>`).join('')}</ul>`;
    return `${art[S.winner].replace('<svg', '<svg class="hero" style="margin-bottom:0"')}<h1 style="text-align:center">${S.winner === 'mafia' ? 'The mafia win' : 'The civilians win'}</h1>
      <p style="text-align:center">${S.winner === 'mafia' ? `${m} mafia against ${c} ${c === 1 ? 'civilian' : 'civilians'}. The civilians can’t outvote them.` : 'Every mafia has been voted out.'}</p>${verdict()}
      ${row('Mafia', list.filter(p => p.role === 'mafia'))}${row('Civilians', list.filter(p => p.role !== 'mafia'))}${tally()}
      <div class="push">${S.me.host ? btn('deal', 'Play again') + btn('lobby', 'Same game, change players or settings', '') : '<p>The host can deal again.</p>'}${btn('leave', 'New game (back to home page)', '')}</div>`;
  }

  function screen() {
    if (!token) return home();
    if (!S) return '<p>Loading…</p>';
    if (S.phase === 'lobby') return lobby();
    if (S.phase === 'over') return bar(S.code, S.me.name) + over();
    const left = S.players.filter(p => p.playing && p.alive).length;
    const topBar = bar(S.code, `${left} still in`);
    let out;
    if (!S.me.playing) out = `<h1>Game in progress</h1><p>You’ll be dealt in next time.</p>${S.phase === 'talk' ? clock : ''}${roster()}`;
    else if (S.phase === 'cards') out = cards();
    else out = { talk, plead, vote, decide, result }[S.phase]();
    const end = S.me.host && S.phase !== 'cards' ? btn('end', asked === 'end' ? 'Tap again to end the game' : 'End game', 'link') : '';
    if (S.me.playing && !S.me.alive) out = `<p class="watch">You’re out. You can only watch now.</p>${out}`;
    return topBar + out + (S.phase === 'cards' ? '' : myCard()) + end;
  }

  function draw() {
    if ($('.held')) return; // don't snatch the card away while it is being read
    const html = screen();
    document.body.dataset.t = token && S ? S.phase : 'home';
    if (html === shown) return tick();
    const key = S ? S.stage : 'home', same = app.dataset.k === key;
    const f = document.activeElement, focus = f && f.dataset?.act ? `[data-act="${f.dataset.act}"]${f.dataset.id ? `[data-id="${f.dataset.id}"]` : ''}` : '';
    shown = html; app.innerHTML = html; app.dataset.k = key;
    if (!same) { scrollTo(0, 0); asked = ''; } else if (focus) $(focus)?.focus({ preventScroll: true });
    tick();
  }

  function tick() {
    if (!S) return;
    const ms = Math.max(0, Math.min(S.phase === 'plead' ? S.total : Infinity, endsAt - Date.now())), s = Math.ceil(ms / 1000), c = $('#clock'), t = $('#secs');
    if (c) { c.lastChild.textContent = `${Math.floor(s / 60)}:${String(s % 60).padStart(2, '0')}`; c.style.setProperty('--p', Math.min(1, ms / S.total)); c.classList.toggle('low', s <= 10); }
    if (t) t.textContent = s;
    if (['talk', 'plead'].includes(S.phase) && rang !== S.stage) {
      if (!ms) ring(S.stage); else if (s <= 5 && ticked !== s) { ticked = s; play('tick'); } else if (s > 5) ticked = 0;
    }
  }

  const at = () => S.stage;
  const name = () => $('#name').value.trim();
  const acts = {
    mute: () => { muted = !muted; store.set('mafia-mute', muted ? '1' : null); draw(); play('tick'); },
    create: () => call({ do: 'create', name: name() }),
    home: () => { store.set('mafia-name', name()); code = ''; history.replaceState(null, '', '/'); draw(); },
    copy: async () => {
      try { await navigator.clipboard.writeText(url); }
      catch { // plain http pages have no clipboard API
        const t = document.createElement('textarea'); t.value = url; document.body.append(t); t.select();
        const ok = document.execCommand('copy'); t.remove(); if (!ok) return say(url);
      }
      say('Invite link copied');
    },
    less: k => call({ do: 'settings', [k]: S[k] - 1 }),
    more: k => call({ do: 'settings', [k]: S[k] + 1 }),
    officer: () => call({ do: 'settings', officer: !S.officer }),
    stop: () => call({ do: 'stop', at: at() }),
    longer: () => call({ do: 'more' }),
    deal: () => { peeked = false; call({ do: 'deal', at: at() }); },
    ready: () => call({ do: 'ready', at: at() }),
    pick: id => call({ do: 'pick', id, at: at() }),
    next: () => call({ do: 'next', at: at() }),
    remove: id => call({ do: 'remove', id }),
    leave: () => call({ do: 'leave' }),
    lobby: () => call({ do: 'lobby' }),
    end: () => { if (asked === 'end') { asked = ''; call({ do: 'lobby' }); } else { asked = 'end'; draw(); setTimeout(() => { asked = ''; draw(); }, 3000); } }
  };
  app.addEventListener('click', e => { const b = e.target.closest('[data-act]'); if (b && !b.disabled) acts[b.dataset.act](isNaN(b.dataset.id) ? b.dataset.id : +b.dataset.id); });
  app.addEventListener('submit', e => { e.preventDefault(); code = $('#code').value.trim().toUpperCase(); code.length === 4 ? call({ do: 'join', name: name() }) : say('Type the 4-letter game code.'); });

  const hold = on => {
    const c = $('#card'); if (!c) return;
    c.classList.toggle('held', on);
    if (on) return;
    if (S?.phase === 'cards') peeked = true;
    draw();
  };
  app.addEventListener('pointerdown', e => { if (e.target.closest('#card')) hold(true); });
  for (const t of ['pointerup', 'pointercancel', 'blur']) addEventListener(t, () => $('.held') && hold(false));
  app.addEventListener('keydown', e => { if (e.target.id === 'card' && [' ', 'Enter'].includes(e.key)) { e.preventDefault(); hold(true); } });
  addEventListener('keyup', () => $('.held') && hold(false));
  app.addEventListener('contextmenu', e => { if (e.target.closest('#card')) e.preventDefault(); });
  document.addEventListener('visibilitychange', () => { if (document.hidden) { if ($('.held')) hold(false); } else if (token) call({}); });

  setInterval(tick, 250);
  for (const t of ['click', 'pointerup', 'keyup']) addEventListener(t, unlock, true);
  draw();
  (async function poll() { if (token && !document.hidden) await call({}); setTimeout(poll, 1000); })();
}

const PAGE = `<!DOCTYPE html><html lang="en"><head><meta charset="utf-8"><meta name="viewport" content="width=device-width,initial-scale=1,viewport-fit=cover"><meta name="theme-color" content="#6b1730"><title>Mafia</title>
<link rel="stylesheet" href="https://fonts.googleapis.com/css2?family=Figtree:wght@400;500;600;700&family=Limelight&family=Marcellus&display=swap" media="print" onload="this.media='all'">
<style>${CSS}</style></head><body><main id="app"></main><div id="reveal" role="status"></div><div id="msg" role="status"></div><script>(${client})()</script></body></html>`;

/* ---------- QR codes: qrcode-generator by Kazuhiko Arase, MIT licence ---------- */
const qrcode = (function () {
const module = { exports: {} }, exports = module.exports, define = undefined;
//---------------------------------------------------------------------
//
// QR Code Generator for JavaScript
//
// Copyright (c) 2009 Kazuhiko Arase
//
// URL: http://www.d-project.com/
//
// Licensed under the MIT license:
//  http://www.opensource.org/licenses/mit-license.php
//
// The word 'QR Code' is registered trademark of
// DENSO WAVE INCORPORATED
//  http://www.denso-wave.com/qrcode/faqpatent-e.html
//
//---------------------------------------------------------------------

var qrcode = function() {

  //---------------------------------------------------------------------
  // qrcode
  //---------------------------------------------------------------------

  /**
   * qrcode
   * @param typeNumber 1 to 40
   * @param errorCorrectionLevel 'L','M','Q','H'
   */
  var qrcode = function(typeNumber, errorCorrectionLevel) {

    var PAD0 = 0xEC;
    var PAD1 = 0x11;

    var _typeNumber = typeNumber;
    var _errorCorrectionLevel = QRErrorCorrectionLevel[errorCorrectionLevel];
    var _modules = null;
    var _moduleCount = 0;
    var _dataCache = null;
    var _dataList = [];

    var _this = {};

    var makeImpl = function(test, maskPattern) {

      _moduleCount = _typeNumber * 4 + 17;
      _modules = function(moduleCount) {
        var modules = new Array(moduleCount);
        for (var row = 0; row < moduleCount; row += 1) {
          modules[row] = new Array(moduleCount);
          for (var col = 0; col < moduleCount; col += 1) {
            modules[row][col] = null;
          }
        }
        return modules;
      }(_moduleCount);

      setupPositionProbePattern(0, 0);
      setupPositionProbePattern(_moduleCount - 7, 0);
      setupPositionProbePattern(0, _moduleCount - 7);
      setupPositionAdjustPattern();
      setupTimingPattern();
      setupTypeInfo(test, maskPattern);

      if (_typeNumber >= 7) {
        setupTypeNumber(test);
      }

      if (_dataCache == null) {
        _dataCache = createData(_typeNumber, _errorCorrectionLevel, _dataList);
      }

      mapData(_dataCache, maskPattern);
    };

    var setupPositionProbePattern = function(row, col) {

      for (var r = -1; r <= 7; r += 1) {

        if (row + r <= -1 || _moduleCount <= row + r) continue;

        for (var c = -1; c <= 7; c += 1) {

          if (col + c <= -1 || _moduleCount <= col + c) continue;

          if ( (0 <= r && r <= 6 && (c == 0 || c == 6) )
              || (0 <= c && c <= 6 && (r == 0 || r == 6) )
              || (2 <= r && r <= 4 && 2 <= c && c <= 4) ) {
            _modules[row + r][col + c] = true;
          } else {
            _modules[row + r][col + c] = false;
          }
        }
      }
    };

    var getBestMaskPattern = function() {

      var minLostPoint = 0;
      var pattern = 0;

      for (var i = 0; i < 8; i += 1) {

        makeImpl(true, i);

        var lostPoint = QRUtil.getLostPoint(_this);

        if (i == 0 || minLostPoint > lostPoint) {
          minLostPoint = lostPoint;
          pattern = i;
        }
      }

      return pattern;
    };

    var setupTimingPattern = function() {

      for (var r = 8; r < _moduleCount - 8; r += 1) {
        if (_modules[r][6] != null) {
          continue;
        }
        _modules[r][6] = (r % 2 == 0);
      }

      for (var c = 8; c < _moduleCount - 8; c += 1) {
        if (_modules[6][c] != null) {
          continue;
        }
        _modules[6][c] = (c % 2 == 0);
      }
    };

    var setupPositionAdjustPattern = function() {

      var pos = QRUtil.getPatternPosition(_typeNumber);

      for (var i = 0; i < pos.length; i += 1) {

        for (var j = 0; j < pos.length; j += 1) {

          var row = pos[i];
          var col = pos[j];

          if (_modules[row][col] != null) {
            continue;
          }

          for (var r = -2; r <= 2; r += 1) {

            for (var c = -2; c <= 2; c += 1) {

              if (r == -2 || r == 2 || c == -2 || c == 2
                  || (r == 0 && c == 0) ) {
                _modules[row + r][col + c] = true;
              } else {
                _modules[row + r][col + c] = false;
              }
            }
          }
        }
      }
    };

    var setupTypeNumber = function(test) {

      var bits = QRUtil.getBCHTypeNumber(_typeNumber);

      for (var i = 0; i < 18; i += 1) {
        var mod = (!test && ( (bits >> i) & 1) == 1);
        _modules[Math.floor(i / 3)][i % 3 + _moduleCount - 8 - 3] = mod;
      }

      for (var i = 0; i < 18; i += 1) {
        var mod = (!test && ( (bits >> i) & 1) == 1);
        _modules[i % 3 + _moduleCount - 8 - 3][Math.floor(i / 3)] = mod;
      }
    };

    var setupTypeInfo = function(test, maskPattern) {

      var data = (_errorCorrectionLevel << 3) | maskPattern;
      var bits = QRUtil.getBCHTypeInfo(data);

      // vertical
      for (var i = 0; i < 15; i += 1) {

        var mod = (!test && ( (bits >> i) & 1) == 1);

        if (i < 6) {
          _modules[i][8] = mod;
        } else if (i < 8) {
          _modules[i + 1][8] = mod;
        } else {
          _modules[_moduleCount - 15 + i][8] = mod;
        }
      }

      // horizontal
      for (var i = 0; i < 15; i += 1) {

        var mod = (!test && ( (bits >> i) & 1) == 1);

        if (i < 8) {
          _modules[8][_moduleCount - i - 1] = mod;
        } else if (i < 9) {
          _modules[8][15 - i - 1 + 1] = mod;
        } else {
          _modules[8][15 - i - 1] = mod;
        }
      }

      // fixed module
      _modules[_moduleCount - 8][8] = (!test);
    };

    var mapData = function(data, maskPattern) {

      var inc = -1;
      var row = _moduleCount - 1;
      var bitIndex = 7;
      var byteIndex = 0;
      var maskFunc = QRUtil.getMaskFunction(maskPattern);

      for (var col = _moduleCount - 1; col > 0; col -= 2) {

        if (col == 6) col -= 1;

        while (true) {

          for (var c = 0; c < 2; c += 1) {

            if (_modules[row][col - c] == null) {

              var dark = false;

              if (byteIndex < data.length) {
                dark = ( ( (data[byteIndex] >>> bitIndex) & 1) == 1);
              }

              var mask = maskFunc(row, col - c);

              if (mask) {
                dark = !dark;
              }

              _modules[row][col - c] = dark;
              bitIndex -= 1;

              if (bitIndex == -1) {
                byteIndex += 1;
                bitIndex = 7;
              }
            }
          }

          row += inc;

          if (row < 0 || _moduleCount <= row) {
            row -= inc;
            inc = -inc;
            break;
          }
        }
      }
    };

    var createBytes = function(buffer, rsBlocks) {

      var offset = 0;

      var maxDcCount = 0;
      var maxEcCount = 0;

      var dcdata = new Array(rsBlocks.length);
      var ecdata = new Array(rsBlocks.length);

      for (var r = 0; r < rsBlocks.length; r += 1) {

        var dcCount = rsBlocks[r].dataCount;
        var ecCount = rsBlocks[r].totalCount - dcCount;

        maxDcCount = Math.max(maxDcCount, dcCount);
        maxEcCount = Math.max(maxEcCount, ecCount);

        dcdata[r] = new Array(dcCount);

        for (var i = 0; i < dcdata[r].length; i += 1) {
          dcdata[r][i] = 0xff & buffer.getBuffer()[i + offset];
        }
        offset += dcCount;

        var rsPoly = QRUtil.getErrorCorrectPolynomial(ecCount);
        var rawPoly = qrPolynomial(dcdata[r], rsPoly.getLength() - 1);

        var modPoly = rawPoly.mod(rsPoly);
        ecdata[r] = new Array(rsPoly.getLength() - 1);
        for (var i = 0; i < ecdata[r].length; i += 1) {
          var modIndex = i + modPoly.getLength() - ecdata[r].length;
          ecdata[r][i] = (modIndex >= 0)? modPoly.getAt(modIndex) : 0;
        }
      }

      var totalCodeCount = 0;
      for (var i = 0; i < rsBlocks.length; i += 1) {
        totalCodeCount += rsBlocks[i].totalCount;
      }

      var data = new Array(totalCodeCount);
      var index = 0;

      for (var i = 0; i < maxDcCount; i += 1) {
        for (var r = 0; r < rsBlocks.length; r += 1) {
          if (i < dcdata[r].length) {
            data[index] = dcdata[r][i];
            index += 1;
          }
        }
      }

      for (var i = 0; i < maxEcCount; i += 1) {
        for (var r = 0; r < rsBlocks.length; r += 1) {
          if (i < ecdata[r].length) {
            data[index] = ecdata[r][i];
            index += 1;
          }
        }
      }

      return data;
    };

    var createData = function(typeNumber, errorCorrectionLevel, dataList) {

      var rsBlocks = QRRSBlock.getRSBlocks(typeNumber, errorCorrectionLevel);

      var buffer = qrBitBuffer();

      for (var i = 0; i < dataList.length; i += 1) {
        var data = dataList[i];
        buffer.put(data.getMode(), 4);
        buffer.put(data.getLength(), QRUtil.getLengthInBits(data.getMode(), typeNumber) );
        data.write(buffer);
      }

      // calc num max data.
      var totalDataCount = 0;
      for (var i = 0; i < rsBlocks.length; i += 1) {
        totalDataCount += rsBlocks[i].dataCount;
      }

      if (buffer.getLengthInBits() > totalDataCount * 8) {
        throw 'code length overflow. ('
          + buffer.getLengthInBits()
          + '>'
          + totalDataCount * 8
          + ')';
      }

      // end code
      if (buffer.getLengthInBits() + 4 <= totalDataCount * 8) {
        buffer.put(0, 4);
      }

      // padding
      while (buffer.getLengthInBits() % 8 != 0) {
        buffer.putBit(false);
      }

      // padding
      while (true) {

        if (buffer.getLengthInBits() >= totalDataCount * 8) {
          break;
        }
        buffer.put(PAD0, 8);

        if (buffer.getLengthInBits() >= totalDataCount * 8) {
          break;
        }
        buffer.put(PAD1, 8);
      }

      return createBytes(buffer, rsBlocks);
    };

    _this.addData = function(data, mode) {

      mode = mode || 'Byte';

      var newData = null;

      switch(mode) {
      case 'Numeric' :
        newData = qrNumber(data);
        break;
      case 'Alphanumeric' :
        newData = qrAlphaNum(data);
        break;
      case 'Byte' :
        newData = qr8BitByte(data);
        break;
      case 'Kanji' :
        newData = qrKanji(data);
        break;
      default :
        throw 'mode:' + mode;
      }

      _dataList.push(newData);
      _dataCache = null;
    };

    _this.isDark = function(row, col) {
      if (row < 0 || _moduleCount <= row || col < 0 || _moduleCount <= col) {
        throw row + ',' + col;
      }
      return _modules[row][col];
    };

    _this.getModuleCount = function() {
      return _moduleCount;
    };

    _this.make = function() {
      if (_typeNumber < 1) {
        var typeNumber = 1;

        for (; typeNumber < 40; typeNumber++) {
          var rsBlocks = QRRSBlock.getRSBlocks(typeNumber, _errorCorrectionLevel);
          var buffer = qrBitBuffer();

          for (var i = 0; i < _dataList.length; i++) {
            var data = _dataList[i];
            buffer.put(data.getMode(), 4);
            buffer.put(data.getLength(), QRUtil.getLengthInBits(data.getMode(), typeNumber) );
            data.write(buffer);
          }

          var totalDataCount = 0;
          for (var i = 0; i < rsBlocks.length; i++) {
            totalDataCount += rsBlocks[i].dataCount;
          }

          if (buffer.getLengthInBits() <= totalDataCount * 8) {
            break;
          }
        }

        _typeNumber = typeNumber;
      }

      makeImpl(false, getBestMaskPattern() );
    };

    _this.createTableTag = function(cellSize, margin) {

      cellSize = cellSize || 2;
      margin = (typeof margin == 'undefined')? cellSize * 4 : margin;

      var qrHtml = '';

      qrHtml += '<table style="';
      qrHtml += ' border-width: 0px; border-style: none;';
      qrHtml += ' border-collapse: collapse;';
      qrHtml += ' padding: 0px; margin: ' + margin + 'px;';
      qrHtml += '">';
      qrHtml += '<tbody>';

      for (var r = 0; r < _this.getModuleCount(); r += 1) {

        qrHtml += '<tr>';

        for (var c = 0; c < _this.getModuleCount(); c += 1) {
          qrHtml += '<td style="';
          qrHtml += ' border-width: 0px; border-style: none;';
          qrHtml += ' border-collapse: collapse;';
          qrHtml += ' padding: 0px; margin: 0px;';
          qrHtml += ' width: ' + cellSize + 'px;';
          qrHtml += ' height: ' + cellSize + 'px;';
          qrHtml += ' background-color: ';
          qrHtml += _this.isDark(r, c)? '#000000' : '#ffffff';
          qrHtml += ';';
          qrHtml += '"/>';
        }

        qrHtml += '</tr>';
      }

      qrHtml += '</tbody>';
      qrHtml += '</table>';

      return qrHtml;
    };

    _this.createSvgTag = function(cellSize, margin, alt, title) {

      var opts = {};
      if (typeof arguments[0] == 'object') {
        // Called by options.
        opts = arguments[0];
        // overwrite cellSize and margin.
        cellSize = opts.cellSize;
        margin = opts.margin;
        alt = opts.alt;
        title = opts.title;
      }

      cellSize = cellSize || 2;
      margin = (typeof margin == 'undefined')? cellSize * 4 : margin;

      // Compose alt property surrogate
      alt = (typeof alt === 'string') ? {text: alt} : alt || {};
      alt.text = alt.text || null;
      alt.id = (alt.text) ? alt.id || 'qrcode-description' : null;

      // Compose title property surrogate
      title = (typeof title === 'string') ? {text: title} : title || {};
      title.text = title.text || null;
      title.id = (title.text) ? title.id || 'qrcode-title' : null;

      var size = _this.getModuleCount() * cellSize + margin * 2;
      var c, mc, r, mr, qrSvg='', rect;

      rect = 'l' + cellSize + ',0 0,' + cellSize +
        ' -' + cellSize + ',0 0,-' + cellSize + 'z ';

      qrSvg += '<svg version="1.1" xmlns="http://www.w3.org/2000/svg"';
      qrSvg += !opts.scalable ? ' width="' + size + 'px" height="' + size + 'px"' : '';
      qrSvg += ' viewBox="0 0 ' + size + ' ' + size + '" ';
      qrSvg += ' preserveAspectRatio="xMinYMin meet"';
      qrSvg += (title.text || alt.text) ? ' role="img" aria-labelledby="' +
          escapeXml([title.id, alt.id].join(' ').trim() ) + '"' : '';
      qrSvg += '>';
      qrSvg += (title.text) ? '<title id="' + escapeXml(title.id) + '">' +
          escapeXml(title.text) + '</title>' : '';
      qrSvg += (alt.text) ? '<description id="' + escapeXml(alt.id) + '">' +
          escapeXml(alt.text) + '</description>' : '';
      qrSvg += '<rect width="100%" height="100%" fill="white" cx="0" cy="0"/>';
      qrSvg += '<path d="';

      for (r = 0; r < _this.getModuleCount(); r += 1) {
        mr = r * cellSize + margin;
        for (c = 0; c < _this.getModuleCount(); c += 1) {
          if (_this.isDark(r, c) ) {
            mc = c*cellSize+margin;
            qrSvg += 'M' + mc + ',' + mr + rect;
          }
        }
      }

      qrSvg += '" stroke="transparent" fill="black"/>';
      qrSvg += '</svg>';

      return qrSvg;
    };

    _this.createDataURL = function(cellSize, margin) {

      cellSize = cellSize || 2;
      margin = (typeof margin == 'undefined')? cellSize * 4 : margin;

      var size = _this.getModuleCount() * cellSize + margin * 2;
      var min = margin;
      var max = size - margin;

      return createDataURL(size, size, function(x, y) {
        if (min <= x && x < max && min <= y && y < max) {
          var c = Math.floor( (x - min) / cellSize);
          var r = Math.floor( (y - min) / cellSize);
          return _this.isDark(r, c)? 0 : 1;
        } else {
          return 1;
        }
      } );
    };

    _this.createImgTag = function(cellSize, margin, alt) {

      cellSize = cellSize || 2;
      margin = (typeof margin == 'undefined')? cellSize * 4 : margin;

      var size = _this.getModuleCount() * cellSize + margin * 2;

      var img = '';
      img += '<img';
      img += '\u0020src="';
      img += _this.createDataURL(cellSize, margin);
      img += '"';
      img += '\u0020width="';
      img += size;
      img += '"';
      img += '\u0020height="';
      img += size;
      img += '"';
      if (alt) {
        img += '\u0020alt="';
        img += escapeXml(alt);
        img += '"';
      }
      img += '/>';

      return img;
    };

    var escapeXml = function(s) {
      var escaped = '';
      for (var i = 0; i < s.length; i += 1) {
        var c = s.charAt(i);
        switch(c) {
        case '<': escaped += '&lt;'; break;
        case '>': escaped += '&gt;'; break;
        case '&': escaped += '&amp;'; break;
        case '"': escaped += '&quot;'; break;
        default : escaped += c; break;
        }
      }
      return escaped;
    };

    var _createHalfASCII = function(margin) {
      var cellSize = 1;
      margin = (typeof margin == 'undefined')? cellSize * 2 : margin;

      var size = _this.getModuleCount() * cellSize + margin * 2;
      var min = margin;
      var max = size - margin;

      var y, x, r1, r2, p;

      var blocks = {
        '██': '█',
        '█ ': '▀',
        ' █': '▄',
        '  ': ' '
      };

      var blocksLastLineNoMargin = {
        '██': '▀',
        '█ ': '▀',
        ' █': ' ',
        '  ': ' '
      };

      var ascii = '';
      for (y = 0; y < size; y += 2) {
        r1 = Math.floor((y - min) / cellSize);
        r2 = Math.floor((y + 1 - min) / cellSize);
        for (x = 0; x < size; x += 1) {
          p = '█';

          if (min <= x && x < max && min <= y && y < max && _this.isDark(r1, Math.floor((x - min) / cellSize))) {
            p = ' ';
          }

          if (min <= x && x < max && min <= y+1 && y+1 < max && _this.isDark(r2, Math.floor((x - min) / cellSize))) {
            p += ' ';
          }
          else {
            p += '█';
          }

          // Output 2 characters per pixel, to create full square. 1 character per pixels gives only half width of square.
          ascii += (margin < 1 && y+1 >= max) ? blocksLastLineNoMargin[p] : blocks[p];
        }

        ascii += '\n';
      }

      if (size % 2 && margin > 0) {
        return ascii.substring(0, ascii.length - size - 1) + Array(size+1).join('▀');
      }

      return ascii.substring(0, ascii.length-1);
    };

    _this.createASCII = function(cellSize, margin) {
      cellSize = cellSize || 1;

      if (cellSize < 2) {
        return _createHalfASCII(margin);
      }

      cellSize -= 1;
      margin = (typeof margin == 'undefined')? cellSize * 2 : margin;

      var size = _this.getModuleCount() * cellSize + margin * 2;
      var min = margin;
      var max = size - margin;

      var y, x, r, p;

      var white = Array(cellSize+1).join('██');
      var black = Array(cellSize+1).join('  ');

      var ascii = '';
      var line = '';
      for (y = 0; y < size; y += 1) {
        r = Math.floor( (y - min) / cellSize);
        line = '';
        for (x = 0; x < size; x += 1) {
          p = 1;

          if (min <= x && x < max && min <= y && y < max && _this.isDark(r, Math.floor((x - min) / cellSize))) {
            p = 0;
          }

          // Output 2 characters per pixel, to create full square. 1 character per pixels gives only half width of square.
          line += p ? white : black;
        }

        for (r = 0; r < cellSize; r += 1) {
          ascii += line + '\n';
        }
      }

      return ascii.substring(0, ascii.length-1);
    };

    _this.renderTo2dContext = function(context, cellSize) {
      cellSize = cellSize || 2;
      var length = _this.getModuleCount();
      for (var row = 0; row < length; row++) {
        for (var col = 0; col < length; col++) {
          context.fillStyle = _this.isDark(row, col) ? 'black' : 'white';
          context.fillRect(row * cellSize, col * cellSize, cellSize, cellSize);
        }
      }
    }

    return _this;
  };

  //---------------------------------------------------------------------
  // qrcode.stringToBytes
  //---------------------------------------------------------------------

  qrcode.stringToBytesFuncs = {
    'default' : function(s) {
      var bytes = [];
      for (var i = 0; i < s.length; i += 1) {
        var c = s.charCodeAt(i);
        bytes.push(c & 0xff);
      }
      return bytes;
    }
  };

  qrcode.stringToBytes = qrcode.stringToBytesFuncs['default'];

  //---------------------------------------------------------------------
  // qrcode.createStringToBytes
  //---------------------------------------------------------------------

  /**
   * @param unicodeData base64 string of byte array.
   * [16bit Unicode],[16bit Bytes], ...
   * @param numChars
   */
  qrcode.createStringToBytes = function(unicodeData, numChars) {

    // create conversion map.

    var unicodeMap = function() {

      var bin = base64DecodeInputStream(unicodeData);
      var read = function() {
        var b = bin.read();
        if (b == -1) throw 'eof';
        return b;
      };

      var count = 0;
      var unicodeMap = {};
      while (true) {
        var b0 = bin.read();
        if (b0 == -1) break;
        var b1 = read();
        var b2 = read();
        var b3 = read();
        var k = String.fromCharCode( (b0 << 8) | b1);
        var v = (b2 << 8) | b3;
        unicodeMap[k] = v;
        count += 1;
      }
      if (count != numChars) {
        throw count + ' != ' + numChars;
      }

      return unicodeMap;
    }();

    var unknownChar = '?'.charCodeAt(0);

    return function(s) {
      var bytes = [];
      for (var i = 0; i < s.length; i += 1) {
        var c = s.charCodeAt(i);
        if (c < 128) {
          bytes.push(c);
        } else {
          var b = unicodeMap[s.charAt(i)];
          if (typeof b == 'number') {
            if ( (b & 0xff) == b) {
              // 1byte
              bytes.push(b);
            } else {
              // 2bytes
              bytes.push(b >>> 8);
              bytes.push(b & 0xff);
            }
          } else {
            bytes.push(unknownChar);
          }
        }
      }
      return bytes;
    };
  };

  //---------------------------------------------------------------------
  // QRMode
  //---------------------------------------------------------------------

  var QRMode = {
    MODE_NUMBER :    1 << 0,
    MODE_ALPHA_NUM : 1 << 1,
    MODE_8BIT_BYTE : 1 << 2,
    MODE_KANJI :     1 << 3
  };

  //---------------------------------------------------------------------
  // QRErrorCorrectionLevel
  //---------------------------------------------------------------------

  var QRErrorCorrectionLevel = {
    L : 1,
    M : 0,
    Q : 3,
    H : 2
  };

  //---------------------------------------------------------------------
  // QRMaskPattern
  //---------------------------------------------------------------------

  var QRMaskPattern = {
    PATTERN000 : 0,
    PATTERN001 : 1,
    PATTERN010 : 2,
    PATTERN011 : 3,
    PATTERN100 : 4,
    PATTERN101 : 5,
    PATTERN110 : 6,
    PATTERN111 : 7
  };

  //---------------------------------------------------------------------
  // QRUtil
  //---------------------------------------------------------------------

  var QRUtil = function() {

    var PATTERN_POSITION_TABLE = [
      [],
      [6, 18],
      [6, 22],
      [6, 26],
      [6, 30],
      [6, 34],
      [6, 22, 38],
      [6, 24, 42],
      [6, 26, 46],
      [6, 28, 50],
      [6, 30, 54],
      [6, 32, 58],
      [6, 34, 62],
      [6, 26, 46, 66],
      [6, 26, 48, 70],
      [6, 26, 50, 74],
      [6, 30, 54, 78],
      [6, 30, 56, 82],
      [6, 30, 58, 86],
      [6, 34, 62, 90],
      [6, 28, 50, 72, 94],
      [6, 26, 50, 74, 98],
      [6, 30, 54, 78, 102],
      [6, 28, 54, 80, 106],
      [6, 32, 58, 84, 110],
      [6, 30, 58, 86, 114],
      [6, 34, 62, 90, 118],
      [6, 26, 50, 74, 98, 122],
      [6, 30, 54, 78, 102, 126],
      [6, 26, 52, 78, 104, 130],
      [6, 30, 56, 82, 108, 134],
      [6, 34, 60, 86, 112, 138],
      [6, 30, 58, 86, 114, 142],
      [6, 34, 62, 90, 118, 146],
      [6, 30, 54, 78, 102, 126, 150],
      [6, 24, 50, 76, 102, 128, 154],
      [6, 28, 54, 80, 106, 132, 158],
      [6, 32, 58, 84, 110, 136, 162],
      [6, 26, 54, 82, 110, 138, 166],
      [6, 30, 58, 86, 114, 142, 170]
    ];
    var G15 = (1 << 10) | (1 << 8) | (1 << 5) | (1 << 4) | (1 << 2) | (1 << 1) | (1 << 0);
    var G18 = (1 << 12) | (1 << 11) | (1 << 10) | (1 << 9) | (1 << 8) | (1 << 5) | (1 << 2) | (1 << 0);
    var G15_MASK = (1 << 14) | (1 << 12) | (1 << 10) | (1 << 4) | (1 << 1);

    var _this = {};

    var getBCHDigit = function(data) {
      var digit = 0;
      while (data != 0) {
        digit += 1;
        data >>>= 1;
      }
      return digit;
    };

    _this.getBCHTypeInfo = function(data) {
      var d = data << 10;
      while (getBCHDigit(d) - getBCHDigit(G15) >= 0) {
        d ^= (G15 << (getBCHDigit(d) - getBCHDigit(G15) ) );
      }
      return ( (data << 10) | d) ^ G15_MASK;
    };

    _this.getBCHTypeNumber = function(data) {
      var d = data << 12;
      while (getBCHDigit(d) - getBCHDigit(G18) >= 0) {
        d ^= (G18 << (getBCHDigit(d) - getBCHDigit(G18) ) );
      }
      return (data << 12) | d;
    };

    _this.getPatternPosition = function(typeNumber) {
      return PATTERN_POSITION_TABLE[typeNumber - 1];
    };

    _this.getMaskFunction = function(maskPattern) {

      switch (maskPattern) {

      case QRMaskPattern.PATTERN000 :
        return function(i, j) { return (i + j) % 2 == 0; };
      case QRMaskPattern.PATTERN001 :
        return function(i, j) { return i % 2 == 0; };
      case QRMaskPattern.PATTERN010 :
        return function(i, j) { return j % 3 == 0; };
      case QRMaskPattern.PATTERN011 :
        return function(i, j) { return (i + j) % 3 == 0; };
      case QRMaskPattern.PATTERN100 :
        return function(i, j) { return (Math.floor(i / 2) + Math.floor(j / 3) ) % 2 == 0; };
      case QRMaskPattern.PATTERN101 :
        return function(i, j) { return (i * j) % 2 + (i * j) % 3 == 0; };
      case QRMaskPattern.PATTERN110 :
        return function(i, j) { return ( (i * j) % 2 + (i * j) % 3) % 2 == 0; };
      case QRMaskPattern.PATTERN111 :
        return function(i, j) { return ( (i * j) % 3 + (i + j) % 2) % 2 == 0; };

      default :
        throw 'bad maskPattern:' + maskPattern;
      }
    };

    _this.getErrorCorrectPolynomial = function(errorCorrectLength) {
      var a = qrPolynomial([1], 0);
      for (var i = 0; i < errorCorrectLength; i += 1) {
        a = a.multiply(qrPolynomial([1, QRMath.gexp(i)], 0) );
      }
      return a;
    };

    _this.getLengthInBits = function(mode, type) {

      if (1 <= type && type < 10) {

        // 1 - 9

        switch(mode) {
        case QRMode.MODE_NUMBER    : return 10;
        case QRMode.MODE_ALPHA_NUM : return 9;
        case QRMode.MODE_8BIT_BYTE : return 8;
        case QRMode.MODE_KANJI     : return 8;
        default :
          throw 'mode:' + mode;
        }

      } else if (type < 27) {

        // 10 - 26

        switch(mode) {
        case QRMode.MODE_NUMBER    : return 12;
        case QRMode.MODE_ALPHA_NUM : return 11;
        case QRMode.MODE_8BIT_BYTE : return 16;
        case QRMode.MODE_KANJI     : return 10;
        default :
          throw 'mode:' + mode;
        }

      } else if (type < 41) {

        // 27 - 40

        switch(mode) {
        case QRMode.MODE_NUMBER    : return 14;
        case QRMode.MODE_ALPHA_NUM : return 13;
        case QRMode.MODE_8BIT_BYTE : return 16;
        case QRMode.MODE_KANJI     : return 12;
        default :
          throw 'mode:' + mode;
        }

      } else {
        throw 'type:' + type;
      }
    };

    _this.getLostPoint = function(qrcode) {

      var moduleCount = qrcode.getModuleCount();

      var lostPoint = 0;

      // LEVEL1

      for (var row = 0; row < moduleCount; row += 1) {
        for (var col = 0; col < moduleCount; col += 1) {

          var sameCount = 0;
          var dark = qrcode.isDark(row, col);

          for (var r = -1; r <= 1; r += 1) {

            if (row + r < 0 || moduleCount <= row + r) {
              continue;
            }

            for (var c = -1; c <= 1; c += 1) {

              if (col + c < 0 || moduleCount <= col + c) {
                continue;
              }

              if (r == 0 && c == 0) {
                continue;
              }

              if (dark == qrcode.isDark(row + r, col + c) ) {
                sameCount += 1;
              }
            }
          }

          if (sameCount > 5) {
            lostPoint += (3 + sameCount - 5);
          }
        }
      };

      // LEVEL2

      for (var row = 0; row < moduleCount - 1; row += 1) {
        for (var col = 0; col < moduleCount - 1; col += 1) {
          var count = 0;
          if (qrcode.isDark(row, col) ) count += 1;
          if (qrcode.isDark(row + 1, col) ) count += 1;
          if (qrcode.isDark(row, col + 1) ) count += 1;
          if (qrcode.isDark(row + 1, col + 1) ) count += 1;
          if (count == 0 || count == 4) {
            lostPoint += 3;
          }
        }
      }

      // LEVEL3

      for (var row = 0; row < moduleCount; row += 1) {
        for (var col = 0; col < moduleCount - 6; col += 1) {
          if (qrcode.isDark(row, col)
              && !qrcode.isDark(row, col + 1)
              &&  qrcode.isDark(row, col + 2)
              &&  qrcode.isDark(row, col + 3)
              &&  qrcode.isDark(row, col + 4)
              && !qrcode.isDark(row, col + 5)
              &&  qrcode.isDark(row, col + 6) ) {
            lostPoint += 40;
          }
        }
      }

      for (var col = 0; col < moduleCount; col += 1) {
        for (var row = 0; row < moduleCount - 6; row += 1) {
          if (qrcode.isDark(row, col)
              && !qrcode.isDark(row + 1, col)
              &&  qrcode.isDark(row + 2, col)
              &&  qrcode.isDark(row + 3, col)
              &&  qrcode.isDark(row + 4, col)
              && !qrcode.isDark(row + 5, col)
              &&  qrcode.isDark(row + 6, col) ) {
            lostPoint += 40;
          }
        }
      }

      // LEVEL4

      var darkCount = 0;

      for (var col = 0; col < moduleCount; col += 1) {
        for (var row = 0; row < moduleCount; row += 1) {
          if (qrcode.isDark(row, col) ) {
            darkCount += 1;
          }
        }
      }

      var ratio = Math.abs(100 * darkCount / moduleCount / moduleCount - 50) / 5;
      lostPoint += ratio * 10;

      return lostPoint;
    };

    return _this;
  }();

  //---------------------------------------------------------------------
  // QRMath
  //---------------------------------------------------------------------

  var QRMath = function() {

    var EXP_TABLE = new Array(256);
    var LOG_TABLE = new Array(256);

    // initialize tables
    for (var i = 0; i < 8; i += 1) {
      EXP_TABLE[i] = 1 << i;
    }
    for (var i = 8; i < 256; i += 1) {
      EXP_TABLE[i] = EXP_TABLE[i - 4]
        ^ EXP_TABLE[i - 5]
        ^ EXP_TABLE[i - 6]
        ^ EXP_TABLE[i - 8];
    }
    for (var i = 0; i < 255; i += 1) {
      LOG_TABLE[EXP_TABLE[i] ] = i;
    }

    var _this = {};

    _this.glog = function(n) {

      if (n < 1) {
        throw 'glog(' + n + ')';
      }

      return LOG_TABLE[n];
    };

    _this.gexp = function(n) {

      while (n < 0) {
        n += 255;
      }

      while (n >= 256) {
        n -= 255;
      }

      return EXP_TABLE[n];
    };

    return _this;
  }();

  //---------------------------------------------------------------------
  // qrPolynomial
  //---------------------------------------------------------------------

  function qrPolynomial(num, shift) {

    if (typeof num.length == 'undefined') {
      throw num.length + '/' + shift;
    }

    var _num = function() {
      var offset = 0;
      while (offset < num.length && num[offset] == 0) {
        offset += 1;
      }
      var _num = new Array(num.length - offset + shift);
      for (var i = 0; i < num.length - offset; i += 1) {
        _num[i] = num[i + offset];
      }
      return _num;
    }();

    var _this = {};

    _this.getAt = function(index) {
      return _num[index];
    };

    _this.getLength = function() {
      return _num.length;
    };

    _this.multiply = function(e) {

      var num = new Array(_this.getLength() + e.getLength() - 1);

      for (var i = 0; i < _this.getLength(); i += 1) {
        for (var j = 0; j < e.getLength(); j += 1) {
          num[i + j] ^= QRMath.gexp(QRMath.glog(_this.getAt(i) ) + QRMath.glog(e.getAt(j) ) );
        }
      }

      return qrPolynomial(num, 0);
    };

    _this.mod = function(e) {

      if (_this.getLength() - e.getLength() < 0) {
        return _this;
      }

      var ratio = QRMath.glog(_this.getAt(0) ) - QRMath.glog(e.getAt(0) );

      var num = new Array(_this.getLength() );
      for (var i = 0; i < _this.getLength(); i += 1) {
        num[i] = _this.getAt(i);
      }

      for (var i = 0; i < e.getLength(); i += 1) {
        num[i] ^= QRMath.gexp(QRMath.glog(e.getAt(i) ) + ratio);
      }

      // recursive call
      return qrPolynomial(num, 0).mod(e);
    };

    return _this;
  };

  //---------------------------------------------------------------------
  // QRRSBlock
  //---------------------------------------------------------------------

  var QRRSBlock = function() {

    var RS_BLOCK_TABLE = [

      // L
      // M
      // Q
      // H

      // 1
      [1, 26, 19],
      [1, 26, 16],
      [1, 26, 13],
      [1, 26, 9],

      // 2
      [1, 44, 34],
      [1, 44, 28],
      [1, 44, 22],
      [1, 44, 16],

      // 3
      [1, 70, 55],
      [1, 70, 44],
      [2, 35, 17],
      [2, 35, 13],

      // 4
      [1, 100, 80],
      [2, 50, 32],
      [2, 50, 24],
      [4, 25, 9],

      // 5
      [1, 134, 108],
      [2, 67, 43],
      [2, 33, 15, 2, 34, 16],
      [2, 33, 11, 2, 34, 12],

      // 6
      [2, 86, 68],
      [4, 43, 27],
      [4, 43, 19],
      [4, 43, 15],

      // 7
      [2, 98, 78],
      [4, 49, 31],
      [2, 32, 14, 4, 33, 15],
      [4, 39, 13, 1, 40, 14],

      // 8
      [2, 121, 97],
      [2, 60, 38, 2, 61, 39],
      [4, 40, 18, 2, 41, 19],
      [4, 40, 14, 2, 41, 15],

      // 9
      [2, 146, 116],
      [3, 58, 36, 2, 59, 37],
      [4, 36, 16, 4, 37, 17],
      [4, 36, 12, 4, 37, 13],

      // 10
      [2, 86, 68, 2, 87, 69],
      [4, 69, 43, 1, 70, 44],
      [6, 43, 19, 2, 44, 20],
      [6, 43, 15, 2, 44, 16],

      // 11
      [4, 101, 81],
      [1, 80, 50, 4, 81, 51],
      [4, 50, 22, 4, 51, 23],
      [3, 36, 12, 8, 37, 13],

      // 12
      [2, 116, 92, 2, 117, 93],
      [6, 58, 36, 2, 59, 37],
      [4, 46, 20, 6, 47, 21],
      [7, 42, 14, 4, 43, 15],

      // 13
      [4, 133, 107],
      [8, 59, 37, 1, 60, 38],
      [8, 44, 20, 4, 45, 21],
      [12, 33, 11, 4, 34, 12],

      // 14
      [3, 145, 115, 1, 146, 116],
      [4, 64, 40, 5, 65, 41],
      [11, 36, 16, 5, 37, 17],
      [11, 36, 12, 5, 37, 13],

      // 15
      [5, 109, 87, 1, 110, 88],
      [5, 65, 41, 5, 66, 42],
      [5, 54, 24, 7, 55, 25],
      [11, 36, 12, 7, 37, 13],

      // 16
      [5, 122, 98, 1, 123, 99],
      [7, 73, 45, 3, 74, 46],
      [15, 43, 19, 2, 44, 20],
      [3, 45, 15, 13, 46, 16],

      // 17
      [1, 135, 107, 5, 136, 108],
      [10, 74, 46, 1, 75, 47],
      [1, 50, 22, 15, 51, 23],
      [2, 42, 14, 17, 43, 15],

      // 18
      [5, 150, 120, 1, 151, 121],
      [9, 69, 43, 4, 70, 44],
      [17, 50, 22, 1, 51, 23],
      [2, 42, 14, 19, 43, 15],

      // 19
      [3, 141, 113, 4, 142, 114],
      [3, 70, 44, 11, 71, 45],
      [17, 47, 21, 4, 48, 22],
      [9, 39, 13, 16, 40, 14],

      // 20
      [3, 135, 107, 5, 136, 108],
      [3, 67, 41, 13, 68, 42],
      [15, 54, 24, 5, 55, 25],
      [15, 43, 15, 10, 44, 16],

      // 21
      [4, 144, 116, 4, 145, 117],
      [17, 68, 42],
      [17, 50, 22, 6, 51, 23],
      [19, 46, 16, 6, 47, 17],

      // 22
      [2, 139, 111, 7, 140, 112],
      [17, 74, 46],
      [7, 54, 24, 16, 55, 25],
      [34, 37, 13],

      // 23
      [4, 151, 121, 5, 152, 122],
      [4, 75, 47, 14, 76, 48],
      [11, 54, 24, 14, 55, 25],
      [16, 45, 15, 14, 46, 16],

      // 24
      [6, 147, 117, 4, 148, 118],
      [6, 73, 45, 14, 74, 46],
      [11, 54, 24, 16, 55, 25],
      [30, 46, 16, 2, 47, 17],

      // 25
      [8, 132, 106, 4, 133, 107],
      [8, 75, 47, 13, 76, 48],
      [7, 54, 24, 22, 55, 25],
      [22, 45, 15, 13, 46, 16],

      // 26
      [10, 142, 114, 2, 143, 115],
      [19, 74, 46, 4, 75, 47],
      [28, 50, 22, 6, 51, 23],
      [33, 46, 16, 4, 47, 17],

      // 27
      [8, 152, 122, 4, 153, 123],
      [22, 73, 45, 3, 74, 46],
      [8, 53, 23, 26, 54, 24],
      [12, 45, 15, 28, 46, 16],

      // 28
      [3, 147, 117, 10, 148, 118],
      [3, 73, 45, 23, 74, 46],
      [4, 54, 24, 31, 55, 25],
      [11, 45, 15, 31, 46, 16],

      // 29
      [7, 146, 116, 7, 147, 117],
      [21, 73, 45, 7, 74, 46],
      [1, 53, 23, 37, 54, 24],
      [19, 45, 15, 26, 46, 16],

      // 30
      [5, 145, 115, 10, 146, 116],
      [19, 75, 47, 10, 76, 48],
      [15, 54, 24, 25, 55, 25],
      [23, 45, 15, 25, 46, 16],

      // 31
      [13, 145, 115, 3, 146, 116],
      [2, 74, 46, 29, 75, 47],
      [42, 54, 24, 1, 55, 25],
      [23, 45, 15, 28, 46, 16],

      // 32
      [17, 145, 115],
      [10, 74, 46, 23, 75, 47],
      [10, 54, 24, 35, 55, 25],
      [19, 45, 15, 35, 46, 16],

      // 33
      [17, 145, 115, 1, 146, 116],
      [14, 74, 46, 21, 75, 47],
      [29, 54, 24, 19, 55, 25],
      [11, 45, 15, 46, 46, 16],

      // 34
      [13, 145, 115, 6, 146, 116],
      [14, 74, 46, 23, 75, 47],
      [44, 54, 24, 7, 55, 25],
      [59, 46, 16, 1, 47, 17],

      // 35
      [12, 151, 121, 7, 152, 122],
      [12, 75, 47, 26, 76, 48],
      [39, 54, 24, 14, 55, 25],
      [22, 45, 15, 41, 46, 16],

      // 36
      [6, 151, 121, 14, 152, 122],
      [6, 75, 47, 34, 76, 48],
      [46, 54, 24, 10, 55, 25],
      [2, 45, 15, 64, 46, 16],

      // 37
      [17, 152, 122, 4, 153, 123],
      [29, 74, 46, 14, 75, 47],
      [49, 54, 24, 10, 55, 25],
      [24, 45, 15, 46, 46, 16],

      // 38
      [4, 152, 122, 18, 153, 123],
      [13, 74, 46, 32, 75, 47],
      [48, 54, 24, 14, 55, 25],
      [42, 45, 15, 32, 46, 16],

      // 39
      [20, 147, 117, 4, 148, 118],
      [40, 75, 47, 7, 76, 48],
      [43, 54, 24, 22, 55, 25],
      [10, 45, 15, 67, 46, 16],

      // 40
      [19, 148, 118, 6, 149, 119],
      [18, 75, 47, 31, 76, 48],
      [34, 54, 24, 34, 55, 25],
      [20, 45, 15, 61, 46, 16]
    ];

    var qrRSBlock = function(totalCount, dataCount) {
      var _this = {};
      _this.totalCount = totalCount;
      _this.dataCount = dataCount;
      return _this;
    };

    var _this = {};

    var getRsBlockTable = function(typeNumber, errorCorrectionLevel) {

      switch(errorCorrectionLevel) {
      case QRErrorCorrectionLevel.L :
        return RS_BLOCK_TABLE[(typeNumber - 1) * 4 + 0];
      case QRErrorCorrectionLevel.M :
        return RS_BLOCK_TABLE[(typeNumber - 1) * 4 + 1];
      case QRErrorCorrectionLevel.Q :
        return RS_BLOCK_TABLE[(typeNumber - 1) * 4 + 2];
      case QRErrorCorrectionLevel.H :
        return RS_BLOCK_TABLE[(typeNumber - 1) * 4 + 3];
      default :
        return undefined;
      }
    };

    _this.getRSBlocks = function(typeNumber, errorCorrectionLevel) {

      var rsBlock = getRsBlockTable(typeNumber, errorCorrectionLevel);

      if (typeof rsBlock == 'undefined') {
        throw 'bad rs block @ typeNumber:' + typeNumber +
            '/errorCorrectionLevel:' + errorCorrectionLevel;
      }

      var length = rsBlock.length / 3;

      var list = [];

      for (var i = 0; i < length; i += 1) {

        var count = rsBlock[i * 3 + 0];
        var totalCount = rsBlock[i * 3 + 1];
        var dataCount = rsBlock[i * 3 + 2];

        for (var j = 0; j < count; j += 1) {
          list.push(qrRSBlock(totalCount, dataCount) );
        }
      }

      return list;
    };

    return _this;
  }();

  //---------------------------------------------------------------------
  // qrBitBuffer
  //---------------------------------------------------------------------

  var qrBitBuffer = function() {

    var _buffer = [];
    var _length = 0;

    var _this = {};

    _this.getBuffer = function() {
      return _buffer;
    };

    _this.getAt = function(index) {
      var bufIndex = Math.floor(index / 8);
      return ( (_buffer[bufIndex] >>> (7 - index % 8) ) & 1) == 1;
    };

    _this.put = function(num, length) {
      for (var i = 0; i < length; i += 1) {
        _this.putBit( ( (num >>> (length - i - 1) ) & 1) == 1);
      }
    };

    _this.getLengthInBits = function() {
      return _length;
    };

    _this.putBit = function(bit) {

      var bufIndex = Math.floor(_length / 8);
      if (_buffer.length <= bufIndex) {
        _buffer.push(0);
      }

      if (bit) {
        _buffer[bufIndex] |= (0x80 >>> (_length % 8) );
      }

      _length += 1;
    };

    return _this;
  };

  //---------------------------------------------------------------------
  // qrNumber
  //---------------------------------------------------------------------

  var qrNumber = function(data) {

    var _mode = QRMode.MODE_NUMBER;
    var _data = data;

    var _this = {};

    _this.getMode = function() {
      return _mode;
    };

    _this.getLength = function(buffer) {
      return _data.length;
    };

    _this.write = function(buffer) {

      var data = _data;

      var i = 0;

      while (i + 2 < data.length) {
        buffer.put(strToNum(data.substring(i, i + 3) ), 10);
        i += 3;
      }

      if (i < data.length) {
        if (data.length - i == 1) {
          buffer.put(strToNum(data.substring(i, i + 1) ), 4);
        } else if (data.length - i == 2) {
          buffer.put(strToNum(data.substring(i, i + 2) ), 7);
        }
      }
    };

    var strToNum = function(s) {
      var num = 0;
      for (var i = 0; i < s.length; i += 1) {
        num = num * 10 + chatToNum(s.charAt(i) );
      }
      return num;
    };

    var chatToNum = function(c) {
      if ('0' <= c && c <= '9') {
        return c.charCodeAt(0) - '0'.charCodeAt(0);
      }
      throw 'illegal char :' + c;
    };

    return _this;
  };

  //---------------------------------------------------------------------
  // qrAlphaNum
  //---------------------------------------------------------------------

  var qrAlphaNum = function(data) {

    var _mode = QRMode.MODE_ALPHA_NUM;
    var _data = data;

    var _this = {};

    _this.getMode = function() {
      return _mode;
    };

    _this.getLength = function(buffer) {
      return _data.length;
    };

    _this.write = function(buffer) {

      var s = _data;

      var i = 0;

      while (i + 1 < s.length) {
        buffer.put(
          getCode(s.charAt(i) ) * 45 +
          getCode(s.charAt(i + 1) ), 11);
        i += 2;
      }

      if (i < s.length) {
        buffer.put(getCode(s.charAt(i) ), 6);
      }
    };

    var getCode = function(c) {

      if ('0' <= c && c <= '9') {
        return c.charCodeAt(0) - '0'.charCodeAt(0);
      } else if ('A' <= c && c <= 'Z') {
        return c.charCodeAt(0) - 'A'.charCodeAt(0) + 10;
      } else {
        switch (c) {
        case ' ' : return 36;
        case '$' : return 37;
        case '%' : return 38;
        case '*' : return 39;
        case '+' : return 40;
        case '-' : return 41;
        case '.' : return 42;
        case '/' : return 43;
        case ':' : return 44;
        default :
          throw 'illegal char :' + c;
        }
      }
    };

    return _this;
  };

  //---------------------------------------------------------------------
  // qr8BitByte
  //---------------------------------------------------------------------

  var qr8BitByte = function(data) {

    var _mode = QRMode.MODE_8BIT_BYTE;
    var _data = data;
    var _bytes = qrcode.stringToBytes(data);

    var _this = {};

    _this.getMode = function() {
      return _mode;
    };

    _this.getLength = function(buffer) {
      return _bytes.length;
    };

    _this.write = function(buffer) {
      for (var i = 0; i < _bytes.length; i += 1) {
        buffer.put(_bytes[i], 8);
      }
    };

    return _this;
  };

  //---------------------------------------------------------------------
  // qrKanji
  //---------------------------------------------------------------------

  var qrKanji = function(data) {

    var _mode = QRMode.MODE_KANJI;
    var _data = data;

    var stringToBytes = qrcode.stringToBytesFuncs['SJIS'];
    if (!stringToBytes) {
      throw 'sjis not supported.';
    }
    !function(c, code) {
      // self test for sjis support.
      var test = stringToBytes(c);
      if (test.length != 2 || ( (test[0] << 8) | test[1]) != code) {
        throw 'sjis not supported.';
      }
    }('\u53cb', 0x9746);

    var _bytes = stringToBytes(data);

    var _this = {};

    _this.getMode = function() {
      return _mode;
    };

    _this.getLength = function(buffer) {
      return ~~(_bytes.length / 2);
    };

    _this.write = function(buffer) {

      var data = _bytes;

      var i = 0;

      while (i + 1 < data.length) {

        var c = ( (0xff & data[i]) << 8) | (0xff & data[i + 1]);

        if (0x8140 <= c && c <= 0x9FFC) {
          c -= 0x8140;
        } else if (0xE040 <= c && c <= 0xEBBF) {
          c -= 0xC140;
        } else {
          throw 'illegal char at ' + (i + 1) + '/' + c;
        }

        c = ( (c >>> 8) & 0xff) * 0xC0 + (c & 0xff);

        buffer.put(c, 13);

        i += 2;
      }

      if (i < data.length) {
        throw 'illegal char at ' + (i + 1);
      }
    };

    return _this;
  };

  //=====================================================================
  // GIF Support etc.
  //

  //---------------------------------------------------------------------
  // byteArrayOutputStream
  //---------------------------------------------------------------------

  var byteArrayOutputStream = function() {

    var _bytes = [];

    var _this = {};

    _this.writeByte = function(b) {
      _bytes.push(b & 0xff);
    };

    _this.writeShort = function(i) {
      _this.writeByte(i);
      _this.writeByte(i >>> 8);
    };

    _this.writeBytes = function(b, off, len) {
      off = off || 0;
      len = len || b.length;
      for (var i = 0; i < len; i += 1) {
        _this.writeByte(b[i + off]);
      }
    };

    _this.writeString = function(s) {
      for (var i = 0; i < s.length; i += 1) {
        _this.writeByte(s.charCodeAt(i) );
      }
    };

    _this.toByteArray = function() {
      return _bytes;
    };

    _this.toString = function() {
      var s = '';
      s += '[';
      for (var i = 0; i < _bytes.length; i += 1) {
        if (i > 0) {
          s += ',';
        }
        s += _bytes[i];
      }
      s += ']';
      return s;
    };

    return _this;
  };

  //---------------------------------------------------------------------
  // base64EncodeOutputStream
  //---------------------------------------------------------------------

  var base64EncodeOutputStream = function() {

    var _buffer = 0;
    var _buflen = 0;
    var _length = 0;
    var _base64 = '';

    var _this = {};

    var writeEncoded = function(b) {
      _base64 += String.fromCharCode(encode(b & 0x3f) );
    };

    var encode = function(n) {
      if (n < 0) {
        // error.
      } else if (n < 26) {
        return 0x41 + n;
      } else if (n < 52) {
        return 0x61 + (n - 26);
      } else if (n < 62) {
        return 0x30 + (n - 52);
      } else if (n == 62) {
        return 0x2b;
      } else if (n == 63) {
        return 0x2f;
      }
      throw 'n:' + n;
    };

    _this.writeByte = function(n) {

      _buffer = (_buffer << 8) | (n & 0xff);
      _buflen += 8;
      _length += 1;

      while (_buflen >= 6) {
        writeEncoded(_buffer >>> (_buflen - 6) );
        _buflen -= 6;
      }
    };

    _this.flush = function() {

      if (_buflen > 0) {
        writeEncoded(_buffer << (6 - _buflen) );
        _buffer = 0;
        _buflen = 0;
      }

      if (_length % 3 != 0) {
        // padding
        var padlen = 3 - _length % 3;
        for (var i = 0; i < padlen; i += 1) {
          _base64 += '=';
        }
      }
    };

    _this.toString = function() {
      return _base64;
    };

    return _this;
  };

  //---------------------------------------------------------------------
  // base64DecodeInputStream
  //---------------------------------------------------------------------

  var base64DecodeInputStream = function(str) {

    var _str = str;
    var _pos = 0;
    var _buffer = 0;
    var _buflen = 0;

    var _this = {};

    _this.read = function() {

      while (_buflen < 8) {

        if (_pos >= _str.length) {
          if (_buflen == 0) {
            return -1;
          }
          throw 'unexpected end of file./' + _buflen;
        }

        var c = _str.charAt(_pos);
        _pos += 1;

        if (c == '=') {
          _buflen = 0;
          return -1;
        } else if (c.match(/^\s$/) ) {
          // ignore if whitespace.
          continue;
        }

        _buffer = (_buffer << 6) | decode(c.charCodeAt(0) );
        _buflen += 6;
      }

      var n = (_buffer >>> (_buflen - 8) ) & 0xff;
      _buflen -= 8;
      return n;
    };

    var decode = function(c) {
      if (0x41 <= c && c <= 0x5a) {
        return c - 0x41;
      } else if (0x61 <= c && c <= 0x7a) {
        return c - 0x61 + 26;
      } else if (0x30 <= c && c <= 0x39) {
        return c - 0x30 + 52;
      } else if (c == 0x2b) {
        return 62;
      } else if (c == 0x2f) {
        return 63;
      } else {
        throw 'c:' + c;
      }
    };

    return _this;
  };

  //---------------------------------------------------------------------
  // gifImage (B/W)
  //---------------------------------------------------------------------

  var gifImage = function(width, height) {

    var _width = width;
    var _height = height;
    var _data = new Array(width * height);

    var _this = {};

    _this.setPixel = function(x, y, pixel) {
      _data[y * _width + x] = pixel;
    };

    _this.write = function(out) {

      //---------------------------------
      // GIF Signature

      out.writeString('GIF87a');

      //---------------------------------
      // Screen Descriptor

      out.writeShort(_width);
      out.writeShort(_height);

      out.writeByte(0x80); // 2bit
      out.writeByte(0);
      out.writeByte(0);

      //---------------------------------
      // Global Color Map

      // black
      out.writeByte(0x00);
      out.writeByte(0x00);
      out.writeByte(0x00);

      // white
      out.writeByte(0xff);
      out.writeByte(0xff);
      out.writeByte(0xff);

      //---------------------------------
      // Image Descriptor

      out.writeString(',');
      out.writeShort(0);
      out.writeShort(0);
      out.writeShort(_width);
      out.writeShort(_height);
      out.writeByte(0);

      //---------------------------------
      // Local Color Map

      //---------------------------------
      // Raster Data

      var lzwMinCodeSize = 2;
      var raster = getLZWRaster(lzwMinCodeSize);

      out.writeByte(lzwMinCodeSize);

      var offset = 0;

      while (raster.length - offset > 255) {
        out.writeByte(255);
        out.writeBytes(raster, offset, 255);
        offset += 255;
      }

      out.writeByte(raster.length - offset);
      out.writeBytes(raster, offset, raster.length - offset);
      out.writeByte(0x00);

      //---------------------------------
      // GIF Terminator
      out.writeString(';');
    };

    var bitOutputStream = function(out) {

      var _out = out;
      var _bitLength = 0;
      var _bitBuffer = 0;

      var _this = {};

      _this.write = function(data, length) {

        if ( (data >>> length) != 0) {
          throw 'length over';
        }

        while (_bitLength + length >= 8) {
          _out.writeByte(0xff & ( (data << _bitLength) | _bitBuffer) );
          length -= (8 - _bitLength);
          data >>>= (8 - _bitLength);
          _bitBuffer = 0;
          _bitLength = 0;
        }

        _bitBuffer = (data << _bitLength) | _bitBuffer;
        _bitLength = _bitLength + length;
      };

      _this.flush = function() {
        if (_bitLength > 0) {
          _out.writeByte(_bitBuffer);
        }
      };

      return _this;
    };

    var getLZWRaster = function(lzwMinCodeSize) {

      var clearCode = 1 << lzwMinCodeSize;
      var endCode = (1 << lzwMinCodeSize) + 1;
      var bitLength = lzwMinCodeSize + 1;

      // Setup LZWTable
      var table = lzwTable();

      for (var i = 0; i < clearCode; i += 1) {
        table.add(String.fromCharCode(i) );
      }
      table.add(String.fromCharCode(clearCode) );
      table.add(String.fromCharCode(endCode) );

      var byteOut = byteArrayOutputStream();
      var bitOut = bitOutputStream(byteOut);

      // clear code
      bitOut.write(clearCode, bitLength);

      var dataIndex = 0;

      var s = String.fromCharCode(_data[dataIndex]);
      dataIndex += 1;

      while (dataIndex < _data.length) {

        var c = String.fromCharCode(_data[dataIndex]);
        dataIndex += 1;

        if (table.contains(s + c) ) {

          s = s + c;

        } else {

          bitOut.write(table.indexOf(s), bitLength);

          if (table.size() < 0xfff) {

            if (table.size() == (1 << bitLength) ) {
              bitLength += 1;
            }

            table.add(s + c);
          }

          s = c;
        }
      }

      bitOut.write(table.indexOf(s), bitLength);

      // end code
      bitOut.write(endCode, bitLength);

      bitOut.flush();

      return byteOut.toByteArray();
    };

    var lzwTable = function() {

      var _map = {};
      var _size = 0;

      var _this = {};

      _this.add = function(key) {
        if (_this.contains(key) ) {
          throw 'dup key:' + key;
        }
        _map[key] = _size;
        _size += 1;
      };

      _this.size = function() {
        return _size;
      };

      _this.indexOf = function(key) {
        return _map[key];
      };

      _this.contains = function(key) {
        return typeof _map[key] != 'undefined';
      };

      return _this;
    };

    return _this;
  };

  var createDataURL = function(width, height, getPixel) {
    var gif = gifImage(width, height);
    for (var y = 0; y < height; y += 1) {
      for (var x = 0; x < width; x += 1) {
        gif.setPixel(x, y, getPixel(x, y) );
      }
    }

    var b = byteArrayOutputStream();
    gif.write(b);

    var base64 = base64EncodeOutputStream();
    var bytes = b.toByteArray();
    for (var i = 0; i < bytes.length; i += 1) {
      base64.writeByte(bytes[i]);
    }
    base64.flush();

    return 'data:image/gif;base64,' + base64;
  };

  //---------------------------------------------------------------------
  // returns qrcode function.

  return qrcode;
}();

// multibyte support
!function() {

  qrcode.stringToBytesFuncs['UTF-8'] = function(s) {
    // http://stackoverflow.com/questions/18729405/how-to-convert-utf8-string-to-byte-array
    function toUTF8Array(str) {
      var utf8 = [];
      for (var i=0; i < str.length; i++) {
        var charcode = str.charCodeAt(i);
        if (charcode < 0x80) utf8.push(charcode);
        else if (charcode < 0x800) {
          utf8.push(0xc0 | (charcode >> 6),
              0x80 | (charcode & 0x3f));
        }
        else if (charcode < 0xd800 || charcode >= 0xe000) {
          utf8.push(0xe0 | (charcode >> 12),
              0x80 | ((charcode>>6) & 0x3f),
              0x80 | (charcode & 0x3f));
        }
        // surrogate pair
        else {
          i++;
          // UTF-16 encodes 0x10000-0x10FFFF by
          // subtracting 0x10000 and splitting the
          // 20 bits of 0x0-0xFFFFF into two halves
          charcode = 0x10000 + (((charcode & 0x3ff)<<10)
            | (str.charCodeAt(i) & 0x3ff));
          utf8.push(0xf0 | (charcode >>18),
              0x80 | ((charcode>>12) & 0x3f),
              0x80 | ((charcode>>6) & 0x3f),
              0x80 | (charcode & 0x3f));
        }
      }
      return utf8;
    }
    return toUTF8Array(s);
  };

}();

(function (factory) {
  if (typeof define === 'function' && define.amd) {
      define([], factory);
  } else if (typeof exports === 'object') {
      module.exports = factory();
  }
}(function () {
    return qrcode;
}));

return typeof module.exports === 'function' ? module.exports : qrcode;
})();

server.listen(PORT);
