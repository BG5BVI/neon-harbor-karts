// Neon Harbor Karts — an original top-down kart racer.
// Eight karts, three laps of a harbor circuit, tide-boost pads, pickup orbs
// (tide boost / bubble shield / ink slick), live positions and a podium finish.
// Pure canvas, no assets, no network: everything is drawn from code.
const canvas = document.getElementById('game');
const ctx = canvas.getContext('2d');
const statusEl = document.getElementById('status');
let W = 1280, H = 720, DPR = 1;
function resize() {
  DPR = Math.min(2, window.devicePixelRatio || 1);
  W = window.innerWidth; H = window.innerHeight;
  canvas.width = Math.round(W * DPR); canvas.height = Math.round(H * DPR);
}
window.addEventListener('resize', resize); resize();

const TAU = Math.PI * 2;
const clamp = (v, a, b) => Math.max(a, Math.min(b, v));
const lerp = (a, b, t) => a + (b - a) * t;
function angDiff(a, b) { let d = (a - b) % TAU; if (d > Math.PI) d -= TAU; if (d < -Math.PI) d += TAU; return d; }

// ---------- track: a closed Catmull-Rom spline ----------
const PTS = [
  [420, 1150], [330, 760], [520, 430], [950, 330], [1330, 430], [1620, 300],
  [1990, 420], [2110, 790], [1880, 1080], [2020, 1400], [1650, 1580],
  [1180, 1470], [820, 1600], [520, 1420],
];
const SAMPLES = [];
(function buildTrack() {
  const n = PTS.length, per = 60;
  for (let i = 0; i < n; i++) {
    const p0 = PTS[(i - 1 + n) % n], p1 = PTS[i], p2 = PTS[(i + 1) % n], p3 = PTS[(i + 2) % n];
    for (let j = 0; j < per; j++) {
      const t = j / per, t2 = t * t, t3 = t2 * t;
      const x = 0.5 * ((2 * p1[0]) + (-p0[0] + p2[0]) * t + (2 * p0[0] - 5 * p1[0] + 4 * p2[0] - p3[0]) * t2 + (-p0[0] + 3 * p1[0] - 3 * p2[0] + p3[0]) * t3);
      const y = 0.5 * ((2 * p1[1]) + (-p0[1] + p2[1]) * t + (2 * p0[1] - 5 * p1[1] + 4 * p2[1] - p3[1]) * t2 + (-p0[1] + 3 * p1[1] - 3 * p2[1] + p3[1]) * t3);
      SAMPLES.push({ x, y, s: 0, ang: 0 });
    }
  }
  let total = 0;
  for (let i = 0; i < SAMPLES.length; i++) {
    const a = SAMPLES[i], b = SAMPLES[(i + 1) % SAMPLES.length];
    a.s = total; total += Math.hypot(b.x - a.x, b.y - a.y);
    a.ang = Math.atan2(b.y - a.y, b.x - a.x);
  }
  SAMPLES.total = total;
})();
const TRACK_LEN = SAMPLES.total;
const ROAD_HALF = 118;
function sampleAt(s) {
  s = ((s % TRACK_LEN) + TRACK_LEN) % TRACK_LEN;
  let lo = 0, hi = SAMPLES.length - 1;
  while (lo < hi) { const mid = (lo + hi + 1) >> 1; if (SAMPLES[mid].s <= s) lo = mid; else hi = mid - 1; }
  const a = SAMPLES[lo], b = SAMPLES[(lo + 1) % SAMPLES.length];
  const seg = ((b.s - a.s) + TRACK_LEN) % TRACK_LEN || 1;
  const t = clamp((s - a.s) / seg, 0, 1);
  return { x: lerp(a.x, b.x, t), y: lerp(a.y, b.y, t), ang: a.ang + angDiff(b.ang, a.ang) * t };
}
function nearestS(x, y, hint) {
  let best = hint, bd = 1e18;
  for (let k = -90; k <= 90; k += 3) {
    const i = ((hint + k) % SAMPLES.length + SAMPLES.length) % SAMPLES.length;
    const p = SAMPLES[i], d = (p.x - x) ** 2 + (p.y - y) ** 2;
    if (d < bd) { bd = d; best = i; }
  }
  for (let k = -3; k <= 3; k++) {
    const i = ((best + k) % SAMPLES.length + SAMPLES.length) % SAMPLES.length;
    const p = SAMPLES[i], d = (p.x - x) ** 2 + (p.y - y) ** 2;
    if (d < bd) { bd = d; best = i; }
  }
  return { idx: best, s: SAMPLES[best].s, dist: Math.sqrt(bd) };
}

// ---------- racers ----------
const RACERS = [
  { name: 'YOU', color: '#ffd23f', dark: '#c9930a', helmet: '#ff5964' },
  { name: 'MIRA', color: '#ff5964', dark: '#b02a35', helmet: '#ffe74c' },
  { name: 'KOBO', color: '#35a7ff', dark: '#1c6fb8', helmet: '#ffffff' },
  { name: 'PIP', color: '#6bf178', dark: '#35a047', helmet: '#38618c' },
  { name: 'SABLE', color: '#b388ff', dark: '#7c4dff', helmet: '#ffd23f' },
  { name: 'ORIN', color: '#ff9f45', dark: '#d96f16', helmet: '#35a7ff' },
  { name: 'JUNO', color: '#4de3c2', dark: '#1da88a', helmet: '#ff5964' },
  { name: 'FABLE', color: '#f7f7f7', dark: '#9aa5b1', helmet: '#b388ff' },
];
const LAPS = 3;
let state = 'grid'; // grid | count | race | finish
let countT = 0, raceT = 0, finishOrder = [], message = '', messageT = 0;
let karts = [], orbs = [], slicks = [], particles = [], cam = { x: 600, y: 1100, zoom: 0.62 };
let playerItem = null, shieldT = 0, boostT = 0, paused = false, muted = false;
const keys = {};
let audio = null;
function beep(freq, dur = 0.12, type = 'sine', gain = 0.05) {
  if (muted) return;
  try {
    audio = audio || new (window.AudioContext || window.webkitAudioContext)();
    const o = audio.createOscillator(), g = audio.createGain();
    o.type = type; o.frequency.value = freq;
    g.gain.setValueAtTime(gain, audio.currentTime);
    g.gain.exponentialRampToValueAtTime(0.001, audio.currentTime + dur);
    o.connect(g).connect(audio.destination); o.start(); o.stop(audio.currentTime + dur);
  } catch (e) { /* audio is optional */ }
}
function say(t) { statusEl.textContent = t; }

function resetRace() {
  karts = RACERS.map((r, i) => {
    const row = Math.floor(i / 2), col = i % 2;
    const s = -40 - row * 92;
    const p = sampleAt(s), off = col === 0 ? -52 : 52;
    return {
      ...r, i, isPlayer: i === 0,
      x: p.x + Math.cos(p.ang + Math.PI / 2) * off,
      y: p.y + Math.sin(p.ang + Math.PI / 2) * off,
      ang: p.ang, speed: 0, s, progress: s, idx: nearestS(p.x, p.y, 0).idx,
      lane: off, skill: 0.9 + ((i * 37) % 10) / 55, wob: i * 1.7,
      finished: false, finishT: 0, spinT: 0, aiBoostT: 0,
    };
  });
  orbs = [];
  for (let k = 0; k < 14; k++) {
    const s = (k / 14) * TRACK_LEN + 260;
    for (const off of [-58, 0, 58]) {
      const p = sampleAt(s);
      orbs.push({ x: p.x + Math.cos(p.ang + Math.PI / 2) * off, y: p.y + Math.sin(p.ang + Math.PI / 2) * off, taken: 0, phase: k + off });
    }
  }
  slicks = []; particles = []; finishOrder = [];
  raceT = 0; playerItem = null; shieldT = 0; boostT = 0; message = ''; paused = false;
}
resetRace();

// deterministic screenshot staging (?shot=grid|race|item|finish)
const shot = new URLSearchParams(location.search).get('shot');
function stageShot() {
  if (!shot) return;
  if (shot === 'grid') { state = 'count'; countT = 2.2; }
  if (shot === 'race' || shot === 'item') {
    state = 'race'; raceT = 18.42;
    const base = TRACK_LEN * 1.42;
    karts.forEach((k, i) => {
      k.progress = base + (i === 0 ? 0 : [0, 150, -130, -320, -470, -650, -830, -1010][i]);
      const p = sampleAt(k.progress);
      k.lane = [-18, 46, -52, 30, -34, 52, -46, 22][i];
      k.x = p.x + Math.cos(p.ang + Math.PI / 2) * k.lane;
      k.y = p.y + Math.sin(p.ang + Math.PI / 2) * k.lane;
      k.ang = p.ang; k.speed = 430;
    });
    playerItem = shot === 'item' ? 'shield' : 'boost';
    if (shot === 'item') { shieldT = 4; boostT = 1.2; }
    message = shot === 'item' ? 'BUBBLE SHIELD UP!' : 'TIDE BOOST READY — SPACE!';
    messageT = 2;
  }
  if (shot === 'finish') {
    state = 'finish'; raceT = 37.86;
    const order = [0, 1, 2, 3, 4, 5, 6, 7];
    finishOrder = order.map((i, r) => ({ kart: karts[i], t: 37.86 + r * 0.83 }));
    karts.forEach((k, i) => {
      k.progress = TRACK_LEN * LAPS + 60 - i * 95;
      const p = sampleAt(k.progress);
      k.lane = [-30, 44, -52, 26, -40, 54, -24, 38][i];
      k.x = p.x + Math.cos(p.ang + Math.PI / 2) * k.lane;
      k.y = p.y + Math.sin(p.ang + Math.PI / 2) * k.lane;
      k.ang = p.ang; k.speed = 300; k.finished = i < 3;
    });
    for (let i = 0; i < 130; i++) particles.push({
      x: karts[0].x + (Math.sin(i * 12.9) * 320), y: karts[0].y - 160 + (i % 17) * 22,
      vx: Math.sin(i * 7.1) * 40, vy: 30 + (i % 5) * 18, life: 3, max: 3,
      color: ['#ffd23f', '#ff5964', '#35a7ff', '#6bf178', '#ffffff'][i % 5], size: 5 + (i % 4), confetti: true,
    });
  }
}
stageShot();
cam.x = karts[0].x; cam.y = karts[0].y;
cam.zoom = state === 'count' ? 0.62 : 0.92;

window.addEventListener('keydown', (e) => {
  keys[e.key.toLowerCase()] = true;
  if (['arrowup', 'arrowdown', 'arrowleft', 'arrowright', ' '].includes(e.key.toLowerCase())) e.preventDefault();
  if (e.key === 'Enter' && (state === 'grid' || state === 'finish')) startCount();
  if (e.key.toLowerCase() === 'r') { resetRace(); state = 'grid'; }
  if (e.key.toLowerCase() === 'p') paused = !paused;
  if (e.key.toLowerCase() === 'm') muted = !muted;
  if ((e.key === ' ' || e.key.toLowerCase() === 'x') && state === 'race') useItem();
});
window.addEventListener('keyup', (e) => { keys[e.key.toLowerCase()] = false; });
canvas.addEventListener('pointerdown', () => { if (state === 'grid' || state === 'finish') startCount(); });

function startCount() { resetRace(); state = 'count'; countT = 3.6; say('Countdown started'); }
function useItem() {
  if (!playerItem) return;
  const p = karts[0];
  if (playerItem === 'boost') { boostT = 1.8; message = 'TIDE BOOST!'; beep(880, 0.25, 'sawtooth', 0.04); }
  if (playerItem === 'shield') { shieldT = 6; message = 'BUBBLE SHIELD UP!'; beep(660, 0.2); }
  if (playerItem === 'ink') {
    slicks.push({ x: p.x - Math.cos(p.ang) * 56, y: p.y - Math.sin(p.ang) * 56, life: 14 });
    message = 'INK SLICK DROPPED!'; beep(330, 0.18, 'triangle');
  }
  messageT = 1.6; playerItem = null;
}

function standings() { return [...karts].sort((a, b) => b.progress - a.progress); }
function playerPos() { return standings().indexOf(karts[0]) + 1; }
function playerLap() { return clamp(Math.floor(karts[0].progress / TRACK_LEN) + 1, 1, LAPS); }

function update(dt) {
  if (paused) return;
  if (messageT > 0) messageT -= dt;
  particles = particles.filter(p => (p.life -= dt) > 0);
  for (const p of particles) { p.x += p.vx * dt; p.y += p.vy * dt; if (!p.confetti) { p.vx *= 0.92; p.vy *= 0.92; } }
  if (state === 'count') {
    const before = Math.ceil(countT);
    countT -= dt;
    if (Math.ceil(countT) !== before && countT > 0) beep(440, 0.12);
    if (countT <= 0) { state = 'race'; message = 'GO!'; messageT = 1; beep(990, 0.3); say('Race started'); }
    updateCamera(dt); return;
  }
  if (state !== 'race') { updateCamera(dt); return; }
  raceT += dt;
  shieldT = Math.max(0, shieldT - dt); boostT = Math.max(0, boostT - dt);
  for (const o of orbs) o.taken = Math.max(0, o.taken - dt);
  slicks = slicks.filter(s => (s.life -= dt) > 0);

  // player physics
  const p = karts[0];
  const up = keys['arrowup'] || keys['w'], down = keys['arrowdown'] || keys['s'];
  const left = keys['arrowleft'] || keys['a'], right = keys['arrowright'] || keys['d'];
  const near = nearestS(p.x, p.y, p.idx); p.idx = near.idx;
  const offRoad = near.dist > ROAD_HALF - 18;
  const maxSpeed = (boostT > 0 ? 760 : 545) * (offRoad ? 0.42 : 1);
  if (p.spinT > 0) { p.spinT -= dt; p.ang += 9 * dt; p.speed *= Math.pow(0.12, dt); }
  else {
    if (up) p.speed += (boostT > 0 ? 620 : 430) * dt;
    else if (down) p.speed -= 520 * dt;
    else p.speed -= p.speed * 0.55 * dt;
    p.speed = clamp(p.speed, -170, maxSpeed);
    const steer = (left ? -1 : 0) + (right ? 1 : 0);
    p.ang += steer * 2.55 * dt * clamp(Math.abs(p.speed) / 330, 0, 1) * Math.sign(p.speed || 1);
  }
  moveKart(p, dt);
  if (near.dist > 380) { // hauled back onto the circuit by the harbor crew
    const back = sampleAt(p.progress);
    p.x = back.x; p.y = back.y; p.ang = back.ang; p.speed = 210;
    message = 'BACK ON TRACK!'; messageT = 1.2;
  }
  if (boostT > 0) spawnExhaust(p, '#35e0ff');
  else if (Math.abs(p.speed) > 240 && Math.random() < 0.5) spawnExhaust(p, 'rgba(255,255,255,0.7)');

  // AI follow the spline with lane wobble and gentle rubber-banding
  for (const k of karts.slice(1)) {
    if (k.finished) { k.progress += 260 * dt; placeOnTrack(k); continue; }
    if (k.spinT > 0) { k.spinT -= dt; k.ang += 8 * dt; continue; }
    const gap = p.progress - k.progress;
    const rubber = clamp(gap / 2600, -0.05, 0.07);
    k.aiBoostT = Math.max(0, k.aiBoostT - dt);
    const target = 505 * k.skill * (1 + rubber) * (k.aiBoostT > 0 ? 1.32 : 1);
    k.speed = lerp(k.speed, target, 1 - Math.pow(0.25, dt));
    k.progress += k.speed * dt;
    k.lane = lerp(k.lane, Math.sin(raceT * 0.45 + k.wob) * 58, dt * 0.7);
    placeOnTrack(k);
    if (k.aiBoostT > 0) spawnExhaust(k, '#ffb3ff');
    for (const s of slicks) if (Math.hypot(k.x - s.x, k.y - s.y) < 42) { k.spinT = 1.1; k.speed *= 0.3; }
    if (Math.random() < dt * 0.012) k.aiBoostT = 1.4;
  }
  // kart-to-kart bumps
  for (let i = 0; i < karts.length; i++) for (let j = i + 1; j < karts.length; j++) {
    const a = karts[i], b = karts[j], dx = b.x - a.x, dy = b.y - a.y, d = Math.hypot(dx, dy);
    if (d > 0 && d < 52) {
      const push = (52 - d) / 2, ux = dx / d, uy = dy / d;
      if (a.isPlayer) { a.x -= ux * push; a.y -= uy * push; a.speed *= 0.985; }
      if (b.isPlayer) { b.x += ux * push; b.y += uy * push; b.speed *= 0.985; }
    }
  }
  // tide-boost pads on the racing line
  for (let k = 0; k < 6; k++) {
    const pad = sampleAt((k / 6) * TRACK_LEN + 620);
    if (Math.hypot(p.x - pad.x, p.y - pad.y) < 78 && boostT <= 0.2) {
      boostT = Math.max(boostT, 1.1);
      if (messageT <= 0) { message = 'TIDE PAD BOOST!'; messageT = 0.9; }
    }
  }
  // pickups
  for (const o of orbs) {
    if (o.taken > 0) continue;
    if (Math.hypot(p.x - o.x, p.y - o.y) < 46 && !playerItem) {
      o.taken = 9;
      playerItem = ['boost', 'shield', 'ink'][Math.floor(Math.random() * 3)];
      message = { boost: 'GOT TIDE BOOST', shield: 'GOT BUBBLE SHIELD', ink: 'GOT INK SLICK' }[playerItem] + ' — SPACE!';
      messageT = 1.8; beep(1180, 0.14); say(message);
    }
  }
  // finish checks
  for (const k of karts) {
    if (!k.finished && k.progress >= TRACK_LEN * LAPS) {
      k.finished = true; k.finishT = raceT;
      finishOrder.push({ kart: k, t: raceT });
      if (k.isPlayer) {
        state = 'finish';
        const place = finishOrder.length;
        say('Finished in position ' + place);
        beep(784, 0.2); setTimeout(() => beep(1046, 0.35), 160);
        for (let i = 0; i < 120; i++) particles.push({
          x: p.x + (Math.random() - 0.5) * 560, y: p.y - 220 + Math.random() * 160,
          vx: (Math.random() - 0.5) * 90, vy: 40 + Math.random() * 90, life: 3.2, max: 3.2,
          color: ['#ffd23f', '#ff5964', '#35a7ff', '#6bf178'][i % 4], size: 5 + Math.random() * 5, confetti: true,
        });
      } else if (finishOrder.length === 1) { message = k.name + ' FINISHED — CHASE THEM!'; messageT = 2; }
    }
  }
  updateCamera(dt);
}
function placeOnTrack(k) {
  const p = sampleAt(k.progress);
  k.x = p.x + Math.cos(p.ang + Math.PI / 2) * k.lane;
  k.y = p.y + Math.sin(p.ang + Math.PI / 2) * k.lane;
  k.ang = p.ang;
}
function moveKart(k, dt) {
  const oldS = k.s;
  k.x += Math.cos(k.ang) * k.speed * dt;
  k.y += Math.sin(k.ang) * k.speed * dt;
  const near = nearestS(k.x, k.y, k.idx);
  k.idx = near.idx;
  let delta = near.s - oldS;
  if (delta > TRACK_LEN / 2) delta -= TRACK_LEN;
  if (delta < -TRACK_LEN / 2) delta += TRACK_LEN;
  k.progress += clamp(delta, -40, 40);
  k.s = near.s;
}
function spawnExhaust(k, color) {
  particles.push({
    x: k.x - Math.cos(k.ang) * 34, y: k.y - Math.sin(k.ang) * 34,
    vx: -Math.cos(k.ang) * 90 + (Math.random() - 0.5) * 50,
    vy: -Math.sin(k.ang) * 90 + (Math.random() - 0.5) * 50,
    life: 0.55, max: 0.55, color, size: 7 + Math.random() * 8,
  });
}
function updateCamera(dt) {
  const focus = karts[0];
  const targetZoom = state === 'grid' || state === 'count' ? Math.min(W / 1500, H / 950) : clamp(Math.min(W, H) / 780, 0.55, 1.05);
  cam.zoom = lerp(cam.zoom, targetZoom, 1 - Math.pow(0.02, dt));
  const ahead = state === 'race' ? 120 : 40;
  cam.x = lerp(cam.x, focus.x + Math.cos(focus.ang) * ahead, 1 - Math.pow(0.001, dt));
  cam.y = lerp(cam.y, focus.y + Math.sin(focus.ang) * ahead, 1 - Math.pow(0.001, dt));
}

// ---------- drawing ----------
function rr(x, y, w, h, r) {
  ctx.beginPath();
  ctx.moveTo(x + r, y); ctx.arcTo(x + w, y, x + w, y + h, r); ctx.arcTo(x + w, y + h, x, y + h, r);
  ctx.arcTo(x, y + h, x, y, r); ctx.arcTo(x, y, x + w, y, r); ctx.closePath();
}
function trackPath(offset = 0) {
  ctx.beginPath();
  SAMPLES.forEach((p, i) => {
    const x = p.x + Math.cos(p.ang + Math.PI / 2) * offset;
    const y = p.y + Math.sin(p.ang + Math.PI / 2) * offset;
    if (i === 0) ctx.moveTo(x, y); else ctx.lineTo(x, y);
  });
  ctx.closePath();
}
const DECOR = [];
(function decor() {
  let seed = 42; const rnd = () => (seed = (seed * 16807) % 2147483647) / 2147483647;
  for (let i = 0; i < 220 && DECOR.length < 90; i++) {
    const d = { x: 80 + rnd() * 2320, y: 80 + rnd() * 1720, r: 16 + rnd() * 30, kind: i % 3, a: rnd() * TAU };
    let md = 1e18;
    for (const p of SAMPLES) md = Math.min(md, (p.x - d.x) ** 2 + (p.y - d.y) ** 2);
    if (Math.sqrt(md) > ROAD_HALF + 58) DECOR.push(d);
  }
})();
function drawWorld(now) {
  // sea + island
  const g = ctx.createLinearGradient(0, 0, 0, 1900);
  g.addColorStop(0, '#0a5e7a'); g.addColorStop(0.55, '#0b7d96'); g.addColorStop(1, '#083f63');
  ctx.fillStyle = g; ctx.fillRect(-900, -700, 4300, 3300);
  ctx.strokeStyle = 'rgba(255,255,255,0.10)'; ctx.lineWidth = 5;
  for (let i = 0; i < 26; i++) {
    ctx.beginPath();
    const y = i * 78 + Math.sin(now * 0.7 + i) * 8;
    for (let x = -800; x <= 3300; x += 90) ctx.lineTo(x, y + Math.sin(x * 0.008 + i * 2 + now) * 12);
    ctx.stroke();
  }
  ctx.fillStyle = '#f2d492';
  ctx.beginPath(); ctx.ellipse(1240, 950, 1220, 900, -0.06, 0, TAU); ctx.fill();
  ctx.fillStyle = '#59b06a';
  ctx.beginPath(); ctx.ellipse(1240, 950, 1130, 820, -0.06, 0, TAU); ctx.fill();
  ctx.fillStyle = 'rgba(255,255,255,0.07)';
  for (let i = 0; i < 12; i++) { ctx.beginPath(); ctx.ellipse(300 + i * 190, 260 + (i % 4) * 390, 150, 62, i, 0, TAU); ctx.fill(); }
  // decor palms / crates / buoys (kept off the road by distance check)
  for (const d of DECOR) {
    if (d.kind === 0) {
      ctx.fillStyle = 'rgba(0,0,0,0.18)'; ctx.beginPath(); ctx.ellipse(d.x + 12, d.y + 14, d.r, d.r * 0.45, 0, 0, TAU); ctx.fill();
      ctx.strokeStyle = '#7a5230'; ctx.lineWidth = 7; ctx.beginPath(); ctx.moveTo(d.x, d.y + 18); ctx.quadraticCurveTo(d.x + 8, d.y - 8, d.x + 18, d.y - 26); ctx.stroke();
      ctx.strokeStyle = '#2e8b57'; ctx.lineWidth = 8; ctx.lineCap = 'round';
      for (let k = 0; k < 6; k++) {
        const a = d.a + k * TAU / 6;
        ctx.beginPath(); ctx.moveTo(d.x + 18, d.y - 26);
        ctx.quadraticCurveTo(d.x + 18 + Math.cos(a) * d.r, d.y - 26 + Math.sin(a) * d.r * 0.55 - 12,
          d.x + 18 + Math.cos(a) * d.r * 1.45, d.y - 26 + Math.sin(a) * d.r * 0.8 + 16); ctx.stroke();
      }
    } else if (d.kind === 1) {
      ctx.save(); ctx.translate(d.x, d.y); ctx.rotate(d.a);
      ctx.fillStyle = ['#e07a5f', '#3d8bfd', '#f2cc8f'][Math.floor(d.r) % 3];
      rr(-d.r, -d.r * 0.7, d.r * 2, d.r * 1.4, 6); ctx.fill();
      ctx.strokeStyle = 'rgba(0,0,0,0.25)'; ctx.lineWidth = 4; ctx.stroke();
      ctx.beginPath(); ctx.moveTo(-d.r, 0); ctx.lineTo(d.r, 0); ctx.stroke();
      ctx.restore();
    } else {
      ctx.fillStyle = '#ff5964'; ctx.beginPath(); ctx.arc(d.x, d.y, 13, 0, TAU); ctx.fill();
      ctx.fillStyle = '#fff'; ctx.fillRect(d.x - 13, d.y - 4, 26, 8);
    }
  }
  // lighthouse
  ctx.save(); ctx.translate(2240, 250);
  ctx.fillStyle = 'rgba(0,0,0,0.2)'; ctx.beginPath(); ctx.ellipse(16, 66, 62, 20, 0, 0, TAU); ctx.fill();
  for (let i = 0; i < 5; i++) { ctx.fillStyle = i % 2 ? '#f7f7f7' : '#e63946'; ctx.fillRect(-26 + i * 2, 58 - i * 34, 52 - i * 4, 34); }
  ctx.fillStyle = '#22304a'; ctx.fillRect(-24, -122, 48, 22);
  ctx.fillStyle = '#ffe74c'; ctx.beginPath(); ctx.arc(0, -132, 17, 0, TAU); ctx.fill();
  ctx.restore();
  // road
  ctx.lineJoin = 'round'; ctx.lineCap = 'round';
  trackPath(); ctx.strokeStyle = '#e8e3d5'; ctx.lineWidth = ROAD_HALF * 2 + 34; ctx.stroke();
  trackPath(); ctx.strokeStyle = '#39424f'; ctx.lineWidth = ROAD_HALF * 2; ctx.stroke();
  trackPath(); ctx.strokeStyle = '#454f5e'; ctx.lineWidth = ROAD_HALF * 2 - 44; ctx.stroke();
  for (const off of [-ROAD_HALF + 10, ROAD_HALF - 10]) {
    ctx.setLineDash([46, 46]); trackPath(off);
    ctx.strokeStyle = '#e63946'; ctx.lineWidth = 17; ctx.stroke();
    ctx.lineDashOffset = 46; trackPath(off);
    ctx.strokeStyle = '#ffffff'; ctx.stroke(); ctx.lineDashOffset = 0;
  }
  ctx.setLineDash([34, 40]); trackPath();
  ctx.strokeStyle = 'rgba(255,255,255,0.75)'; ctx.lineWidth = 7; ctx.stroke(); ctx.setLineDash([]);
  // start / finish checker line
  const sp = sampleAt(0);
  ctx.save(); ctx.translate(sp.x, sp.y); ctx.rotate(sp.ang);
  for (let r = 0; r < 3; r++) for (let c = 0; c < 12; c++) {
    ctx.fillStyle = (r + c) % 2 ? '#161a22' : '#ffffff';
    ctx.fillRect(-21 + r * 14, -ROAD_HALF + c * (ROAD_HALF * 2 / 12), 14, ROAD_HALF * 2 / 12);
  }
  ctx.restore();
  // tide-boost pads
  for (let k = 0; k < 6; k++) {
    const p = sampleAt((k / 6) * TRACK_LEN + 620);
    ctx.save(); ctx.translate(p.x, p.y); ctx.rotate(p.ang);
    ctx.fillStyle = 'rgba(53,224,255,0.30)'; rr(-58, -64, 116, 128, 14); ctx.fill();
    ctx.strokeStyle = '#35e0ff'; ctx.lineWidth = 6;
    for (const dx of [-34, 0, 34]) {
      ctx.beginPath(); ctx.moveTo(dx - 16, -38); ctx.lineTo(dx + 18, 0); ctx.lineTo(dx - 16, 38); ctx.stroke();
    }
    ctx.restore();
  }
  // ink slicks
  for (const s of slicks) {
    ctx.fillStyle = 'rgba(18,16,38,0.88)';
    ctx.beginPath(); ctx.ellipse(s.x, s.y, 44, 30, 0.5, 0, TAU); ctx.fill();
    ctx.fillStyle = 'rgba(140,120,255,0.5)';
    ctx.beginPath(); ctx.ellipse(s.x - 12, s.y - 8, 17, 9, 0.5, 0, TAU); ctx.fill();
  }
  // pickup orbs
  for (const o of orbs) {
    if (o.taken > 0) continue;
    const bob = Math.sin(now * 3.4 + o.phase) * 6;
    ctx.fillStyle = 'rgba(0,0,0,0.25)'; ctx.beginPath(); ctx.ellipse(o.x, o.y + 24, 22, 8, 0, 0, TAU); ctx.fill();
    const og = ctx.createRadialGradient(o.x - 8, o.y + bob - 10, 4, o.x, o.y + bob, 30);
    og.addColorStop(0, '#ffffff'); og.addColorStop(0.45, '#7df3ff'); og.addColorStop(1, '#1c7ed6');
    ctx.fillStyle = og; ctx.beginPath(); ctx.arc(o.x, o.y + bob, 27, 0, TAU); ctx.fill();
    ctx.strokeStyle = 'rgba(255,255,255,0.9)'; ctx.lineWidth = 3; ctx.stroke();
    ctx.fillStyle = '#fff'; ctx.font = '900 30px system-ui, sans-serif';
    ctx.textAlign = 'center'; ctx.textBaseline = 'middle';
    ctx.fillText('?', o.x, o.y + bob + 1);
  }
}
function drawKart(k, now) {
  ctx.save(); ctx.translate(k.x, k.y);
  ctx.fillStyle = 'rgba(0,0,0,0.30)';
  ctx.beginPath(); ctx.ellipse(7, 13, 44, 27, k.ang, 0, TAU); ctx.fill();
  ctx.rotate(k.ang);
  // wheels
  ctx.fillStyle = '#161a22';
  for (const [wx, wy] of [[24, -27], [24, 27], [-26, -28], [-26, 28]]) { rr(wx - 13, wy - 8, 26, 16, 6); ctx.fill(); }
  // body
  const bg = ctx.createLinearGradient(-40, 0, 44, 0);
  bg.addColorStop(0, k.dark); bg.addColorStop(0.55, k.color); bg.addColorStop(1, k.color);
  ctx.fillStyle = bg;
  ctx.beginPath();
  ctx.moveTo(46, 0); ctx.quadraticCurveTo(40, -24, 8, -26); ctx.lineTo(-30, -24);
  ctx.quadraticCurveTo(-44, -14, -44, 0); ctx.quadraticCurveTo(-44, 14, -30, 24);
  ctx.lineTo(8, 26); ctx.quadraticCurveTo(40, 24, 46, 0); ctx.fill();
  ctx.strokeStyle = 'rgba(0,0,0,0.35)'; ctx.lineWidth = 3; ctx.stroke();
  // nose stripe + spoiler
  ctx.fillStyle = 'rgba(255,255,255,0.85)'; rr(8, -7, 34, 14, 7); ctx.fill();
  ctx.fillStyle = k.dark; rr(-50, -30, 13, 60, 5); ctx.fill();
  ctx.fillStyle = 'rgba(255,255,255,0.9)'; ctx.font = '900 17px system-ui, sans-serif';
  ctx.textAlign = 'center'; ctx.textBaseline = 'middle';
  ctx.save(); ctx.translate(-43, 0); ctx.rotate(Math.PI / 2); ctx.fillText(String(k.i + 1), 0, 1); ctx.restore();
  // seat + driver
  ctx.fillStyle = '#22304a'; rr(-26, -17, 30, 34, 10); ctx.fill();
  ctx.fillStyle = k.dark; ctx.beginPath(); ctx.arc(-8, 0, 15, 0, TAU); ctx.fill();
  ctx.fillStyle = k.helmet; ctx.beginPath(); ctx.arc(-8, 0, 14, 0, TAU); ctx.fill();
  ctx.fillStyle = 'rgba(255,255,255,0.9)'; rr(-1, -11, 9, 22, 4); ctx.fill();
  ctx.strokeStyle = '#161a22'; ctx.lineWidth = 5;
  ctx.beginPath(); ctx.arc(13, 0, 11, -1.2, 1.2); ctx.stroke();
  ctx.restore();
  if (k.isPlayer && shieldT > 0) {
    ctx.strokeStyle = 'rgba(125,243,255,0.95)'; ctx.lineWidth = 5;
    ctx.fillStyle = 'rgba(125,243,255,0.16)';
    ctx.beginPath(); ctx.arc(k.x, k.y, 62 + Math.sin(now * 6) * 4, 0, TAU); ctx.fill(); ctx.stroke();
  }
  // name plate
  ctx.font = '800 19px system-ui, sans-serif'; ctx.textAlign = 'center';
  const label = k.isPlayer ? '▼ YOU' : k.name;
  const w = ctx.measureText(label).width + 22;
  ctx.fillStyle = k.isPlayer ? 'rgba(255,210,63,0.95)' : 'rgba(10,24,40,0.72)';
  rr(k.x - w / 2, k.y - 82, w, 30, 15); ctx.fill();
  ctx.fillStyle = k.isPlayer ? '#22304a' : '#ffffff';
  ctx.textBaseline = 'middle'; ctx.fillText(label, k.x, k.y - 66);
}
function fmtTime(t) {
  const m = Math.floor(t / 60), s = t - m * 60;
  return m + ':' + s.toFixed(2).padStart(5, '0');
}
function drawHUD(now) {
  const pad = 22;
  // title on grid
  if (state === 'grid' || state === 'count') {
    ctx.textAlign = 'center';
    ctx.font = '900 ' + Math.round(clamp(W * 0.038, 34, 50)) + 'px system-ui, sans-serif';
    ctx.lineWidth = 10; ctx.strokeStyle = 'rgba(6,32,52,0.85)';
    ctx.strokeText('NEON HARBOR KARTS', W / 2, 72);
    const tg = ctx.createLinearGradient(0, 30, 0, 100);
    tg.addColorStop(0, '#ffe74c'); tg.addColorStop(1, '#ff9f45');
    ctx.fillStyle = tg; ctx.fillText('NEON HARBOR KARTS', W / 2, 72);
    ctx.font = '700 21px system-ui, sans-serif'; ctx.fillStyle = '#ffffff';
    ctx.fillText('8 karts · 3 laps · tide boosts, bubble shields & ink slicks', W / 2, 106);
  }
  // position + lap card
  ctx.fillStyle = 'rgba(6,32,52,0.92)'; rr(pad, pad, 268, 104, 18); ctx.fill();
  ctx.strokeStyle = 'rgba(255,255,255,0.35)'; ctx.lineWidth = 2; ctx.stroke();
  ctx.textAlign = 'left'; ctx.textBaseline = 'alphabetic';
  ctx.fillStyle = '#ffd23f'; ctx.font = '900 58px system-ui, sans-serif';
  ctx.fillText(playerPos() + (['', 'st', 'nd', 'rd'][playerPos()] || 'th'), pad + 20, pad + 62);
  ctx.fillStyle = '#ffffff'; ctx.font = '800 24px system-ui, sans-serif';
  ctx.fillText('LAP ' + playerLap() + '/' + LAPS, pad + 146, pad + 48);
  ctx.font = '700 20px system-ui, sans-serif'; ctx.fillStyle = '#bfe9ff';
  ctx.fillText(fmtTime(raceT), pad + 146, pad + 80);
  // item slot
  const ix = W - pad - 118;
  ctx.fillStyle = 'rgba(6,32,52,0.92)'; rr(ix, pad, 118, 104, 18); ctx.fill();
  ctx.strokeStyle = playerItem ? '#ffd23f' : 'rgba(255,255,255,0.35)'; ctx.lineWidth = 3; ctx.stroke();
  ctx.textAlign = 'center'; ctx.fillStyle = '#bfe9ff'; ctx.font = '800 16px system-ui, sans-serif';
  ctx.fillText('ITEM · SPACE', ix + 59, pad + 26);
  ctx.font = '900 44px system-ui, sans-serif';
  ctx.fillText(playerItem === 'boost' ? '≫' : playerItem === 'shield' ? '◯' : playerItem === 'ink' ? '●' : '—', ix + 59, pad + 78);
  ctx.font = '800 15px system-ui, sans-serif'; ctx.fillStyle = '#ffffff';
  ctx.fillText(playerItem ? playerItem.toUpperCase() : 'grab a ? orb', ix + 59, pad + 98);
  // speed
  ctx.textAlign = 'left'; ctx.fillStyle = 'rgba(6,32,52,0.92)';
  rr(pad, H - pad - 74, 210, 74, 16); ctx.fill();
  ctx.fillStyle = '#ffffff'; ctx.font = '900 42px system-ui, sans-serif';
  ctx.fillText(Math.round(Math.abs(karts[0].speed) * 0.32) + '', pad + 18, H - pad - 22);
  ctx.font = '800 18px system-ui, sans-serif'; ctx.fillStyle = '#bfe9ff';
  ctx.fillText('km/h', pad + 118, H - pad - 22);
  // minimap
  const mw = 230, mh = 176, mx = W - pad - mw, my = H - pad - mh;
  ctx.fillStyle = 'rgba(6,32,52,0.92)'; rr(mx, my, mw, mh, 16); ctx.fill();
  const sx = v => mx + 14 + (v / 2500) * (mw - 28), sy = v => my + 12 + (v / 1900) * (mh - 24);
  ctx.beginPath();
  SAMPLES.forEach((p, i) => i === 0 ? ctx.moveTo(sx(p.x), sy(p.y)) : ctx.lineTo(sx(p.x), sy(p.y)));
  ctx.closePath(); ctx.strokeStyle = '#e8e3d5'; ctx.lineWidth = 9; ctx.stroke();
  ctx.strokeStyle = '#39424f'; ctx.lineWidth = 5; ctx.stroke();
  for (const k of karts) {
    ctx.fillStyle = k.color; ctx.beginPath(); ctx.arc(sx(k.x), sy(k.y), k.isPlayer ? 7 : 5, 0, TAU); ctx.fill();
    ctx.strokeStyle = '#fff'; ctx.lineWidth = 2; ctx.stroke();
  }
  // standings strip
  ctx.textAlign = 'center'; ctx.font = '800 17px system-ui, sans-serif';
  const strip = standings().map((k, i) => (i + 1) + ' ' + k.name).join('   ');
  const sw = ctx.measureText(strip).width + 36;
  ctx.fillStyle = 'rgba(6,32,52,0.66)'; rr(W / 2 - sw / 2, H - 52, sw, 36, 18); ctx.fill();
  ctx.fillStyle = '#ffffff'; ctx.fillText(strip, W / 2, H - 28);
  // center messages
  if (state === 'count') {
    const n = Math.ceil(countT - 0.6);
    ctx.font = '900 118px system-ui, sans-serif'; ctx.textAlign = 'center';
    ctx.lineWidth = 16; ctx.strokeStyle = 'rgba(6,32,52,0.9)';
    const label = countT > 0.6 ? String(clamp(n, 1, 3)) : 'GO!';
    ctx.strokeText(label, W / 2, H * 0.34);
    ctx.fillStyle = label === 'GO!' ? '#6bf178' : '#ffd23f';
    ctx.fillText(label, W / 2, H * 0.34);
  } else if (messageT > 0 && message) {
    ctx.font = '900 44px system-ui, sans-serif'; ctx.textAlign = 'center';
    ctx.lineWidth = 9; ctx.strokeStyle = 'rgba(6,32,52,0.9)';
    ctx.strokeText(message, W / 2, 176); ctx.fillStyle = '#ffffff'; ctx.fillText(message, W / 2, 176);
  }
  if (state === 'grid') {
    ctx.font = '800 25px system-ui, sans-serif'; ctx.textAlign = 'center';
    ctx.fillStyle = 'rgba(6,32,52,0.82)'; rr(W / 2 - 330, H - 150, 660, 58, 29); ctx.fill();
    ctx.fillStyle = '#ffffff';
    ctx.fillText('ENTER / CLICK to race · ↑ drive · ← → steer · SPACE item', W / 2, H - 113);
  }
  if (paused) {
    ctx.fillStyle = 'rgba(4,20,36,0.55)'; ctx.fillRect(0, 0, W, H);
    ctx.fillStyle = '#fff'; ctx.font = '900 64px system-ui, sans-serif'; ctx.textAlign = 'center';
    ctx.fillText('PAUSED', W / 2, H / 2);
  }
  if (state === 'finish') drawFinish();
}
function drawFinish() {
  const place = finishOrder.findIndex(f => f.kart.isPlayer) + 1 || 1;
  const bw = Math.min(560, W - 60), bh = 470, bx = W / 2 - bw / 2, by = H / 2 - bh / 2 + 26;
  ctx.fillStyle = 'rgba(6,32,52,0.88)'; rr(bx, by, bw, bh, 26); ctx.fill();
  ctx.strokeStyle = '#ffd23f'; ctx.lineWidth = 4; ctx.stroke();
  ctx.textAlign = 'center';
  ctx.font = '900 58px system-ui, sans-serif'; ctx.fillStyle = '#ffd23f';
  ctx.fillText(place === 1 ? '🏆 YOU WIN!' : 'FINISHED ' + place + (['', 'st', 'nd', 'rd'][place] || 'th'), W / 2, by + 78);
  ctx.font = '700 21px system-ui, sans-serif'; ctx.fillStyle = '#bfe9ff';
  ctx.fillText('Neon Harbor Grand Prix · 3 laps · your time ' + fmtTime(raceT), W / 2, by + 114);
  const rows = standings().map(k => finishOrder.find(f => f.kart === k) || { kart: k, t: null });
  rows.slice(0, 8).forEach((f, i) => {
    const y = by + 162 + i * 34;
    if (f.kart.isPlayer) { ctx.fillStyle = 'rgba(255,210,63,0.22)'; rr(bx + 34, y - 25, bw - 68, 32, 10); ctx.fill(); }
    ctx.fillStyle = f.kart.color; ctx.beginPath(); ctx.arc(bx + 72, y - 8, 11, 0, TAU); ctx.fill();
    ctx.textAlign = 'left'; ctx.font = '900 22px system-ui, sans-serif'; ctx.fillStyle = '#ffffff';
    ctx.fillText((i + 1) + '.  ' + f.kart.name, bx + 98, y);
    ctx.textAlign = 'right'; ctx.font = '700 20px system-ui, sans-serif'; ctx.fillStyle = '#bfe9ff';
    ctx.fillText(f.t === null ? 'still racing' : fmtTime(f.t), bx + bw - 52, y);
    ctx.textAlign = 'center';
  });
  for (let i = 0; i < 70; i++) {
    ctx.fillStyle = ['#ffd23f', '#ff5964', '#35a7ff', '#6bf178'][i % 4];
    const cx = bx - 90 + ((i * 137) % (bw + 180)), cy = by - 40 + ((i * 89) % (bh + 60));
    ctx.save(); ctx.translate(cx, cy); ctx.rotate(i * 1.3); ctx.fillRect(-6, -3, 12, 6); ctx.restore();
  }
  ctx.font = '800 21px system-ui, sans-serif'; ctx.fillStyle = '#ffffff';
  ctx.fillText('ENTER to race again', W / 2, by + bh - 26);
}
function draw(now) {
  ctx.setTransform(DPR, 0, 0, DPR, 0, 0);
  ctx.fillStyle = '#083f63'; ctx.fillRect(0, 0, W, H);
  ctx.save();
  ctx.translate(W / 2, H / 2); ctx.scale(cam.zoom, cam.zoom); ctx.translate(-cam.x, -cam.y);
  drawWorld(now);
  for (const p of particles) {
    ctx.globalAlpha = clamp(p.life / p.max, 0, 1);
    ctx.fillStyle = p.color;
    if (p.confetti) ctx.fillRect(p.x, p.y, p.size, p.size * 0.55);
    else { ctx.beginPath(); ctx.arc(p.x, p.y, p.size, 0, TAU); ctx.fill(); }
  }
  ctx.globalAlpha = 1;
  for (const k of [...karts].sort((a, b) => a.y - b.y)) drawKart(k, now);
  ctx.restore();
  drawHUD(now);
}
let last = performance.now();
function frame(t) {
  const dt = clamp((t - last) / 1000, 0, 0.05); last = t;
  if (!shot) update(dt); draw(t / 1000);
  requestAnimationFrame(frame);
}
requestAnimationFrame(frame);
