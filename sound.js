/* sound.js: the soundtrack, the ambience and the effects. Everything is synthesized in the
   browser with Web Audio; there are no audio files.

   Music. A generative piece that never repeats exactly: a drone pad and a soft piano (the
   ambient-game part), electric-piano chords, a round bass, a lazy swung beat and a high
   portamento lead (the West Coast part). Scenes share one key, so they cross-fade into each
   other as you move: sun (neighbourhoods), city (dense blocks), canyon (hills and trails),
   beach (surf guitar) and night (slow arpeggios). How much of the band plays follows how fast
   you move. A few live scenes (rock, jazz, orchestra, organ) play inside venues.

   Ambience. Surf near the ocean, wind up high, traffic near busy streets, birds by day and
   crickets by night, a crowd inside a stadium.

   Effects. Footsteps, the camera shutter, the secret chime, and so on: DVSound.fx(name).

   The page drives it with DVSound.scene({...}) a few times a second. makeEngine(ctx) builds the
   whole graph on any BaseAudioContext, so tests can render it offline and measure it. */
(function () {
'use strict';

const mtof = (m) => 440 * Math.pow(2, (m - 69) / 12);
const cl = (v, a, b) => v < a ? a : v > b ? b : v;
function rng(s) { return () => { s = s + 0x6D2B79F5 | 0; let t = Math.imul(s ^ s >>> 15, 1 | s); t = t + Math.imul(t ^ t >>> 7, 61 | t) ^ t; return ((t ^ t >>> 14) >>> 0) / 4294967296; }; }

/* chord tones, in semitones above the root */
const CH = {
  maj: [0, 4, 7], min: [0, 3, 7], maj7: [0, 4, 7, 11], maj9: [0, 4, 7, 11, 14], add9: [0, 4, 7, 14], '69': [0, 4, 7, 9, 14],
  m7: [0, 3, 7, 10], m9: [0, 3, 7, 10, 14], '9sus': [0, 5, 7, 10, 14], '13sus': [0, 5, 7, 10, 14, 21],
  '7': [0, 4, 7, 10], '7#9': [0, 4, 7, 10, 15], '5': [0, 7, 12], '9': [0, 4, 7, 10, 14], '13': [0, 4, 10, 14, 21]
};
const PENT = [0, 2, 4, 7, 9];                    // major pentatonic of the key = minor pentatonic of its relative minor
const BLUES = [0, 3, 5, 6, 7, 10];               // for the jazz and rock scenes, from the scene's own root

/* Scenes. Roots are semitones above the key's tonic (D to begin with): 0 D, 2 E, 4 F#, 5 G, 7 A, 9 B.
   prog: [root, chord, bars]; K S H: kick, snare and hat rows over a bar of sixteenths ('x' hit, 'o' soft). */
const SCENES = {
  sun: {bpm: 88, swing: 0.58, prog: [[0, 'maj9', 2], [9, 'm9', 2], [5, 'maj9', 2], [7, '13sus', 2]],
    alt: [[5, 'maj9', 2], [4, 'm7', 2], [2, 'm9', 2], [7, '9sus', 2]],
    K: ['x......x..x.....', 'x.....x...x..x..'], S: '....x.......x...', H: 'x.o.x.o.x.o.x.o.', ghost: 0.22,
    bass: 'bounce', keys: 'stab', piano: 0.9, lead: 'whistle', mix: {pad: 0.8, piano: 1, keys: 0.9, bass: 0.9, drums: 0.8, lead: 0.8, arp: 0, gtr: 0, drone: 0.7}},
  city: {bpm: 92, swing: 0.6, prog: [[9, 'm9', 2], [2, 'm9', 2], [9, 'm9', 2], [5, 'maj7', 1], [4, '7#9', 1]],
    K: ['x..x....x.x.....', 'x..x...x..x...x.'], S: '....x.......x...', H: 'xoxoxoxoxoxoxoxo', ghost: 0, clap: true, tick: '..x...x...x...x.',
    bass: 'funk', keys: 'funk', piano: 0.35, lead: 'whistle', mix: {pad: 0.6, piano: 0.6, keys: 1, bass: 1.1, drums: 1, lead: 0.5, arp: 0, gtr: 0, drone: 0.4}},
  canyon: {bpm: 72, swing: 0.5, prog: [[0, 'add9', 4], [5, 'maj7', 4], [9, 'm7', 4], [5, 'add9', 4]],
    K: [''], S: '', H: '', ghost: 0, bass: 'none', keys: 'none', piano: 1.2, lead: 'none',
    mix: {pad: 1, piano: 1.15, keys: 0, bass: 0, drums: 0, lead: 0, arp: 0, gtr: 0, drone: 1}},
  beach: {bpm: 98, swing: 0.5, prog: [[9, 'min', 1], [7, 'maj', 1], [5, 'maj', 1], [4, 'maj', 1], [9, 'min', 1], [7, 'maj', 1], [5, 'maj7', 1], [4, '7', 1]],
    K: ['x.......x.x.....'], S: '....x.x.....x...', H: 'x.x.x.x.x.x.x.x.', ghost: 0, ride: true,
    bass: 'surf', keys: 'none', piano: 0.3, lead: 'gtr', mix: {pad: 0.55, piano: 0.5, keys: 0, bass: 0.9, drums: 0.75, lead: 0, arp: 0, gtr: 1, drone: 0.5}},
  night: {bpm: 84, swing: 0.5, prog: [[9, 'm9', 2], [5, 'maj7', 2], [0, 'maj9', 2], [7, '69', 2]],
    K: ['x...x...x...x...'], S: '....x.......x...', H: '..x...x...x...x.', ghost: 0, soft: true,
    bass: 'pulse', keys: 'none', piano: 0.5, lead: 'whistle', mix: {pad: 0.9, piano: 0.7, keys: 0, bass: 0.9, drums: 0.6, lead: 0.5, arp: 1, gtr: 0, drone: 0.8}},
  /* live scenes, played inside venues */
  rock: {bpm: 132, swing: 0.5, live: true, prog: [[9, '5', 2], [5, '5', 2], [0, '5', 2], [7, '5', 2]],
    K: ['x.....x.x.......', 'x.....x.x.....x.'], S: '....x.......x...', H: 'x.x.x.x.x.x.x.x.', ghost: 0, loud: true,
    bass: 'eights', keys: 'none', piano: 0, lead: 'solo', mix: {pad: 0, piano: 0, keys: 0, bass: 0.8, drums: 1.25, lead: 0.9, arp: 0, gtr: 0, drone: 0, crunch: 1}},
  jazz: {bpm: 138, swing: 0.66, live: true, prog: [[2, 'm9', 1], [7, '13', 1], [0, 'maj9', 1], [9, 'm7', 1]],
    K: ['x...............'], S: '', H: '', ghost: 0, jazz: true,
    bass: 'walk', keys: 'comp', piano: 0, lead: 'horn', mix: {pad: 0, piano: 0, keys: 1.2, bass: 0.65, drums: 1.6, lead: 0.9, arp: 0, gtr: 0, drone: 0}},
  orch: {bpm: 66, swing: 0.5, live: true, prog: [[0, 'maj', 2], [9, 'min', 2], [5, 'maj7', 2], [7, '9sus', 2]],
    K: [''], S: '', H: '', ghost: 0, bass: 'none', keys: 'none', piano: 0, lead: 'horn', timp: true,
    mix: {pad: 1.5, piano: 0, keys: 0, bass: 0, drums: 0.7, lead: 0.8, arp: 0, gtr: 0, drone: 0.6, strings: 1}},
  organ: {bpm: 108, swing: 0.5, live: true, prog: [[0, 'maj', 1], [5, 'maj', 1], [7, 'maj', 1], [0, 'maj', 1]],
    K: [''], S: '', H: '', ghost: 0, bass: 'none', keys: 'organ', piano: 0, lead: 'none',
    mix: {pad: 0, piano: 0, keys: 3, bass: 0, drums: 0, lead: 0, arp: 0, gtr: 0, drone: 0}}
};
const LAYERS = ['pad', 'piano', 'keys', 'bass', 'drums', 'lead', 'arp', 'gtr', 'drone', 'crunch'];
/* bus levels, set by measuring offline renders (tests/sound.py) */
const LEVEL = {pad: 0.3, piano: 0.44, keys: 0.2, bass: 0.25, drums: 0.42, lead: 0.27, arp: 0.22, gtr: 0.36, drone: 0.16, crunch: 0.14};
/* how much of the band plays at an intensity (0 standing about ... 1 moving fast): [starts at, full at] */
const GATE = {pad: [0, 0], piano: [0, 0], drone: [0, 0], keys: [0.18, 0.38], bass: [0.3, 0.48], drums: [0.42, 0.62], lead: [0.55, 0.75], arp: [0.1, 0.3], gtr: [0.3, 0.5], crunch: [0, 0]};

function makeEngine(ctx, seed) {
  const R = rng(seed || 20261203), sr = ctx.sampleRate;
  const E = {ctx, musicOn: true, sfxOn: true};
  const G = (v) => { const g = ctx.createGain(); g.gain.value = v; return g; };

  /* ---------------------------------------------------------------- buffers */
  function noiseBuffer(sec, brown) {
    const n = Math.floor(sr * sec), b = ctx.createBuffer(1, n, sr), d = b.getChannelData(0);
    let last = 0;
    for (let i = 0; i < n; i++) {
      const w = R() * 2 - 1;
      if (brown) { last = (last + 0.02 * w) / 1.02; d[i] = last * 3.5; } else d[i] = w;
    }
    // close the loop: fade the last 50 ms into the first
    const f = Math.floor(sr * 0.05);
    for (let i = 0; i < f; i++) { const k = i / f; d[n - f + i] = d[n - f + i] * (1 - k) + d[i] * k; }
    return b;
  }
  function reverbBuffer(sec, tau) {
    const n = Math.floor(sr * sec), b = ctx.createBuffer(2, n, sr);
    for (let c = 0; c < 2; c++) {
      const d = b.getChannelData(c);
      let lp = 0;
      for (let i = 0; i < n; i++) {
        const t = i / sr, a = Math.min(0.92, 0.25 + t * 0.5);        // the tail darkens as it decays
        lp = lp * a + (R() * 2 - 1) * (1 - a);
        d[i] = lp * Math.exp(-t / tau) * (t < 0.012 ? t / 0.012 : 1);
      }
    }
    return b;
  }
  /* a crowd, as many voices would sum: noise shaped into a roar, with slow swells */
  function crowdBuffer(sec) {
    const n = Math.floor(sr * sec), b = ctx.createBuffer(2, n, sr);
    for (let c = 0; c < 2; c++) {
      const d = b.getChannelData(c);
      let l1 = 0, l2 = 0, h1 = 0;
      for (let i = 0; i < n; i++) {
        const w = R() * 2 - 1;
        l1 += (w - l1) * 0.22; l2 += (l1 - l2) * 0.22; h1 += (l2 - h1) * 0.02;       // a band around 0.5 to 2.5 kHz
        const sw = 0.75 + 0.25 * Math.sin(2 * Math.PI * (i / n) * 3 + c) * Math.sin(2 * Math.PI * (i / n) * 7 + 1.3 * c);
        d[i] = (l2 - h1) * 3.2 * sw;
      }
      const f = Math.floor(sr * 0.1);
      for (let i = 0; i < f; i++) { const k = i / f; d[n - f + i] = d[n - f + i] * (1 - k) + d[i] * k; }
    }
    return b;
  }
  /* applause: thousands of single claps, each a few milliseconds of bright noise */
  function clapBuffer(sec, rate) {
    const n = Math.floor(sr * sec), b = ctx.createBuffer(2, n, sr);
    for (let c = 0; c < 2; c++) {
      const d = b.getChannelData(c), claps = Math.floor(sec * rate);
      for (let k = 0; k < claps; k++) {
        const at = Math.floor(R() * (n - 600)), len = 180 + Math.floor(R() * 260), amp = 0.25 + R() * 0.6;
        let lp = 0;
        for (let i = 0; i < len; i++) { const w = R() * 2 - 1; lp += (w - lp) * 0.45; d[at + i] += (w - lp) * amp * Math.exp(-i / (len * 0.28)); }
      }
      const f = Math.floor(sr * 0.08);
      for (let i = 0; i < f; i++) { const k = i / f; d[n - f + i] = d[n - f + i] * (1 - k) + d[i] * k; }
    }
    return b;
  }
  /* a room laughing: a few dozen voices, each a run of "ha" syllables falling in pitch */
  function laughBuffer(sec, voices) {
    const n = Math.floor(sr * sec), b = ctx.createBuffer(2, n, sr);
    for (let v = 0; v < voices; v++) {
      const c = v & 1, d = b.getChannelData(c);
      let f0 = 150 + R() * 260, at = R() * 0.55 * sec, amp = 0.05 + R() * 0.07;
      const syl = 3 + Math.floor(R() * 6), gap = 0.15 + R() * 0.07, form = 650 + R() * 500;
      for (let s = 0; s < syl; s++) {
        const i0 = Math.floor(at * sr), len = Math.floor((0.07 + R() * 0.05) * sr);
        let ph = 0, low = 0, band = 0;
        const kf = 2 * Math.sin(Math.PI * form / sr);
        for (let i = 0; i < len && i0 + i < n; i++) {
          const e = Math.sin(Math.PI * i / len), f = f0 * (1 - 0.12 * i / len);
          ph += f / sr; if (ph > 1) ph -= 1;
          const src = (ph < 0.35 ? 1 : -0.5) * 0.7 + (R() * 2 - 1) * 0.5;      // a glottal pulse with breath on it
          low += kf * band; band += kf * (src - low - 0.5 * band);              // a formant
          d[i0 + i] += band * e * amp;
        }
        at += gap; f0 *= 0.94; amp *= 0.88;
      }
    }
    return b;
  }
  const noise = noiseBuffer(2.5, false), brown = noiseBuffer(3, true);
  let crowdB = null, clapB = null, laughB = null;

  /* ---------------------------------------------------------------- graph */
  const out = G(0.9), comp = ctx.createDynamicsCompressor();
  comp.threshold.value = -15; comp.knee.value = 10; comp.ratio.value = 3.5; comp.attack.value = 0.008; comp.release.value = 0.22;
  const pre = G(1);
  pre.connect(comp); comp.connect(out); out.connect(ctx.destination);
  const musicBus = G(0.6), ambBus = G(1), sfxBus = G(1), warm = ctx.createBiquadFilter(), rumble = ctx.createBiquadFilter();
  warm.type = 'lowpass'; warm.frequency.value = 9500; warm.Q.value = 0.3;
  rumble.type = 'highpass'; rumble.frequency.value = 32;
  musicBus.connect(warm); warm.connect(rumble); rumble.connect(pre);
  ambBus.connect(pre); sfxBus.connect(pre);
  // a hall and a dotted-eighth echo that the layers send to
  const rev = ctx.createConvolver(), revIn = G(1), revOut = G(0.55);
  rev.buffer = reverbBuffer(2.4, 0.5);
  revIn.connect(rev); rev.connect(revOut); revOut.connect(musicBus);
  const dly = ctx.createDelay(1.5), dlyIn = G(1), dlyFb = G(0.36), dlyLp = ctx.createBiquadFilter(), dlyOut = G(0.5);
  dlyLp.type = 'lowpass'; dlyLp.frequency.value = 2300;
  dlyIn.connect(dly); dly.connect(dlyLp); dlyLp.connect(dlyFb); dlyFb.connect(dly); dlyLp.connect(dlyOut); dlyOut.connect(musicBus); dlyOut.connect(revIn);
  // tape wow: every pitched voice drifts a few cents together
  const wow = ctx.createOscillator(), wowG = G(3.5);
  wow.frequency.value = 0.43; wow.connect(wowG); wow.start();
  const bus = {};
  const SEND = {pad: [0.5, 0], piano: [0.42, 0.3], keys: [0.22, 0.12], bass: [0, 0], drums: [0.1, 0], lead: [0.3, 0.42], arp: [0.2, 0.3], gtr: [0.55, 0.25], drone: [0.3, 0], crunch: [0.12, 0]};
  for (const k of LAYERS) {
    const g = G(0);
    bus[k] = g;
    g.connect(musicBus);
    if (SEND[k][0]) { const s = G(SEND[k][0]); g.connect(s); s.connect(revIn); }
    if (SEND[k][1]) { const s = G(SEND[k][1]); g.connect(s); s.connect(dlyIn); }
  }
  // the electric piano sways between the speakers; the surf guitar trembles; the arpeggio opens and closes
  const keysIn = G(1), gtrIn = G(1), arpIn = ctx.createBiquadFilter(), padIn = ctx.createBiquadFilter(), crunchIn = ctx.createWaveShaper(), crunchLp = ctx.createBiquadFilter();
  if (ctx.createStereoPanner) {
    const pan = ctx.createStereoPanner(), lfo = ctx.createOscillator(), lg = G(0.45);
    lfo.frequency.value = 3.8; lfo.connect(lg); lg.connect(pan.pan); lfo.start();
    keysIn.connect(pan); pan.connect(bus.keys);
  } else keysIn.connect(bus.keys);
  { const tr = G(0.72), lfo = ctx.createOscillator(), lg = G(0.28); lfo.frequency.value = 6.1; lfo.connect(lg); lg.connect(tr.gain); lfo.start(); gtrIn.connect(tr); tr.connect(bus.gtr); }
  arpIn.type = 'lowpass'; arpIn.frequency.value = 1100; arpIn.Q.value = 4;
  { const lfo = ctx.createOscillator(), lg = G(650); lfo.frequency.value = 0.07; lfo.connect(lg); lg.connect(arpIn.frequency); lfo.start(); }
  arpIn.connect(bus.arp);
  padIn.type = 'lowpass'; padIn.frequency.value = 1150; padIn.Q.value = 0.4;
  { const lfo = ctx.createOscillator(), lg = G(320); lfo.frequency.value = 0.05; lfo.connect(lg); lg.connect(padIn.frequency); lfo.start(); }
  padIn.connect(bus.pad);
  { const n = 1024, curve = new Float32Array(n); for (let i = 0; i < n; i++) { const x = i / (n - 1) * 2 - 1; curve[i] = Math.tanh(5 * x); } crunchIn.curve = curve; }
  crunchLp.type = 'lowpass'; crunchLp.frequency.value = 3400; crunchLp.Q.value = 0.7;
  crunchIn.connect(crunchLp); crunchLp.connect(bus.crunch);
  // the pad and the arpeggio duck under the kick at night
  const duck = G(1);
  bus.pad.disconnect(); bus.pad.connect(duck); duck.connect(musicBus); { const s = G(SEND.pad[0]); duck.connect(s); s.connect(revIn); }

  /* ---------------------------------------------------------------- voices */
  function osc(type, f, t, stopAt) {
    const o = ctx.createOscillator();
    o.type = type; o.frequency.value = f;
    wowG.connect(o.detune);
    o.start(t); o.stop(stopAt);
    return o;
  }
  function burst(buf, t, dur, dest, rate) {
    const s = ctx.createBufferSource();
    s.buffer = buf; s.loop = true;
    if (rate) s.playbackRate.value = rate;
    s.connect(dest);
    s.start(t, R() * (buf.duration - 0.1)); s.stop(t + dur);
    return s;
  }
  // a soft piano: a triangle and a sine a hair apart (two strings), two more partials, a dark felt hammer
  function vPiano(t, m, vel, hold) {
    const f = mtof(m), tau = cl(1.5 * Math.pow(2, -(m - 60) / 26), 0.35, 2.2), end = t + hold + 1.6;
    const g = G(0), lp = ctx.createBiquadFilter();
    lp.type = 'lowpass'; lp.Q.value = 0.5;
    lp.frequency.setValueAtTime(Math.min(10000, f * 3 + 2000 + 5000 * vel), t); lp.frequency.setTargetAtTime(Math.min(5000, f * 2 + 700), t + 0.01, 0.4);
    const parts = [['triangle', 1, 0.55], ['sine', 1.0028, 0.42], ['sine', 2.001, 0.2], ['sine', 3.004, 0.07]];
    for (const [ty, k, a] of parts) { const o = osc(ty, f * k, t, end), og = G(a); o.connect(og); og.connect(g); }
    g.gain.setValueAtTime(0, t); g.gain.linearRampToValueAtTime(vel, t + 0.006);
    g.gain.setTargetAtTime(vel * 0.04, t + 0.006, tau); g.gain.setTargetAtTime(0, t + hold, 0.22);
    g.connect(lp); lp.connect(bus.piano);
  }
  // an electric piano: a sine bent by another at its own pitch, harder when struck harder
  function vKeys(t, m, vel, hold) {
    const f = mtof(m), end = t + hold + 0.9;
    const car = osc('sine', f, t, end), mod = osc('sine', f, t, end), mg = G(0), g = G(0);
    mg.gain.setValueAtTime(f * (0.5 + 2.4 * vel), t); mg.gain.setTargetAtTime(f * 0.22, t, 0.16);
    mod.connect(mg); mg.connect(car.frequency);
    g.gain.setValueAtTime(0, t); g.gain.linearRampToValueAtTime(vel, t + 0.004);
    g.gain.setTargetAtTime(vel * 0.25, t + 0.004, 0.55); g.gain.setTargetAtTime(0, t + hold, 0.1);
    car.connect(g); g.connect(keysIn);
  }
  // a ballpark organ: drawbars
  function vOrgan(t, m, vel, hold) {
    const f = mtof(m), end = t + hold + 0.2, g = G(0);
    for (const [k, a] of [[0.5, 0.5], [1, 1], [2, 0.6], [3, 0.3], [4, 0.2]]) { const o = osc('sine', f * k, t, end), og = G(a * 0.4); o.connect(og); og.connect(g); }
    g.gain.setValueAtTime(0, t); g.gain.linearRampToValueAtTime(vel, t + 0.012); g.gain.setTargetAtTime(0, t + hold, 0.03);
    g.connect(keysIn);
  }
  // a chord of saws under a slow filter: the drone that holds everything together
  function vPad(t, notes, hold, vel, att) {
    const end = t + hold + 4, g = G(0), a = att || 1.1;
    for (const m of notes) for (const det of [-7, 7]) {
      const o = osc('sawtooth', mtof(m), t, end), og = G(m < 52 ? 0.5 : 0.34);
      o.detune.value = det + (R() - 0.5) * 3;
      o.connect(og); og.connect(g);
    }
    g.gain.setValueAtTime(0, t); g.gain.linearRampToValueAtTime(vel, t + a);
    g.gain.setTargetAtTime(0, t + hold, 0.9);
    g.connect(padIn);
  }
  // a round bass: a filtered saw over a sine, sliding into the note
  function vBass(t, m, vel, hold, from, bright) {
    const f = mtof(m), end = t + hold + 0.25;
    const s = osc('sawtooth', f, t, end), sub = osc('sine', f, t, end), up = osc('triangle', f * 2, t, end), lp = ctx.createBiquadFilter(), g = G(0), sg = G(0.4), ug = G(0.34);
    if (from) for (const [o, k] of [[s, 1], [sub, 1], [up, 2]]) { o.frequency.setValueAtTime(mtof(from) * k, t); o.frequency.exponentialRampToValueAtTime(f * k, t + 0.07); }
    lp.type = 'lowpass'; lp.Q.value = 2.2;
    lp.frequency.setValueAtTime((bright || 1) * 1100, t); lp.frequency.setTargetAtTime((bright || 1) * 340, t, 0.12);
    s.connect(lp); lp.connect(g); sub.connect(sg); sg.connect(g); up.connect(ug); ug.connect(g);
    g.gain.setValueAtTime(0, t); g.gain.linearRampToValueAtTime(vel, t + 0.008);
    g.gain.setTargetAtTime(vel * 0.7, t + 0.01, 0.2); g.gain.setTargetAtTime(0, t + hold, 0.04);
    g.connect(bus.bass);
  }
  // one phrase on one oscillator, sliding from note to note: [[midi, start, length], ...] in seconds from t
  function vGlide(t, notes, vel, kind) {
    if (!notes.length) return;
    const last = notes[notes.length - 1], end = t + last[1] + last[2] + 0.5;
    const o = osc(kind === 'whistle' ? 'sine' : 'sawtooth', mtof(notes[0][0]), t + notes[0][1], end), g = G(0), lp = ctx.createBiquadFilter();
    const vib = ctx.createOscillator(), vg = G(kind === 'horn' ? 5 : 9);
    vib.frequency.value = kind === 'whine' ? 5.6 : 5; vib.connect(vg); vg.connect(o.detune); vib.start(t); vib.stop(end);
    lp.type = 'lowpass'; lp.frequency.value = kind === 'whine' ? 2300 : kind === 'horn' ? 1500 : kind === 'solo' ? 3200 : 6000; lp.Q.value = kind === 'whine' ? 5 : 1;
    const peak = kind === 'whistle' ? vel : vel * 0.6;
    g.gain.setValueAtTime(0, t);
    for (let i = 0; i < notes.length; i++) {
      const [m, at, len] = notes[i], t0 = t + at;
      if (i) o.frequency.setTargetAtTime(mtof(m), t0, kind === 'horn' ? 0.012 : 0.035);
      g.gain.setTargetAtTime(peak, t0, kind === 'horn' ? 0.03 : 0.02);
      const gap = i + 1 < notes.length ? notes[i + 1][1] - (at + len) : 1;
      if (gap > 0.06) g.gain.setTargetAtTime(0, t0 + len, kind === 'horn' ? 0.05 : 0.09);
    }
    o.connect(lp); lp.connect(g);
    if (kind === 'solo') g.connect(crunchIn); else g.connect(bus.lead);
  }
  // a plucked, twanging string for the surf guitar
  function vPluck(t, m, vel, hold) {
    const f = mtof(m), end = t + hold + 0.8, g = G(0), lp = ctx.createBiquadFilter();
    const a = osc('sawtooth', f, t, end), b = osc('square', f, t, end), bg = G(0.3);
    for (const o of [a, b]) { o.frequency.setValueAtTime(f * 1.014, t); o.frequency.setTargetAtTime(f, t, 0.012); }
    lp.type = 'lowpass'; lp.Q.value = 2.5;
    lp.frequency.setValueAtTime(5200, t); lp.frequency.setTargetAtTime(900, t, 0.09);
    a.connect(lp); b.connect(bg); bg.connect(lp); lp.connect(g);
    g.gain.setValueAtTime(0, t); g.gain.linearRampToValueAtTime(vel, t + 0.003);
    g.gain.setTargetAtTime(vel * 0.1, t + 0.003, 0.3); g.gain.setTargetAtTime(0, t + hold, 0.08);
    g.connect(gtrIn);
  }
  function vArp(t, m, vel, len) {
    const f = mtof(m), end = t + len + 0.3, o = osc('sawtooth', f, t, end), o2 = osc('square', f * 1.005, t, end), g = G(0), g2 = G(0.4);
    o.connect(g); o2.connect(g2); g2.connect(g);
    g.gain.setValueAtTime(0, t); g.gain.linearRampToValueAtTime(vel, t + 0.004); g.gain.setTargetAtTime(0, t + 0.01, len * 0.5);
    g.connect(arpIn);
  }
  // power chords through the fuzz
  function vCrunch(t, notes, vel, hold) {
    const end = t + hold + 0.2, g = G(0);
    for (const m of notes) { const o = osc('sawtooth', mtof(m), t, end), og = G(0.3); o.connect(og); og.connect(g); }
    g.gain.setValueAtTime(0, t); g.gain.linearRampToValueAtTime(vel, t + 0.005); g.gain.setTargetAtTime(vel * 0.6, t + 0.01, 0.2); g.gain.setTargetAtTime(0, t + hold, 0.03);
    g.connect(crunchIn);
  }
  // drums
  function dKick(t, vel, soft) {
    const o = ctx.createOscillator(), g = G(0);
    o.frequency.setValueAtTime(soft ? 110 : 165, t); o.frequency.exponentialRampToValueAtTime(50, t + 0.1);
    g.gain.setValueAtTime(vel, t); g.gain.setTargetAtTime(0, t + 0.02, soft ? 0.09 : 0.075);
    o.connect(g); g.connect(bus.drums); o.start(t); o.stop(t + 0.6);
    if (!soft) { const c = G(vel * 0.25), hp = ctx.createBiquadFilter(); hp.type = 'highpass'; hp.frequency.value = 2500; c.gain.setTargetAtTime(0, t, 0.004); burst(noise, t, 0.03, hp); hp.connect(c); c.connect(bus.drums); }
  }
  function dSnare(t, vel, soft) {
    const bp = ctx.createBiquadFilter(), g = G(0), o = ctx.createOscillator(), og = G(0);
    bp.type = 'bandpass'; bp.frequency.value = soft ? 1500 : 1900; bp.Q.value = 0.7;
    g.gain.setValueAtTime(vel, t); g.gain.setTargetAtTime(0, t + 0.01, soft ? 0.07 : 0.055);
    burst(noise, t, 0.4, bp); bp.connect(g); g.connect(bus.drums);
    o.type = 'triangle'; o.frequency.setValueAtTime(205, t); o.frequency.exponentialRampToValueAtTime(160, t + 0.07);
    og.gain.setValueAtTime(vel * 0.55, t); og.gain.setTargetAtTime(0, t + 0.005, 0.035);
    o.connect(og); og.connect(bus.drums); o.start(t); o.stop(t + 0.3);
  }
  function dClap(t, vel) {
    const bp = ctx.createBiquadFilter(), g = G(0);
    bp.type = 'bandpass'; bp.frequency.value = 1250; bp.Q.value = 1.3;
    for (const d of [0, 0.011, 0.023]) { g.gain.setValueAtTime(vel, t + d); g.gain.setTargetAtTime(vel * 0.2, t + d + 0.001, 0.004); }
    g.gain.setTargetAtTime(0, t + 0.03, 0.06);
    burst(noise, t, 0.4, bp); bp.connect(g); g.connect(bus.drums);
  }
  function dHat(t, vel, open) {
    const hp = ctx.createBiquadFilter(), g = G(0);
    hp.type = 'highpass'; hp.frequency.value = open === 2 ? 5200 : 7800;
    g.gain.setValueAtTime(vel, t); g.gain.setTargetAtTime(0, t + 0.002, open === 2 ? 0.16 : open ? 0.07 : 0.013);
    burst(noise, t, open ? 0.9 : 0.12, hp); hp.connect(g); g.connect(bus.drums);
  }
  function dTick(t, vel, f) {
    const o = ctx.createOscillator(), g = G(0);
    o.type = 'triangle'; o.frequency.value = f || 1250;
    g.gain.setValueAtTime(vel, t); g.gain.setTargetAtTime(0, t + 0.002, 0.012);
    o.connect(g); g.connect(bus.drums); o.start(t); o.stop(t + 0.12);
  }
  function dTom(t, vel, f) {
    const o = ctx.createOscillator(), g = G(0);
    o.frequency.setValueAtTime(f * 1.5, t); o.frequency.exponentialRampToValueAtTime(f, t + 0.06);
    g.gain.setValueAtTime(vel, t); g.gain.setTargetAtTime(0, t + 0.02, 0.12);
    o.connect(g); g.connect(bus.drums); o.start(t); o.stop(t + 0.8);
  }

  /* ---------------------------------------------------------------- the band */
  const M = {next: 0, ix: 0, bar: 0, key: 50, scene: 'sun', want: 'sun', sc: SCENES.sun, chords: [], ci: 0, chord: null, chordBar: 0, chordLen: 2,
    I: 0.3, wantI: 0.3, bpm: 88, motif: [], motifAge: 99, lastBass: 0, section: 0, kpat: '', lead: [], keysPat: [], keyTimer: 0, alt: false, gain: {}, dlyT: 0, droneKey: 0};
  for (const k of LAYERS) M.gain[k] = 0;
  let hear = null;                // the sound check: {key, grp, name, until}, one sound played alone for a few seconds
  E.muted = new Set();            // sounds switched off for good: 'mus:<layer>', 'amb:<bed>', 'fx:<name>'
  const pent = (deg) => M.key + 12 * Math.floor(deg / 5) + PENT[((deg % 5) + 5) % 5];
  function chordNotes(root, type, centre, count) {
    // the chord's upper tones, each in the octave nearest the centre, lowest first
    const iv = CH[type].slice(1), out = [];
    for (const i of iv) { let m = M.key + root + (i % 12); while (m < centre - 6) m += 12; while (m > centre + 6) m -= 12; if (out.indexOf(m) < 0) out.push(m); }
    out.sort((a, b) => a - b);
    return count ? out.slice(0, count) : out;
  }
  const bassOf = (root) => { let m = M.key - 12 + root; if (root > 5) m -= 12; return m; };

  function newMotif(sc) {
    // a two-bar piano figure on the pentatonic scale, repeated and varied until the next one
    const shapes = [[0, 6, 8, 14, 22], [0, 4, 10, 16, 20, 26], [2, 8, 12, 18, 24], [0, 3, 6, 16, 19, 22], [0, 12, 16, 28], [4, 6, 12, 20, 22, 28], [0, 8, 14, 16, 24, 30]];
    const sparse = [[0, 12, 20], [4, 16, 26], [0, 10, 16, 28], [2, 14, 24]];
    const sh = (sc.piano > 1 ? sparse : shapes)[(R() * (sc.piano > 1 ? sparse : shapes).length) | 0];
    let deg = 9 + ((R() * 5) | 0);
    M.motif = sh.map((st, i) => {
      deg += [-2, -1, -1, 1, 1, 2, 3][(R() * 7) | 0];
      if (deg < 6) deg += 3; if (deg > 15) deg -= 3;
      return {st, deg, vel: (st % 8 === 0 ? 0.6 : 0.42) + R() * 0.14, len: 0.5 + R() * 0.9, hi: R() < 0.16};
    });
    M.motifAge = 0;
  }
  function newLead(sc, beat) {
    // a phrase of a few long notes for the lead, as [[midi, start, length], ...]
    const kinds = {whine: [15, 19], whistle: [13, 17], horn: [8, 13], solo: [10, 17]}, rg = kinds[sc.lead];
    if (!rg) return [];
    const n = sc.lead === 'solo' || sc.lead === 'horn' ? 6 + ((R() * 6) | 0) : 3 + ((R() * 3) | 0), out = [];
    let deg = rg[0] + ((R() * (rg[1] - rg[0])) | 0), at = (R() < 0.5 ? 0 : 0.5) * beat;
    for (let i = 0; i < n; i++) {
      const len = (sc.lead === 'solo' || sc.lead === 'horn' ? [0.5, 0.5, 1, 1, 1.5, 0.25][(R() * 6) | 0] : [1, 1.5, 2, 3][(R() * 4) | 0]) * beat;
      if (at + len > 7.5 * beat) break;
      out.push([pent(deg), at, len * 0.92]);
      at += len + (R() < 0.25 ? beat * 0.5 : 0);
      deg += [-2, -1, -1, 1, 1, 2][(R() * 6) | 0];
      deg = cl(deg, rg[0] - 1, rg[1] + 2);
    }
    return out;
  }

  function setScene(name) {
    const sc = SCENES[name] || SCENES.sun;
    M.scene = name; M.sc = sc;
    M.chords = M.alt && sc.alt ? sc.alt : sc.prog; M.ci = -1; M.chordBar = 0; M.chordLen = 0;
    M.motifAge = 99; M.lead = [];
  }
  function layerTargets(now) {
    const sc = M.sc, I = sc.live ? 1 : M.I;
    const sect = M.section % 8, breakdown = !sc.live && sect === 4 && (M.bar % 8) < 4;
    for (const k of LAYERS) {
      const g = GATE[k];
      let v = (sc.mix[k] || 0) * LEVEL[k] * (g[1] > g[0] ? cl((I - g[0]) / (g[1] - g[0]), 0, 1) : 1);
      if (breakdown && (k === 'drums' || k === 'bass' || k === 'keys')) v = 0;
      if (k === 'lead' && !sc.live && !(sect === 1 || sect === 3 || sect === 6 || sect === 7)) v *= 0;
      if (k === 'pad' || k === 'drone') v *= 1.25 - 0.45 * I;       // the drone carries more when the band is thin
      if (!E.musicOn) v = 0;
      if (E.muted.has('mus:' + k)) v = 0;
      if (hear) v = hear.grp === 'mus' && hear.name === k ? (sc.mix[k] || (k === 'lead' ? 0.6 : 0)) * LEVEL[k] * 1.5 : hear.grp === 'mus' ? 0 : v;
      if (Math.abs(v - M.gain[k]) > 1e-4) { M.gain[k] = v; bus[k].gain.setTargetAtTime(v, now, hear ? 0.1 : k === 'drums' || k === 'bass' ? 0.25 : 0.9); }
    }
  }
  let droneSet = null;
  function drone(t) {
    // The tonic and its fifth, always there under the chords. When the piece changes key (every few minutes) a
    // new drone comes up in the new key as the old one fades. It used to slide the old one to the new pitch:
    // five held notes, the lowest near 70 Hz, bending by up to a fourth over several seconds. A slow siren.
    if (droneSet && M.droneKey === M.key) return;
    const old = droneSet, set = {g: G(old ? 0 : 1), oscs: []};
    for (const [off, ty, a] of [[-12, 'sine', 0.3], [0, 'sine', 0.5], [7, 'sine', 0.3], [12, 'triangle', 0.2], [19, 'sine', 0.08]]) {
      const o = ctx.createOscillator(), g = G(a), lfo = ctx.createOscillator(), lg = G(a * 0.35);
      o.type = ty; o.frequency.value = mtof(M.key + off); wowG.connect(o.detune);
      lfo.frequency.value = 0.05 + R() * 0.09; lfo.connect(lg); lg.connect(g.gain);
      o.connect(g); g.connect(set.g); o.start(t); lfo.start(t);
      set.oscs.push(o, lfo);
    }
    set.g.connect(bus.drone);
    if (old) {
      const X = 3.5;
      set.g.gain.setValueAtTime(0, t); set.g.gain.linearRampToValueAtTime(1, t + X);
      old.g.gain.setValueAtTime(1, t); old.g.gain.linearRampToValueAtTime(0, t + X);
      for (const o of old.oscs) o.stop(t + X + 0.1);
    }
    droneSet = set;
    M.droneKey = M.key;
  }

  function onBar(t, s16) {
    const sc0 = M.sc;
    // scene changes land on a bar line; the tempo eases toward the new scene's
    if (M.want !== M.scene && (sc0.live || SCENES[M.want].live || M.chordBar >= M.chordLen || M.bar % 2 === 0)) setScene(M.want);
    const sc = M.sc;
    M.bpm += cl(sc.bpm - M.bpm, sc.live || sc0.live ? -99 : -3, sc.live || sc0.live ? 99 : 3);
    if (M.bar % 8 === 0) {
      M.section++;
      // every few minutes the whole piece moves to a neighbouring key
      if (!sc.live && ++M.keyTimer >= 12) { M.keyTimer = 0; M.key += [5, -2, -3, 2, -2][(R() * 5) | 0]; if (M.key > 54) M.key -= 7; if (M.key < 46) M.key += 5; M.alt = !M.alt; setScene(M.scene); }
    }
    M.I += cl(M.wantI - M.I, -0.05, 0.14);
    layerTargets(t);
    drone(t);
    // next chord
    if (M.chordBar >= M.chordLen) {
      M.ci = (M.ci + 1) % M.chords.length;
      const c = M.chords[M.ci];
      M.chord = c; M.chordLen = c[2]; M.chordBar = 0;
      const beat = 60 / M.bpm, hold = c[2] * 4 * beat;
      if (sc.mix.pad) {
        const up = chordNotes(c[0], c[1], M.key + 14);
        vPad(t, [bassOf(c[0]) + 12].concat(up), hold - 0.3, 0.5, sc.mix.strings ? 0.5 : 1.1);
      }
      if (sc.mix.crunch) { const b = bassOf(c[0]) + 12; for (let k = 0; k < c[2] * 8; k++) vCrunch(t + k * beat * 0.5, [b, b + 7, b + 12], k % 4 === 0 ? 0.9 : 0.6, beat * (k % 8 === 7 ? 0.3 : 0.42)); }
      if (sc.piano > 1 && R() < 0.8) { const b = bassOf(c[0]) + 12; vPiano(t, b, 0.42, hold * 0.8); vPiano(t + beat * 0.5, b + 7, 0.3, hold * 0.7); }
      if (sc.timp && M.ci === 0) { dTom(t, 0.7, 73); dTom(t + beat * 3.5, 0.4, 73); dTom(t + beat * 3.75, 0.5, 73); }
    }
    M.chordBar++;
    M.kpat = sc.K[(R() * sc.K.length) | 0] || '';
    // the piano's figure: a new one every eight bars, small changes in between
    if (++M.motifAge > 3 || !M.motif.length) newMotif(sc);
    else if (M.bar % 2 === 0) for (const n of M.motif) if (R() < 0.22) n.deg += R() < 0.5 ? -1 : 1;
    // electric piano hits for this bar
    const kp = {stab: [[0, 7, 10], [0, 6, 12], [3, 10], [0, 10, 14]], funk: [[2, 5, 8, 14], [0, 3, 10], [2, 8, 11], [5, 10, 14]],
      comp: [[0, 7], [3, 10], [6, 14], [0, 10]], organ: [[0, 4, 8, 12], [0, 2, 4, 8, 12]], none: [[]]}[sc.keys] || [[]];
    M.keysPat = kp[(R() * kp.length) | 0];
    // a lead phrase now and then, two bars long
    if (sc.lead !== 'none' && sc.lead !== 'gtr' && M.bar % 2 === 0 && M.gain.lead > 0.001 && R() < (sc.live ? 0.85 : 0.6)) {
      const ph = newLead(sc, 60 / M.bpm);
      if (ph.length) vGlide(t, ph, sc.lead === 'whistle' ? 0.5 : 0.8, sc.lead);
    }
    // the kick ducks the pad at night
    if (sc.soft && M.gain.drums > 0.001) for (let b = 0; b < 4; b++) { const tt = t + b * 4 * s16; duck.gain.setTargetAtTime(0.55, tt, 0.01); duck.gain.setTargetAtTime(1, tt + 0.06, 0.12); }
  }

  function step(t, s16) {
    const s = M.ix % 16;
    if (s === 0) { onBar(t, s16); M.bar++; }
    const sc = M.sc, c = M.chord, beat = 60 / M.bpm, on = (k) => M.gain[k] > 0.001;
    if (!c) return;
    const two = ((M.bar - 1) % 2) * 16 + s;                 // the step inside a two-bar phrase
    // ---- drums
    if (on('drums')) {
      const fill = !sc.live && M.bar % 8 === 0 && s >= 12, v = sc.loud ? 1 : 0.85;
      if (sc.jazz) {
        // ride: ding, ding-a-ding; the hat on two and four; soft comping on the snare
        if (s % 4 === 0 || s % 8 === 6) dHat(t, s % 4 === 0 ? 0.3 : 0.18, 2);
        if (s === 4 || s === 12) dHat(t, 0.22, 0);
        if (R() < 0.07) dSnare(t, 0.16, true);
        if (s === 0 && R() < 0.4) dKick(t, 0.3, true);
      } else {
        if (M.kpat[s] === 'x' && !fill) dKick(t, v, sc.soft);
        if (sc.S[s] === 'x') { if (sc.clap) dClap(t, 0.55); dSnare(t, sc.soft ? 0.5 : 0.72 * v, sc.soft); }
        if (fill && s % 2 === 0) dTom(t, 0.5, [150, 120, 95][((s - 12) / 2) | 0] || 95); else if (fill) dSnare(t, 0.3, true);
        const h = sc.H[s];
        if (h === 'x') dHat(t, sc.ride ? 0.3 : 0.4, sc.ride ? 2 : s === 14 && R() < 0.25 ? 1 : 0);
        else if (h === 'o') dHat(t, 0.2, 0);
        else if (sc.ghost && R() < sc.ghost) dHat(t, 0.11, 0);
        if (sc.tick && sc.tick[s] === 'x') dTick(t, 0.12, s % 8 === 2 ? 1250 : 940);
      }
    }
    // ---- bass
    if (on('bass')) {
      const r = bassOf(c[0]), nx = M.chords[(M.ci + 1) % M.chords.length], last = M.chordBar >= M.chordLen;
      const play = (m, vel, len, bright) => { vBass(t, m, vel, len * s16 * 0.95, M.lastBass && Math.abs(M.lastBass - m) < 13 && R() < 0.55 ? M.lastBass : 0, bright); M.lastBass = m; };
      switch (sc.bass) {
        case 'bounce': if (s === 0) play(r, 0.85, 5); else if (s === 6) play(r, 0.6, 2); else if (s === 8 && R() < 0.5) play(r + 7, 0.55, 2); else if (s === 11) play(r + 12, 0.5, 2); else if (s === 14 && last) play(bassOf(nx[0]) + (R() < 0.5 ? -2 : 2), 0.55, 2); break;
        case 'funk': if (s === 0) play(r, 0.9, 3); else if (s === 3) play(r, 0.65, 2); else if (s === 6) play(r + 12, 0.6, 1.5); else if (s === 8) play(r, 0.8, 2); else if (s === 11) play(r + 10, 0.55, 2); else if (s === 14) play(last ? bassOf(nx[0]) - 1 : r + 7, 0.6, 2); break;
        case 'pulse': if (s % 2 === 0) play(s % 8 === 6 && R() < 0.3 ? r + 12 : r, s % 4 === 0 ? 0.7 : 0.5, 1.6, 1.4); break;
        case 'surf': if (s === 0) play(r, 0.85, 3.5); else if (s === 6) play(r + 7, 0.6, 2); else if (s === 8) play(r + 12, 0.75, 3); else if (s === 12) play(r + 7, 0.65, 2); else if (s === 14) play(r + (last ? 5 : 4), 0.5, 2); break;
        case 'eights': if (s % 2 === 0) play(r, s % 4 === 0 ? 0.9 : 0.7, 1.7, 1.6); break;
        case 'walk': if (s % 4 === 0) { const q = s / 4, steps = CH[c[1]], m = q === 3 ? bassOf(nx[0]) + (R() < 0.5 ? 1 : -1) : r + (steps[(q + ((R() * 2) | 0)) % steps.length] % 12); play(m, 0.8, 3.4); } break;
      }
    }
    // ---- electric piano
    if (on('keys') && M.keysPat.indexOf(s) >= 0) {
      const v = chordNotes(c[0], c[1], M.key + 12, 4), first = s === M.keysPat[0];
      if (sc.keys === 'organ') { const run = [0, 4, 7, 12, 7, 4][(M.ix >> 1) % 6]; vOrgan(t, M.key + 12 + c[0] + run, 0.5, s16 * 1.6); if (first) for (const m of v) vOrgan(t, m, 0.22, s16 * 3.5); }
      else for (let k = 0; k < v.length; k++) vKeys(t + k * 0.008, v[k], (first ? 0.55 : 0.4) + R() * 0.1, (first && sc.keys !== 'funk' ? 5 : 1.6) * s16);
    }
    // ---- piano
    if (on('piano')) for (const n of M.motif) if (n.st === two && R() < Math.min(1, sc.piano) * (1.15 - 0.4 * M.I)) {
      const hold = n.len * beat * (sc.piano > 1 ? 2.2 : 1.2);
      vPiano(t + R() * 0.012, pent(n.deg), n.vel, hold);
      if (n.hi) vPiano(t + s16, pent(n.deg + 5), n.vel * 0.45, hold * 0.6);
    }
    // ---- night arpeggio: chord tones up and down in sixteenths
    if (on('arp')) {
      const tones = chordNotes(c[0], c[1], M.key + 12), seq = [0, 1, 2, 3, 2, 1, 0, 2];
      vArp(t, tones[seq[s % 8] % tones.length] + (s % 16 >= 8 && seq[s % 8] === 0 ? 12 : 0), s % 4 === 0 ? 0.5 : 0.32, s16 * 1.5);
    }
    // ---- surf guitar: the melody on the eighths, a tremolo-picked run now and then
    if (on('gtr')) {
      const tones = chordNotes(c[0], c[1], M.key + 19), line = [0, 2, 1, 2, 0, 1, 2, 1];
      if (s % 2 === 0 && (M.section % 2 === 0 || s % 4 === 0)) vPluck(t, tones[line[(s >> 1) % 8] % tones.length], s % 8 === 0 ? 0.7 : 0.48, s16 * 1.8);
      else if (s % 2 === 1 && M.bar % 4 === 0 && s > 8) vPluck(t, pent(14 - ((s - 9) >> 1)), 0.4, s16);
    }
  }

  /* ---------------------------------------------------------------- ambience */
  const A = {lev: {ocean: 0, wind: 0, city: 0, crowd: 0, birds: 0, crickets: 0, gulls: 0}, nodes: null, set: {}, wave: 0, bird: 0, crick: 0, gull: 0, windT: 0};
  function ambStart(t) {
    const N = A.nodes = {};
    const loop = (buf, rate) => { const s = ctx.createBufferSource(); s.buffer = buf; s.loop = true; if (rate) s.playbackRate.value = rate; s.start(t); return s; };
    const filt = (type, f, q) => { const b = ctx.createBiquadFilter(); b.type = type; b.frequency.value = f; b.Q.value = q || 0.7; return b; };
    // surf: a low wash that swells, and foam hissing over it
    N.ocean = G(0); N.wash = G(0.2); N.foam = G(0);
    { const lp = filt('lowpass', 520, 0.3), bp = filt('bandpass', 3100, 0.6); loop(brown).connect(lp); loop(noise, 0.9).connect(lp); lp.connect(N.wash); N.wash.connect(N.ocean); loop(noise, 1.1).connect(bp); bp.connect(N.foam); N.foam.connect(N.ocean); }
    N.ocean.connect(ambBus);
    // wind
    N.wind = G(0); N.windF = filt('bandpass', 420, 0.9);
    loop(noise, 0.7).connect(N.windF); N.windF.connect(N.wind); N.wind.connect(ambBus);
    // the city: a low rumble with a little tyre hiss
    N.city = G(0);
    { const lp = filt('lowpass', 260, 0.5), bp = filt('bandpass', 1100, 0.5), bg = G(0.14); loop(brown, 0.8).connect(lp); lp.connect(N.city); loop(noise, 0.8).connect(bp); bp.connect(bg); bg.connect(N.city); }
    N.city.connect(ambBus);
  }
  function crowdStart(t) {
    if (A.nodes.crowd) return;
    if (!crowdB) crowdB = crowdBuffer(5);
    const N = A.nodes, s = ctx.createBufferSource();
    s.buffer = crowdB; s.loop = true; s.start(t);
    N.crowd = G(0); N.crowdF = ctx.createBiquadFilter(); N.crowdF.type = 'lowpass'; N.crowdF.frequency.value = 1500;
    s.connect(N.crowdF); N.crowdF.connect(N.crowd); N.crowd.connect(ambBus);
  }
  function chirp(t, f0, f1, dur, vel, pan, type) {
    const o = ctx.createOscillator(), g = G(0);
    o.type = type || 'sine';
    o.frequency.setValueAtTime(f0, t); o.frequency.exponentialRampToValueAtTime(f1, t + dur);
    g.gain.setValueAtTime(0, t); g.gain.linearRampToValueAtTime(vel, t + Math.min(0.012, dur * 0.3)); g.gain.setTargetAtTime(0, t + dur * 0.6, dur * 0.2);
    o.connect(g);
    if (ctx.createStereoPanner) { const p = ctx.createStereoPanner(); p.pan.value = pan || 0; g.connect(p); p.connect(ambBus); } else g.connect(ambBus);
    o.start(t); o.stop(t + dur + 0.2);
  }
  /* Small songbirds only, and no figure twice the same. There were a dove (five plain tones near 450 Hz) and a
     crow (a buzzing sawtooth, two or three times over): on a phone speaker they read as an alarm and a horn, so
     they are gone, and the repeated figure now drifts in pitch, pace and loudness so it cannot pass for a siren. */
  function birdSong(t, lev) {
    const pan = R() * 1.6 - 0.8, kind = R(), v = lev * (0.025 + R() * 0.03);
    if (kind < 0.62) {           // a finch: a quick, bright warble
      let at = t;
      for (let k = 0, n = 4 + ((R() * 6) | 0); k < n; k++) { const f = 2600 + R() * 2600, d = 0.04 + R() * 0.07; chirp(at, f, f * (0.75 + R() * 0.6), d, v, pan); at += d + 0.02 + R() * 0.05; }
    } else {                     // a mockingbird: one figure a few times, never quite the same
      const f0 = 2300 + R() * 1700, f1 = f0 * (0.65 + R() * 0.8), d = 0.06 + R() * 0.05, two = R() < 0.5;
      let at = t;
      for (let k = 0, n = 2 + ((R() * 2) | 0); k < n; k++) {
        const j = 0.93 + R() * 0.14, dk = d * (0.8 + R() * 0.4), vk = v * (1 - k * 0.22);
        chirp(at, f0 * j, f1 * j, dk, vk, pan);
        if (two) chirp(at + dk + 0.02, f1 * j, f0 * j * (1 + R() * 0.2), dk * 0.8, vk * 0.8, pan);
        at += dk * (two ? 2.3 : 1.2) + 0.07 + R() * 0.09;
      }
    }
  }
  function gull(t, lev) {
    const pan = R() * 1.6 - 0.8, v = lev * 0.05;
    let at = t, f = 1500 + R() * 400;
    for (let k = 0, n = 3 + ((R() * 4) | 0); k < n; k++) { chirp(at, f * 0.8, f, 0.07, v, pan, 'triangle'); chirp(at + 0.07, f, f * 0.62, 0.22 + R() * 0.1, v, pan, 'triangle'); at += 0.36 + R() * 0.1; f *= 0.97; }
  }
  function cricket(t, lev) {
    const f = 3900 + R() * 900, pan = R() * 1.8 - 0.9, v = lev * 0.028;
    for (let b = 0, n = 2 + ((R() * 4) | 0); b < n; b++) for (let k = 0; k < 3; k++) chirp(t + b * 0.42 + k * 0.03, f, f, 0.016, v, pan);
  }
  function ambTick(now) {
    const N = A.nodes;
    let L = A.lev;
    if (!N) return;
    const on = E.sfxOn ? 1 : 0;
    // how loud each one is: as the place has it, or silent if switched off, or it alone during the sound check
    const want = (k) => hear ? (hear.key === 'amb:' + k ? 1 : 0) : E.muted.has('amb:' + k) ? 0 : L[k] * on;
    const lev = (k, node, v, tau) => { if (Math.abs((A.set[k] || 0) - v) > 0.004) { A.set[k] = v; node.gain.setTargetAtTime(v, now, hear ? 0.12 : tau); } };
    lev('ocean', N.ocean, want('ocean') * 0.3, 0.8);
    lev('wind', N.wind, want('wind') * 0.18, 1.2);
    lev('city', N.city, want('city') * 0.2, 1.0);
    if (want('crowd') > 0.01) crowdStart(now);
    if (N.crowd) lev('crowd', N.crowd, want('crowd') * 0.2, 0.8);
    if (hear) L = {ocean: want('ocean'), wind: want('wind'), birds: 0, gulls: 0, crickets: 0};       // nothing else chirps in
    else if (!on) return;
    else L = {ocean: want('ocean'), wind: want('wind'), birds: want('birds'), gulls: want('gulls'), crickets: want('crickets')};
    if (L.ocean > 0.02 && now >= A.wave) {
      // one wave: the wash rises, breaks into foam, and draws back
      const t = now + 0.05, big = 0.5 + R() * 0.5, rise = 1.6 + R() * 1.2;
      N.wash.gain.setTargetAtTime(0.25 + 0.75 * big, t, rise * 0.5);
      N.foam.gain.setTargetAtTime(0.22 * big, t + rise * 0.8, 0.25);
      N.foam.gain.setTargetAtTime(0.01, t + rise + 0.6, 1.3);
      N.wash.gain.setTargetAtTime(0.2, t + rise + 0.3, 1.8);
      A.wave = now + rise + 3.5 + R() * 4;
    }
    if (L.wind > 0.02 && now >= A.windT) { N.windF.frequency.setTargetAtTime(280 + R() * 520, now, 1.5); A.windT = now + 1.5 + R() * 2.5; }
    if (L.birds > 0.02 && now >= A.bird) { birdSong(now + 0.05, L.birds); A.bird = now + (1.2 + R() * 5) / (0.3 + L.birds); }
    if (L.gulls > 0.02 && now >= A.gull) { gull(now + 0.05, L.gulls); A.gull = now + 4 + R() * 9; }
    if (L.crickets > 0.02 && now >= A.crick) { cricket(now + 0.05, L.crickets); A.crick = now + 0.25 + R() * 0.9; }
  }

  /* ---------------------------------------------------------------- effects */
  function note(t, type, f, dur, vel, dest, f1) {
    const o = ctx.createOscillator(), g = G(0);
    o.type = type; o.frequency.setValueAtTime(f, t);
    if (f1) o.frequency.exponentialRampToValueAtTime(f1, t + dur);
    g.gain.setValueAtTime(0, t); g.gain.linearRampToValueAtTime(vel, t + 0.006); g.gain.setTargetAtTime(0, t + dur * 0.5, dur * 0.25);
    o.connect(g); g.connect(dest || sfxBus); o.start(t); o.stop(t + dur * 2 + 0.1);
  }
  function hiss(t, dur, vel, type, f0, f1, q, buf) {
    const b = ctx.createBiquadFilter(), g = G(0);
    b.type = type; b.frequency.setValueAtTime(f0, t); b.Q.value = q || 0.8;
    if (f1) b.frequency.exponentialRampToValueAtTime(f1, t + dur);
    g.gain.setValueAtTime(0, t); g.gain.linearRampToValueAtTime(vel, t + Math.min(0.01, dur * 0.3)); g.gain.setTargetAtTime(0, t + dur * 0.4, dur * 0.22);
    burst(buf || noise, t, dur * 2 + 0.1, b); b.connect(g); g.connect(sfxBus);
  }
  function oneShot(buf, t, dur, vel, lp) {
    const s = ctx.createBufferSource(), g = G(0), f = ctx.createBiquadFilter();
    s.buffer = buf; s.loop = true; f.type = 'lowpass'; f.frequency.value = lp || 6000;
    g.gain.setValueAtTime(0, t); g.gain.linearRampToValueAtTime(vel, t + 0.25); g.gain.setTargetAtTime(0, t + dur * 0.55, dur * 0.2);
    s.connect(f); f.connect(g); g.connect(sfxBus);
    s.start(t, R() * (buf.duration - 0.2)); s.stop(t + dur + 1.5);
  }
  let stepFoot = 0;
  const FX = {
    step(t, surf) {
      // a footfall: a thud and a scuff, by what is underfoot (0 pavement, 1 grass, 2 sand, 3 boards, 4 dirt)
      const s = surf | 0, v = 0.05 + R() * 0.025, hi = (stepFoot ^= 1) ? 1 : 0.9;
      if (s === 1) hiss(t, 0.09, v * 0.8, 'bandpass', 620 * hi, 0, 0.8);
      else if (s === 2) hiss(t, 0.14, v, 'bandpass', 2300 * hi, 1400, 0.6);
      else if (s === 3) { note(t, 'sine', 150 * hi, 0.07, v * 2.4, sfxBus, 95); hiss(t, 0.04, v * 0.6, 'bandpass', 800, 0, 1.2); }
      else if (s === 4) hiss(t, 0.08, v, 'bandpass', 1300 * hi, 800, 0.7);
      else { note(t, 'sine', 170 * hi, 0.045, v * 1.5, sfxBus, 100); hiss(t, 0.035, v * 1.7, 'bandpass', 1050 * hi, 0, 1.4); }
    },
    shutter(t) { hiss(t, 0.018, 0.3, 'highpass', 2600); hiss(t + 0.07, 0.03, 0.24, 'bandpass', 1500, 0, 1.5); note(t + 0.07, 'square', 180, 0.02, 0.12); },
    secret(t) { [74, 78, 81, 86, 90].forEach((m, k) => { note(t + k * 0.085, 'triangle', mtof(m), 0.5, 0.12); note(t + k * 0.085, 'sine', mtof(m + 12), 0.4, 0.05); }); },
    sight(t) { [69, 74, 78].forEach((m, k) => note(t + k * 0.1, 'sine', mtof(m), 0.45, 0.11)); },
    toast(t) { note(t, 'sine', mtof(81), 0.12, 0.1); note(t + 0.09, 'sine', mtof(86), 0.2, 0.1); },
    click(t) { note(t, 'triangle', 900, 0.03, 0.12); },
    jump(t) { hiss(t, 0.5, 0.3, 'bandpass', 260, 2600, 1.2); note(t, 'sine', 180, 0.45, 0.14, sfxBus, 520); },
    land(t) { hiss(t, 0.3, 0.2, 'bandpass', 1800, 300, 1); },
    talk(t) { let at = t; for (let k = 0, n = 3 + ((R() * 3) | 0); k < n; k++) { const f = 380 + R() * 420; note(at, 'triangle', f, 0.06, 0.09, sfxBus, f * (0.9 + R() * 0.25)); at += 0.07 + R() * 0.05; } },
    done(t) { [62, 69, 74, 78, 81].forEach((m, k) => { note(t + k * 0.13, 'sawtooth', mtof(m), k === 4 ? 0.9 : 0.22, 0.09); note(t + k * 0.13, 'triangle', mtof(m), k === 4 ? 0.9 : 0.22, 0.14); }); },
    whoosh(t, v) { hiss(t, 0.7, 0.16 * (v || 1), 'bandpass', 500, 1500, 0.7); },
    jet(t, v) { hiss(t, 6, 0.5 * (v || 1), 'lowpass', 2600, 240, 0.6, brown); hiss(t, 5, 0.12 * (v || 1), 'bandpass', 2800, 700, 0.5); },
    heli(t, v) { const g = G(0), lp = ctx.createBiquadFilter(), am = ctx.createOscillator(), ag = G(0.9); lp.type = 'lowpass'; lp.frequency.value = 420; am.type = 'sawtooth'; am.frequency.value = 13; am.connect(ag); ag.connect(g.gain);
      g.gain.setValueAtTime(0, t); g.gain.linearRampToValueAtTime(0.15 * (v || 1), t + 2); g.gain.setTargetAtTime(0, t + 5, 1.2); burst(brown, t, 9, lp); lp.connect(g); g.connect(sfxBus); am.start(t); am.stop(t + 9); },
    bell(t) { for (let k = 0; k < 6; k++) { const f = k % 2 ? 1320 : 1580; note(t + k * 0.28, 'sine', f, 0.2, 0.09); note(t + k * 0.28, 'sine', f * 2.76, 0.12, 0.03); } },
    whistle(t) { note(t, 'square', 2900, 0.35, 0.06); note(t, 'square', 3150, 0.35, 0.05); },
    cheer(t, v) { if (!crowdB) crowdB = crowdBuffer(5); oneShot(crowdB, t, 3.5, 0.3 * (v || 1), 2600); hiss(t, 2.5, 0.04 * (v || 1), 'bandpass', 2400, 0, 0.5); },
    applause(t, v) { if (!clapB) clapB = clapBuffer(3, 420); oneShot(clapB, t, 3.2, 0.3 * (v || 1), 7000); },
    laugh(t, v) { if (!laughB) laughB = laughBuffer(2.6, 44); const s = ctx.createBufferSource(), g = G((v || 1) * 0.9); s.buffer = laughB; s.connect(g); g.connect(sfxBus); s.start(t); if (R() < 0.4) { if (!clapB) clapB = clapBuffer(3, 420); oneShot(clapB, t + 0.9, 1.6, 0.1 * (v || 1), 7000); } },
    groan(t) { if (!crowdB) crowdB = crowdBuffer(5); oneShot(crowdB, t, 1.4, 0.2, 700); },
    organ(t) { [62, 66, 69, 74, 69, 74].forEach((m, k) => vOrganFx(t + [0, 0.16, 0.32, 0.48, 0.72, 0.84][k], m, k === 5 ? 0.7 : 0.14)); },
    coin(t) { note(t, 'square', 988, 0.06, 0.07); note(t + 0.06, 'square', 1319, 0.25, 0.07); },
    blip(t, f) { note(t, 'square', f || 440, 0.05, 0.06); },
    crash(t) { hiss(t, 0.5, 0.3, 'lowpass', 1800, 200, 0.7); note(t, 'sawtooth', 110, 0.4, 0.14, sfxBus, 40); },
    over(t) { [67, 64, 60, 55].forEach((m, k) => note(t + k * 0.16, 'square', mtof(m), 0.2, 0.07)); },
    splash(t) { hiss(t, 0.5, 0.25, 'bandpass', 2600, 900, 0.5); },
    horn(t) { note(t, 'sawtooth', 311, 0.5, 0.06); note(t, 'sawtooth', 370, 0.5, 0.06); },
    crossing(t) { for (let k = 0; k < 8; k++) note(t + k * 0.25, 'sine', k % 2 ? 950 : 1180, 0.16, 0.07); },
    icecream(t) { [76, 72, 74, 67, 67, 74, 76, 72].forEach((m, k) => { note(t + k * 0.22, 'sine', mtof(m + 12), 0.3, 0.035); note(t + k * 0.22, 'sine', mtof(m + 24) * 1.003, 0.2, 0.012); }); }
  };
  function vOrganFx(t, m, hold) {
    const f = mtof(m), g = G(0);
    for (const [k, a] of [[0.5, 0.5], [1, 1], [2, 0.6], [3, 0.3], [4, 0.2]]) { const o = ctx.createOscillator(), og = G(a * 0.045); o.frequency.value = f * k; o.connect(og); og.connect(g); o.start(t); o.stop(t + hold + 0.2); }
    g.gain.setValueAtTime(0, t); g.gain.linearRampToValueAtTime(1, t + 0.012); g.gain.setTargetAtTime(0, t + hold, 0.03);
    g.connect(sfxBus);
  }

  /* ---------------------------------------------------------------- driving it */
  E.start = (t) => { M.next = (t || ctx.currentTime) + 0.08; ambStart(t || ctx.currentTime); layerTargets(t || ctx.currentTime); };
  /* schedule everything up to `until` (seconds on the context's clock) */
  E.pump = (until) => {
    while (M.next < until) {
      const s16 = 60 / M.bpm / 4, sw = M.sc.swing, d = 2 * s16 * (M.ix % 2 ? 1 - sw : sw);
      if (Math.abs(M.dlyT - s16 * 3) > 1e-4) { M.dlyT = s16 * 3; dly.delayTime.setTargetAtTime(M.dlyT, M.next, 0.05); }
      if (E.musicOn || (hear && hear.grp === 'mus')) step(M.next, s16); else if (M.ix % 16 === 0) { M.bar++; layerTargets(M.next); }
      M.next += d; M.ix++;
    }
  };
  E.tick = () => {
    const now = ctx.currentTime;
    if (hear && now >= hear.until) hearEnd(now);
    if (M.next < now - 0.25) { M.next = now + 0.06; M.ix = Math.ceil(M.ix / 16) * 16; }      // the tab was asleep: pick up on a bar line
    E.pump(now + 0.4);
    ambTick(now);
  };
  E.setScene = (name) => { if (SCENES[name]) M.want = name; };
  E.setIntensity = (v) => { M.wantI = cl(v, 0, 1); };
  E.amb = (lev) => { for (const k in lev) if (k in A.lev) A.lev[k] = cl(lev[k], 0, 1); };
  E.ambTick = ambTick;
  E.fx = (name, a, b) => { if (!E.sfxOn || !FX[name] || hear || E.muted.has('fx:' + name)) return; FX[name](Math.max(ctx.currentTime, 0) + 0.01, a, b); };
  /* The sound check: one sound by itself for a few seconds while everything else stands back. Returns false
     when it is a part of the music that this scene does not have (the guitar away from the beach). */
  function hearEnd(now) { hear = null; musicBus.gain.setTargetAtTime(0.6, now, 0.2); M.I = Math.min(M.I, M.wantI + 0.2); layerTargets(now); ambTick(now); }
  E.hear = (key) => {
    const now = ctx.currentTime, i = key.indexOf(':'), grp = key.slice(0, i), name = key.slice(i + 1), sc = M.sc;
    if (hear) hearEnd(now);
    if (grp === 'mus' && name !== 'lead' && !(sc.mix[name] > 0)) return false;
    hear = {key, grp, name, until: now + (grp === 'mus' ? 8 : name === 'jet' || name === 'heli' ? 7 : 4.5)};
    musicBus.gain.setTargetAtTime(grp === 'mus' ? 0.9 : 0, now, 0.08);
    if (grp === 'mus') {
      M.I = 1;                                                  // the whole band is written out, and only this part is let through
      if (name === 'lead') { const k = sc.lead === 'none' || sc.lead === 'gtr' ? 'whistle' : sc.lead; vGlide(now + 0.5, newLead({lead: k}, 60 / M.bpm), k === 'whistle' ? 0.5 : 0.8, k); }
    } else if (grp === 'fx') {
      const t = now + 0.3, a = {blip: 440, jet: 1, heli: 1, cheer: 1, applause: 1, laugh: 1, whoosh: 1}[name];
      if (name === 'step') for (let k = 0; k < 5; k++) FX.step(t + k * 0.42, 0); else if (FX[name]) FX[name](t, a);
    } else if (name === 'birds') for (let k = 0; k < 3; k++) birdSong(now + 0.3 + k * 1.3, 1);
    else if (name === 'gulls') gull(now + 0.3, 1);
    else if (name === 'crickets') for (let k = 0; k < 4; k++) cricket(now + 0.3 + k * 0.9, 1);
    else if (name === 'ocean') A.wave = 0;
    layerTargets(now); ambTick(now);
    return true;
  };
  E.remix = () => { layerTargets(ctx.currentTime); ambTick(ctx.currentTime); };
  E.fxAt = (name, t, a) => { if (FX[name]) FX[name](t, a); };
  E.setMusic = (on) => { E.musicOn = on; layerTargets(ctx.currentTime); };
  E.setSfx = (on) => { E.sfxOn = on; ambTick(ctx.currentTime); };
  E.setVolume = (v) => { out.gain.setTargetAtTime(0.9 * v, ctx.currentTime, 0.05); };
  E.fadeIn = (sec) => { out.gain.setValueAtTime(0.0001, ctx.currentTime); out.gain.linearRampToValueAtTime(0.9, ctx.currentTime + sec); };
  /* where the music is: bar, the beat inside it (0 to 4), the scene, how much of the band is in */
  E.clock = () => {
    const s16 = 60 / M.bpm / 4, behind = (M.next - ctx.currentTime) / s16;
    const pos = M.ix - behind;
    return {bar: Math.floor(pos / 16), beat: ((pos % 16) + 16) % 16 / 4, bpm: M.bpm, scene: M.scene, I: M.I, key: M.key};
  };
  E.M = M; E.bus = bus; E.out = out;
  setScene(M.want);
  return E;
}

/* ---------------------------------------------------------------- the page's handle */
const prefs = {music: true, sfx: true, station: 'auto'};
try { Object.assign(prefs, JSON.parse(localStorage.getItem('doomview-la-sound') || '{}')); } catch (e) { /* storage blocked */ }
const save = () => { try { localStorage.setItem('doomview-la-sound', JSON.stringify(prefs)); } catch (e) { /* storage blocked */ } };
let eng = null, timer = 0, live = null, auto = 'sun';
// sounds the player has switched off in the sound check
const muted = new Set();
try { for (const k of JSON.parse(localStorage.getItem('doomview-la-muted') || '[]')) muted.add(k); } catch (e) { /* storage blocked */ }
// everything the game can sound like, for the sound check: [group, [[key, what it is], ...]]
const PARTS = [
  ['The music', [['mus:drone', 'Drone: the low hum under it all'], ['mus:pad', 'Chords'], ['mus:piano', 'Piano'], ['mus:keys', 'Electric piano'], ['mus:bass', 'Bass'],
    ['mus:drums', 'Drums'], ['mus:lead', 'The tune'], ['mus:arp', 'Arpeggio (night)'], ['mus:gtr', 'Guitar (beach)']]],
  ['Around you', [['amb:city', 'City rumble'], ['amb:wind', 'Wind'], ['amb:ocean', 'Surf'], ['amb:birds', 'Birds'], ['amb:gulls', 'Gulls'], ['amb:crickets', 'Crickets'], ['amb:crowd', 'Crowd']]],
  ['Now and then', [['fx:jet', 'Plane overhead'], ['fx:toast', 'Notice'], ['fx:sight', 'Sight found'], ['fx:secret', 'Secret found'], ['fx:step', 'Footsteps'], ['fx:talk', 'Someone talking'],
    ['fx:jump', 'Teleport'], ['fx:whoosh', 'Soar'], ['fx:click', 'Button'], ['fx:shutter', 'Camera'], ['fx:done', 'Arrived'], ['fx:coin', 'Coin'], ['fx:heli', 'Helicopter'], ['fx:crossing', 'Train doors']]],
  ['At games and shows', [['fx:cheer', 'Cheer'], ['fx:applause', 'Applause'], ['fx:laugh', 'Laughter'], ['fx:groan', 'Groan'], ['fx:organ', 'Ballpark organ'], ['fx:whistle', 'Whistle'],
    ['fx:blip', 'Arcade blip'], ['fx:crash', 'Crash'], ['fx:over', 'Game over'], ['fx:splash', 'Splash']]]
];
const AC = window.AudioContext || window.webkitAudioContext;

const DVSound = {
  prefs, SCENES,
  available: !!AC,
  get running() { return !!eng && eng.ctx.state === 'running'; },
  /* call from a tap or a key press: browsers only let sound start from one */
  unlock() { if (prefs.music || prefs.sfx) this.unlock0(); },
  unlock0() {
    if (!AC) return;
    if (!eng) {
      let ctx;
      try { ctx = new AC({latencyHint: 'playback'}); } catch (e) { try { ctx = new AC(); } catch (e2) { return; } }
      eng = makeEngine(ctx);
      eng.musicOn = prefs.music; eng.sfxOn = prefs.sfx; eng.muted = muted;
      eng.setScene(live || (prefs.station === 'auto' ? auto : prefs.station));
      eng.fadeIn(3.5);
      eng.start();
      timer = setInterval(() => { if (eng.ctx.state === 'running') eng.tick(); }, 60);
      document.addEventListener('visibilitychange', () => { if (document.hidden) eng.ctx.suspend(); else if (prefs.music || prefs.sfx) eng.ctx.resume(); });
    }
    // 'interrupted' is what a phone calls it after a call or a trip to another app
    if (eng.ctx.state !== 'running' && !document.hidden) { const p = eng.ctx.resume(); if (p && p.catch) p.catch(() => {}); }
  },
  setMusic(on) { prefs.music = !!on; save(); if (eng) eng.setMusic(prefs.music); else if (on) this.unlock(); },
  setSfx(on) { prefs.sfx = !!on; save(); if (eng) eng.setSfx(prefs.sfx); else if (on) this.unlock(); },
  setStation(name) { prefs.station = name; save(); if (eng && !live) eng.setScene(name === 'auto' ? auto : name); },
  /* what the world is like around the player, a few times a second:
     {scene, move (0 still, 1 walking, 2 fast), ocean, wind, city, crowd, birds, crickets, gulls} with levels 0 to 1 */
  scene(s) {
    auto = s.scene || auto;
    if (!eng) return;
    if (!live) eng.setScene(prefs.station === 'auto' ? auto : prefs.station);
    eng.setIntensity(s.move >= 2 ? 1 : s.move >= 1 ? 0.62 : 0.12);
    eng.amb(s);
  },
  /* a venue's own music (rock, jazz, orch, organ), or null to go back outside; 'quiet' holds the band */
  live(kind) {
    live = kind || null;
    if (!eng) return;
    if (kind === 'quiet') { eng.setMusic(false); return; }
    eng.setMusic(prefs.music);
    eng.setScene(live || (prefs.station === 'auto' ? auto : prefs.station));
  },
  fx(name, a, b) { if (eng && eng.ctx.state === 'running') eng.fx(name, a, b); },
  /* the sound check: play one sound alone ('ok', 'absent' when this scene has no such part, 'silent' when the
     sound has not started), and switch one off or back on for good */
  parts: PARTS,
  isMuted(key) { return muted.has(key); },
  hear(key) { this.unlock0(); return !eng || eng.ctx.state !== 'running' ? 'silent' : eng.hear(key) ? 'ok' : 'absent'; },
  mute(key, off) {
    if (off) muted.add(key); else muted.delete(key);
    try { localStorage.setItem('doomview-la-muted', JSON.stringify([...muted])); } catch (e) { /* storage blocked */ }
    if (eng) eng.remix();
  },
  get engine() { return eng; },
  clock() { return eng ? eng.clock() : null; },
  /* render `sec` seconds offline and return the samples, for tests:
     opts {scene, move, music, solo, amb: {...levels}, fx: [[name, at, arg], ...], seed} */
  async offline(sec, opts) {
    const o = opts || {}, sr = o.rate || 44100, OC = window.OfflineAudioContext || window.webkitOfflineAudioContext;
    const ctx = new OC(2, Math.floor(sr * sec), sr), e = makeEngine(ctx, o.seed);
    e.musicOn = o.music !== false;
    e.setScene(o.scene || 'sun');
    e.M.I = e.M.wantI = o.move === 0 ? 0.12 : o.move === 1 ? 0.62 : 1;
    if (o.keyTimer !== undefined) e.M.keyTimer = o.keyTimer;      // 10: the piece changes key at its second eight-bar section
    e.start(0);
    if (o.solo) for (const k in e.bus) if (k !== o.solo) e.bus[k].disconnect();
    e.pump(sec);
    if (o.amb) {
      // the ambience schedules itself as time passes: stop the render every tenth of a second to let it
      e.amb(o.amb);
      for (let t = 0.1; t < sec - 0.05; t += 0.1) { const at = t; ctx.suspend(at).then(() => { e.ambTick(at); ctx.resume(); }); }
    }
    for (const [name, at, a] of o.fx || []) e.fxAt(name, at, a);
    const buf = await ctx.startRendering();
    return {rate: sr, l: buf.getChannelData(0), r: buf.getChannelData(1), bars: e.M.bar, bpm: e.M.bpm};
  }
};
window.DVSound = DVSound;
})();
