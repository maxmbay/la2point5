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
/* round 17: tables for the round 17 block in makeEngine (rests, home motifs, placed sounds, rides) */
const hashStr = (s) => { let h = 2166136261; for (let i = 0; i < s.length; i++) { h ^= s.charCodeAt(i); h = Math.imul(h, 16777619); } return h >>> 0; };
/* additive voices, [ratio, level, decay as a share of the voice's]: a vibraphone bar, an aluminium chime, a music-box tine,
   and a church bell (hum, prime, minor third, fifth, nominal, and up; the nominal is the note you hear) */
const MALLET = {
  vibes: [[1, 1, 1], [4, 0.26, 0.3], [10, 0.05, 0.12]],
  chime: [[1, 1, 1], [2.76, 0.46, 0.6], [5.4, 0.2, 0.35], [8.93, 0.07, 0.2]],
  box: [[1, 1, 1], [2.01, 0.16, 0.5], [5.43, 0.1, 0.25]],
  bell: [[0.5, 0.5, 1.6], [1, 0.62, 1], [1.19, 0.42, 0.8], [1.5, 0.2, 0.6], [2, 0.46, 0.55], [2.52, 0.16, 0.35], [3, 0.12, 0.3], [4.17, 0.06, 0.2]]
};
/* The Entertainer (Scott Joplin, 1902, public domain), the first strain as the truck's music box plays it:
   [semitones above the tonic, start, length] in sixteenths of the score's own clock, 64 to the loop */
const TUNE = [[2, 62, 1], [3, 63, 1], [4, 0, 1], [12, 1, 2], [4, 3, 1], [12, 4, 2], [4, 6, 1], [12, 7, 3], [12, 10, 1], [14, 11, 1], [15, 12, 1], [16, 13, 1], [12, 14, 1], [14, 15, 1],
  [16, 16, 2], [11, 18, 1], [14, 19, 2], [12, 21, 3], [2, 30, 1], [3, 31, 1], [4, 32, 1], [12, 33, 2], [4, 35, 1], [12, 36, 2], [4, 38, 1], [12, 39, 3],
  [9, 42, 1], [7, 43, 1], [6, 44, 1], [9, 45, 1], [12, 46, 1], [16, 47, 1], [14, 48, 2], [12, 50, 1], [9, 51, 2], [14, 53, 3]];
const TUNEAT = []; for (const n of TUNE) (TUNEAT[n[1]] = TUNEAT[n[1]] || []).push(n);
const RADIOS = ['cumbia', 'doowop', 'thump', 'talk'];

function makeEngine(ctx, seed) {
  const R = rng(seed || 20261203), R0 = R, sr = ctx.sampleRate;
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
  // (round 17: dest, and upright: three strings further apart and a brighter hammer, for the old houses)
  function vPiano(t, m, vel, hold, dest, upright) {
    const f = mtof(m), tau = cl(1.5 * Math.pow(2, -(m - 60) / 26), 0.35, 2.2), end = t + hold + 1.6;
    const g = G(0), lp = ctx.createBiquadFilter();
    lp.type = 'lowpass'; lp.Q.value = 0.5;
    lp.frequency.setValueAtTime(Math.min(10000, (f * 3 + 2000 + 5000 * vel) * (upright ? 1.35 : 1)), t); lp.frequency.setTargetAtTime(Math.min(5000, f * 2 + 700) * (upright ? 1.25 : 1), t + 0.01, 0.4);
    const parts = upright ? [['triangle', 1, 0.48], ['sine', 1.0068, 0.36], ['sine', 0.9958, 0.3], ['sine', 2.005, 0.24], ['sine', 3.012, 0.1]]
      : [['triangle', 1, 0.55], ['sine', 1.0028, 0.42], ['sine', 2.001, 0.2], ['sine', 3.004, 0.07]];
    for (const [ty, k, a] of parts) { const o = osc(ty, f * k, t, end), og = G(a); o.connect(og); og.connect(g); }
    g.gain.setValueAtTime(0, t); g.gain.linearRampToValueAtTime(vel, t + 0.006);
    g.gain.setTargetAtTime(vel * 0.04, t + 0.006, tau); g.gain.setTargetAtTime(0, t + hold, 0.22);
    g.connect(lp); lp.connect(dest || bus.piano);
  }
  // an electric piano: a sine bent by another at its own pitch, harder when struck harder
  // (round 17: dest, and ratio: a modulator off the harmonic series makes a glassy bell, for the towers and strip malls)
  function vKeys(t, m, vel, hold, dest, ratio) {
    const f = mtof(m), end = t + hold + (ratio ? 3.2 : 0.9);
    const car = osc('sine', f, t, end), mod = osc('sine', f * (ratio || 1), t, end), mg = G(0), g = G(0);
    mg.gain.setValueAtTime(f * (ratio ? 1.1 + vel : 0.5 + 2.4 * vel), t); mg.gain.setTargetAtTime(f * (ratio ? 0.06 : 0.22), t, ratio ? 0.45 : 0.16);
    mod.connect(mg); mg.connect(car.frequency);
    g.gain.setValueAtTime(0, t); g.gain.linearRampToValueAtTime(vel, t + 0.004);
    g.gain.setTargetAtTime(vel * 0.25, t + 0.004, ratio ? 1.3 : 0.55); g.gain.setTargetAtTime(0, t + hold, ratio ? 0.7 : 0.1);
    car.connect(g); g.connect(dest || keysIn);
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

  function newMotif(sc, rr) {
    // a two-bar piano figure on the pentatonic scale, repeated and varied until the next one (rr: round 17's seeded random)
    const R = rr || R0;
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
      v = mix17(k, v);                                              // round 17: rests, rides, the truck and a door
      if (!E.musicOn) v = 0;
      if (E.muted.has('mus:' + k)) v = 0;
      if (hear) v = hear.grp === 'mus' && hear.name === k ? (sc.mix[k] || (k === 'lead' ? 0.6 : 0)) * LEVEL[k] * 1.5 : hear.grp === 'mus' ? 0 : v;
      if (Math.abs(v - M.gain[k]) > 1e-4) { M.gain[k] = v; bus[k].gain.setTargetAtTime(v, now, hear ? 0.1 : tau17(k, now)); }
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
    M.bpm += cl(sc.bpm * (sc.live ? 1 : M.tempoK) - M.bpm, sc.live || sc0.live ? -99 : -3, sc.live || sc0.live ? 99 : 3);
    if (M.bar % 8 === 0) {
      M.section++;
      // every few minutes the whole piece moves to a neighbouring key
      if (!sc.live && ++M.keyTimer >= 12) { M.keyTimer = 0; M.key += [5, -2, -3, 2, -2][(R() * 5) | 0]; if (M.key > 54) M.key -= 7; if (M.key < 46) M.key += 5; M.alt = !M.alt; setScene(M.scene); }
    }
    M.I += cl(M.Ie - M.I, -0.05, 0.14);
    layerTargets(t);
    drone(t);
    // next chord
    if (M.chordBar >= M.chordLen) {
      M.ci = (M.ci + 1) % M.chords.length;
      const c = M.chords[M.ci];
      const bars = c[2] * (W17.ride === 'soar' && !sc.live ? 2 : 1);       // in Soar the chords go to half time
      M.chord = c; M.chordLen = bars; M.chordBar = 0;
      const beat = 60 / M.bpm, hold = bars * 4 * beat;
      if (sc.mix.pad) vPad(t, padNotes(c, sc), hold - 0.3, 0.5, sc.mix.strings ? 0.5 : W17.ride === 'soar' ? 2.6 : 1.1);
      if (sc.mix.crunch) { const b = bassOf(c[0]) + 12; for (let k = 0; k < c[2] * 8; k++) vCrunch(t + k * beat * 0.5, [b, b + 7, b + 12], k % 4 === 0 ? 0.9 : 0.6, beat * (k % 8 === 7 ? 0.3 : 0.42)); }
      if (sc.piano > 1 && R() < 0.8) { const b = bassOf(c[0]) + 12; vPiano(t, b, 0.42, hold * 0.8); vPiano(t + beat * 0.5, b + 7, 0.3, hold * 0.7); }
      if (sc.timp && M.ci === 0) { dTom(t, 0.7, 73); dTom(t + beat * 3.5, 0.4, 73); dTom(t + beat * 3.75, 0.5, 73); }
    }
    M.chordBar++;
    M.kpat = sc.K[(R() * sc.K.length) | 0] || '';
    // the piano's figure: a new one every eight bars, small changes in between
    motifBar(sc);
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
      motifNote(t + R() * 0.012, pent(n.deg), n.vel, hold);
      if (n.hi) motifNote(t + s16, pent(n.deg + 5), n.vel * 0.45, hold * 0.6);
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
    loop(noise, 0.7).connect(N.windF); N.gust = G(1); N.windF.connect(N.gust); N.gust.connect(N.wind); N.wind.connect(ambBus);      // round 17 air: gusts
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
    o.connect(g); g.connect(fxTo && (!dest || dest === sfxBus) ? fxTo : dest || sfxBus); o.start(t); o.stop(t + dur * 2 + 0.1);
  }
  function hiss(t, dur, vel, type, f0, f1, q, buf) {
    const b = ctx.createBiquadFilter(), g = G(0);
    b.type = type; b.frequency.setValueAtTime(f0, t); b.Q.value = q || 0.8;
    if (f1) b.frequency.exponentialRampToValueAtTime(f1, t + dur);
    g.gain.setValueAtTime(0, t); g.gain.linearRampToValueAtTime(vel, t + Math.min(0.01, dur * 0.3)); g.gain.setTargetAtTime(0, t + dur * 0.4, dur * 0.22);
    burst(buf || noise, t, dur * 2 + 0.1, b); b.connect(g); g.connect(fxTo || sfxBus);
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
    thump(t, v) { const a = Math.min(1, v || 0.7); hiss(t, 0.5, 0.3 * a, 'lowpass', 300, 110, 0.7, brown); note(t, 'sine', 58, 0.2, 0.1 * a); },      // fireworks far off (round 17)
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

  /* ================================================================ round 17 sound: rests, home motifs, the ground's voicing,
     sounds placed in the world (a band through a club wall, the ice-cream truck, a car radio, church bells, things that play
     along) and the rides. The page tells it what it knows through DVSound.scene (r17Scene in engine.js), which reaches
     world17 below; tick17 runs with the page's tick and step17 on every sixteenth. */
  const W17 = {ridge: 0, seaKm: 6, colour: 'piano', sky: 'haze', vista: 0, vLowT: -99, bloomCool: 0, bloomUntil: 0, ride: null, rideV: 0, climb: 0, tunnel: false,
    hood: '', hoodNext: '', sparse: null, answer: 0, answerBars: 0, seen: 0, t0: 0, lastT: 0, ltT: 0, radios: false, fig: '', blooms: 0};
  const REST = {on: false, next: 1e9, cool: 1e9, still: 0, moveT: 0, end: 0, min: 0, fade: 0, n: 0, noteBar: 0, why: ''};
  M.Ie = M.wantI; M.tempoK = 1; M.tauK = 1;
  let fxTo = null;                       // note() and hiss() send here for a moment when set (the footsteps' slap echo)
  // the lone piano note of a rest: its own bus, since the band's are all down
  const restBus = G(0); restBus.connect(musicBus); { const s = G(0.75); restBus.connect(s); s.connect(revIn); }
  // the bloom of a wide view: chimes into the hall
  const bloomBus = G(0.7); bloomBus.connect(musicBus); { const s = G(1); bloomBus.connect(s); s.connect(revIn); }
  // the rail joints, as the Metro's hi-hat
  const railBus = G(0); railBus.connect(musicBus); { const s = G(0.2); railBus.connect(s); s.connect(revIn); }
  // a longer, darker hall on ridges and in wide views: the hall's tail rings on through four damped combs, no second
  // convolver. Each comb's loop gain stays under 0.85 (its lowpass never lifts), so it always dies away.
  const revFb = G(0), combOut = G(0.42);
  rev.connect(revFb); combOut.connect(musicBus);
  for (const [d, g] of [[0.0531, 0.84], [0.0613, 0.83], [0.0687, 0.82], [0.0773, 0.81]]) {
    const dl = ctx.createDelay(0.1), lp = ctx.createBiquadFilter(), fb = G(g);
    dl.delayTime.value = d; lp.type = 'lowpass'; lp.frequency.value = 2200; lp.Q.value = -3;
    revFb.connect(dl); dl.connect(lp); lp.connect(fb); fb.connect(dl); lp.connect(combOut);
  }
  // the pad swells as you climb in Soar
  const padSwell = G(1);
  padIn.disconnect(); padIn.connect(padSwell); padSwell.connect(bus.pad);
  // the footsteps' slap echo off close walls
  const stepBus = G(1), slapSend = G(0), slapD = ctx.createDelay(0.25), slapLp = ctx.createBiquadFilter();
  slapD.delayTime.value = 0.04; slapLp.type = 'lowpass'; slapLp.frequency.value = 3200;
  stepBus.connect(sfxBus); stepBus.connect(slapSend); slapSend.connect(slapD); slapD.connect(slapLp); slapLp.connect(sfxBus);
  // every placed sound goes through here, so the sound check can hold them all back at once
  const plBus = G(1); plBus.connect(ambBus);
  // the vibraphone's motor
  const vibesTrem = G(1); { const lfo = ctx.createOscillator(), lg = G(0.28); lfo.frequency.value = 5.3; lfo.connect(lg); lg.connect(vibesTrem.gain); lfo.start(); vibesTrem.connect(bus.piano); }
  const gridAt = (n) => M.next + ((n - (M.ix % n)) % n) * (60 / M.bpm / 4);     // the next step on a multiple of n sixteenths
  const setT = (p, v, now, tau) => { if (Math.abs((p._v17 === undefined ? p.value : p._v17) - v) > 1e-4) { p._v17 = v; p.setTargetAtTime(v, now, tau); } };

  /* additive voice: a sine per partial, each with its own decay; att > 0 swells in instead of striking */
  function vMallet(t, m, vel, partials, decay, dest, att, cents, wob) {
    const f = mtof(m) * (cents ? Math.pow(2, cents / 1200) : 1), g = G(vel), a = att || 0.003, end = t + a + decay * 4.5;
    for (const [k, amp, dk] of partials) {
      if (f * k > sr * 0.45) continue;
      const o = ctx.createOscillator(), og = G(0);
      o.frequency.value = f * k; wowG.connect(o.detune); if (wob) wob.connect(o.detune);
      og.gain.setValueAtTime(0, t); og.gain.linearRampToValueAtTime(amp, t + a); og.gain.setTargetAtTime(0, t + a, decay * dk);
      o.connect(og); og.connect(g); o.start(t); o.stop(end);
    }
    g.connect(dest);
  }
  /* the motif's instrument, by the buildings around: an upright among the old houses, vibes in the postwar tracts,
     glassy FM bells by the newer towers and strip malls, the soft piano everywhere else */
  function motifNote(t, m, vel, hold, dest) {
    const c = W17.colour;
    if (c === 'upright') vPiano(t, m, vel * 0.95, hold, dest, true);
    else if (c === 'vibes') vMallet(t, m, vel * 0.5, MALLET.vibes, 0.9 + hold * 0.25, dest || vibesTrem);
    else if (c === 'glass') vKeys(t, m, vel * 0.42, hold, dest || bus.piano, 3.5);
    else vPiano(t, m, vel, hold, dest);
  }
  /* the pad's chord: close in the basin; open fifths on a ridge (root, fifth, the fifth an octave up, the third two up) */
  function padNotes(c, sc) {
    const b = bassOf(c[0]) + 12;
    if (W17.ridge > 0.5 && !sc.live) return [b, b + 7, b + 19, b + 24 + (CH[c[1]][1] % 12)];
    return [b].concat(chordNotes(c[0], c[1], M.key + 14));
  }
  /* the piano's figure. With a place named, each place has its own, seeded from its name: crossing into another place
     queues its figure for the next section, and coming back brings the old one back. After a rest, one section of its answer. */
  function motifBar(sc) {
    if (!W17.hoodNext) {                 // nowhere named (offline renders): a new figure every four bars, as before
      if (++M.motifAge > 3 || !M.motif.length) newMotif(sc);
      else if (M.bar % 2 === 0) for (const n of M.motif) if (R() < 0.22) n.deg += R() < 0.5 ? -1 : 1;
      return;
    }
    const sparse = sc.piano > 1;
    if (W17.answerBars > 0) W17.answerBars--;
    if (M.bar % 8 === 0 || !M.motif.length || W17.sparse !== sparse) {
      W17.hood = W17.hoodNext; W17.sparse = sparse;
      newMotif(sc, rng((hashStr(W17.hood) + (W17.answerBars > 0 ? 7919 * W17.answer : 0)) >>> 0 || 1));
      W17.fig = M.motif.map((n) => n.st + ':' + n.deg).join(' ');
    } else if (M.bar % 2 === 0) for (const n of M.motif) if (R() < 0.18) n.deg += R() < 0.5 ? -1 : 1;
  }
  /* round 17's part of the mix: a rest silences the band; the Metro drops the drums; Soar drops the beat; the truck
     ducks the piano and the tune; a club door ducks the band */
  function mix17(k, v) {
    if (M.sc.live) return v;
    if (REST.on) return 0;
    const r = W17.ride;
    if (r === 'metro' && k === 'drums') return 0;
    if (r === 'soar') { if (k === 'drums' || k === 'bass' || k === 'keys') return 0; if (k === 'pad') v *= 1.25; }
    if (k === 'piano' || k === 'lead') v *= PLX.tune;
    return v * PLX.band;
  }
  // how fast a layer follows: slower in the page than offline, so a nudge of the stick does not pump the band; slow into and out of a rest
  const tau17 = (k, now) => now < REST.fade ? 2.6 : (k === 'drums' || k === 'bass' ? 0.25 : 0.9) * M.tauK;

  /* ---- rests: every twenty minutes or so, or after a minute standing still, the band and the drone fade out for one to
     three minutes. Only the ambience and now and then one piano note. The music comes back on an event where it can
     (sunset, a crest, the first sight of the sea), in a new key and with a new figure. */
  function beginRest(now) {
    REST.on = true; REST.fade = now + 10; REST.min = now + 40; REST.end = now + 60 + R() * 120; REST.noteBar = M.bar + 2; REST.why = '';
    layerTargets(now);
  }
  function endRest(now, why) {
    REST.on = false; REST.fade = now + 9; REST.next = now + 1080 + R() * 420; REST.cool = now + 300; REST.still = 0; REST.why = why || 'time';
    if (why !== 'live') {
      M.keyTimer = 0; M.key += [5, -2, -3, 2, -2][(R() * 5) | 0]; if (M.key > 54) M.key -= 7; if (M.key < 46) M.key += 5;
      setScene(M.scene);
      W17.answer = ++REST.n; W17.answerBars = 9; M.motif = [];
    }
    layerTargets(now);
  }
  function rest17(now, dt) {
    if (M.wantI <= 0.15) { REST.still += dt; REST.moveT = 0; } else if ((REST.moveT += dt) > 2) REST.still = 0;
    const live = SCENES[M.want].live;
    if (REST.on) {
      if (live || hear || !E.musicOn) endRest(now, live ? 'live' : 'off');
      else if (now >= REST.end) endRest(now, 'time');
      return;
    }
    if (live || hear || !E.musicOn || W17.ride) return;
    if (now >= REST.next || (REST.still >= 60 && now >= REST.cool)) beginRest(now);
  }
  function event17(ev, now) {
    W17.lastEv = ev;
    if (REST.on && now >= REST.min) endRest(now, ev);
  }

  /* ---- the ground, the hour and the view */
  function sky17(now) {
    const gloom = W17.sky === 'gloom' || W17.sky === 'rain', smog = W17.sky === 'smog';      // round 17 air: rain too
    warm.frequency.setTargetAtTime(gloom ? 2300 : 9500, now, 3);              // June gloom muffles and slows
    M.tempoK = gloom ? 0.92 : 1;
    wowG.gain.setTargetAtTime(smog ? 9 : 3.5, now, 3);                       // smog wobbles a little
    wow.frequency.setTargetAtTime(smog ? 0.62 : 0.43, now, 3);
  }
  function vista17(v, now) {
    W17.vista += (v - W17.vista) * 0.35;
    if (v < 0.45) W17.vLowT = now;
    if (v > 0.8 && now - W17.vLowT < 12 && now >= W17.bloomCool && E.musicOn && !E.muted.has('fx:bloom') && !hear && !SCENES[M.want].live) {
      W17.bloomCool = now + 240; W17.blooms++; bloom(gridAt(4), bloomBus);
    }
  }
  function bloom(t, dest) {
    const beat = 60 / M.bpm;
    [17, 19, 21].forEach((d, k) => vMallet(t + k * beat * 1.5, pent(d), 0.13, MALLET.chime, 2.4, dest, 1.3));
    W17.bloomUntil = Math.max(W17.bloomUntil, t + 9);
  }
  function rev17(now) {
    const bl = now < W17.bloomUntil ? 0.15 : 0;
    setT(revFb.gain, cl(0.9 * W17.ridge + 0.4 * W17.vista + bl, 0, 1), now, 2);
    setT(revOut.gain, 0.55 * (1 + 0.45 * W17.vista + bl), now, 2);
  }

  /* ---- sounds placed in the world. Never more than two at once: the page picks them, nearest and likeliest first.
     Each runs in -> lowpass -> gain -> pan -> the ambience, by distance, bearing and whether a wall is in the way. */
  const PLX = {m: new Map(), dying: [], tune: 1, band: 1, gust: 0, gustT: 0, windT: 0, pos: 0};
  const MUTE17 = {door: 'fx:door', truck: 'fx:icecream', radio: 'fx:radio', bells: 'fx:bells', chimes: 'fx:chimes', pumpjack: 'fx:pumpjack', hum: 'fx:hum', fountain: 'fx:fountain'};
  const keyRate = () => Math.pow(2, (M.key - 50) / 12);         // loops are rendered in D (key 50)
  function chain17(it, dest) {
    const p = {kind: it.kind, id: it.id, in: G(1), lp: ctx.createBiquadFilter(), g: G(0), pan: ctx.createStereoPanner ? ctx.createStereoPanner() : null, src: null, extra: []};
    p.lp.type = 'lowpass'; p.lp.frequency.value = 1500;
    p.in.connect(p.lp); p.lp.connect(p.g);
    if (p.pan) { p.g.connect(p.pan); p.pan.connect(dest || plBus); } else p.g.connect(dest || plBus);
    return p;
  }
  function loopSrc(buf, rate, dest, at) {
    const s = ctx.createBufferSource();
    s.buffer = buf; s.loop = true; s.playbackRate.value = rate;
    s.connect(dest); s.start(at, R() * buf.duration * 0.9);
    return s;
  }
  function startPlaced(it, now) {
    const k = it.kind;
    if (k === 'door' && !LOOPS[it.scene]) { ensureLoop(it.scene, ctx); return null; }
    if (k === 'radio' && !LOOPS[it.radio]) return null;
    const p = chain17(it);
    p.scene = it.scene;
    if (k === 'door') p.src = loopSrc(LOOPS[it.scene], keyRate(), p.in, now);
    else if (k === 'truck') PLX.pos = 62;                                                  // the tune from its pickup
    else if (k === 'radio') {
      const hp = ctx.createBiquadFilter(), pk = ctx.createBiquadFilter();
      hp.type = 'highpass'; hp.frequency.value = it.radio === 'thump' ? 30 : 260;            // a car's speakers, from outside
      pk.type = 'peaking'; pk.frequency.value = 1300; pk.Q.value = 0.8; pk.gain.value = it.radio === 'thump' ? 0 : 6;
      p.src = loopSrc(LOOPS[it.radio], it.radio === 'talk' ? 1 : keyRate(), hp, now); hp.connect(pk); pk.connect(p.in);
      p.radio = it.radio;
    } else if (k === 'hum') humSet(p, now);
    else if (k === 'fountain') {
      const bp = ctx.createBiquadFilter(), fl = G(0.7), lfo = ctx.createOscillator(), lg = G(0.3);
      bp.type = 'bandpass'; bp.frequency.value = 2400; bp.Q.value = 0.5;
      lfo.frequency.value = 0.6 + R() * 0.4; lfo.connect(lg); lg.connect(fl.gain); lfo.start(now);
      p.src = loopSrc(noise, 0.85, bp, now); bp.connect(fl); fl.connect(p.in); p.extra.push(lfo);
    } else if (k === 'bells') peal(p, it, now);
    else if (k === 'fire') p.src = loopSrc(fireBuf(), 1, p.in, now);              // round 17 lures: a beach fire
    p.g.gain.setValueAtTime(0, now);
    return p;
  }
  function updatePlaced(p, it, now) {
    const d = Math.max(1, it.d || 1);
    let g = 0, f = 8000;
    switch (p.kind) {
      case 'door': {                    // muffled through the wall; it opens up as you face the door, in front of it
        const near = 1 / (1 + d / 7), open = cl(it.face || 0, 0, 1) * (it.front ? 1 : 0.25);
        g = 0.5 * near * (0.5 + 0.5 * open); f = 240 + 380 * near + 2600 * open * near * near;
        p.src.playbackRate.setTargetAtTime(keyRate(), now, 0.5);
        PLX.band = Math.min(PLX.band, cl(1 - 0.85 * near * (0.4 + 0.6 * open), 0.35, 1));
        break;
      }
      case 'truck': g = 0.46 / (1 + d / 16); f = 6500 / (1 + d / 45); PLX.tune = Math.min(PLX.tune, cl(1 - 2.2 * g, 0.2, 1)); break;
      case 'radio': {                   // Doppler as it passes, and in the score's key
        g = 0.5 / (1 + d / 8); f = p.radio === 'thump' ? 190 : 3300;
        const vr = cl(it.vr || 0, -30, 30);
        p.src.playbackRate.setTargetAtTime((p.radio === 'talk' ? 1 : keyRate()) * 343 / (343 - vr), now, 0.12);
        break;
      }
      case 'bells': g = 0.62 / (1 + d / 120); f = 9000 / (1 + d / 900); break;
      case 'chimes': g = 0.5 / (1 + d / 5); f = 9000; break;
      case 'pumpjack': g = 0.62 / (1 + d / 9); f = 5000 / (1 + d / 60); break;
      case 'hum': g = 0.3 / (1 + d / 7); f = 900; humSet(p, now); break;
      case 'fountain': g = 0.42 / (1 + d / 5); f = 7000 / (1 + d / 30); break;
      case 'fire': g = 0.34 / (1 + d / 4); f = 7000 / (1 + d / 35); break;          // round 17 lures: quiet, close by
    }
    if (it.occl) { g *= 0.45; f *= 0.3; }
    setT(p.g.gain, g, now, p.kind === 'bells' ? 0.05 : 0.35);
    setT(p.lp.frequency, cl(f, 80, 12000), now, 0.25);
    if (p.pan) setT(p.pan.pan, cl(it.pan || 0, -1, 1) * 0.85, now, 0.15);
  }
  function stopPlaced(p, now, tau) {
    p.g.gain.cancelScheduledValues(now); p.g.gain.setTargetAtTime(0, now, tau || 0.45);
    const end = now + (tau || 0.45) * 6;
    for (const s of [p.src].concat(p.extra)) if (s) try { s.stop(end); } catch (e) { /* already stopped */ }
    if (p.set) for (const o of p.set.o) o.stop(end);
    p.dead = end + 0.5; PLX.dying.push(p);
  }
  function placedUpdate(list, now) {
    const want = new Set(), allow = E.sfxOn && !SCENES[M.want].live;
    let n = 0;
    PLX.tune = 1; PLX.band = 1;
    for (const it of list) {
      if (n >= 2) break;                                   // two at once, at most
      if (!allow || E.muted.has(MUTE17[it.kind])) continue;
      let p = PLX.m.get(it.id);
      if (!p) { p = startPlaced(it, now); if (!p) continue; PLX.m.set(it.id, p); }
      updatePlaced(p, it, now); want.add(it.id); n++;
    }
    for (const [id, p] of PLX.m) if (!want.has(id)) { stopPlaced(p, now); PLX.m.delete(id); }
  }
  // going into a venue: the door opens and its set plays in full for a moment, then the band takes over
  function enterLive17(name) {
    const now = ctx.currentTime;
    for (const [id, p] of PLX.m) {
      if (p.kind === 'door' && p.scene === name) {
        p.lp.frequency.cancelScheduledValues(now); p.lp.frequency.setTargetAtTime(11000, now, 0.12);
        p.g.gain.cancelScheduledValues(now); p.g.gain.setTargetAtTime(0.42, now, 0.12);
        if (p.pan) p.pan.pan.setTargetAtTime(0, now, 0.2);
        p.g.gain.setTargetAtTime(0, now + 1.7, 0.5);
        for (const s of [p.src].concat(p.extra)) if (s) s.stop(now + 5);
        p.dead = now + 5.5; PLX.dying.push(p);
      } else stopPlaced(p, now);
      PLX.m.delete(id);
    }
    PLX.tune = PLX.band = 1;
    if (REST.on) endRest(now, 'live');
  }
  // the power-line hum on the drone's root: a new set of notes fades in when the key moves, never a slide
  function humSet(p, now) {
    if (p.key === M.key) return;
    const old = p.set, set = {g: G(0), o: []};
    for (const [k, ty, a] of [[1, 'sine', 0.5], [2, 'sine', 0.24], [1, 'sawtooth', 0.07], [3, 'sine', 0.08]]) {
      const o = ctx.createOscillator(), og = G(a);
      o.type = ty; o.frequency.value = mtof(M.key) * k; o.connect(og); og.connect(set.g); o.start(now); set.o.push(o);
    }
    set.g.connect(p.in);
    set.g.gain.setValueAtTime(0, now); set.g.gain.linearRampToValueAtTime(1, now + 3.5);
    if (old) { old.g.gain.setValueAtTime(1, now); old.g.gain.linearRampToValueAtTime(0, now + 3.5); for (const o of old.o) o.stop(now + 3.6); }
    p.set = set; p.key = M.key;
  }
  // a pumpjack's beam: a squeak rising into the beat at t, and a thud on it
  function creak(t, dest, v) {
    const t0 = Math.max(ctx.currentTime, t - 0.09), bp = ctx.createBiquadFilter(), g = G(0), o = ctx.createOscillator(), og = G(0);
    bp.type = 'bandpass'; bp.Q.value = 9; bp.frequency.setValueAtTime(600 + R() * 60, t0); bp.frequency.exponentialRampToValueAtTime(980 + R() * 80, t + 0.23);
    g.gain.setValueAtTime(0, t0); g.gain.linearRampToValueAtTime(0.9 * v, t); g.gain.setTargetAtTime(0, t + 0.01, 0.08);
    burst(noise, t0, 0.6, bp); bp.connect(g); g.connect(dest);
    o.frequency.setValueAtTime(70, t); o.frequency.exponentialRampToValueAtTime(48, t + 0.15);
    og.gain.setValueAtTime(0.45 * v, t); og.gain.setTargetAtTime(0, t + 0.02, 0.05);
    o.connect(og); og.connect(dest); o.start(t); o.stop(t + 0.45);
  }
  // a drop off a fountain's lip, on a high note of the key
  function drip(t, dest) {
    const o = ctx.createOscillator(), g = G(0), f = mtof(pent(16 + ((R() * 5) | 0)));
    o.frequency.setValueAtTime(f, t); o.frequency.exponentialRampToValueAtTime(f * 0.72, t + 0.05);
    g.gain.setValueAtTime(0, t); g.gain.linearRampToValueAtTime(0.09, t + 0.004); g.gain.setTargetAtTime(0, t + 0.01, 0.025);
    o.connect(g); g.connect(dest); o.start(t); o.stop(t + 0.2);
  }
  const chimeAt = (t, dest) => vMallet(t, pent(15 + ((R() * 6) | 0)), 0.16 + R() * 0.12, MALLET.chime, 1.5, dest);
  // a rail joint: a metal click and a knock
  function clack(t, v, dest) {
    const bp = ctx.createBiquadFilter(), g = G(0), o = ctx.createOscillator(), og = G(0);
    bp.type = 'bandpass'; bp.frequency.value = 3000 + R() * 600; bp.Q.value = 4;
    g.gain.setValueAtTime(v * 0.9, t); g.gain.setTargetAtTime(0, t + 0.002, 0.016);
    burst(noise, t, 0.1, bp); bp.connect(g); g.connect(dest);
    o.frequency.setValueAtTime(150, t); o.frequency.exponentialRampToValueAtTime(70, t + 0.05);
    og.gain.setValueAtTime(v * 0.5, t); og.gain.setTargetAtTime(0, t + 0.004, 0.03);
    o.connect(og); og.connect(dest); o.start(t); o.stop(t + 0.2);
  }
  // the truck's music box: one note of the tune on this sixteenth, a little out of tune and wobbling. Each pitch is
  // written into a buffer once (three partials), so a note is one source and a gain, not three oscillators.
  let boxWob = null;
  const boxCache = new Map();
  function boxBuf(m) {
    if (boxCache.has(m)) return boxCache.get(m);
    const rate = 22050, n = Math.round(rate * 2.2), b = ctx.createBuffer(1, n, rate), d = b.getChannelData(0), f = mtof(m);
    for (const [k, a, dk] of MALLET.box) {
      if (f * k > rate * 0.45) continue;
      const w = 2 * Math.PI * f * k / rate, q = Math.exp(-1 / (0.5 * dk * rate)), c = Math.cos(w), sn = Math.sin(w);
      let env = a, x = 1, y = 0;
      for (let i = 0; i < n; i++) { d[i] += env * y * (i < 66 ? i / 66 : 1); const x1 = x * c - y * sn; y = x * sn + y * c; x = x1; env *= q; }
    }
    boxCache.set(m, b);
    return b;
  }
  function boxNote(t, rel, len, s16, dest, v) {
    if (!boxWob) { boxWob = G(14); const l = ctx.createOscillator(); l.frequency.value = 4.6; l.connect(boxWob); l.start(); }
    const src = ctx.createBufferSource(), g = G(0), off = t + 0.1 + len * s16;
    src.buffer = boxBuf(M.key + 24 + rel); src.detune.value = (R() - 0.5) * 34;
    boxWob.connect(src.detune); wowG.connect(src.detune);
    g.gain.setValueAtTime((v || 0.3) * (0.85 + R() * 0.3), t); g.gain.setTargetAtTime(0, off, 0.2);
    src.connect(g); g.connect(dest); src.start(t); src.stop(Math.min(t + 2.2, off + 1));
  }
  /* church bells: one strike per note, additive, written into a buffer once (a buffer per note: cheaper than eight
     live oscillators per strike). The nearest church rings rounds on five bells in the key, then tolls; the others toll
     one bell each, fainter and late by their distance over 343 m/s, and duller. */
  const bellCache = new Map();
  function bellBuf(m) {
    if (bellCache.has(m)) return bellCache.get(m);
    const rate = 11025, n = Math.round(rate * 4.5), b = ctx.createBuffer(1, n, rate), d = b.getChannelData(0), f = mtof(m) / 2;
    for (const [k, a, dk] of MALLET.bell) {
      if (f * k > rate * 0.42) continue;
      const w = 2 * Math.PI * f * k / rate, q = Math.exp(-1 / (1.5 * dk * rate)), c = Math.cos(w), sn = Math.sin(w), ph = R() * 6.283;
      let env = a, x = Math.cos(ph), y = Math.sin(ph);
      for (let i = 0; i < n; i++) { d[i] += env * y; const x1 = x * c - y * sn; y = x * sn + y * c; x = x1; env *= q; }   // a turning phasor: no sin per sample
    }
    for (let i = 0; i < 240; i++) d[i] += (R() * 2 - 1) * 0.25 * Math.exp(-i / 50);        // the clapper
    let pk = 0; for (let i = 0; i < n; i++) pk = Math.max(pk, Math.abs(d[i]));
    for (let i = 0; i < n; i++) d[i] *= 0.8 / pk;
    bellCache.set(m, b);
    return b;
  }
  function strike(t, m, v, dest) { const s = ctx.createBufferSource(), g = G(v); s.buffer = bellBuf(m); s.connect(g); g.connect(dest); s.start(t); }
  function peal(p, it, now) {
    const beat = 60 / M.bpm, t0 = Math.max(gridAt(4), now + 0.05), bells = [9, 8, 7, 6, 5].map(pent);
    let at = t0;
    for (let r = 0; r < 3; r++) for (const m of bells) { strike(at, m, 0.55, p.in); at += beat * 0.75; }
    at += beat;
    for (let k = 0; k < 3; k++) { strike(at, bells[4], 0.62, p.in); at += beat * 2; }
    for (const o of (it.others || []).slice(0, 3)) {
      const lp = ctx.createBiquadFilter(), g = G(0.5 / (1 + o.d / 160)), pn = ctx.createStereoPanner ? ctx.createStereoPanner() : null;
      lp.type = 'lowpass'; lp.frequency.value = 1600 / (1 + o.d / 500);
      lp.connect(g); if (pn) { pn.pan.value = cl(o.pan || 0, -1, 1) * 0.85; g.connect(pn); pn.connect(plBus); } else g.connect(plBus);
      const m = pent(3 + ((o.n || 0) % 4)), late = o.d / 343;
      for (let k = 0; k < 6; k++) strike(t0 + late + beat * (1 + k * 1.75), m, 0.5, lp);
    }
    p.until = at + 5;
  }
  // bells for the current key, a note at a time while the page is idle, so a peal never waits on them
  function bellWarm() {
    const want = [9, 8, 7, 6, 5, 3, 4, 6].map(pent);
    if (bellCache.size > 12) for (const m of [...bellCache.keys()]) if (want.indexOf(m) < 0) bellCache.delete(m);
    for (const m of want) if (!bellCache.has(m)) { bellBuf(m); return; }
  }

  /* ---- rides: the Metro's rail joints click as its hi-hat; the helicopter's rotor chops in time; Soar drops the beat */
  const rotor = {on: false, g: null, chop: null, src: null};
  function rotorOn(on, now) {
    if (on === rotor.on) return;
    rotor.on = on;
    if (on) {
      const lp = ctx.createBiquadFilter();
      lp.type = 'lowpass'; lp.frequency.value = 420;
      rotor.chop = G(0.2); rotor.g = G(0);
      rotor.src = loopSrc(brown, 1, lp, now); lp.connect(rotor.chop); rotor.chop.connect(rotor.g); rotor.g.connect(sfxBus);
      rotor.g.gain.setTargetAtTime(0.22, now, 0.8);
    } else { rotor.g.gain.setTargetAtTime(0, now, 0.5); rotor.src.stop(now + 3); }
  }
  function chopAt(c, t, s16) { for (const k of [0, 0.5]) { const tt = t + k * s16; c.setValueAtTime(1, tt); c.setTargetAtTime(0.16, tt + 0.004, s16 * 0.16); } }

  /* on every sixteenth, music or not: the things that play along, the truck's tune, the rail joints, the rotor,
     and in a rest the lone piano note */
  function step17(t, s16, s) {
    if (s === 0 && REST.on && M.bar >= REST.noteBar) {
      REST.noteBar = M.bar + 2 + ((R() * 3) | 0);
      motifNote(t + R() * 0.02, pent(8 + ((R() * 7) | 0)), 0.36, 14 * s16, restBus);
    }
    for (const p of PLX.m.values()) {
      if (p.kind === 'truck') { for (const n of TUNEAT[PLX.pos % 64] || []) boxNote(t, n[0], n[2], s16, p.in); }
      else if (p.kind === 'chimes') { if (PLX.gust > t && s % 2 === 0 && R() < 0.6) chimeAt(t, p.in); }
      else if (p.kind === 'pumpjack') { if (s === 0) creak(t, p.in, 1); }
      else if (p.kind === 'fountain') { if (R() < 0.16) drip(t, p.in); }
    }
    PLX.pos++;
    if (W17.ride === 'metro' && W17.rideV > 2 && (s === 0 || s === 1 || s === 8 || s === 9 || (W17.rideV > 14 && (s === 4 || s === 12))))
      clack(t, cl(W17.rideV / 30, 0.3, 1) * (s % 2 ? 0.7 : 1) * (W17.tunnel ? 1.15 : 0.9), railBus);
    if (rotor.on) chopAt(rotor.chop.gain, t, s16);
  }

  /* what the page says, a few times a second (DVSound.scene): every key is optional */
  function world17(s) {
    const now = ctx.currentTime;
    if (typeof s.hood === 'string' && s.hood) W17.hoodNext = s.hood;
    if (s.ridge !== undefined) W17.ridge = cl(+s.ridge || 0, 0, 1);
    if (s.era) W17.colour = s.era;
    if (s.seaKm !== undefined && Math.abs(s.seaKm - W17.seaKm) > 0.2) { W17.seaKm = +s.seaKm; padIn.frequency.setTargetAtTime(cl(800 + 75 * W17.seaKm, 800, 2300), now, 4); }
    if (s.sky && s.sky !== W17.sky) { W17.sky = s.sky; sky17(now); }
    if (s.vista !== undefined) vista17(+s.vista || 0, now);
    if (s.slap !== undefined) {
      setT(slapD.delayTime, cl(+s.slap || 0.04, 0.012, 0.2), now, 0.1);
      setT(slapSend.gain, E.muted.has('fx:slap') ? 0 : 0.55 * cl(+s.slapK || 0, 0, 1), now, 0.3);
    }
    if ('ride' in s) {
      W17.ride = s.ride || null; W17.rideV = +s.rideV || 0; W17.tunnel = !!s.tunnel; W17.climb = +s.climb || 0;
      setT(padSwell.gain, W17.ride === 'soar' ? 1 + 0.9 * cl(W17.climb / 12, 0, 1) : 1, now, 1.6);
      rotorOn(W17.ride === 'heli' && E.sfxOn && !E.muted.has('fx:rotor'), now);
    }
    if (s.ev) event17(s.ev, now);
    if (s.prefetch) ensureLoop(s.prefetch, ctx);
    if (s.bellsNear !== undefined) W17.bellsNear = !!s.bellsNear;
    if ('placed' in s || 'scene' in s) { W17.seen = now; placedUpdate(s.placed || [], now); }
    rev17(now);
  }
  function tick17(now) {
    if (!W17.on) { W17.on = true; W17.t0 = W17.lastT = now; REST.next = now + 1080 + R() * 420; REST.cool = now + 150; }
    const dt = cl(now - W17.lastT, 0, 0.5);
    W17.lastT = now;
    // the band eases in over seconds and out slower, so a nudge between standing and walking does not pump it
    M.tauK = 3;
    M.Ie += (M.wantI - M.Ie) * (1 - Math.exp(-dt / (M.wantI > M.Ie ? 3.5 : 7)));
    if (!hear) M.I = M.Ie;
    rest17(now, dt);
    if (now >= W17.ltT && !hear) { W17.ltT = now + 0.25; layerTargets(now); }
    setT(restBus.gain, REST.on && E.musicOn && !hear && !E.muted.has('mus:piano') ? LEVEL.piano * 0.9 : 0, now, 0.5);
    setT(railBus.gain, E.musicOn && !hear && !E.muted.has('fx:rail') ? LEVEL.drums * 0.9 : 0, now, 0.2);
    setT(plBus.gain, hear || !E.sfxOn ? 0 : 1, now, 0.15);
    if (rotor.on && (hear || !E.sfxOn || W17.ride !== 'heli')) rotorOn(false, now);
    // the page has stopped saying where things are (a show, a sheet over the view): the placed sounds go quiet
    if (PLX.m.size && now - W17.seen > 1.2) placedUpdate([], now);
    // gusts for the chimes: the wind's own when it blows, otherwise now and then
    if (A.windT !== PLX.windT) { PLX.windT = A.windT; PLX.gust = now + 1.2 + R() * 1.6; }
    else if (now >= PLX.gustT) { PLX.gust = now + 1.6 + R() * 2; PLX.gustT = now + 4 + R() * 7; }
    for (let i = PLX.dying.length - 1; i >= 0; i--) if (now > PLX.dying[i].dead) { const p = PLX.dying[i]; try { (p.pan || p.g).disconnect(); } catch (e) { /* gone */ } PLX.dying.splice(i, 1); }
    // the car radios' loops, rendered once, a few seconds after the sound starts
    if (!W17.radios && now - W17.t0 > 4) { W17.radios = true; renderRadios(ctx); }
    if (W17.bellsNear && now - W17.t0 > 6) bellWarm();
  }

  /* a few bars of a car radio, for the loops (rendered offline once, at 22 kHz, then played on the page's own context) */
  function sketch(kind, t0) {
    for (const k of LAYERS) bus[k].gain.value = k === 'pad' ? LEVEL.pad * 0.8 : LEVEL[k];
    const key = M.key, bpm = {cumbia: 96, doowop: 66, thump: 78, talk: 90}[kind], beat = 60 / bpm, s16 = beat / 4;
    const stab = (t, notes, v, len) => {
      for (const m of notes) {
        const g = G(0), lp = ctx.createBiquadFilter(), a = osc('sawtooth', mtof(m), t, t + len + 0.3), b = osc('sawtooth', mtof(m) * 1.004, t, t + len + 0.3);
        lp.type = 'lowpass'; lp.frequency.setValueAtTime(3200, t); lp.frequency.setTargetAtTime(1400, t, 0.06);
        g.gain.setValueAtTime(0, t); g.gain.linearRampToValueAtTime(v, t + 0.015); g.gain.setTargetAtTime(0, t + len, 0.05);
        a.connect(lp); b.connect(lp); lp.connect(g); g.connect(bus.lead);
      }
    };
    if (kind === 'cumbia') {
      for (let bar = 0; bar < 2; bar++) {
        const tb = t0 + bar * 4 * beat, root = bar ? 7 : 0, tri = bar ? [key + 19, key + 23, key + 26] : [key + 14, key + 18, key + 21];
        for (let q = 0; q < 4; q++) {
          const tq = tb + q * beat;
          hissTo(tq, 0.16, 0.22, 'bandpass', 4200, 0, 2, bus.drums); hissTo(tq + 2 * s16, 0.05, 0.16, 'bandpass', 4200, 0, 2, bus.drums); hissTo(tq + 3 * s16, 0.05, 0.16, 'bandpass', 4200, 0, 2, bus.drums);
          if (q % 2 === 1) { dTom(tq + 2 * s16, 0.4, 240); stab(tq + 2 * s16, tri, 0.16, s16 * 1.6); }
          if (q === 3 && bar) dTom(tq + 3 * s16, 0.35, 190);
        }
        vBass(tb, key - 12 + root, 0.8, beat * 1.5); vBass(tb + 2 * beat, key - 12 + root + 7, 0.7, beat * 1.5);
        if (bar) vGlide(tb, [[key + 21, 0, s16 * 1.8], [key + 19, s16 * 2, s16 * 1.8], [key + 18, s16 * 4, s16 * 3.6]], 0.7, 'horn');
      }
    } else if (kind === 'doowop') {
      const ch = [[0, [0, 4, 7]], [9, [0, 3, 7]], [5, [0, 4, 7]], [7, [0, 4, 7]]];
      ch.forEach(([r, tri], i) => {
        const tc = t0 + i * 2 * beat, notes = tri.map((x) => key + 12 + ((r + x) % 12));
        for (let k = 0; k < 6; k++) for (const m of notes) vPiano(tc + k * beat / 3, m + (k % 3 === 0 ? 0 : 12), k % 3 === 0 ? 0.32 : 0.2, beat / 3);
        vBass(tc, key - 12 + r, 0.75, beat * 0.9); vBass(tc + beat, key - 12 + r + 7, 0.6, beat * 0.9);
        // the "ooh": a few saws through two vowel formants
        const f1 = ctx.createBiquadFilter(), f2 = ctx.createBiquadFilter(), g = G(0);
        f1.type = 'bandpass'; f1.frequency.value = 330; f1.Q.value = 3; f2.type = 'bandpass'; f2.frequency.value = 820; f2.Q.value = 4;
        for (const m of notes) { const o = osc('sawtooth', mtof(m), tc, tc + 2 * beat + 0.5); o.connect(f1); o.connect(f2); }
        f1.connect(g); f2.connect(g); g.connect(bus.lead);
        g.gain.setValueAtTime(0, tc); g.gain.linearRampToValueAtTime(0.5, tc + 0.25); g.gain.setTargetAtTime(0, tc + 2 * beat - 0.1, 0.12);
      });
      dSnare(t0 + beat, 0.25, true); dSnare(t0 + 3 * beat, 0.25, true); dSnare(t0 + 5 * beat, 0.25, true); dSnare(t0 + 7 * beat, 0.25, true);
    } else if (kind === 'thump') {
      for (let bar = 0; bar < 2; bar++) {
        const tb = t0 + bar * 4 * beat;
        for (const q of [0, 1.5, 2.5]) {
          const t = tb + q * beat, o = ctx.createOscillator(), g = G(0);
          o.frequency.setValueAtTime(120, t); o.frequency.exponentialRampToValueAtTime(mtof(key - 24), t + 0.07);
          g.gain.setValueAtTime(0.9, t); g.gain.setTargetAtTime(0, t + 0.05, 0.28);
          o.connect(g); g.connect(bus.bass); o.start(t); o.stop(t + 1.4);
        }
        dClap(tb + beat, 0.4); dClap(tb + 3 * beat, 0.4);
        for (let k = 0; k < 8; k++) dHat(tb + k * beat / 2, 0.16, 0);
      }
    } else if (kind === 'talk') {
      const s = ctx.createBufferSource(), g = G(0.8);
      s.buffer = talkBuffer(6.5); s.connect(g); g.connect(sfxBus); s.start(t0);
    }
    return {cumbia: 8 * beat, doowop: 8 * beat, thump: 8 * beat, talk: 6.5}[kind];
  }
  function hissTo(t, dur, vel, type, f0, f1, q, dest) { fxTo = dest; hiss(t, dur, vel, type, f0, f1, q); fxTo = null; }
  // talk radio with the words taken out: a voice's pitch and two formants that move syllable by syllable, phrases and pauses
  function talkBuffer(sec) {
    const n = Math.floor(sr * sec), b = ctx.createBuffer(1, n, sr), d = b.getChannelData(0), V = [[700, 1150], [400, 1900], [300, 850], [550, 1700], [650, 1050]];
    let i = Math.floor(sr * 0.1), ph = 0, l1 = 0, b1 = 0, l2 = 0, b2 = 0;
    while (i < n - sr * 0.3) {
      const syl = 4 + ((R() * 9) | 0), f0 = 105 + R() * 25;
      for (let k = 0; k < syl && i < n - sr * 0.3; k++) {
        const len = Math.floor(sr * (0.11 + R() * 0.09)), v = V[(R() * V.length) | 0], k1 = 2 * Math.sin(Math.PI * v[0] / sr), k2 = 2 * Math.sin(Math.PI * v[1] / sr);
        const fs = f0 * (1.1 - 0.25 * k / syl) * (0.95 + R() * 0.1);
        for (let j = 0; j < len && i + j < n; j++) {
          ph += fs / sr; if (ph > 1) ph -= 1;
          const src = (ph < 0.3 ? 1 : -0.4) + (R() * 2 - 1) * 0.15, e = Math.sin(Math.PI * j / len) ** 0.6;
          l1 += k1 * b1; b1 += k1 * (src - l1 - 0.3 * b1); l2 += k2 * b2; b2 += k2 * (src - l2 - 0.4 * b2);
          d[i + j] = (b1 * 0.5 + b2 * 0.3) * e * 0.12;
        }
        i += len + Math.floor(sr * R() * 0.03);
      }
      i += Math.floor(sr * (0.25 + R() * 0.45));
    }
    return b;
  }

  /* the sound check: each of these plays by itself for a few seconds */
  const FX17 = {
    icecream(t) { const s16 = 60 / M.bpm / 4; for (let k = 0; k < 26; k++) for (const n of TUNEAT[(62 + k) % 64] || []) boxNote(t + k * s16, n[0], n[2], s16, sfxBus, 0.34); },
    bells(t) {
      const beat = 60 / M.bpm, near = G(1), far = G(0.4), lp = ctx.createBiquadFilter();
      near.connect(sfxBus); lp.type = 'lowpass'; lp.frequency.value = 900; lp.connect(far); far.connect(sfxBus);
      [9, 8, 7, 6, 5].forEach((d, k) => strike(t + k * beat * 0.75, pent(d), 0.5, near));
      for (let k = 0; k < 3; k++) strike(t + 0.9 + k * beat * 1.75, pent(3), 0.5, lp);
    },
    door(t) {
      const play = (at) => {
        const lp = ctx.createBiquadFilter(), g = G(0), s = loopSrc(LOOPS.rock, keyRate(), lp, at);
        lp.type = 'lowpass'; lp.frequency.value = 520; lp.connect(g); g.connect(sfxBus);
        g.gain.setValueAtTime(0, at); g.gain.linearRampToValueAtTime(0.5, at + 0.4); g.gain.setTargetAtTime(0, at + 5, 0.3); s.stop(at + 7);
      };
      if (LOOPS.rock) play(t); else ensureLoop('rock', ctx).then(() => { if (LOOPS.rock) play(ctx.currentTime + 0.05); });
    },
    radio(t) {
      const k = LOOPS.cumbia ? 'cumbia' : null;
      if (!k) { renderRadios(ctx); return; }
      const hp = ctx.createBiquadFilter(), lp = ctx.createBiquadFilter(), g = G(0), pn = ctx.createStereoPanner ? ctx.createStereoPanner() : null, s = loopSrc(LOOPS[k], keyRate() * 1.04, hp, t);
      hp.type = 'highpass'; hp.frequency.value = 260; lp.type = 'lowpass'; lp.frequency.value = 3300; hp.connect(lp); lp.connect(g);
      if (pn) { pn.pan.setValueAtTime(-0.8, t); pn.pan.linearRampToValueAtTime(0.8, t + 5); g.connect(pn); pn.connect(sfxBus); } else g.connect(sfxBus);
      s.playbackRate.setValueAtTime(keyRate() * 1.04, t + 2.2); s.playbackRate.linearRampToValueAtTime(keyRate() * 0.96, t + 2.8);   // it passes
      g.gain.setValueAtTime(0, t); g.gain.linearRampToValueAtTime(0.4, t + 2.4); g.gain.linearRampToValueAtTime(0, t + 5.5); s.stop(t + 6);
    },
    chimes(t) { const s16 = 60 / M.bpm / 4; for (let k = 0; k < 7; k++) chimeAt(t + k * 2 * s16 + (k > 3 ? 4 * s16 : 0), sfxBus); },
    pumpjack(t) { creak(t, sfxBus, 0.8); creak(t + 240 / M.bpm, sfxBus, 0.8); },
    hum(t) { const p = {in: G(0.12)}; p.in.connect(sfxBus); humSet(p, t); p.in.gain.setTargetAtTime(0, t + 3.6, 0.3); for (const o of p.set.o) o.stop(t + 5); },
    fountain(t) {
      const bp = ctx.createBiquadFilter(), g = G(0), s16 = 60 / M.bpm / 4;
      bp.type = 'bandpass'; bp.frequency.value = 2400; bp.Q.value = 0.5;
      burst(noise, t, 4.2, bp); bp.connect(g); g.connect(sfxBus);
      g.gain.setValueAtTime(0, t); g.gain.linearRampToValueAtTime(0.2, t + 0.4); g.gain.setTargetAtTime(0, t + 3.6, 0.2);
      for (let k = 0; k < 24; k++) if (R() < 0.4) drip(t + k * s16, sfxBus);
    },
    bloom(t) { const g = G(1.6); g.connect(sfxBus); bloom(t, g); },
    slap(t) { slapD.delayTime.setValueAtTime(0.045, t); slapSend.gain.setValueAtTime(0.55, t); slapSend.gain.setValueAtTime(0, t + 2.5); for (let k = 0; k < 5; k++) FX.step(t + k * 0.42, 0); },
    rail(t) { const s16 = 60 / M.bpm / 4; for (let k = 0; k < 32; k++) { const s = k % 16; if (s === 0 || s === 1 || s === 8 || s === 9 || s === 4 || s === 12) clack(t + k * s16, s % 2 ? 0.6 : 0.85, sfxBus); } },
    rotor(t) {
      const lp = ctx.createBiquadFilter(), c = G(0.2), g = G(0), s16 = 60 / M.bpm / 4, s = loopSrc(brown, 1, lp, t);
      lp.type = 'lowpass'; lp.frequency.value = 420; lp.connect(c); c.connect(g); g.connect(sfxBus);
      g.gain.setValueAtTime(0, t); g.gain.linearRampToValueAtTime(0.3, t + 0.8); g.gain.setTargetAtTime(0, t + 3.8, 0.3); s.stop(t + 5.5);
      for (let k = 0; k < 28; k++) chopAt(c.gain, t + k * s16, s16);
    }
  };
  const LONG17 = new Set(['fx:icecream', 'fx:door', 'fx:radio', 'fx:bells', 'fx:bloom', 'fx:hum', 'fx:fountain', 'fx:rotor', 'fx:rail']);
  function install17() {
    Object.assign(FX, FX17);
    const step0 = FX.step;
    FX.step = (t, surf) => { fxTo = stepBus; try { step0(t, surf); } finally { fxTo = null; } };     // footsteps go by the slap echo
    const heli0 = FX.heli;
    FX.heli = (t, v) => { if (rotor.on && !hear) return; heli0(t, v); };                         // the ride's rotor stands in for it
    const amb0 = E.amb;
    E.amb = (lev) => { amb0(lev); world17(lev); };                                              // DVSound.scene passes everything here
    const set0 = E.setScene;
    E.setScene = (name) => { if (SCENES[name] && SCENES[name].live && M.want !== name) enterLive17(name); set0(name); };
    const tick0 = E.tick;
    E.tick = () => { tick0(); tick17(ctx.currentTime); };
    const hear0 = E.hear;
    E.hear = (key) => { const r = hear0(key); if (r && hear && LONG17.has(key)) hear.until = ctx.currentTime + 7.5; if (r && hear) for (const [id, p] of PLX.m) { stopPlaced(p, ctx.currentTime, 0.1); PLX.m.delete(id); } return r; };
    E.world = world17; E.sketch = sketch;
    // for tests: the state, and a few handles a timeline in offline17 can call
    E.r17 = {W17, REST, PLX, beginRest, endRest, bloom: () => bloom(gridAt(4), bloomBus), bellBuf, padNotes, scene: (now, name) => E.setScene(name), setRest: (now, o) => Object.assign(REST, o),
      ping: (now, m) => { const g = G(1), s = G(0.5); g.connect(musicBus); g.connect(s); s.connect(revIn); vPiano(now + 0.02, m || 74, 0.7, 0.1, g); },
      state: () => ({rest: REST.on, why: REST.why, still: +REST.still.toFixed(1), next: +(REST.next - ctx.currentTime).toFixed(0), hood: W17.hood, hoodNext: W17.hoodNext, fig: W17.fig,
        motif: M.motif.map((n) => n.st + ':' + n.deg).join(' '), colour: W17.colour, ridge: W17.ridge, seaKm: W17.seaKm, sky: W17.sky, vista: +W17.vista.toFixed(2), blooms: W17.blooms,
        ride: W17.ride, I: +M.I.toFixed(3), Ie: +M.Ie.toFixed(3), key: M.key, bar: M.bar, bpm: +M.bpm.toFixed(1), chordLen: M.chordLen, scene: M.scene, tune: +PLX.tune.toFixed(3), band: +PLX.band.toFixed(3), rotor: rotor.on,
        placed: [...PLX.m.values()].map((p) => p.kind + ":" + p.id), pl: [...PLX.m.values()].map((p) => ({k: p.kind, g: +p.g.gain.value.toFixed(3), f: Math.round(p.lp.frequency.value), pan: p.pan ? +p.pan.pan.value.toFixed(2) : 0, r: p.src ? +p.src.playbackRate.value.toFixed(4) : 1})),
        revFb: +revFb.gain.value.toFixed(3), wow: +wowG.gain.value.toFixed(2), slap: +slapSend.gain.value.toFixed(3), swell: +padSwell.gain.value.toFixed(3), gains: Object.fromEntries(LAYERS.map((k) => [k, +M.gain[k].toFixed(3)]))})};
  }

  /* ---------------------------------------------------------------- round 17 air: rain, and gusts in the wind
     The page says what the weather is with E.air({rain, sa, gust}) a few times a second (engine.js, the round 17 air
     section): rain 0 to 1 while rain is falling where you are, sa 1 on a Santa Ana day, gust 0 to 1 as the trees sway.
     Rain is a soft hiss, a gutter's trickle and now and then a drop off the eaves (a tick of filtered noise, never a
     tone), on the ambience bus, with its own sound check row (amb:rain); it goes quiet within a second or two once the
     page stops saying it rains. A Santa Ana adds nothing new: it raises the wind and swells it with the gusts. */
  const AIRW = {rain: 0, sa: 0, gust: 0, seen: -9, N: null, drip: 0, wob: 0};
  function airInstall() {
    const amb0 = E.amb;
    E.amb = (lev) => { if (AIRW.sa > 0 && lev && lev.wind !== undefined) lev = Object.assign({}, lev, {wind: Math.max(lev.wind, 0.55 * AIRW.sa)}); amb0(lev); };
    const tick0 = E.tick;
    E.tick = () => { tick0(); airTickS(ctx.currentTime); };
    E.air = (s) => { AIRW.rain = cl(+s.rain || 0, 0, 1); AIRW.sa = cl(+s.sa || 0, 0, 1); AIRW.gust = cl(+s.gust || 0, 0, 1); AIRW.seen = ctx.currentTime; };
    E.airState = () => ({rain: AIRW.rain, sa: AIRW.sa, gust: AIRW.gust, hiss: AIRW.N ? +AIRW.N.hiss.gain.value.toFixed(4) : 0, gutter: AIRW.N ? +AIRW.N.gut.gain.value.toFixed(4) : 0,
      gustGain: A.nodes && A.nodes.gust ? +A.nodes.gust.gain.value.toFixed(3) : 1, wind: A.nodes ? +A.nodes.wind.gain.value.toFixed(4) : 0});
  }
  function airNodes(t) {
    const N = AIRW.N = {}, src = (buf, rate) => { const s = ctx.createBufferSource(); s.buffer = buf; s.loop = true; s.playbackRate.value = rate; s.start(t); return s; };
    const hp = ctx.createBiquadFilter(), lp = ctx.createBiquadFilter(), bp = ctx.createBiquadFilter();
    hp.type = 'highpass'; hp.frequency.value = 2400; hp.Q.value = 0.5; lp.type = 'lowpass'; lp.frequency.value = 8500; lp.Q.value = 0.5;
    bp.type = 'bandpass'; bp.frequency.value = 900; bp.Q.value = 1.2;
    N.hiss = G(0); N.gut = G(0); N.bp = bp;
    src(noise, 0.97).connect(hp); hp.connect(lp); lp.connect(N.hiss); N.hiss.connect(ambBus);
    src(brown, 1.3).connect(bp); bp.connect(N.gut); N.gut.connect(ambBus);
  }
  function airDrip(t, v) {
    const b = ctx.createBiquadFilter(), g = G(0);
    b.type = 'bandpass'; b.frequency.value = 1400 + R() * 1600; b.Q.value = 3;
    g.gain.setValueAtTime(0, t); g.gain.linearRampToValueAtTime(v, t + 0.004); g.gain.setTargetAtTime(0, t + 0.01, 0.018);
    burst(noise, t, 0.12, b); b.connect(g); g.connect(ambBus);
  }
  function airTickS(now) {
    const live = now - AIRW.seen < 1.2;
    const want = hear ? (hear.key === 'amb:rain' ? 1 : 0) : E.muted.has('amb:rain') || !live ? 0 : AIRW.rain * (E.sfxOn ? 1 : 0);
    if (want > 0.01 && !AIRW.N) airNodes(now);
    const N = AIRW.N;
    if (N) {
      setT(N.hiss.gain, 0.05 * want, now, hear ? 0.12 : 1.2);
      setT(N.gut.gain, 0.045 * want, now, hear ? 0.12 : 1.5);
      if (want > 0.01 && now >= AIRW.wob) { setT(N.bp.frequency, 650 + R() * 700, now, 0.6); AIRW.wob = now + 0.5 + R() * 1.5; }
      if (want > 0.05 && now >= AIRW.drip) { airDrip(now + 0.02, 0.05 * want * (0.4 + R() * 0.6)); AIRW.drip = now + 0.15 + R() * R() * 1.6; }
    }
    const AN = A.nodes;
    if (AN && AN.gust) setT(AN.gust.gain, hear || !live ? 1 : 1 + AIRW.sa * (AIRW.gust * 1.3 - 0.35), now, 0.5);
  }

  /* ---------------------------------------------------------------- round 17: riding
     The sounds of whatever carries you, and only while it does: the wind of your own speed, a bike's
     freewheel ticking while you coast, a longboard's wheels on concrete and the clack of each seam, a bus's
     or a boat's engine (a low noise that only gets louder or quieter, never changes pitch), the boat's
     wash. The page says what you are on with E.ride({kind, v, coast}) a few times a second; kind null is
     on foot, and everything fades out. One-offs: the stop bell, the bus doors, the canopy opening. */
  const RV = {kind: null, v: 0, coast: false, n: null, tick: 0, seam: 0, set: {}};
  function rideNodes(t) {
    if (RV.n) return RV.n;
    const N = RV.n = {};
    const loop = (buf, rate) => { const s = ctx.createBufferSource(); s.buffer = buf; s.loop = true; s.playbackRate.value = rate; s.start(t); return s; };
    const filt = (type, f, q) => { const b = ctx.createBiquadFilter(); b.type = type; b.frequency.value = f; b.Q.value = q; return b; };
    N.wind = G(0); { const f = filt('bandpass', 650, 0.5); loop(noise, 0.9).connect(f); f.connect(N.wind); }
    N.roll = G(0); { const f = filt('bandpass', 1900, 0.9); loop(noise, 1.05).connect(f); f.connect(N.roll); }
    N.eng = G(0); { const f = filt('lowpass', 150, 0.8); loop(brown, 0.7).connect(f); f.connect(N.eng); }
    N.wash = G(0); { const f = filt('bandpass', 900, 0.4); loop(noise, 0.8).connect(f); f.connect(N.wash); }
    for (const k of ['wind', 'roll', 'eng', 'wash']) N[k].connect(sfxBus);
    return N;
  }
  function hubClick(t, v) { hiss(t, 0.008, v, 'bandpass', 5000 + R() * 700, 0, 3); }
  function seamClack(t, v) { note(t, 'sine', 95, 0.05, 0.07 * v, sfxBus, 70); hiss(t, 0.02, 0.05 * v, 'bandpass', 900, 0, 1); }
  function rideTick(now) {
    const s = RV;
    if (!s.kind && !s.n) return;
    const N = rideNodes(now), k = s.kind, v = s.v, on = (name) => (E.sfxOn && !hear && !E.muted.has('fx:' + name) ? 1 : 0);
    const lev = (name, val) => { if (Math.abs((s.set[name] || 0) - val) > 0.003) { s.set[name] = val; N[name].gain.setTargetAtTime(val, now, 0.35); } };
    lev('wind', on('ridewind') * (k === 'bike' || k === 'board' || k === 'glide' ? cl((v - 2) / 14, 0, 1) * 0.22 : k === 'boat' ? 0.05 : 0));
    lev('roll', on('wheels') * (k === 'board' ? cl(v / 7, 0, 1) * 0.15 : k === 'bike' ? cl(v / 12, 0, 1) * 0.03 : 0));
    lev('eng', on(k === 'boat' ? 'boatride' : 'busride') * (k === 'bus' ? 0.14 + cl(v / 12, 0, 1) * 0.1 : k === 'boat' ? 0.2 : 0));
    lev('wash', on('boatride') * (k === 'boat' ? 0.03 + cl(v / 20, 0, 1) * 0.06 : 0));
    // a freewheel ticks while the wheel turns and the pedals do not
    if (k === 'bike' && s.coast && v > 0.8 && on('hub')) {
      const rate = Math.min(26, v * 3.2);
      if (s.tick < now) s.tick = now + 0.02;
      while (s.tick < now + 0.2) { hubClick(s.tick, 0.08); s.tick += (0.9 + R() * 0.2) / rate; }
    }
    // a board's wheels clack over the joints in the concrete, one every metre and a half
    if (k === 'board' && v > 1 && on('wheels')) {
      if (s.seam < now) s.seam = now + 0.05;
      while (s.seam < now + 0.2) { seamClack(s.seam, cl(v / 6, 0.3, 1)); s.seam += 1.5 / v; }
    }
  }
  E.ride = (st) => { RV.kind = (st && st.kind) || null; RV.v = (st && st.v) || 0; RV.coast = !!(st && st.coast); };
  Object.assign(FX, {
    hub(t) { for (let k = 0, at = t; k < 70; k++) { hubClick(at, 0.1); at += 1 / (24 - k * 0.25); } },
    ridewind(t) { hiss(t, 3.5, 0.22, 'bandpass', 500, 900, 0.5); },
    wheels(t) { hiss(t, 3.5, 0.12, 'bandpass', 1900, 1500, 0.9); for (let k = 0; k < 9; k++) seamClack(t + 0.2 + k * 0.36, 0.8); },
    busride(t) { hiss(t, 4, 0.3, 'lowpass', 150, 0, 0.8, brown); },
    boatride(t) { hiss(t, 4, 0.3, 'lowpass', 150, 0, 0.8, brown); hiss(t, 4, 0.08, 'bandpass', 900, 700, 0.4); },
    cord(t) { note(t, 'sine', 1760, 0.6, 0.08); note(t, 'sine', 1760 * 2.76, 0.3, 0.02); },
    doors(t) { hiss(t, 0.9, 0.12, 'highpass', 2500, 0, 0.7); note(t + 0.85, 'sine', 120, 0.12, 0.08, sfxBus, 80); },
    canopy(t) { hiss(t, 0.5, 0.14, 'bandpass', 300, 900, 0.8); hiss(t + 0.35, 0.35, 0.1, 'bandpass', 200, 120, 0.9); }
  });

  /* ---------------------------------------------------------------- round 17 lures: a beach fire
     The crackle of a fire in a ring on the sand, placed where the fire is: engine.js (the round 17 lures
     section) puts it in the placed list while a lit fire is on screen and within 32 m, so it goes with what
     you see. A soft hiss of burning wood with sparse pops and ticks, built once into a looped buffer with its
     own random numbers (the score's are left alone), its ends crossfaded so the loop does not click. */
  let fireB = null;
  function fireBuf() {
    if (fireB) return fireB;
    const n = Math.floor(sr * 2.7), m = Math.floor(sr * 0.06), a = new Float32Array(n + m);
    let q = 1709, lo = 0;
    const rnd = () => { q = (Math.imul(q, 1103515245) + 12345) & 0x7fffffff; return q / 0x7fffffff; };
    for (let i = 0; i < n + m; i++) { lo += 0.06 * (rnd() * 2 - 1 - lo); a[i] = lo * 0.5; }               // the wood burning
    for (let k = 0; k < 38; k++) {                                                                         // pops and ticks
      const i0 = Math.floor(rnd() * (n + m - sr * 0.04)), len = Math.floor(sr * (0.003 + rnd() * 0.018)), v = rnd() < 0.2 ? 0.7 + rnd() * 0.3 : 0.12 + rnd() * 0.25;
      let prev = 0;
      for (let i = 0; i < len; i++) { const w = rnd() * 2 - 1; a[i0 + i] += (w - prev) * v * Math.exp(-4 * i / len); prev = w; }
    }
    const b = ctx.createBuffer(1, n, sr), d = b.getChannelData(0);
    for (let i = 0; i < n; i++) d[i] = i < m ? a[i] * (i / m) + a[n + i] * (1 - i / m) : a[i];
    return (fireB = b);
  }
  MUTE17.fire = 'fx:fire';
  FX.fire = (t) => {                     // the sound check: four seconds of it
    const g = G(0), s = loopSrc(fireBuf(), 1, g, t);
    g.connect(sfxBus); g.gain.setValueAtTime(0, t); g.gain.linearRampToValueAtTime(0.3, t + 0.3); g.gain.setTargetAtTime(0, t + 3.6, 0.25); s.stop(t + 5);
  };

  /* ---------------------------------------------------------------- driving it */
  E.start = (t) => { M.next = (t || ctx.currentTime) + 0.08; ambStart(t || ctx.currentTime); layerTargets(t || ctx.currentTime); };
  /* schedule everything up to `until` (seconds on the context's clock) */
  E.pump = (until) => {
    while (M.next < until) {
      const s16 = 60 / M.bpm / 4, sw = M.sc.swing, d = 2 * s16 * (M.ix % 2 ? 1 - sw : sw);
      if (Math.abs(M.dlyT - s16 * 3) > 1e-4) { M.dlyT = s16 * 3; dly.delayTime.setTargetAtTime(M.dlyT, M.next, 0.05); }
      if (E.musicOn || (hear && hear.grp === 'mus')) step(M.next, s16); else if (M.ix % 16 === 0) { M.bar++; layerTargets(M.next); }
      step17(M.next, s16, M.ix % 16);
      M.next += d; M.ix++;
    }
  };
  E.tick = () => {
    const now = ctx.currentTime;
    if (hear && now >= hear.until) hearEnd(now);
    if (M.next < now - 0.25) { M.next = now + 0.06; M.ix = Math.ceil(M.ix / 16) * 16; }      // the tab was asleep: pick up on a bar line
    E.pump(now + 0.4);
    ambTick(now);
    rideTick(now);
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
  install17();
  airInstall();      // round 17 air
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
  ['In the sky', [['fx:thump', 'Fireworks far off (Fourth of July night)']]],
  ['At games and shows', [['fx:cheer', 'Cheer'], ['fx:applause', 'Applause'], ['fx:laugh', 'Laughter'], ['fx:groan', 'Groan'], ['fx:organ', 'Ballpark organ'], ['fx:whistle', 'Whistle'],
    ['fx:blip', 'Arcade blip'], ['fx:crash', 'Crash'], ['fx:over', 'Game over'], ['fx:splash', 'Splash']]],
  // round 17: sounds with a place in the world (two at most at once), and what the ground and the rides do
  ['Out in the world', [['fx:bells', 'Church bells (dawn, noon, dusk)'], ['fx:door', 'A band through a club wall'], ['fx:icecream', 'Ice-cream truck'],
    ['fx:radio', 'A car radio going by'], ['fx:chimes', 'Wind chimes on a porch'], ['fx:pumpjack', 'Pumpjack creak'], ['fx:hum', 'Power line hum'],
    ['fx:fountain', 'Fountain'], ['fx:bloom', 'Chime when the view opens'], ['fx:slap', 'Footsteps echo in an alley'], ['fx:rail', 'Rail joints (Metro)'],
    ['fx:rotor', 'Rotor (helicopter ride)']]]
];
// round 17: what you hear while riding something (engine.js, the round 17 move section)
PARTS.push(['Riding', [['fx:ridewind', 'Wind as you ride'], ['fx:hub', 'Bike freewheel, coasting'], ['fx:wheels', 'Longboard wheels'], ['fx:busride', 'Bus engine'],
  ['fx:boatride', 'Boat engine and wash'], ['fx:cord', 'Bus stop bell'], ['fx:doors', 'Bus doors'], ['fx:canopy', 'Paraglider opening']]]);
PARTS[1][1].push(['amb:rain', 'Rain and the gutters (rainy days)']);      // round 17 air
PARTS.find((p) => p[0] === 'Out in the world')[1].push(['fx:fire', 'A beach fire crackling']);        // round 17 lures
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
  /* round 17: what you are riding, a few times a second: {kind: bike|board|glide|bus|boat|null, v m/s, coast} */
  ride(s) { if (eng) eng.ride(s); },
  /* round 17 air: the weather, a few times a second: {rain 0 to 1, sa 0 or 1, gust 0 to 1} */
  air(s) { if (eng && eng.air) eng.air(s); },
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
    e.M.I = e.M.wantI = e.M.Ie = o.move === 0 ? 0.12 : o.move === 1 ? 0.62 : 1;
    if (o.bpm) e.M.bpm = o.bpm;                                   // round 17: a loop starts at its own tempo
    if (o.keyTimer !== undefined) e.M.keyTimer = o.keyTimer;      // 10: the piece changes key at its second eight-bar section
    e.start(0);
    if (o.solo) for (const k in e.bus) if (k !== o.solo) e.bus[k].disconnect();
    const end = o.until || sec;                                    // round 17: until, so a loop's last notes ring into the tail only
    if (o.chunk && !o.amb) {                                       // round 17: half a second of the score at a time, so the page never waits long
      e.pump(Math.min(end, 0.6));
      for (let t = 0.25; t < end - 0.35; t += 0.5) { const at = t; ctx.suspend(at).then(() => { e.pump(Math.min(end, at + 0.85)); ctx.resume(); }); }
    } else e.pump(end);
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

/* ---------------------------------------------------------------- round 17: loops rendered once, for club doors and car radios */
const LOOPS = {}, LOOPING = {};
let radiosP = null;
// a buffer `len` seconds long from a render that started at at0, with what rang on past the end folded onto the start
function fold17(ctx, ch, rate, at0, len) {
  const i0 = Math.round(at0 * rate), n = Math.round(len * rate), out = ctx.createBuffer(2, n, rate);
  for (let c = 0; c < 2; c++) { const s = ch[c], d = out.getChannelData(c); for (let i = 0; i < n; i++) d[i] = (s[i0 + i] || 0) + (s[i0 + n + i] || 0); }
  return out;
}
// a live scene's four or eight bars, rendered once with offline() at 22 kHz, for a band heard through a club's wall
function ensureLoop(kind, ctx) {
  if (LOOPS[kind] || !SCENES[kind] || !SCENES[kind].live || !ctx) return Promise.resolve(LOOPS[kind] || null);
  if (LOOPING[kind]) return LOOPING[kind];
  const sc = SCENES[kind], bars = sc.bpm < 80 ? 4 : 8, len = bars * 240 / sc.bpm, at0 = 0.08, rate = 22050;
  LOOPING[kind] = DVSound.offline(at0 + len + 2.5, {scene: kind, move: 2, seed: 1700 + kind.length, rate, bpm: sc.bpm, until: at0 + len - 0.01, chunk: true})
    .then((r) => (LOOPS[kind] = fold17(ctx, [r.l, r.r], rate, at0, len))).catch(() => null);
  return LOOPING[kind];
}
// the car radios: a few bars each of cumbia horns, doo-wop, a bassy thump and talk radio with the words taken out
function renderRadios(live) {
  const OC = window.OfflineAudioContext || window.webkitOfflineAudioContext;
  if (radiosP || !OC || !live) return radiosP || Promise.resolve();
  radiosP = (async () => {
    for (const kind of RADIOS) {
      if (LOOPS[kind]) continue;
      try {
        const rate = 22050, ctx = new OC(2, Math.ceil(rate * 9.5), rate), e = makeEngine(ctx, 1717 + kind.length);
        e.musicOn = false;
        await new Promise((res) => setTimeout(res, 0));             // the set-up and the bars in two goes: neither holds the page long
        const len = e.sketch(kind, 0.05), b = await ctx.startRendering();
        LOOPS[kind] = fold17(live, [b.getChannelData(0), b.getChannelData(1)], rate, 0.05, len);
      } catch (err) { /* no offline rendering here: no radios */ }
      await new Promise((res) => setTimeout(res, 250));
    }
  })();
  return radiosP;
}
/* for tests: like offline(), but the page's tick runs every tenth of a second, so what round 17 does over time can be
   rendered: opts.timeline [[at, {what DVSound.scene would pass}], [at, {call: 'beginRest'}], ...] */
async function offline17(sec, opts) {
  const o = opts || {}, sr = o.rate || 44100, OC = window.OfflineAudioContext || window.webkitOfflineAudioContext;
  const ctx = new OC(2, Math.floor(sr * sec), sr), e = makeEngine(ctx, o.seed);
  e.musicOn = o.music !== false; e.sfxOn = o.sfx !== false;
  if (o.muted) for (const k of o.muted) e.muted.add(k);
  e.setScene(o.scene || 'sun');
  e.M.I = e.M.wantI = e.M.Ie = o.move === 0 ? 0.12 : o.move === 1 ? 0.62 : 1;
  e.start(0);
  if (o.solo) for (const k in e.bus) if (k !== o.solo) e.bus[k].disconnect();
  const tl = (o.timeline || []).slice().sort((a, b) => a[0] - b[0]), log = [];
  let k = 0;
  const apply = (at) => {
    while (k < tl.length && tl[k][0] <= at + 1e-6) {
      const w = tl[k++][1];
      if (w.call) e.r17[w.call](at, w.arg); else if (w.move !== undefined && Object.keys(w).length === 1) e.setIntensity(w.move >= 2 ? 1 : w.move >= 1 ? 0.62 : 0.12); else e.amb(w);
    }
  };
  apply(0); e.tick();
  for (let t = 0.1; t < sec - 0.05; t += 0.1) {
    const at = Math.round(t * 10) / 10;
    ctx.suspend(at).then(() => { apply(at); e.tick(); if (o.log && Math.round(at * 10) % Math.round(o.log * 10) === 0) log.push([at, e.r17.state()]); ctx.resume(); });
  }
  for (const [name, at, a] of o.fx || []) e.fxAt(name, at, a);
  const t0 = performance.now(), buf = await ctx.startRendering(), ms = performance.now() - t0;
  return {rate: sr, l: buf.getChannelData(0), r: buf.getChannelData(1), ms, bars: e.M.bar, bpm: e.M.bpm, state: e.r17.state(), log};
}
// the loops are plain buffers, so a test without the page's sound running can render them into a throwaway context
const loopCtx = () => (eng && eng.ctx) || new (window.OfflineAudioContext || window.webkitOfflineAudioContext)(2, 1, 22050);
DVSound.r17 = {LOOPS, offline17, ensureLoop: (k) => ensureLoop(k, loopCtx()), renderRadios: () => renderRadios(loopCtx()), TUNE, MALLET};
window.DVSound = DVSound;
})();
