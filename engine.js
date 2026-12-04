/* engine.js: Doom-style street view of LA County.
   One front-to-back pass per screen column: a 5 m DDA over wall segments of the
   streamed 500 m tiles, interleaved with a Comanche-style terrain march, then a
   coarse skyline DDA and a far-terrain march out to the horizon. Two clip rows per
   column plus a per-pixel depth buffer (which doubles as the coverage mask). */
(function () {
'use strict';
/* A hands-off showing of the game, for the public site's front page: play.html?attract=1&lat=…, in a frame
   behind the title. No interface (the page's styles hide it), no input (the frame is inert), and nothing is
   remembered: every write to storage is dropped, so a showing never touches a player's place, mood or sights. */
const ATTRACT = /[?&]attract\b/.test(location.search);
if (ATTRACT) {
  document.documentElement.classList.add('attract');
  try { Storage.prototype.setItem = function () {}; Storage.prototype.removeItem = function () {}; } catch (e) { /* nothing to protect */ }
}
const $ = (id) => document.getElementById(id);
const view = $('view'), cv = $('v'), ctx = cv.getContext('2d', {alpha: false}), am = $('am'), actx = am.getContext('2d');

/* ------------------------------------------------------------------ constants */
const FOV0 = 72 * Math.PI / 180, TH0 = Math.tan(FOV0 / 2), EYE = 1.65;
let FOV = FOV0, TH = TH0;      // binoculars narrow them
const TILE = 500, CELL = 5, CELLS = 100, GN = 1000;
// MAXD: how far the full map is drawn (walls, roads, ground paint); beyond it, the skyline and the far terrain.
// Tiles are fetched to PREFETCH_R and kept to KEEP_R; TREE_R is how far trees are drawn. setRange() moves them all.
let MAXD = 500, PREFETCH_R = 950, KEEP_R = 1400, MAX_TILES = 72, TREE_R = 240;
const SKY_MAXD = 24000, FAR_MAXD = 70000, FAR_ZMAX = 3200, T_NEAR = 0.3;
const HZ = [214, 176, 138], HZL = [158, 148, 148], SKYC = [92, 130, 178], SKYTOP = [58, 92, 150];
// The light. SUN: a unit vector (east, north, up) toward whatever lights the scene (the sun, or the moon at night);
// SUNX, SUNY: its compass direction on the ground; SUNZ: its height, floored so low light still grazes the ground.
// TR TG TB: the tint shade() applies, set per surface between the sky's light (AMBC) and the sun's (SUNC).
// WAMB WDIR WBACK: how walls take the sun; AMBG: the ground's light with no sun on it; SHK: how much of the sun a cast
// shadow takes away; SUNUP: 1 by day, 0 at night; NIGHTK: 1 at night.
const SUN = [0, 0, 1], SUNC = [1, 0.98, 0.94], AMBC = [0.88, 0.93, 1];
let SUNX = 0, SUNY = 1, SUNZ = 0.6, TR = 1, TG = 1, TB = 1, WAMB = 0.74, WDIR = 0.26, WBACK = 0.1, AMBG = 0.42, SHK = 0.65, SUNUP = 1, NIGHTK = 0;
function setSun(az, el) {     // degrees: compass bearing, height over the horizon
  const a = az * Math.PI / 180, e = el * Math.PI / 180;
  SUN[0] = Math.cos(e) * Math.sin(a); SUN[1] = Math.cos(e) * Math.cos(a); SUN[2] = Math.sin(e);
  SUNX = Math.sin(a); SUNY = Math.cos(a); SUNZ = Math.max(SUN[2], 0.3);
}
setSun(215, 38);
// the same light as scalars for the hot paths: skylight, and what the sun adds to it (zero at night)
let AR = 0.88, AG = 0.93, AB = 1, DR = 0.12, DG = 0.05, DB = -0.06;
function lightTerms() { AR = AMBC[0]; AG = AMBC[1]; AB = AMBC[2]; DR = (SUNC[0] - AR) * SUNUP; DG = (SUNC[1] - AG) * SUNUP; DB = (SUNC[2] - AB) * SUNUP; }
// k: 1 for a surface in full sun, 0 for one in shade
function tintK(k) { TR = AR + DR * k; TG = AG + DG * k; TB = AB + DB * k; }
// the light on a wall whose outward normal makes `face` (a cosine) with the sun's compass direction
function wallLight(t, face) { tintK(face > 0 ? face : 0); return lightAt(t) * (face > 0 ? WAMB + WDIR * face : WAMB + WBACK * face); }
const pk = (r, g, b) => 0xff000000 | (b << 16) | (g << 8) | r;
const cl = (v, a, b) => v < a ? a : v > b ? b : v;
function rng(s) { return () => { s = s + 0x6D2B79F5 | 0; let t = Math.imul(s ^ s >>> 15, 1 | s); t = t + Math.imul(t ^ t >>> 7, 61 | t) ^ t; return ((t ^ t >>> 14) >>> 0) / 4294967296; }; }
function hsh(a, b) { let h = Math.imul(a | 0, 374761393) + Math.imul(b | 0, 668265263) | 0; h = Math.imul(h ^ h >>> 13, 1274126177); return ((h ^ h >>> 16) >>> 0) / 4294967296; }

/* ------------------------------------------------------------------ UTM zone 11N <-> WGS84 (Krueger series) */
const UTM = (() => {
  const a = 6378137, f = 1 / 298.257223563, k0 = 0.9996, lon0 = -117 * Math.PI / 180, FE = 500000;
  const n = f / (2 - f), n2 = n * n, n3 = n2 * n, A = a / (1 + n) * (1 + n2 / 4 + n2 * n2 / 64);
  const al = [n / 2 - 2 * n2 / 3 + 5 * n3 / 16, 13 * n2 / 48 - 3 * n3 / 5, 61 * n3 / 240];
  const be = [n / 2 - 2 * n2 / 3 + 37 * n3 / 96, n2 / 48 + n3 / 15, 17 * n3 / 480];
  const de = [2 * n - 2 * n2 / 3 - 2 * n3, 7 * n2 / 3 - 8 * n3 / 5, 56 * n3 / 15];
  const c = 2 * Math.sqrt(n) / (1 + n);
  return {
    fwd(lat, lon) {
      const p = lat * Math.PI / 180, l = lon * Math.PI / 180 - lon0;
      const t = Math.sinh(Math.atanh(Math.sin(p)) - c * Math.atanh(c * Math.sin(p)));
      const xi = Math.atan(t / Math.cos(l)), eta = Math.atanh(Math.sin(l) / Math.sqrt(1 + t * t));
      let E = eta, N = xi;
      for (let j = 1; j <= 3; j++) { E += al[j - 1] * Math.cos(2 * j * xi) * Math.sinh(2 * j * eta); N += al[j - 1] * Math.sin(2 * j * xi) * Math.cosh(2 * j * eta); }
      return [FE + k0 * A * E, k0 * A * N];
    },
    inv(E, N) {
      const xi = N / (k0 * A), eta = (E - FE) / (k0 * A);
      let xp = xi, ep = eta;
      for (let j = 1; j <= 3; j++) { xp -= be[j - 1] * Math.sin(2 * j * xi) * Math.cosh(2 * j * eta); ep -= be[j - 1] * Math.cos(2 * j * xi) * Math.sinh(2 * j * eta); }
      const chi = Math.asin(Math.sin(xp) / Math.cosh(ep));
      let p = chi;
      for (let j = 1; j <= 3; j++) p += de[j - 1] * Math.sin(2 * j * chi);
      return [p * 180 / Math.PI, (lon0 + Math.atan(Math.sinh(ep) / Math.cos(xp))) * 180 / Math.PI];
    }
  };
})();

/* ------------------------------------------------------------------ facade styles */
// palettes: base, trim, window, lit/alt window
const PAL = {
  house: [[[230, 220, 198], [156, 120, 92], [52, 58, 66], [210, 186, 128]], [[220, 198, 172], [132, 98, 74], [50, 56, 64], [214, 190, 130]],
    [[226, 194, 182], [150, 110, 96], [54, 58, 66], [210, 186, 128]], [[206, 212, 198], [118, 120, 110], [50, 58, 66], [206, 186, 132]],
    [[236, 230, 216], [104, 108, 112], [48, 56, 66], [214, 194, 140]], [[198, 174, 142], [120, 92, 70], [46, 52, 60], [210, 184, 124]],
    [[214, 206, 160], [140, 128, 92], [50, 56, 64], [210, 186, 128]], [[186, 196, 204], [96, 104, 112], [44, 52, 62], [206, 190, 140]]],
  punch: [[[139, 72, 50], [88, 50, 38], [34, 42, 56], [200, 180, 118]], [[188, 162, 118], [128, 106, 78], [46, 56, 70], [122, 142, 152]],
    [[150, 147, 138], [98, 96, 90], [38, 46, 60], [150, 168, 176]], [[204, 200, 190], [140, 138, 132], [50, 64, 82], [176, 190, 204]],
    [[122, 104, 84], [76, 64, 52], [30, 36, 44], [196, 170, 110]], [[214, 196, 168], [150, 128, 100], [44, 54, 66], [190, 176, 140]]],
  glass: [[[58, 98, 110], [150, 158, 158], [66, 116, 132], [124, 172, 182]], [[94, 76, 54], [58, 48, 38], [108, 88, 60], [164, 132, 88]],
    [[70, 84, 110], [168, 170, 176], [64, 82, 116], [132, 154, 196]], [[88, 96, 100], [190, 192, 192], [80, 98, 108], [150, 170, 180]]],
  ind: [[[176, 172, 164], [122, 120, 114], [72, 78, 84], [150, 152, 150]], [[198, 188, 168], [144, 136, 120], [80, 82, 84], [160, 156, 146]],
    [[150, 156, 160], [104, 110, 116], [64, 70, 78], [140, 146, 152]], [[212, 208, 200], [150, 148, 142], [86, 90, 96], [170, 170, 166]]],
  civic: [[[216, 204, 180], [160, 146, 120], [50, 56, 66], [208, 190, 140]], [[196, 184, 164], [134, 122, 104], [46, 52, 62], [200, 184, 140]],
    [[226, 222, 212], [170, 164, 152], [56, 64, 76], [206, 196, 160]]]
};
const ROOFS = [[178, 94, 64], [160, 82, 58], [88, 84, 82], [122, 118, 112], [146, 140, 130], [196, 196, 190], [74, 74, 76], [168, 156, 136]];
// landmark styles (ids shared with pipeline/landmarks.py STYLE): default base, trim, window, alt colours
const LM_PAL = {
  1: [[200, 204, 208], [150, 156, 164], [234, 236, 240], [172, 178, 186]],   // steel: Disney Hall
  2: [[224, 214, 202], [176, 166, 154], [62, 70, 80], [196, 186, 172]],      // City Hall stone
  3: [[232, 230, 222], [150, 150, 146], [40, 46, 54], [200, 200, 194]],      // Capitol Records louvres
  4: [[236, 232, 220], [196, 190, 176], [58, 64, 72], [214, 208, 194]],      // deco white
  5: [[232, 224, 206], [196, 184, 160], [46, 40, 36], [178, 92, 60]],        // mission stucco
  6: [[238, 238, 234], [210, 210, 206], [64, 64, 66], [226, 226, 222]],      // The Broad's veil
  7: [[86, 82, 66], [140, 134, 110], [120, 132, 140], [70, 66, 54]],         // bronze mirror
  8: [[170, 150, 140], [120, 106, 98], [44, 52, 62], [232, 220, 170]],       // granite and glass
  9: [[96, 150, 186], [150, 190, 214], [70, 118, 156], [214, 236, 246]],     // blue glass
  10: [[164, 48, 38], [214, 172, 72], [40, 30, 28], [62, 120, 96]],          // pagoda red, jade
  11: [[204, 190, 166], [176, 162, 140], [48, 42, 38], [190, 176, 152]],     // arcade concrete
  12: [[34, 34, 36], [150, 46, 36], [236, 234, 228], [210, 188, 120]],       // hull black, red, white
  13: [[236, 236, 232], [200, 200, 196], [58, 70, 82], [220, 220, 216]],     // saucer white
  14: [[206, 200, 190], [150, 146, 140], [222, 186, 54], [66, 154, 176]],    // stadium bowl
  15: [[92, 142, 122], [70, 112, 96], [120, 170, 150], [80, 128, 110]],      // copper dome
  16: [[214, 214, 210], [180, 180, 176], [214, 214, 210], [230, 40, 30]],    // spire with red light
  17: [[196, 160, 110], [164, 130, 88], [232, 214, 170], [184, 150, 102]],   // cathedral ochre
  18: [[150, 84, 62], [196, 170, 130], [44, 36, 32], [130, 70, 52]],         // brick and arches
  19: [[88, 132, 112], [62, 98, 82], [88, 132, 112], [110, 156, 134]],       // bridge steel green
  20: [[196, 52, 34], [30, 30, 30], [196, 52, 34], [236, 234, 228]],         // funnel red, black top
  21: [[236, 236, 230], [206, 206, 200], [236, 236, 230], [220, 220, 214]],  // plain white
  22: [[186, 104, 64], [150, 78, 48], [186, 104, 64], [168, 90, 56]],        // terracotta tiles
  23: [[224, 190, 72], [108, 112, 118], [38, 40, 46], [184, 192, 200]],     // stadium seats: seat, soffit, concourse, concrete
  24: [[240, 240, 236], [116, 118, 122], [38, 40, 46], [40, 92, 170]],       // deck fascia: paint, soffit, -, rail
  25: [[78, 80, 84], [58, 60, 64], [38, 40, 46], [240, 238, 222]],          // bank of stadium lamps
  26: [[234, 230, 218], [176, 172, 160], [244, 244, 240], [30, 86, 168]],    // elevator tower and its sign
  // venues (pipeline/venues.py): the building's own colour replaces the first, its roof colour the last (the accent)
  27: [[176, 108, 78], [216, 198, 162], [44, 36, 32], [150, 78, 52]],        // Lombard brick: stone bands, arched windows
  28: [[232, 236, 238], [204, 210, 214], [244, 246, 248], [186, 192, 198]],  // a translucent roof's panels
  29: [[176, 186, 200], [120, 130, 146], [208, 216, 228], [90, 120, 170]],   // a dome of diamond panels
  30: [[238, 234, 224], [214, 208, 196], [60, 20, 22], [176, 40, 44]],       // white columns on a coloured drum
  31: [[32, 82, 164], [22, 58, 122], [46, 102, 188], [20, 50, 104]],         // the blue pyramid's cladding
  32: [[156, 162, 170], [108, 114, 122], [66, 92, 116], [85, 37, 130]],      // arena: metal over glass, a band of the team's colour
  33: [[214, 200, 176], [176, 162, 140], [58, 50, 44], [226, 214, 192]],     // peristyle arches
  34: [[40, 90, 200], [20, 30, 60], [240, 240, 236], [250, 200, 60]],        // a video board
  35: [[228, 216, 196], [200, 188, 168], [70, 84, 96], [236, 226, 208]],     // travertine blocks
  36: [[48, 110, 170], [34, 84, 140], [206, 224, 238], [22, 48, 88]],        // whales on a wall
  37: [[186, 36, 36], [204, 208, 212], [148, 152, 158], [138, 26, 28]],      // steel ribbons over red
  38: [[232, 230, 222], [192, 190, 182], [214, 212, 204], [244, 242, 236]],  // a geodesic dome's panels
  39: [[170, 200, 186], [236, 228, 206], [50, 60, 64], [60, 110, 96]],       // deco racetrack green
  40: [[236, 236, 232], [30, 30, 32], [150, 150, 152], [196, 190, 178]],     // a rocket booster, sooty lower down
  41: [[96, 88, 80], [60, 54, 50], [96, 88, 80], [96, 88, 80]],              // a stage
  42: [[236, 232, 222], [188, 184, 174], [62, 84, 104], [248, 240, 214]],    // off-white steel piers and glass: 777 Tower
  43: [[232, 224, 206], [196, 184, 160], [46, 40, 36], [212, 198, 170]],     // Union Station: stucco, trim, glass, travertine
  44: [[232, 224, 206], [196, 184, 160], [46, 40, 36], [178, 92, 60]],       // its clock tower
  45: [[224, 214, 202], [176, 166, 154], [62, 70, 80], [58, 62, 70]]         // City Hall's columns, and the dark between them
};
const unpack = (v) => { v -= 1; return [(v >> 16) & 255, (v >> 8) & 255, v & 255]; };
const darker = (c, k) => [c[0] * k | 0, c[1] * k | 0, c[2] * k | 0];
// style codes: 0 punched windows, 1 glass curtain, 2 house, 3 industrial, 4 plain, 5 civic
function styleBuildings(T) {
  const n = T.nb;
  if (!T.bsty || T.bsty.length !== n) T.bsty = new Uint8Array(n);
  T.bstyle_ = new Uint8Array(n);
  T.bfh = new Float32Array(n); T.bbay = new Float32Array(n); T.blit = new Float32Array(n);
  T.bpal = new Array(n); T.broof = new Uint8Array(n); T.bshop = new Uint8Array(n); T.broofc = new Array(n); T.bfa = new Array(n);
  const decks = [];
  T.bmx = new Float32Array(n); T.bmy = new Float32Array(n);
  for (let i = 0; i < n; i++) {
    let x0 = 1e9, y0 = 1e9, x1 = -1e9, y1 = -1e9;
    for (let k = T.bs0[i]; k < T.bs1[i]; k++) { if (T.ax[k] < x0) x0 = T.ax[k]; if (T.ax[k] > x1) x1 = T.ax[k]; if (T.ay[k] < y0) y0 = T.ay[k]; if (T.ay[k] > y1) y1 = T.ay[k]; }
    T.bmx[i] = (x0 + x1) / 2; T.bmy[i] = (y0 + y1) / 2;
    const lsty = T.bsty && T.bsty.length ? T.bsty[i] : 0, col = T.bcol && T.bcol.length ? T.bcol[i] : 0, rcol = T.brcol && T.brcol.length ? T.brcol[i] : 0;
    const kind0 = T.bkind[i] & 15;
    if (kind0 === 11 || kind0 === 12) {
      // bridge deck or pier: concrete fascia, the deck surface comes from the data
      const c = col ? unpack(col) : [186, 182, 172];
      T.bsty[i] = lsty; T.bpal[i] = [c, darker(c, 0.72), darker(c, 0.6), darker(c, 0.85)];
      T.bfh[i] = 3; T.bbay[i] = 30; T.blit[i] = 0; T.broof[i] = 6; T.broofc[i] = rcol ? unpack(rcol) : null;
      if (kind0 === 11) {
        let x0 = 1e9, y0 = 1e9, x1 = -1e9, y1 = -1e9;
        for (let k = T.bs0[i]; k < T.bs1[i]; k++) { if (T.ax[k] < x0) x0 = T.ax[k]; if (T.ax[k] > x1) x1 = T.ax[k]; if (T.ay[k] < y0) y0 = T.ay[k]; if (T.ay[k] > y1) y1 = T.ay[k]; }
        decks.push(i, x0, y0, x1, y1);
      }
      T.bstyle_[i] = kind0 === 11 ? 6 : 4;
      continue;
    }
    if (T.blook && T.blook[i] && !lsty) {
      // an ordinary building in the style LA built for its age and use
      const P = lookParams(T, i);
      T.bfa[i] = P; T.bstyle_[i] = 200 + P.lk;
      T.bpal[i] = [P.wall, P.trim, GLASS, P.acc];
      T.bfh[i] = P.fh; T.bbay[i] = P.bay; T.blit[i] = P.lit; T.broof[i] = 0; T.bshop[i] = 0; T.broofc[i] = P.roof;
      continue;
    }
    if (lsty) {
      const d = LM_PAL[lsty] || LM_PAL[21];
      const base = col ? unpack(col) : d[0];
      // stadium seats and fascias keep grey concrete undersides; a fascia's rail takes the roof colour
      T.bpal[i] = lsty >= 27 ? [base, d[1], d[2], rcol ? unpack(rcol) : d[3]]
        : [base, col && lsty !== 23 && lsty !== 24 ? darker(base, 0.78) : d[1], d[2], lsty === 24 && rcol ? unpack(rcol) : d[3]];
      T.bfh[i] = 3.8; T.bbay[i] = 2.4; T.blit[i] = 0.15; T.broof[i] = 4; T.bshop[i] = 0;
      T.broofc[i] = lsty >= 27 ? darker(base, lsty === 34 ? 0.5 : 0.9) : rcol ? unpack(rcol) : null;
      T.bstyle_[i] = 100 + lsty;
      if (lsty === 23) decks.push(i, x0, y0, x1, y1);      // rows of seats: you can walk on them (see deckTop)
      continue;
    }
    const R = rng((Math.round(T.bcx[i] * 7) ^ Math.round(T.bcy[i] * 13)) * 9973 + 17);
    const kind = T.bkind[i] & 15, h = T.bh[i], ar = Math.abs(T.barea[i]);
    let sty, pal, fh = 3.4 + R() * 0.8, bay = 2.6 + R() * 1.4, roof, shop = 0;
    const small = ar < 420 && h < 11;
    if (kind === 1 || (kind === 0 && small) || (kind === 2 && small)) {
      sty = 2; pal = PAL.house[(R() * PAL.house.length) | 0]; fh = 2.9 + R() * 0.3; bay = 3.2 + R() * 1.6; roof = R() < 0.55 ? (R() < 0.6 ? 0 : 1) : 2 + ((R() * 3) | 0);
    } else if (kind === 4 || kind === 9) {
      sty = 3; pal = PAL.ind[(R() * PAL.ind.length) | 0]; fh = 4.5; bay = 6 + R() * 4; roof = 3 + ((R() * 3) | 0);
    } else if (kind === 5 || kind === 10) {
      sty = 4; pal = PAL.ind[(R() * PAL.ind.length) | 0]; roof = 3 + ((R() * 4) | 0);
    } else if (kind === 6 || kind === 7 || kind === 8) {
      sty = 5; pal = PAL.civic[(R() * PAL.civic.length) | 0]; fh = 4.2 + R() * 0.8; bay = 3 + R(); roof = 3 + ((R() * 3) | 0);
    } else if (h >= 45 && R() < 0.75) {
      sty = 1; pal = PAL.glass[(R() * PAL.glass.length) | 0]; bay = 1.5 + R() * 0.6; roof = 4 + ((R() * 3) | 0);
    } else {
      sty = 0; pal = PAL.punch[(R() * PAL.punch.length) | 0]; roof = 3 + ((R() * 5) | 0);
      shop = (kind === 3 || kind === 0) && h < 40 && R() < 0.7 ? 1 : 0;
      if (kind === 2) fh = 3.0 + R() * 0.3;
    }
    if (col) { const c = unpack(col); pal = [c, darker(c, 0.74), pal[2], pal[3]]; }
    T.bstyle_[i] = sty;
    T.bpal[i] = pal; T.bfh[i] = fh; T.bbay[i] = bay; T.blit[i] = 0.1 + R() * 0.2; T.broof[i] = roof; T.bshop[i] = shop;
    T.broofc[i] = rcol ? unpack(rcol) : null;
  }
  T.decks = decks;
  focusTile(T);
  // shop signs: the text in the sign font, and a colour pair by category
  const ns = T.nsg || 0;
  T.sgtext = new Array(ns); T.sgcol = new Array(ns);
  for (let k = 0; k < ns; k++) {
    const nm = T.sgname[k] >= 0 ? T.names[T.sgname[k]] : '';
    const tx = signText(nm);
    T.sgtext[k] = tx;
    if (tx.length < 2) T.sgw[k] = -1;
    const pal = SIGN_PAL[T.sgcat[k]] || SIGN_PAL[4];
    let hh = 7; for (let c = 0; c < nm.length; c++) hh = (hh * 31 + nm.charCodeAt(c)) | 0;
    T.sgcol[k] = pal[(hh >>> 0) % pal.length];
  }
  if (!T.ssign) { T.ssign = new Int32Array(T.ns).fill(-1); T.snext = new Int32Array(0); }
  if (!T.sfront) { T.sfront = new Uint8Array(T.ns).fill(1); T.sridge = new Uint8Array(T.ns); }
}

/* where each stand's seats look: the nearest field's middle (the 'focus' props), set when a tile or the props arrive */
function focusTile(T) {
  if (!T.bfx || T.bfx.length !== T.nb) { T.bfx = new Float32Array(T.nb); T.bfy = new Float32Array(T.nb); }
  for (let i = 0; i < T.nb; i++) {
    T.bfx[i] = NaN;
    if (T.bsty[i] !== 23 || !FOCI.length) continue;
    let bd = 420 * 420;
    for (const q of FOCI) { const d = (q.x - T.bmx[i]) * (q.x - T.bmx[i]) + (q.y - T.bmy[i]) * (q.y - T.bmy[i]); if (d < bd) { bd = d; T.bfx[i] = q.x; T.bfy[i] = q.y; } }
  }
}

/* ------------------------------------------------------------------ world state */
const world = {manifest: null, NTX: 0, NTY: 0, grid: null, pending: new Map(), count: 0, far: null, sky: null,
  palette: null, gcodes: null, zmaxNear: 0, base: ''};
const VOID = {void: true};
let tick = 0;
const P = {x: 0, y: 0, a: 0, pitch: 0, z: 0};
let eyeZ = 0, eyeReady = false;
const stats = {frameMs: 0, renderMs: 0, fps: 0, frames: 0, tilesLoaded: 0, bytes: 0, pendingBytes: 0, errors: []};

function tileAt(tx, ty) {
  if (tx < 0 || ty < 0 || tx >= world.NTX || ty >= world.NTY) return VOID;
  return world.grid[ty * world.NTX + tx];
}

/* terrain height (m) at a point, from a loaded tile or the far grid */
function groundZ(x, y) {
  const T = tileAt(Math.floor(x / TILE), Math.floor(y / TILE));
  if (T && !T.void) return tileZ(T, x, y);
  return farZ(x, y);
}
function tileZ(T, x, y) {
  const n = T.zn, s = T.zstep, z = T.z;
  let gx = (x - T.x0) / s, gy = (y - T.y0) / s;
  gx = gx < 0 ? 0 : gx > n - 1.0001 ? n - 1.0001 : gx;
  gy = gy < 0 ? 0 : gy > n - 1.0001 ? n - 1.0001 : gy;
  const ix = gx | 0, iy = gy | 0, fx = gx - ix, fy = gy - iy, i = iy * n + ix;
  return (z[i] * (1 - fx) + z[i + 1] * fx) * (1 - fy) + (z[i + n] * (1 - fx) + z[i + n + 1] * fx) * fy;
}
function farZ(x, y) {
  const Fd = world.far;
  if (!Fd) return 0;
  let gx = (x - Fd.x0) / Fd.step, gy = (y - Fd.y0) / Fd.step;
  if (gx < 0 || gy < 0 || gx >= Fd.nx - 1 || gy >= Fd.ny - 1) return 0;
  const ix = gx | 0, iy = gy | 0, fx = gx - ix, fy = gy - iy, i = iy * Fd.nx + ix, z = Fd.z;
  return (z[i] * (1 - fx) + z[i + 1] * fx) * (1 - fy) + (z[i + Fd.nx] * (1 - fx) + z[i + Fd.nx + 1] * fx) * fy;
}

/* ------------------------------------------------------------------ frame buffers */
let W = 240, H = 200, F = 1, img = null, px = null, depth = null;
let hitT = new Float32Array(1), hitTile = [], hitSeg = new Int32Array(1), hitU = new Float32Array(1);
const hT = new Float64Array(128), hS = new Float64Array(128), hI = new Int32Array(128), hF = new Uint8Array(128);
const openK = new Float64Array(32), openT = new Float64Array(32);
let nOpen = 0, stamp = 1;
// the sky is a panorama: SKW columns around the compass, SKH rows from the horizon to the zenith, stored column by column
const SKW = 1024, SKH = 256, skyTex = new Uint32Array(SKW * SKH), skyV = new Int32Array(4096), skyU = new Int32Array(4096);      // one entry per picture row and column: room for a picture far wider than the game's own
// per-column ray state shared by the helpers below
let cx_ = 0, rdx = 0, rdy = 0, yTop = 0, yBot = 0, mT = 0, hor = 0, eye = 0, PX = 0, PY = 0;
let GP = null; // ground palette [code] -> [r,g,b]

// Doom-style light bands near the viewer; aerial haze toward a land-haze colour darker than the sky's horizon,
// so distant ridgelines stay readable against the sky
let NL = 1, FOGMAX = 0.6, FOGD = 8000, FOGD0 = 8000;     // night dims the light; SMOG and CLEAR move the haze
const lightAt = (t) => Math.round(cl(1.1 - t / 600, 0.62, 1) * 16) / 16 * NL;
const fogAt = (t) => FOGMAX * (1 - Math.exp(-t / FOGD));
const litC = (f) => pk(250 * (1 - f) + HZL[0] * f | 0, 212 * (1 - f) + HZL[1] * f | 0, 132 * (1 - f) + HZL[2] * f | 0);

/* ------------------------------------------------------------------ terrain march */
// Advance the column's terrain march up to distance tEnd inside tile T (or the far grid).
let SMOOTH = true;      // ground edges voted straight (see marchTo); false reads the raster cell by cell, as before round 12
const VOTE = new Float32Array(32), VC = new Uint8Array(16), VX = new Int32Array(4), VW = new Float32Array(4);
// paint codes that are thin lines on the ground: yellow and white road paint, rails, stair treads, kerbs
// (crosswalk bars are two cells wide, which the wide vote keeps exactly)
const THIN = new Uint8Array(32); for (const k of [3, 4, 21, 27, 28]) THIN[k] = 1;
function marchTo(tEnd, T) {
  if (mT >= tEnd || yTop >= yBot) { if (mT < tEnd) mT = tEnd; return; }
  const useTile = T && !T.void;
  const z = useTile ? T.z : null, n = useTile ? T.zn : 0, s = useTile ? T.zstep : 0, tx0 = useTile ? T.x0 : 0, ty0 = useTile ? T.y0 : 0, gr = useTile ? T.ground : null;
  const shb = useTile ? T.shBit | 0 : 0;        // which of the raster's two shadow bits is current
  const smoothT = SMOOTH ? F * 0.75 : 0;        // out to where a ground cell is about two thirds of a pixel wide
  const Fd = world.far;
  while (mT < tEnd) {
    const t = mT;
    const wx = PX + rdx * t, wy = PY + rdy * t;
    let h, dzx, dzy, code, fl = 0;
    if (useTile) {
      let gx = (wx - tx0) / s, gy = (wy - ty0) / s;
      gx = gx < 0 ? 0 : gx > n - 1.0001 ? n - 1.0001 : gx;
      gy = gy < 0 ? 0 : gy > n - 1.0001 ? n - 1.0001 : gy;
      const ix = gx | 0, iy = gy | 0, fx = gx - ix, fy = gy - iy, i = iy * n + ix;
      const z00 = z[i], z10 = z[i + 1], z01 = z[i + n], z11 = z[i + n + 1];
      h = (z00 * (1 - fx) + z10 * fx) * (1 - fy) + (z01 * (1 - fx) + z11 * fx) * fy;
      dzx = ((z10 - z00) * (1 - fy) + (z11 - z01) * fy) / s;
      dzy = ((z01 - z00) * (1 - fx) + (z11 - z10) * fx) / s;
      // a ground cell: paint code in the low five bits, a street lamp's pool of light, two shadow bits
      if (t < smoothT) {
        // Near enough that a 50 cm cell covers more than a pixel, the raster is not read cell by cell: every kerb
        // and shadow edge that runs at an angle would come out as a staircase. Where the four cells around the
        // point agree, that is the answer. Where they differ there is an edge here, and the sixteen cells
        // around the point vote, each weighted by how near its centre is (a tent two cells wide): the heaviest
        // paint code wins, which draws the straight line through the steps. A vote that wide would rub out
        // lane lines and rails, so those are settled first by the four nearest cells alone.
        const u = (wx - tx0) * 2 - 0.5, v = (wy - ty0) * 2 - 0.5;
        let ix = Math.floor(u), iy = Math.floor(v);
        const fx = u - ix, fy = v - iy;
        let ix1 = ix + 1, iy1 = iy + 1;
        ix = ix < 0 ? 0 : ix > GN - 1 ? GN - 1 : ix; ix1 = ix1 < 0 ? 0 : ix1 > GN - 1 ? GN - 1 : ix1;
        iy = iy < 0 ? 0 : iy > GN - 1 ? GN - 1 : iy; iy1 = iy1 < 0 ? 0 : iy1 > GN - 1 ? GN - 1 : iy1;
        const c00 = gr[iy * GN + ix], c10 = gr[iy * GN + ix1], c01 = gr[iy1 * GN + ix], c11 = gr[iy1 * GN + ix1];
        if (c00 === c10 && c00 === c01 && c00 === c11) { code = c00 & 31; fl = (c00 & shb ? 1 : 0) | (c00 & 32 ? 2 : 0); }
        else {
          const w00 = (1 - fx) * (1 - fy), w10 = fx * (1 - fy), w01 = (1 - fx) * fy, w11 = fx * fy, a = c00 & 31, b = c10 & 31, c = c01 & 31, d = c11 & 31;
          if (a === b && a === c && a === d) {
            // one paint, and only a shadow's or a lamp's edge crossing it: the four cells settle that
            code = a;
            fl = ((c00 & shb ? w00 : 0) + (c10 & shb ? w10 : 0) + (c01 & shb ? w01 : 0) + (c11 & shb ? w11 : 0) > 0.5 ? 1 : 0)
              | ((c00 & 32 ? w00 : 0) + (c10 & 32 ? w10 : 0) + (c01 & 32 ? w01 : 0) + (c11 & 32 ? w11 : 0) > 0.5 ? 2 : 0);
          } else {
          const wa = w00 + (b === a ? w10 : 0) + (c === a ? w01 : 0) + (d === a ? w11 : 0), wb = w10 + (a === b ? w00 : 0) + (c === b ? w01 : 0) + (d === b ? w11 : 0);
          const wc = w01 + (a === c ? w00 : 0) + (b === c ? w10 : 0) + (d === c ? w11 : 0), wd = w11 + (a === d ? w00 : 0) + (b === d ? w10 : 0) + (c === d ? w01 : 0);
          let bw = wa; code = a;
          if (wb > bw) { bw = wb; code = b; }
          if (wc > bw) { bw = wc; code = c; }
          if (wd > bw) code = d;
          // the wide vote: columns ix-1 .. ix+2 and rows iy-1 .. iy+2, weights (1-f)/2, 1-f/2, (1+f)/2, f/2 each way
          const X0 = ix > 0 ? ix - 1 : 0, X3 = ix1 < GN - 1 ? ix1 + 1 : GN - 1, Y0 = iy > 0 ? iy - 1 : 0, Y3 = iy1 < GN - 1 ? iy1 + 1 : GN - 1;
          VX[0] = X0; VX[1] = ix; VX[2] = ix1; VX[3] = X3; VW[0] = (1 - fx) / 2; VW[1] = 1 - fx / 2; VW[2] = (1 + fx) / 2; VW[3] = fx / 2;
          let sw = 0, lw = 0, best = -1, bestW = 0;
          for (let j = 0; j < 4; j++) {
            const row = (j === 0 ? Y0 : j === 1 ? iy : j === 2 ? iy1 : Y3) * GN, wy_ = j === 0 ? (1 - fy) / 2 : j === 1 ? 1 - fy / 2 : j === 2 ? (1 + fy) / 2 : fy / 2;
            for (let i = 0; i < 4; i++) {
              const cc = gr[row + VX[i]], w = VW[i] * wy_, k = cc & 31;
              if (cc & shb) sw += w;
              if (cc & 32) lw += w;
              const tot = (VOTE[k] += w);
              if (tot > bestW) { bestW = tot; best = k; }
              VC[j * 4 + i] = k;
            }
          }
          for (let q = 0; q < 16; q++) VOTE[VC[q]] = 0;
          if (THIN[code] === 0 && THIN[best] === 0) code = best;
          fl = (sw > 2 ? 1 : 0) | (lw > 2 ? 2 : 0);
          }
        }
      } else {
        let rx = ((wx - tx0) * 2) | 0, ry = ((wy - ty0) * 2) | 0;
        rx = rx < 0 ? 0 : rx > GN - 1 ? GN - 1 : rx; ry = ry < 0 ? 0 : ry > GN - 1 ? GN - 1 : ry;
        const cc = gr[ry * GN + rx];
        code = cc & 31; fl = (cc & shb ? 1 : 0) | (cc & 32 ? 2 : 0);
      }
    } else if (Fd) {
      let gx = (wx - Fd.x0) / Fd.step, gy = (wy - Fd.y0) / Fd.step;
      if (gx < 0 || gy < 0 || gx >= Fd.nx - 1 || gy >= Fd.ny - 1) { h = 0; dzx = dzy = 0; code = 100; }
      else {
        const ix = gx | 0, iy = gy | 0, fx = gx - ix, fy = gy - iy, nn = Fd.nx, i = iy * nn + ix, fz = Fd.z;
        const z00 = fz[i], z10 = fz[i + 1], z01 = fz[i + nn], z11 = fz[i + nn + 1];
        h = (z00 * (1 - fx) + z10 * fx) * (1 - fy) + (z01 * (1 - fx) + z11 * fx) * fy;
        dzx = ((z10 - z00) * (1 - fy) + (z11 - z01) * fy) / Fd.step;
        dzy = ((z01 - z00) * (1 - fx) + (z11 - z10) * fx) / Fd.step;
        const cv_ = Fd.cover[(fx < 0.5 ? ix : ix + 1) + (fy < 0.5 ? iy : iy + 1) * nn];
        code = 100 + cv_;
      }
    } else { h = 0; dzx = dzy = 0; code = 104; }
    const ys = hor - (h - eye) * F / t;
    if (ys >= yBot && yBot > hor && eye > h) {
      // this ground is still below the column's lowest open row (near the feet, or under a nearer wall):
      // skip to where it could first show, allowing it to climb at up to 30 % on the way. Whatever ground
      // is drawn next fills every row below it, so nothing is left open.
      const tj = (eye - h + 0.3 * t) * F / (yBot - hor + 0.3 * F);
      if (tj > t * 1.02) { mT = tj < tEnd ? tj : tEnd; continue; }
    }
    if (ys < yBot) {
      const y0 = ys < yTop ? yTop : Math.ceil(ys);
      if (y0 < yBot) {
        let col = groundColor(code, h, dzx, dzy, t, wx, wy, fl);
        if (ARROWS !== null && t < 70) { const ar = arrowAt(wx, wy); if (ar !== 0) col = arrowCol(ar, t, fl); }
        if (WALKSEG !== null && t < 80 && walkAt(wx, wy)) col = walkCol(t, fl);
        if (STARS !== null && t < 60 * (TH0 / TH)) { const sc = starAt(wx, wy, t, fl); if (sc !== 0) col = sc; }
        for (let y = y0, p = y0 * W + cx_; y < yBot; y++, p += W) if (depth[p] === Infinity) { px[p] = col; depth[p] = t; }
        yBot = y0;
        if (yBot <= yTop) { mT = tEnd; return; }
      }
    }
    // step: about one screen row, but at least 5 cm (the ground raster's cells are 50 cm, so finer steps near
    // the feet only repaint the same colour), and at most 2.5 % of the distance far away
    const above = eye - h;
    let fr = t / ((above > 0.6 ? above : 0.6) * F);
    const fmax = t < 1500 ? 0.025 : t < 6000 ? 0.032 : 0.04;   // the far grid is 100 m; a pixel spans more beyond a few km
    fr = fr < 0.004 ? 0.004 : fr > fmax ? fmax : fr;
    mT = t + (t * fr > 0.05 ? t * fr : 0.05);
  }
}

const COVER = [[60, 100, 128], [150, 146, 140], [144, 140, 128], [126, 128, 100], [112, 110, 74]];
const COVER_PINE = [62, 84, 58], COVER_OAK = [88, 98, 66], COVER_DESERT = [172, 156, 120];
// water takes the sky's colour toward the horizon, ripples, and glitters on the sun's side when the sun is low
function waterColor(code, t, wx, wy, fl) {
  const c = code === 13 ? GP[13] : GP[12] || COVER[0], k = 1 - Math.min(0.5, t / 3000);
  let r = c[0] * k + SKYC[0] * 1.2 * (1 - k), g = c[1] * k + SKYC[1] * 1.15 * (1 - k), b = c[2] * k + SKYC[2] * (1 - k), sh = 1, lk = 0.8;
  if (code !== 13) {
    if (hsh(Math.floor(wx / 2.4) + waveT, Math.floor(wy / 2.4)) < 0.1) { const up = t < 400 ? 14 : 8; r += up; g += up; b += up; }
    const toSun = (rdx * SUNX + rdy * SUNY) / Math.hypot(rdx, rdy);
    if (toSun > 0.9 && SUNUP > 0 && t > 30) {
      const gl = (toSun - 0.9) * 10 * (1 - SUN[2]) * SUNUP;
      if (hsh(Math.floor(wx / 1.6) + waveT * 3, Math.floor(wy / 1.6)) < gl * gl * 0.9) { r = 255 * SUNC[0]; g = 250 * SUNC[1]; b = 236 * SUNC[2]; lk = 1; sh = 1.15; }
    }
  }
  if (fl & 1) { sh *= 1 - 0.4 * SHK; lk *= 1 - SHK; }
  const f = fogAt(t), m = lightAt(t) * sh * (1 - f);
  r = r * m * (AR + DR * lk) + HZL[0] * f; g = g * m * (AG + DG * lk) + HZL[1] * f; b = b * m * (AB + DB * lk) + HZL[2] * f;
  return pk(r > 255 ? 255 : r | 0, g > 255 ? 255 : g | 0, b > 255 ? 255 : b | 0);
}
// the common case first and small (streets, yards, lots in the open); everything else in groundSlow
/* Arrows painted along a stadium's walkways, a row for each way and each on its walker's right: yellow leads
   in to the field and the seats, white leads out to the street. ARROWS holds the walkways of the stadium the
   player is at ([x, y, ux, uy, length] from the street end), or null. */
let ARROWS = null;
const ARR_IN = [250, 206, 56], ARR_OUT = [238, 240, 234];
function arrowsNear() {
  let best = null, bd = 1e9;
  for (const v of VENUES) if (v.gates) { const d = Math.hypot(P.x - v.x, P.y - v.y); if (d < v.r + 160 && d < bd) { bd = d; best = v; } }
  if (best && !best.ga) best.ga = best.gates.map((g) => { const L = Math.hypot(g[2] - g[0], g[3] - g[1]); return [g[0], g[1], (g[2] - g[0]) / L, (g[3] - g[1]) / L, L]; });
  ARROWS = best ? best.ga : null;
}
function arrowAt(wx, wy) {           // 1: a chevron pointing in; 2: one pointing out; 0: bare ground
  for (let k = 0; k < ARROWS.length; k++) {
    const g = ARROWS[k], dx = wx - g[0], dy = wy - g[1], a = dx * g[2] + dy * g[3];
    if (a < 0.5 || a > g[4] - 0.5) continue;
    const lat = dy * g[2] - dx * g[3];                   // to the left of the way in
    if (lat > 1.5 || lat < -1.5) continue;
    if (lat < -0.15) { const l = lat + 0.8, al = l < 0 ? -l : l; if (al < 0.6) { const q = (a + al * 1.4) % 6; if (q > 1 && q < 1.55) return 1; } }
    else if (lat > 0.15) { const l = lat - 0.8, al = l < 0 ? -l : l; if (al < 0.6) { const q = (a - al * 1.4 + 6) % 6; if (q > 1 && q < 1.55) return 2; } }
    return 0;
  }
  return 0;
}
function arrowCol(ar, t, fl) {       // road paint: it keeps some of its brightness in shadow and at night
  const c = ar === 1 ? ARR_IN : ARR_OUT, f = fogAt(t), m = (1 - 0.42 * NIGHTK) * (fl & 1 ? 0.78 : 1) * (1 - f);
  return pk(c[0] * m + HZL[0] * f | 0, c[1] * m + HZL[1] * f | 0, c[2] * m + HZL[2] * f | 0);
}
function groundColor(code, h, dzx, dzy, t, wx, wy, fl) {
  if (fl !== 0 || code >= 100 || code === 12 || code === 13) return groundSlow(code, h, dzx, dzy, t, wx, wy, fl);
  const c = GP[code], d = (-dzx * SUN[0] - dzy * SUN[1] + SUN[2]) / Math.sqrt(dzx * dzx + dzy * dzy + 1);
  let lk = d > 0 ? d / SUNZ : 0;
  if (lk > 1.5) lk = 1.5;
  let sh = AMBG + (1 - AMBG) * lk;
  if (lk > 1) lk = 1;
  if (t < 24) sh *= 0.965 + 0.07 * hsh(Math.floor(wx * 5), Math.floor(wy * 5));
  const f = fogAt(t), m = lightAt(t) * sh * (1 - f);
  const r = c[0] * m * (AR + DR * lk) + HZL[0] * f, g = c[1] * m * (AG + DG * lk) + HZL[1] * f, b = c[2] * m * (AB + DB * lk) + HZL[2] * f;
  return pk(r > 255 ? 255 : r | 0, g > 255 ? 255 : g | 0, b > 255 ? 255 : b | 0);
}
// water; the far grid's land cover; ground in a cast shadow or under a street lamp
function groundSlow(code, h, dzx, dzy, t, wx, wy, fl) {
  if (code === 12 || code === 13 || code === 100) return waterColor(code, t, wx, wy, fl);
  let c;
  if (code >= 100) {
    c = COVER[code - 100] || COVER[4];
    if (code === 104) {
      // open land: chaparral below, pines up high, desert north of the San Gabriels
      if (h > 1900) c = COVER_PINE; else if (h > 1300) c = COVER_OAK; else if (wy > 186000 && h < 1250) c = COVER_DESERT;
    }
    if (FX.night && code <= 103 && t > 300 && hsh(Math.floor(wx / 37), Math.floor(wy / 37)) < (code === 101 ? 0.5 : code === 102 ? 0.32 : 0.14)) return litC(fogAt(t) * 0.6);
  } else c = GP[code];
  // slope light: Lambert against the sun, flat ground in full sun is 1; a cast shadow keeps a third of the sun
  const d = (-dzx * SUN[0] - dzy * SUN[1] + SUN[2]) / Math.sqrt(dzx * dzx + dzy * dzy + 1);
  let lk = d > 0 ? d / SUNZ : 0;
  if (lk > 1.5) lk = 1.5;
  if (fl & 1) lk *= 1 - SHK;
  let sh = AMBG + (1 - AMBG) * lk;
  if (lk > 1) lk = 1;
  if (t < 24 && code < 100) sh *= 0.965 + 0.07 * hsh(Math.floor(wx * 5), Math.floor(wy * 5));
  const f = fogAt(t), m = lightAt(t) * sh * (1 - f);
  let r = c[0] * m * (AR + DR * lk) + HZL[0] * f, g = c[1] * m * (AG + DG * lk) + HZL[1] * f, b = c[2] * m * (AB + DB * lk) + HZL[2] * f;
  if (fl & 2 && NIGHTK > 0.05 && code < 100) { const a = 0.62 * NIGHTK * (1 - f); r += c[0] * a; g += c[1] * a * 0.88; b += c[2] * a * 0.62; }      // under a street lamp
  return pk(r > 255 ? 255 : r | 0, g > 255 ? 255 : g | 0, b > 255 ? 255 : b | 0);
}

/* ------------------------------------------------------------------ walls */
function shade(c, L, f) { const m = L * (1 - f); return pk(c[0] * m * TR + HZL[0] * f | 0, c[1] * m * TG + HZL[1] * f | 0, c[2] * m * TB + HZL[2] * f | 0); }

/* Footprints the ray is inside of. Their roofs are filled progressively: before anything
   farther is drawn, the highest open roof below the eye covers the column down to where
   that roof would be at the current distance. That is what keeps a deck or a podium's top
   from showing the faces of whatever stands on it. */
const openZ = new Float64Array(32), openB = new Int32Array(32), openTile = new Array(32);
const openC = new Float64Array(32);       // the screen row down to which a raised part's underside is already drawn
/* The underside of the raised parts the ray is under, out to distance t: a ceiling. It is drawn as the ray goes,
   lowest part first, so that it hides what is above it (the next room's lintel, panels on the roof), the way a
   roof hides the ground under it. Each part remembers how far down the screen its underside has got. */
function fillCeil(t) {
  // lowest underside first; at most three raised parts overhead are worth the trouble
  let done0 = -1, done1 = -1;
  for (let pass = 0; pass < 3; pass++) {
    let best = -1, bz = Infinity;
    for (let k = 0; k < nOpen; k++) {
      if (k === done0 || k === done1) continue;
      const T = openTile[k], b = openB[k];
      if (!T || T.bmin[b] <= 0.3) continue;
      const zb = T.bbase[b] + T.bmin[b];
      if (zb > eye && zb < bz) { bz = zb; best = k; }
    }
    if (best < 0) return;
    const yb = hor - (bz - eye) * F / t, ya = openC[best];
    const y0 = ya < yTop ? yTop : Math.ceil(ya), y1 = yb > yBot ? yBot : Math.ceil(yb);
    if (yb > ya) openC[best] = yb;
    if (y0 < y1) {
      const T = openTile[best], b = openB[best];
      tintK(0);
      const col = shade(T.bpal[b][1], lightAt(t) * 0.8, fogAt(t));
      for (let y = y0, p = y0 * W + cx_; y < y1; y++, p += W) if (depth[p] === Infinity) { px[p] = col; depth[p] = t; }
      if (y0 <= yTop) yTop = y1;
      else if (y1 >= yBot) yBot = y0;
    }
    if (pass === 0) done0 = best; else done1 = best;
  }
}
function fillRoofs(t) {
  let best = -1, bz = -Infinity;
  for (let k = 0; k < nOpen; k++) if (openZ[k] < eye && openZ[k] > bz) { bz = openZ[k]; best = k; }
  if (best < 0) return;
  const y = hor - (bz - eye) * F / t, y0 = y < yTop ? yTop : Math.ceil(y);
  if (y0 >= yBot) return;
  const T = openTile[best], b = openB[best];
  tintK(1);
  const Lr = lightAt(t) * (0.6 + 0.32 * SUN[2] / SUNZ), f = fogAt(t), col = shade(T.broofc[b] || ROOFS[T.broof[b]], Lr, f);
  if (T.bsty[b] === 23 && T.bfx[b] === T.bfx[b] && eye - bz < 30 && y0 > hor) {
    // rows of seats from above: a tread between rows that curve around the field, an aisle every 15 m, people
    // in the seats while a game is on. Row by row only close up, where it does not shimmer.
    const pal = T.bpal[b], fx = T.bfx[b], fy = T.bfy[b], dz = eye - bz;
    const cSeat = shade(pal[0], Lr, f), cGap = shade(darker(pal[0], 0.6), Lr, f), cCon = shade(pal[3], Lr * 0.92, f);
    for (let yy = y0, p = y0 * W + cx_; yy < yBot; yy++, p += W) {
      if (depth[p] !== Infinity) continue;
      const tt = dz * F / (yy + 0.5 - hor);
      let c = col;
      if (tt < 60) {
        const wx = PX + rdx * tt - fx, wy = PY + rdy * tt - fy, d = Math.hypot(wx, wy), th = Math.atan2(wy, wx);
        const am = (th * 57.29578 + 360) % AISLE;
        if ((am < AISLE - am ? am : AISLE - am) * 0.0174533 * d < 0.55) c = cCon;
        else if (tt < 34) {
          const row = d / 0.86, ri = Math.floor(row), fr = row - ri;
          if (fr < 0.36) c = cGap;
          else {
            // a seat is 0.58 m of the row; whoever sits in it is a pair of shoulders and a head, seen from above
            const cu = th * (ri + 0.5) * 0.86 / 0.58, ci = Math.floor(cu), du = (cu - ci - 0.5) * 0.58, dv = (fr - 0.7) * 0.86;
            c = Math.abs(du) > 0.26 ? cGap : cSeat;
            if (CROWD > 0) {
              const q = hsh(ri + b * 7, ci);
              if (q < CROWD) {
                if (du * du + dv * dv < 0.0121) c = shade(HAIR[(q * 977) & 3], Lr, f);
                else if (du * du * 18.9 + dv * dv * 51 < 1) c = shade(CROWDC[(q * 61) & 7], Lr, f);
              }
            }
          }
        }
      }
      px[p] = c; depth[p] = tt < t ? tt : t;
    }
  } else for (let yy = y0, p = y0 * W + cx_; yy < yBot; yy++, p += W) if (depth[p] === Infinity) { px[p] = col; depth[p] = t; }
  yBot = y0;
}

function wallSpan(T, i, t, s, front) {
  const b = T.sb[i], base = T.bbase[b], minh = T.bmin[b];
  const sty = T.bstyle_[b], u = T.u0[i] + s * T.len[i];
  // Disney Hall's sails: the top edge rises and falls along the facade
  let zt = base + T.bh[b] + (sty === 101 ? 5.5 * Math.sin(u / 11) + 3 * Math.sin(u / 4.7 + 1) + 3 : 0);
  if (sty >= 200 && T.bfa[b].pitch) zt = base + pitchTop(T.bfa[b], T.sridge[i], s, T.len[i]);
  const kk = t / F;
  const key = T.bgid ? T.bgid[b] : T.key * 65536 + b;
  if (nOpen) { fillRoofs(t); fillCeil(t); }
  if (front) {
    const yT = hor - (zt - eye) / kk;
    const floating = minh > 0.3;
    const zb = base + minh;
    const yB = floating ? hor - (zb - eye) / kk : 1e9;
    const y0 = yT < yTop ? yTop : Math.ceil(yT);
    const y1 = floating ? (yB > yBot ? yBot : Math.ceil(yB)) : yBot;
    if (nOpen < 32) { openK[nOpen] = key; openT[nOpen] = t; openZ[nOpen] = zt; openB[nOpen] = b; openTile[nOpen] = T; openC[nOpen] = floating ? yB : 1e9; nOpen++; }
    if (y0 < y1) {
      if (hitSeg[cx_] < 0) { hitSeg[cx_] = i; hitTile[cx_] = T; hitT[cx_] = t; hitU[cx_] = u; }
      drawWall(T, i, b, t, u, kk, base, zt, y0, y1);
      if (y1 >= yBot) yBot = y0;
      else if (y0 <= yTop) yTop = y1;
    }
  } else {
    // leaving the footprint (its roof is already filled); from below, the underside of a raised part
    let t1 = -1;
    for (let k = nOpen - 1; k >= 0; k--) if (openK[k] === key) {
      t1 = openT[k]; nOpen--;
      openK[k] = openK[nOpen]; openT[k] = openT[nOpen]; openZ[k] = openZ[nOpen]; openB[k] = openB[nOpen]; openTile[k] = openTile[nOpen]; openC[k] = openC[nOpen];
      break;
    }
    if (minh > 0.3 && eye < base + minh && t1 > 0) {
      const zb = base + minh;
      const ya = hor - (zb - eye) * F / t1, yb = hor - (zb - eye) / kk;
      const y0 = ya < yTop ? yTop : Math.ceil(ya), y1 = yb > yBot ? yBot : Math.ceil(yb);
      if (y0 < y1) {
        tintK(0);
        const pal = T.bpal[b], L = lightAt(t) * 0.55, f = fogAt(t), col = shade(pal[1], L, f);
        for (let y = y0, p = y0 * W + cx_; y < y1; y++, p += W) if (depth[p] === Infinity) { px[p] = col; depth[p] = t1; }
        if (y1 >= yBot) yBot = y0;
        else if (y0 <= yTop) yTop = y1;
      }
    }
  }
}

function drawWall(T, i, b, t, u, kk, base, zt, y0, y1) {
  const sty = T.bstyle_[b], pal = T.bpal[b];
  if (sty >= 200) { drawFacade(T, i, b, t, u, kk, base, zt, y0, y1); return; }
  if (sty >= 100) { drawLandmark(T, i, b, t, u, kk, base, zt, y0, y1, sty - 100); return; }
  const face = T.nx[i] * SUNX + T.ny[i] * SUNY;
  const L = wallLight(t, face), f = fogAt(t);
  const cB = shade(pal[0], L, f), cR = shade(pal[1], L, f), cW = shade(pal[2], L, f), cA = FX.night && sty !== 6 && sty !== 4 ? litC(f) : shade(pal[3], L, f);
  const far = F / t < 0.9, h = zt - base;
  const fh = T.bfh[b], bay = T.bbay[b], lit = FX.night ? 0.42 : T.blit[b], bs = b * 31 + (T.key & 0xffff);
  const iu = u / bay, bi = Math.floor(iu), fu = iu - bi;
  const winC = fu > 0.2 && fu < 0.8, mull = fu < 0.07 || fu > 0.93, shop = fu > 0.07 && fu < 0.93;
  const hasShop = T.bshop[b] === 1;
  for (let y = y0, p = y0 * W + cx_; y < y1; y++, p += W) {
    if (depth[p] !== Infinity) continue;
    const zz = eye + (hor - y) * kk - base;   // height above the building's base
    let c;
    if (zz > h - 0.5) c = cR;
    else if (far) c = sty === 1 ? cW : cB;
    else if (sty === 2) {
      // houses: one or two rows of windows, eave trim
      const q = zz / fh, fi = Math.floor(q), fz = q - fi;
      c = (fu > 0.28 && fu < 0.72 && fz > 0.32 && fz < 0.78 && zz > 0.4) ? (hsh(bi + bs, fi) < 0.18 ? cA : cW) : (zz < 0.35 ? cR : cB);
    } else if (sty === 3) {
      c = zz < 0.5 ? cR : (zz > h - 2.2 && zz < h - 1.0 && winC) ? cW : ((u * 3.3 | 0) & 1 ? cB : cR);
      if (c === cR && zz >= 0.5) c = cB;
    } else if (sty === 4) {
      c = zz < 0.3 ? cR : cB;
    } else if (sty === 6) {
      // bridge deck fascia: a lit edge over a girder shadow
      c = zz > h - 0.45 ? cA : zz > h - 1.2 ? cB : cR;
    } else if (sty === 1) {
      const q = (zz - 4.4) / fh, fi = Math.floor(q), fz = q - fi;
      if (zz < 4.4) c = (zz > 0.3 && zz < 3.6 && shop) ? cW : cR;
      else c = (mull || fz < 0.07) ? cR : (hsh(bi + bs, fi) < 0.22 ? cA : cW);
    } else {
      const g0 = hasShop ? 4.4 : 0.8;
      if (zz < g0) c = hasShop ? ((zz > 0.35 && zz < 3.5 && shop) ? cW : cR) : cR;
      else {
        const q = (zz - g0) / fh, fi = Math.floor(q), fz = q - fi;
        c = fz < 0.07 ? cR : (winC && fz > 0.3 && fz < 0.85) ? (hsh(bi + bs, fi) < lit ? cA : cW) : cB;
        if (sty === 5 && c === cW && fz < 0.2) c = cB;
      }
    }
    px[p] = c; depth[p] = t;
  }
}

function drawLandmark(T, i, b, t, u, kk, base, zt, y0, y1, ls) {
  const pal = T.bpal[b], face = T.nx[i] * SUNX + T.ny[i] * SUNY;
  const L = wallLight(t, face), f = fogAt(t);
  const cB = shade(pal[0], L, f), cR = shade(pal[1], L, f), cW = shade(pal[2], L, f), cA = FX.night ? litC(f) : shade(pal[3], L, f);
  const h = zt - base, far = F / t < 0.6;
  let inner = T.sin[i] === 1 || ((ls === 11 || ls === 14) && T.nx[i] * (T.bmx[b] - T.ax[i]) + T.ny[i] * (T.bmy[b] - T.ay[i]) > 0);
  // Dodger Stadium: seat-row shadow, bare concrete (not lit at night), the part's underside height. Seats face
  // the middle of the field (the focus prop); faces that don't, like the stepped ends of the decks, are concrete.
  // Aisles run up the stands along lines from the focus.
  let cS = 0, cC = 0, cD = 0, zb = 0, aisle = false;
  const cA2 = ls >= 36 ? shade(pal[3], L, f) : 0;      // an accent that does not light up at night
  if (ls >= 23) { cS = shade(darker(pal[0], 0.62), L, f); cC = shade(pal[3], L, f); cD = shade(darker(pal[3], 0.74), L, f); zb = T.bmin[b]; }
  if (ls === 23) {
    const fx = T.bfx[b], fy = T.bfy[b];
    if (fx === fx) {
      const qx = fx - T.ax[i], qy = fy - T.ay[i], qd = Math.hypot(qx, qy);
      inner = T.nx[i] * qx + T.ny[i] * qy > 0.3 * qd;
      const sg = (u - T.u0[i]) / T.len[i], wx = T.ax[i] + sg * (T.bx[i] - T.ax[i]), wy = T.ay[i] + sg * (T.by[i] - T.ay[i]);
      // aisles run straight up the stand, away from the middle of the field: one every AISLE degrees, 1.1 m wide
      const am = (Math.atan2(wy - fy, wx - fx) * 57.29578 + 360) % AISLE;
      aisle = (am < AISLE - am ? am : AISLE - am) * 0.0174533 * Math.hypot(wx - fx, wy - fy) < 0.55;
    } else inner = T.nx[i] * (T.bmx[b] - T.ax[i]) + T.ny[i] * (T.bmy[b] - T.ay[i]) > 0;
  }
  const crowd = ls === 23 && inner && CROWD > 0 && kk < 0.5;
  const ytt = Math.ceil(hor - (zt - eye) / kk);   // the face's true top row
  for (let y = y0, p = y0 * W + cx_; y < y1; y++, p += W) {
    if (depth[p] !== Infinity) continue;
    const zz = eye + (hor - y) * kk - base;
    let c = cB;
    if (far && ls !== 34) c = ls === 9 || ls === 7 ? cW : ls === 23 && !inner ? cC : cB;
    else switch (ls) {
      case 1: {   // brushed steel panels; brighter where they catch the sky
        const g = zz / h;
        c = (zz % 3.2 < 0.14 || u % 1.9 < 0.07) ? cR : g > 0.62 ? cW : g > 0.3 ? cB : cA;
        break;
      }
      case 2: {   // City Hall: rusticated base, tall window slits, cornice under each setback
        if (zz > h - 1.4) c = cR;
        else if (zz < 7) c = (zz % 0.7 < 0.1) ? cR : cB;
        else { const fu = (u % 2.3) / 2.3, fz = (zz % 3.9) / 3.9; c = (fu > 0.38 && fu < 0.62 && fz > 0.18 && fz < 0.86) ? cW : cB; }
        break;
      }
      case 3: {   // Capitol Records: a stack of white sunshade louvres over dark glass
        if (zz < 4) c = (u % 2 < 0.12) ? cR : cW;
        else { const fz = ((zz - 4) % 3.45) / 3.45; c = fz < 0.24 ? cB : fz < 0.31 ? cR : (u % 1.6 < 0.09 ? cR : cW); }
        break;
      }
      case 4: {   // deco: tall narrow windows between pilasters, a plain frieze
        const fu = (u % 4.2) / 4.2;
        c = zz > h - 2.2 ? (zz > h - 0.6 ? cR : cB) : (fu > 0.42 && fu < 0.58 && zz > 2.4 && zz < h - 3.2) ? cW : (fu < 0.08 ? cA : cB);
        break;
      }
      case 5: {   // mission revival: an arcade at street level, small deep windows above
        if (zz > h - 0.7) c = cR;
        else if (zz < 6.2) { const fu = (u % 5.2) / 5.2, top = 3.9 + 1.6 * Math.sin(Math.PI * Math.min(1, Math.max(0, (fu - 0.14) / 0.72))); c = (fu > 0.14 && fu < 0.86 && zz < top) ? cW : cB; }
        else { const fu = (u % 4.4) / 4.4, fz = ((zz - 6.2) % 4.2) / 4.2; c = (fu > 0.36 && fu < 0.64 && fz > 0.3 && fz < 0.75) ? cW : cB; }
        break;
      }
      case 6: {   // The Broad: honeycomb veil
        const a = u / 1.7, q = zz / 1.7, d = Math.abs((a + q) % 1 - 0.5) + Math.abs(((a - q) % 1 + 1) % 1 - 0.5);
        c = zz < 3 ? (u % 3 < 0.2 ? cR : cW) : d > 0.62 ? cW : cB;
        break;
      }
      case 7: {   // bronze mirror glass with spandrel bands, sky in the upper floors
        const fz = (zz % 3.7) / 3.7;
        c = fz < 0.09 ? cR : zz / h > 0.55 ? cW : cB;
        break;
      }
      case 8: {   // granite piers and dark glass, a lit glass crown
        if (zz > h - 24) c = (u % 1.4 < 0.08) ? cR : cA;
        else { const fu = (u % 3.2) / 3.2, fz = (zz % 3.9) / 3.9; c = fz < 0.07 ? cR : fu < 0.34 ? cB : cW; }
        break;
      }
      case 9: {   // blue glass with fine mullions and an LED crown
        if (zz > h - 18) c = (u % 1.5 < 0.1) ? cB : cA;
        else c = (u % 1.5 < 0.08 || zz % 4.1 < 0.12) ? cR : (zz / h > 0.5 ? cA : cB);
        break;
      }
      case 10: {  // Chinese Theatre: red walls, gold trim, jade roof bands
        c = zz > h - 5 ? ((zz % 0.8) < 0.15 ? cR : cA) : zz < 6 && (u % 9) > 3 && (u % 9) < 6 ? cW : (zz % 3 < 0.25 ? cR : cB);
        break;
      }
      case 11: {  // the Coliseum: two tiers of arches outside, seats inside
        if (inner) { const g = zz / h; c = (u % 6 < 0.35) ? cR : g < 0.5 ? cB : cA; }
        else { const fu = (u % 6.5) / 6.5, z1 = zz % (h / 2), top = h / 2 - 3 + 2 * Math.sin(Math.PI * Math.min(1, Math.max(0, (fu - 0.16) / 0.68))); c = zz > h - 1.2 ? cR : (fu > 0.16 && fu < 0.84 && z1 > 1.2 && z1 < top) ? cW : cB; }
        break;
      }
      case 12: {  // Queen Mary hull: red boot topping, black hull, white upper strakes, portholes
        const g = zz / h;
        c = zz < 1.4 ? cR : g < 0.62 ? (Math.abs(g - 0.4) < 0.035 && (u % 2.6) < 0.5 ? cA : cB) : cW;
        break;
      }
      case 13: {  // Theme Building saucer: white rim, a band of restaurant glass
        const g = zz / h;
        c = g > 0.3 && g < 0.72 ? (u % 2.2 < 0.15 ? cR : cW) : cB;
        break;
      }
      case 14: {  // stadium bowl: coloured seat decks inside, concrete ramps outside
        if (inner) { const g = zz / h; c = (u % 7 < 0.4) ? cR : g < 0.28 ? cW : g < 0.55 ? shade([214, 120, 52], L, f) : g < 0.8 ? cA : shade([52, 86, 150], L, f); }
        else { const fz = (zz % 4.5) / 4.5; c = zz > h - 1.0 ? cR : (fz < 0.12 || (u + zz * 1.3) % 14 < 1.4) ? cR : cB; }
        break;
      }
      case 15: c = (u % 1.3 < 0.12) ? cR : cB; break;                                        // copper ribs
      case 16: c = zz > h - 2 ? cA : cB; break;                                               // spire, red beacon
      case 17: c = (u % 7 > 3.1 && u % 7 < 3.5 && zz > 3) ? cW : (zz % 6 < 0.15 ? cR : cB); break;   // cathedral
      case 18: {  // brick with round-headed windows
        const fu = (u % 3.4) / 3.4, fz = (zz % 4.6) / 4.6, top = 0.62 + 0.18 * Math.sin(Math.PI * Math.min(1, Math.max(0, (fu - 0.3) / 0.4)));
        c = zz > h - 1 ? cR : (fu > 0.3 && fu < 0.7 && fz > 0.18 && fz < top) ? cW : cB;
        break;
      }
      case 19: c = ((u + zz) % 7 < 0.7 || ((u - zz) % 7 + 7) % 7 < 0.7) ? cR : cB; break;    // bridge tower bracing
      case 20: c = zz > h - 4.5 ? cR : (zz > h - 6 && zz < h - 5.2 ? cA : cB); break;         // funnel
      case 22: c = (zz % 0.45) < 0.12 ? cR : cB; break;                                       // tile courses
      case 23: {  // Dodger Stadium seats: rows on each riser, an aisle every 15 m, the concourse in shade below
        if (inner) {
          // each band's top edge is a dark line at any distance; single rows only close up, where they don't shimmer
          if (zz > h - 2.3) {
            c = y === ytt ? cS : aisle ? cC : kk < 0.14 && (h - zz) % 0.62 < 0.2 ? cS : cB;
            // a crowd in the seats while something is on: heads and shirts, in the home side's colours here and there
            if (crowd && c === cB) { const q = hsh(Math.floor(u * 1.5) + b * 7, Math.floor(zz * 2.2)); if (q < CROWD) c = shade(CROWDC[(q * 61) & 7], L, f); }
          } else c = cW;
        } else {
          // the back of the grandstand: a slab edge at each concourse, columns every 9 m, open concourses between
          const lv = zz < 10.8 ? zz : zz < 18.6 ? zz - 10.8 : zz < 24.4 ? zz - 18.6 : zz < 34 ? zz - 24.4 : zz - 34;
          c = (lv < 0.9 || u % 9 < 0.9) ? cC : (lv > 1.7 && lv < 4.6) ? cW : cD;
        }
        break;
      }
      case 24: c = zz > h - 0.34 ? cC : zz - zb < 0.24 ? cR : cB; break;                     // deck lip: fascia, rail on top
      case 25: { const gu = u % 1.5, gz = (h - zz) % 1.5; c = (gu < 0.3 || gz < 0.3) ? cB : cA; break; }   // lamps
      case 26: {  // elevator tower: a sign near the top of every face, a white ball on it
        const fu = u % 9, top = h - zz;
        if (top < 0.7) c = cR;
        else if (top > 1.5 && top < 9.5 && fu > 0.7 && fu < 8.3) {
          const ex = fu - 4.5, ey = top - 5.5;
          if (Math.hypot(ex, ey) < 2.4) c = (Math.abs(Math.hypot(ex - 2.9, ey) - 1.9) < 0.17 || Math.abs(Math.hypot(ex + 2.9, ey) - 1.9) < 0.17) ? shade([200, 44, 40], L, f) : cW;
          else c = cA;
        } else c = (zz % 3.4 < 0.14) ? cR : cB;
        break;
      }
      case 27: {  // Lombard Romanesque: brick with stone bands, round-headed windows in pairs, corbels under the eaves
        const fu = (u % 3.8) / 3.8, half = fu < 0.5 ? fu * 2 : fu * 2 - 1, fz = (zz % 4.4) / 4.4;
        if (zz > h - 0.45) c = cR;
        else if (zz > h - 1.2) c = (u % 0.9) < 0.45 ? cR : cB;
        else if (half > 0.24 && half < 0.76 && fz > 0.2 && fz < 0.74 + 0.12 * Math.sin(Math.PI * (half - 0.24) / 0.52) && zz > 1.2) c = FX.night && hsh(Math.floor(u / 1.9) + b, Math.floor(zz / 4.4)) < 0.3 ? litC(f) : cW;
        else c = (zz % 1.5) < 0.24 ? cR : cB;
        break;
      }
      case 28: c = ((u % 4.2) < 0.16 || (zz % 0.8) < 0.12) ? cR : cB; break;                 // roof panels between cables
      case 29: {  // diamond panels, a few of them glass
        const a = (u + zz * 1.6) / 3.2, q = (u - zz * 1.6) / 3.2, ia = Math.floor(a), iq = Math.floor(q), hh = hsh(ia + 31, iq + 17);
        c = (a - ia < 0.07 || q - iq < 0.07) ? cR : hh < 0.26 ? cW : hh < 0.4 ? cA : cB;
        break;
      }
      case 30: {  // the Forum: tall white columns round a coloured drum, a white fascia
        const fu = (u % 3.6) / 3.6;
        c = zz > h - 1.7 ? (zz > h - 0.3 ? cR : cB) : fu < 0.2 ? cB : zz < 0.5 ? cR : cA;
        break;
      }
      case 31: c = (zz % 2.4) < 0.14 ? cR : ((u * 0.5 + zz * 0.31) % 2) < 1 ? cB : cW; break;      // corrugated blue
      case 32: {  // arena: glass at the concourse, metal panels above, a band of colour under the roof
        const g = zz / h;
        if (g > 0.9) c = cB;
        else if (g > 0.8) c = cA;
        else if (zz < 6.5) c = (u % 2.4) < 0.13 || zz > 6.2 ? cR : FX.night ? litC(f) : cW;
        else c = (zz % 3) < 0.14 || (u % 6) < 0.14 ? cR : cB;
        break;
      }
      case 33: {  // a peristyle: round arches, one giant arch on a tall face
        const Lf = T.len[i], nb = Math.max(1, Math.round(Lf / (h > 24 ? 22 : 7))), bw = Lf / nb, fu = ((u - T.u0[i]) % bw) / bw, x = (fu - 0.5) / 0.37;
        const spring = h > 24 ? h * 0.52 : h * 0.5, rise = h > 24 ? h * 0.26 : Math.min(3.4, bw * 0.37);
        if (zz > h - 1.1) c = cR;
        else if (Math.abs(x) < 1 && zz < spring + rise * Math.sqrt(1 - x * x)) c = cW;
        else c = (zz % 1.6) < 0.1 ? cR : cB;
        break;
      }
      case 34: {  // a video board: blocks of light that change
        const q = hsh(Math.floor(u / 1.7) + ((sigT * 1.3) | 0) * 13, Math.floor(zz / 1.3) + b), k = 1 - f * 0.6;
        const cc = q < 0.3 ? pal[0] : q < 0.5 ? pal[2] : q < 0.68 ? pal[3] : pal[1];
        c = pk(cc[0] * k + HZL[0] * (1 - k) | 0, cc[1] * k + HZL[1] * (1 - k) | 0, cc[2] * k + HZL[2] * (1 - k) | 0);
        break;
      }
      case 35: c = ((u % 0.76) < 0.05 || (zz % 0.76) < 0.05) ? cR : (zz > 2.6 && (u % 9) > 2.4 && (u % 9) < 6.6 && (zz % 5.2) > 1.2 && (zz % 5.2) < 4 ? cW : cB); break;
      case 36: {  // whales, nose to tail around the wall
        const bw = 27, fu = u % bw, g = zz / h, du = (fu - 12) / 9, dz = (g - 0.44) / 0.17, tail = (fu - 22.5) / 2.2;
        if (du * du + dz * dz < 1 && !(dz < -0.2 && du * du + (dz + 0.5) * (dz + 0.5) < 0.5)) c = cA2;
        else if (Math.abs(tail) < 1 && Math.abs(g - 0.5 - Math.abs(tail) * 0.09) < 0.035 + 0.02 * (1 - Math.abs(tail))) c = cA2;
        else if (fu > 3.2 && fu < 3.8 && g > 0.62 && g < 0.8) c = cW;
        else c = g > 0.7 ? cB : cR;
        break;
      }
      case 37: { const d = ((u * 0.9 + zz * 1.4) % 5 + 5) % 5; c = d < 1.6 ? (d < 0.14 || d > 1.46 ? cW : cR) : cB; break; }      // ribbons
      case 38: {  // triangles
        const q = zz / 1.9, row = Math.floor(q), fq = q - row, a = u / 2.2 + (row & 1) * 0.5, fa = a - Math.floor(a);
        c = (fq < 0.08 || Math.abs(fa - fq * 0.5) < 0.045 || Math.abs(fa - 1 + fq * 0.5) < 0.045) ? cR : cB;
        break;
      }
      case 39: {  // deco: fins, tall windows, a frieze under the roof
        const fu = (u % 5.2) / 5.2;
        if (zz > h - 2.4) c = zz > h - 0.5 ? cR : (u % 1.3) < 0.65 ? cA2 : cR;
        else c = fu < 0.1 ? cR : (zz > 3.5 && zz < h - 4 && fu > 0.3 && fu < 0.78 && (zz % 4.2) > 0.8) ? cW : cB;
        break;
      }
      case 40: { const g = zz / h; c = g > 0.86 || g < 0.08 ? cR : (zz % 9.8) < 0.3 ? cW : g < 0.45 ? cA2 : cB; break; }      // booster
      case 41: c = zz > h - 0.22 ? cR : cB; break;
      case 42: {  // 777 Tower: paired round piers with a fin between them, glass in the gaps, all of it vertical.
        // The foot of each tier is lit (the real tower's setbacks are footlit at night) and each has a pale cap.
        const fu = (u % 3.3) / 3.3, lit = zb > 1 && zz - zb < 5.5;         // zb: how far above the ground this tier starts
        if (zz > h - 1.1) c = cA2;
        else if (fu < 0.5) c = fu > 0.22 && fu < 0.28 ? cR : lit ? cA : cB;
        else c = lit ? cA : (zz % 3.9) < 0.55 ? cR : cW;
        break;
      }
      case 43: {  // Union Station: travertine to shoulder height; on a high wall tall round-headed windows, on a low one small ones
        if (zz > h - 0.9) c = cR;
        else if (zz < 2.3) c = cA2;
        else if (h > 11) {
          const fu = (u % 6.4) - 3.2, top = h - 3.2;                       // across a bay from its middle
          const inW = Math.abs(fu) < 1.5 && zz > 4.2 && (zz < top - 1.5 || Math.hypot(fu, zz - (top - 1.5)) < 1.5);
          c = !inW ? cB : (Math.abs(fu) < 0.09 || (zz % 2.4) < 0.1) ? cR : FX.night ? cA : cW;
        } else { const fu = (u % 4.4) / 4.4; c = (fu > 0.36 && fu < 0.64 && zz > 3 && zz < 5.6 && zz < h - 1.6) ? cW : cB; }
        break;
      }
      case 44: {  // the clock tower: a belfry of three openings, slit windows, and a clock on each face that tells the game's time
        const fu = ((u % 10) + 10) % 10 - 5, top = h - zz;                 // across the face from its middle; down from the eave
        if (top < 0.8) c = cR;
        else if (top > 2 && top < 6.5 && Math.abs(fu) < 3.9 && Math.abs(((fu + 3.9) % 2.6) - 1.3) < 0.75) c = cW;
        else {
          const ex = fu, ey = 11.5 - top, rr = Math.hypot(ex, ey);         // from the clock's middle: right, up
          if (rr < 2.5) {
            if (rr > 2.12) c = cR;
            else {
              const hr = (TOD.h % 12) / 12 * 6.2832, mn = (TOD.h % 1) * 6.2832;
              const on = (a, len, wd) => { const dx = Math.sin(a), dy = Math.cos(a), t = Math.max(0, Math.min(len, ex * dx + ey * dy)); return Math.hypot(ex - t * dx, ey - t * dy) < wd; };
              c = on(hr, 1.15, 0.2) || on(mn, 1.8, 0.14) ? cW : FX.night ? cA : shade([244, 240, 228], L, f);
            }
          } else c = (Math.abs(fu) < 0.4 && zz > 3 && top > 16 && (zz % 4.6) < 2.4) ? cW : (zz < 2.3 ? shade([212, 198, 170], L, f) : cB);
        }
        break;
      }
      case 45: {  // City Hall's top stage: tall square columns and the dark between them (lit at night); its slit windows below
        const top = h - zz;
        if (top < 1.2) c = cR;
        else if (top < 11.5) c = (u % 3.4) < 1.45 ? cB : FX.night ? cA : cA2;
        else { const fu = (u % 2.3) / 2.3, fz = (zz % 3.9) / 3.9; c = (fu > 0.38 && fu < 0.62 && fz > 0.18 && fz < 0.86) ? cW : cB; }
        break;
      }
      default: c = (zz % 3.6) < 0.08 ? cR : cB;
    }
    px[p] = c; depth[p] = t;
  }
}

/* ------------------------------------------------------------------ LA looks
   Ordinary buildings are drawn in a style LA built for their age and use. pipeline/looks.py picks
   the look from the assessor's year built, use and unit count, and the roof colour from NAIP aerial
   photos; the manifest carries the wall and roof palettes. Each face's column is cut into spans from
   the top down (roof, eaves, cap, floors of windows, doors, storefront, foundation). A few spans carry
   a texture worked out per pixel: siding, shingles, brick, clay tile, the floors of a tower. */
let WALLP = null, ROOFP = null;
const LOOK_NAME = {1: 'Victorian house', 2: 'Craftsman bungalow', 3: 'Spanish revival house', 4: 'Tudor revival house',
  5: 'Postwar cottage', 6: 'Ranch house', 7: 'Mid-century modern house', 8: 'Stucco house', 9: 'Modern house', 10: 'Garage',
  11: 'Spanish courtyard apartments', 12: 'Brick apartments', 13: 'Dingbat apartments', 14: 'Garden apartments',
  15: 'Stucco apartments', 16: 'Mixed-use apartments', 17: 'Apartment tower', 20: 'Main-street block',
  21: 'Streamline moderne shops', 22: 'Mid-century shops', 23: 'Strip mall', 24: 'Retail building', 25: 'Big-box store',
  26: 'Motel', 30: 'Beaux-arts building', 31: 'Art deco building', 32: 'International style building',
  33: 'Brutalist building', 34: 'Postmodern building', 35: 'Glass tower', 40: 'Brick warehouse', 41: 'Tilt-up warehouse',
  42: 'Metal building', 50: 'School', 51: 'Mission revival church', 52: 'Gothic revival church', 53: 'Modern church',
  54: 'Civic building'};
const F_FLAT = 0, F_HIP = 1, F_GABLE = 2, F_EAVES = 3, F_MANSARD = 4, F_TPAR = 5, F_SHED = 6, F_STEEP = 7;
const TRIM = {white: [238, 236, 228], cream: [230, 220, 194], brown: [96, 70, 50], black: [46, 46, 48], green: [58, 86, 66],
  terra: [172, 94, 64], grey: [132, 134, 136], navy: [48, 62, 92], teal: [54, 128, 128], red: [148, 54, 46], tan: [196, 172, 136]};
const DOORS = [[150, 54, 46], [60, 88, 70], [46, 60, 92], [48, 46, 46], [124, 84, 54], [238, 236, 228], [58, 132, 132], [196, 150, 60]];
const AWNS = [[48, 108, 72], [150, 46, 44], [46, 64, 110], [110, 40, 56], [40, 120, 120], [196, 120, 40]];
const GLASS = [40, 50, 62], SKYG = [116, 138, 160], CURT = [196, 176, 132], BLIND = [214, 210, 196], SHADOW = [36, 36, 40];
const TILE_C = [176, 94, 64], STONE = [164, 152, 136], BRICK = [150, 90, 68], WOOD = [132, 94, 62], GDOOR = [226, 224, 216];
const STAIN = [[60, 80, 150], [150, 40, 50], [200, 160, 60], [60, 120, 80]];
const CAR_COLS = [[200, 202, 204], [40, 42, 46], [150, 30, 32], [44, 70, 130], [226, 226, 222], [120, 124, 128], [180, 150, 90], [30, 90, 70]];
const DINGBAT_NAMES = ['THE CAPRI', 'LANAI', 'KONA KAI', 'THE FLAMINGO', 'THE RIVIERA', 'SEA BREEZE', 'THE MONACO',
  'TROPICANA', 'THE ALOHA', 'SAN REMO', 'THE PALMS', 'CASA BLANCA', 'LE PARC', 'THE VALENCIA'];
const lighter = (c, k) => [c[0] + (255 - c[0]) * k | 0, c[1] + (255 - c[1]) * k | 0, c[2] + (255 - c[2]) * k | 0];
const pickc = (arr, r) => arr[Math.min(arr.length - 1, (r * arr.length) | 0)];

/* sign colours by category (pipeline/classify.py SK): [background, letters] */
const SIGN_PAL = {
  14: [[[20, 20, 40], [90, 255, 220]], [[32, 14, 46], [255, 96, 200]], [[14, 24, 42], [255, 220, 80]]],      // arcades: neon on dark
  1: [[[196, 40, 34], [250, 236, 200]], [[244, 196, 52], [150, 30, 26]], [[246, 240, 226], [184, 36, 30]], [[30, 96, 60], [246, 238, 210]]],
  2: [[[24, 22, 30], [255, 96, 176]], [[30, 28, 40], [96, 224, 244]], [[90, 20, 36], [248, 214, 120]]],
  3: [[[40, 128, 64], [248, 248, 240]], [[244, 244, 236], [30, 120, 60]], [[200, 48, 40], [255, 255, 255]]],
  4: [[[28, 44, 96], [244, 244, 236]], [[244, 242, 234], [24, 24, 28]], [[120, 30, 44], [246, 234, 210]], [[236, 226, 196], [60, 48, 40]]],
  5: [[[120, 70, 150], [250, 240, 250]], [[236, 170, 200], [70, 30, 60]], [[24, 24, 28], [236, 206, 140]]],
  6: [[[246, 246, 244], [30, 140, 80]], [[246, 246, 244], [30, 80, 160]], [[30, 110, 170], [250, 250, 250]]],
  7: [[[22, 48, 110], [236, 196, 80]], [[40, 90, 170], [250, 250, 250]], [[246, 246, 244], [22, 48, 110]]],
  8: [[[196, 40, 34], [250, 250, 250]], [[24, 72, 150], [248, 210, 60]], [[240, 240, 236], [200, 40, 30]]],
  9: [[[180, 30, 40], [250, 240, 220]], [[20, 90, 110], [250, 230, 150]], [[240, 236, 220], [180, 30, 40]]],
  10: [[[20, 20, 22], [250, 220, 90]], [[160, 26, 30], [250, 220, 90]]],
  11: [[[60, 64, 70], [236, 236, 232]], [[236, 234, 226], [50, 54, 60]]],
  12: [[[36, 80, 60], [240, 236, 220]], [[110, 80, 56], [244, 236, 214]]],
  13: [[[20, 20, 24], [250, 130, 40]], [[220, 60, 40], [255, 255, 255]]]
};

/* a 5 x 7 pixel font: each glyph is 7 rows of 5 bits, top row first */
const FONT5 = {
  A: '0e 11 11 1f 11 11 11', B: '1e 11 11 1e 11 11 1e', C: '0e 11 10 10 10 11 0e', D: '1c 12 11 11 11 12 1c',
  E: '1f 10 10 1e 10 10 1f', F: '1f 10 10 1e 10 10 10', G: '0e 11 10 17 11 11 0f', H: '11 11 11 1f 11 11 11',
  I: '0e 04 04 04 04 04 0e', J: '07 02 02 02 02 12 0c', K: '11 12 14 18 14 12 11', L: '10 10 10 10 10 10 1f',
  M: '11 1b 15 15 11 11 11', N: '11 11 19 15 13 11 11', O: '0e 11 11 11 11 11 0e', P: '1e 11 11 1e 10 10 10',
  Q: '0e 11 11 11 15 12 0d', R: '1e 11 11 1e 14 12 11', S: '0f 10 10 0e 01 01 1e', T: '1f 04 04 04 04 04 04',
  U: '11 11 11 11 11 11 0e', V: '11 11 11 11 11 0a 04', W: '11 11 11 15 15 15 0a', X: '11 11 0a 04 0a 11 11',
  Y: '11 11 11 0a 04 04 04', Z: '1f 01 02 04 08 10 1f',
  0: '0e 11 13 15 19 11 0e', 1: '04 0c 04 04 04 04 0e', 2: '0e 11 01 02 04 08 1f', 3: '1f 02 04 02 01 11 0e',
  4: '02 06 0a 12 1f 02 02', 5: '1f 10 1e 01 01 11 0e', 6: '06 08 10 1e 11 11 0e', 7: '1f 01 02 04 08 08 08',
  8: '0e 11 11 0e 11 11 0e', 9: '0e 11 11 0f 01 02 0c',
  '&': '0c 12 14 08 15 12 0d', "'": '04 04 08 00 00 00 00', '-': '00 00 00 1f 00 00 00', '.': '00 00 00 00 00 0c 0c',
  '!': '04 04 04 04 04 00 04', '/': '00 01 02 04 08 10 00', '#': '0a 0a 1f 0a 1f 0a 0a', '+': '00 04 04 1f 04 04 00',
  ':': '00 0c 0c 00 0c 0c 00', '?': '0e 11 01 02 04 00 04', '@': '0e 11 01 0d 15 15 0e', ' ': '00 00 00 00 00 00 00'
};
// column masks: FCOL[char][x] has bit r set when row r (from the top) is lit in column x
const FCOL = {};
for (const ch in FONT5) {
  const rows = FONT5[ch].split(' ').map((v) => parseInt(v, 16)), cols = [];
  for (let x = 0; x < 5; x++) { let m = 0; for (let r = 0; r < 7; r++) if (rows[r] >> (4 - x) & 1) m |= 1 << r; cols.push(m); }
  FCOL[ch] = cols;
}
function signText(s) {
  let t = s.normalize ? s.normalize('NFKD').replace(/[̀-ͯ]/g, '') : s;
  t = t.replace(/[’‘`]/g, "'").replace(/[–—·]/g, '-').toUpperCase().replace(/[^A-Z0-9&'\-.!/#+:?@ ]/g, ' ').replace(/\s+/g, ' ').trim();
  if (t.length > 22) { const cut = t.slice(0, 23).lastIndexOf(' '); t = cut >= 8 ? t.slice(0, cut) : t.slice(0, 22); }
  return t.replace(/^[\s\-&/.:]+|[\s\-&/.:]+$/g, '');
}

/* per-building parameters of a look (cached on the tile as T.bfa[i]) */
function lookParams(T, i) {
  const R = rng((Math.round(T.bmx[i] * 7) ^ Math.round(T.bmy[i] * 13)) * 7919 + 91);
  const lk = T.blook[i], fm = T.bform[i], h = T.bh[i];
  let form = fm & 7;
  const st = Math.max(1, fm >> 3);
  const own = T.bcol && T.bcol.length ? T.bcol[i] : 0;
  const wall = own ? unpack(own) : WALLP && T.bwall[i] && T.bwall[i] < WALLP.length ? WALLP[T.bwall[i]] : [222, 212, 190];
  const roofObs = ROOFP && T.broofi[i] && T.broofi[i] < ROOFP.length ? ROOFP[T.broofi[i]] : null;
  const P = {lk, form, st, h, wall, roof: roofObs || [128, 120, 112], trim: TRIM.white, door: pickc(DOORS, R()), acc: pickc(AWNS, R()),
    mat: 0, win: 1, gf: 0, cap: 0, rt: 0, fh: 3.2, g0: 0, bay: 3.4, wl: 0.3, wr: 0.7, sill: 0.32, head: 0.8,
    eave: h, pitch: false, run: 2, found: 0.35, shut: false, awn: false, bars: R() < 0.2, balc: 0, fire: false,
    porch: false, garage: 0, gpos: R() < 0.5 ? 0 : 1, dpos: 0.3 + R() * 0.4, lit: 0.1 + R() * 0.2, seed: (R() * 1e6) | 0,
    wain: 0, wainC: STONE, ad: false, name: -1, sz0: 2.3, sh: 0.6, fins: false, stripe: null, pair: false, picture: false,
    rafters: false, timber: false, mull: false, glassWall: false, slats: false, two: null, star: false, speed: false,
    walkway: false, stained: false, reflect: false, spandrel: false, crown: false, base2: false, doors: false, gcol: GDOOR, accW: null};
  const red = roofObs && roofObs[0] > roofObs[2] + 40 && roofObs[0] > roofObs[1] + 18;
  switch (lk) {
    case 1: P.mat = 1; P.win = 6; P.trim = pickc([TRIM.white, TRIM.cream, TRIM.red, TRIM.green, TRIM.navy], R()); P.porch = R() < 0.6; P.bay = 2.6; P.wl = 0.34; P.wr = 0.66; P.sill = 0.2; P.head = 0.86; P.rt = R() < 0.3 ? 3 : 0; break;
    case 2: P.mat = R() < 0.5 ? 2 : 1; P.win = 3; P.trim = pickc([TRIM.cream, TRIM.white, TRIM.brown, TRIM.tan], R()); P.porch = R() < 0.8; P.bay = 3.6; P.wl = 0.12; P.wr = 0.88; P.sill = 0.3; P.head = 0.78; P.rafters = true; break;
    case 3: P.win = 2; P.trim = pickc([TRIM.brown, TRIM.black, TRIM.green, TRIM.terra], R()); P.door = pickc([[110, 72, 46], [92, 60, 40], [60, 88, 70]], R()); P.rt = 1; P.bay = 3.2; P.awn = R() < 0.2; P.bars = R() < 0.35; P.picture = true; break;
    case 4: P.mat = R() < 0.4 ? 3 : 0; P.trim = pickc([TRIM.brown, TRIM.black], R()); P.timber = true; P.bay = 2.8; P.mull = true; P.door = [104, 68, 44]; break;
    case 5: P.mat = R() < 0.6 ? 0 : 1; P.shut = R() < 0.45; P.trim = pickc([TRIM.white, TRIM.cream, TRIM.green, TRIM.brown], R()); P.picture = true; P.bay = 3.0; break;
    case 6: P.mat = R() < 0.3 ? 4 : 0; P.wain = R() < 0.4 ? 0.9 : 0; P.wainC = R() < 0.5 ? BRICK : STONE; P.wl = 0.16; P.wr = 0.84; P.sill = 0.42; P.head = 0.8; P.bay = 4.2;
      P.picture = true; P.garage = R() < 0.45 ? 1 : 2; P.trim = pickc([TRIM.white, TRIM.brown, TRIM.cream, TRIM.black], R()); P.rt = R() < 0.15 ? 3 : 0; break;
    case 7: P.mat = R() < 0.5 ? 4 : 0; P.win = 4; P.glassWall = true; P.wl = 0.06; P.wr = 0.94; P.sill = 0.05; P.head = 0.9; P.bay = 4.0; P.trim = pickc([TRIM.white, TRIM.black, TRIM.brown], R());
      P.garage = R() < 0.5 ? 1 : 0; if (form === F_FLAT) form = F_EAVES; break;
    case 8: P.win = R() < 0.3 ? 2 : 1; P.garage = 2; P.rt = red ? 1 : 0; P.bay = 3.4; P.trim = pickc([TRIM.white, TRIM.cream, TRIM.tan], R()); P.picture = true; break;
    case 9: P.wl = 0.1; P.wr = 0.9; P.sill = 0.08; P.head = 0.92; P.bay = 4.2; P.trim = TRIM.black; P.slats = R() < 0.6; P.garage = R() < 0.5 ? 2 : 0; P.gcol = WOOD; break;
    case 10: P.mat = R() < 0.6 ? 0 : 1; P.win = 0; P.garage = 1; P.trim = pickc([TRIM.white, TRIM.brown], R()); P.found = 0.15; break;
    case 11: P.gf = 7; P.awn = R() < 0.5; P.trim = pickc([TRIM.brown, TRIM.black, TRIM.green], R()); P.rt = 1; P.cap = form === F_TPAR ? 3 : 0; P.bay = 3.4; break;
    case 12: P.mat = 3; P.cap = 2; P.fire = true; P.pair = true; P.bay = 3.0; P.wl = 0.16; P.wr = 0.84; P.trim = pickc([TRIM.cream, TRIM.white, [190, 176, 150]], R()); break;
    case 13: P.win = 5; P.gf = 3; P.cap = 1; P.trim = pickc([TRIM.white, [220, 220, 214]], R()); P.bay = 3.6; P.name = (R() * DINGBAT_NAMES.length) | 0; P.star = R() < 0.6;
      P.accW = pickc([[60, 120, 160], [196, 90, 60], [70, 150, 110], [220, 180, 60], [150, 150, 150]], R()); break;
    case 14: P.mat = R() < 0.6 ? 0 : 1; P.shut = R() < 0.3; P.doors = true; P.bay = 3.2; P.trim = pickc([TRIM.white, TRIM.green, TRIM.brown], R()); break;
    case 15: P.win = 5; P.gf = 4; P.balc = 0.45; P.cap = form === F_MANSARD ? 5 : 1; P.rt = red ? 1 : 0; P.bay = 3.6; P.trim = pickc([TRIM.white, TRIM.cream, TRIM.tan], R()); break;
    case 16: P.mat = 5; P.wl = 0.16; P.wr = 0.84; P.sill = 0.1; P.head = 0.88; P.gf = 2; P.balc = 0.35; P.cap = 1; P.bay = 3.2; P.trim = TRIM.grey;
      P.two = pickc([[196, 110, 72], [62, 90, 122], [96, 100, 104], [214, 200, 170], [236, 236, 232]], R()); break;
    case 17: P.mat = 5; P.win = 5; P.balc = 0.7; P.cap = 1; P.gf = 5; P.bay = 3.4; P.trim = pickc([TRIM.white, TRIM.grey], R()); break;
    case 20:
      if (form === F_TPAR) {   // a 1920s block in Spanish dress: stucco, arched windows upstairs, clay tile on the parapet
        P.gf = 2; P.win = 2; P.cap = 3; P.bay = 3.8; P.trim = pickc([TRIM.brown, TRIM.black, TRIM.green], R()); P.awn = R() < 0.4; break;
      }
      P.mat = wall[0] > wall[2] + 50 && wall[1] < 140 ? 3 : 7; P.gf = 2; P.win = 6; P.pair = true; P.cap = 2; P.bay = 4.2; P.wl = 0.18; P.wr = 0.82;
      P.trim = pickc([TRIM.cream, TRIM.white, TRIM.green], R()); P.ad = R() < 0.35; break;
    case 21: P.gf = 2; P.win = 4; P.cap = 1; P.fins = true; P.speed = true; P.trim = pickc([TRIM.white, TRIM.teal, TRIM.navy, [200, 120, 80]], R()); P.bay = 4.0; break;
    case 22: P.mat = R() < 0.4 ? 12 : 0; P.gf = 2; P.win = 4; P.cap = 4; P.trim = pickc([TRIM.white, [220, 200, 150], TRIM.teal, [200, 90, 60]], R()); P.bay = 4.4; break;
    case 23: P.gf = 2; P.win = 4; P.cap = form === F_MANSARD ? 5 : 1; P.rt = red ? 1 : 3; P.bay = 6.0; P.trim = pickc([TRIM.tan, TRIM.brown, TRIM.white], R()); break;
    case 24: P.gf = 2; P.cap = 2; P.wain = 0.8; P.bay = 5.0; P.trim = pickc([TRIM.white, TRIM.brown, TRIM.grey], R()); break;
    case 25: P.mat = 5; P.gf = 9; P.win = 0; P.cap = 1; P.bay = 9.0; P.stripe = pickc([[196, 46, 40], [40, 80, 150], [40, 120, 70], [230, 160, 40], [90, 90, 96]], R()); P.trim = TRIM.grey; break;
    case 26: P.gf = 8; P.win = 0; P.cap = form === F_MANSARD ? 5 : 6; P.rt = red ? 1 : 0; P.bay = 3.8; P.trim = pickc([TRIM.white, TRIM.teal, TRIM.red, TRIM.navy], R()); break;
    case 30: P.mat = wall[0] > wall[2] + 50 && wall[1] < 140 ? 3 : 7; P.gf = 2; P.base2 = true; P.pair = true; P.cap = 2; P.bay = 3.6; P.wl = 0.2; P.wr = 0.8; P.trim = lighter(wall, 0.3); break;
    case 31: P.mat = 7; P.win = 8; P.gf = 2; P.cap = 1; P.bay = 2.6; P.trim = lighter(wall, 0.25); P.crown = true; break;
    case 32: P.win = 7; P.gf = 5; P.cap = 1; P.bay = 1.6; P.spandrel = true; P.trim = pickc([TRIM.grey, [200, 200, 196], [60, 62, 66]], R()); break;
    case 33: P.mat = 14; P.wl = 0.24; P.wr = 0.76; P.sill = 0.3; P.head = 0.74; P.gf = 5; P.cap = 1; P.bay = 2.4; P.trim = darker(wall, 0.8); break;
    case 34: P.mat = 12; P.win = 4; P.gf = 5; P.cap = 2; P.bay = 3.0; P.trim = darker(wall, 0.78); P.crown = true; break;
    case 35: P.win = 7; P.gf = 5; P.cap = 1; P.bay = 1.5; P.trim = pickc([[150, 156, 160], [90, 96, 100]], R()); P.reflect = true; break;
    case 40: P.mat = 3; P.win = 10; P.gf = 6; P.cap = 1; P.bay = 4.6; P.wl = 0.18; P.wr = 0.82; P.sill = 0.4; P.head = 0.84; P.trim = pickc([[110, 104, 96], TRIM.green, [80, 70, 60]], R()); P.ad = R() < 0.3; break;
    case 41: P.mat = 5; P.win = 0; P.gf = 6; P.cap = 1; P.bay = 7.5; P.stripe = pickc([[60, 100, 150], [170, 60, 50], [60, 120, 90], [214, 160, 60], [110, 110, 116]], R()); P.trim = darker(wall, 0.85); break;
    case 42: P.mat = 6; P.win = 0; P.gf = 6; P.bay = 6.0; P.trim = darker(wall, 0.8); break;
    case 50:
      if (T.byear[i] && T.byear[i] + 1800 < 1950) { P.mat = R() < 0.4 ? 3 : 0; P.win = 6; P.cap = 2; P.bay = 3.0; P.trim = TRIM.cream; }
      else { P.win = 4; P.walkway = true; P.cap = 6; P.bay = 4.0; P.trim = pickc([TRIM.white, [60, 110, 160], [170, 70, 50]], R()); }
      break;
    case 51: P.win = 2; P.gf = 7; P.rt = 1; P.bay = 4.0; P.sill = 0.25; P.head = 0.85; P.trim = TRIM.brown; P.stained = true; P.wl = 0.38; P.wr = 0.62; break;
    case 52: P.mat = R() < 0.6 ? 3 : 7; P.win = 9; P.bay = 3.6; P.sill = 0.18; P.head = 0.9; P.wl = 0.36; P.wr = 0.64; P.trim = darker(wall, 0.8); P.stained = true; break;
    case 53: P.win = 6; P.bay = 3.0; P.wl = 0.42; P.wr = 0.58; P.sill = 0.1; P.head = 0.92; P.stained = true; break;
    case 54: P.mat = R() < 0.5 ? 12 : 0; P.cap = 2; P.bay = 3.2; P.trim = lighter(wall, 0.3); break;
  }
  const fam = lk <= 10 ? 1 : lk <= 17 ? 2 : lk <= 26 ? 3 : lk <= 35 ? 4 : lk <= 42 ? 5 : 6;
  P.st = st;
  P.fam = fam;
  P.pitch = form === F_HIP || form === F_GABLE || form === F_STEEP || form === F_SHED;
  if (P.pitch) {
    let eave = fam === 1 ? P.found + st * (form === F_STEEP ? 2.7 : 2.85) : 0.3 + st * 3.0;
    eave = Math.min(eave, h - 0.9);
    if (eave < 2.3) eave = Math.min(2.3, h * 0.6);
    const rise = h - eave;
    if (rise < 0.8) { P.pitch = false; form = F_EAVES; }
    else { P.eave = eave; P.run = Math.max(0.9, ((T.bwid ? T.bwid[i] : 10) / 2) / rise); }
  }
  P.form = form;
  if (form === F_EAVES && !P.cap) P.cap = 6;
  if (form === F_MANSARD && !P.cap) P.cap = 5;
  if (form === F_TPAR && !P.cap) P.cap = 3;
  if (form === F_FLAT && !P.cap && fam !== 1) P.cap = 1;
  const capH = [0.12, 0.3, 0.9, 0.38, 1.25, 1.6, 0.6][P.cap] || 0.12;
  const wtop = P.pitch ? P.eave : Math.max(2.2, h - capH);
  P.wtop = wtop;
  if (lk >= 51 && lk <= 53) P.st = 1;                  // a church's windows run its full height
  const nst = P.st;
  if (fam === 1) { P.g0 = P.found; P.fh = Math.max(2.2, (wtop - P.found) / nst); }
  else if (fam === 3 || fam === 4 || P.gf === 2 || P.gf === 5) {
    P.g0 = nst <= 1 ? wtop : Math.min(4.6, Math.max(3.9, wtop - (nst - 1) * 2.9));
    P.fh = nst > 1 ? Math.max(2.5, (wtop - P.g0) / (nst - 1)) : wtop;
  } else if (fam === 5) {
    P.g0 = Math.min(wtop, 4.8); P.fh = Math.max(1.0, wtop - P.g0);
  } else if (P.gf === 3 || P.gf === 4) {
    if (nst <= 1) { P.gf = 0; P.g0 = 0.3; P.fh = Math.max(2.4, wtop - 0.3); }
    else { P.g0 = Math.min(3.1, Math.max(2.6, wtop / nst)); P.fh = Math.max(2.4, (wtop - P.g0) / (nst - 1)); }
  } else if (P.gf === 7 || P.gf === 8) {
    P.g0 = nst <= 1 ? wtop : Math.min(3.2, Math.max(2.6, wtop / nst));
    P.fh = nst <= 1 ? wtop : Math.max(2.4, (wtop - P.g0) / (nst - 1));
  } else { P.g0 = 0.3; P.fh = Math.max(2.4, (wtop - 0.3) / nst); }
  // where signs hang
  if (fam === 3 || P.gf === 2) {
    P.sz0 = Math.max(2.3, Math.min(P.g0, wtop) - 1.12); P.sh = 0.94;
    if (P.cap === 5) { P.sz0 = h - 1.5; P.sh = 1.15; }
    if (lk === 25) { P.sz0 = Math.max(3, h - 4); P.sh = 2.4; }
  } else if (fam === 4) { P.sz0 = Math.max(2.4, P.g0 - 1.05); P.sh = 0.8; }
  else { P.sz0 = Math.max(1.6, Math.min(2.5, wtop - 0.85)); P.sh = 0.6; }
  P.wallD = darker(wall, 0.84); P.wallL = lighter(wall, 0.2);
  P.trimD = darker(P.trim, 0.72);
  P.roofD = darker(P.roof, 0.76); P.roofL = lighter(P.roof, 0.14);
  return P;
}

/* where a pitched roof's edge is, along one face: hips rise from each corner, gable ends peak mid-face */
function pitchTop(P, ridge, s, L) {
  const d = (s < 0.5 ? s : 1 - s) * L, rise = P.h - P.eave;
  if (ridge) return P.form === F_HIP ? P.eave + Math.min(rise, d / P.run) : P.h;
  return P.form === F_HIP ? P.eave + Math.min(rise, d / P.run) : P.eave + rise * Math.min(1, 2 * d / L);
}

// one column's spans, top down: bottom z, colour, its dark and light variants, texture code
const SZ = new Float32Array(256), SC = new Int32Array(256), SD = new Int32Array(256), SL = new Int32Array(256), SX = new Uint8Array(256);
let nsp = 0;
function sp(z, c, d, l, x) {
  if (nsp === 0 || z < SZ[nsp - 1]) { if (nsp < 255) { SZ[nsp] = z; SC[nsp] = c; SD[nsp] = d; SL[nsp] = l; SX[nsp] = x; nsp++; } }
}
// shaded colours and texture state for the column being drawn
let cW = 0, cWD = 0, cWL = 0, cT = 0, cTD = 0, cSh = 0, cG = 0, cGS = 0, cCu = 0, cBl = 0, cLit = 0, cDr = 0;
let wC = 0, wD = 0, wL = 0, wX = 0, txU = 0, txS = 0, txJ = false, txRib = false, txK = 0, txSeen = false;
let tG0 = 0, tFh = 3, tSill = 0.3, tHead = 0.8, tWin = false, tMull = false, tLitP = 0.2, tSpan = false, tTop = 0, tRef = false;
let fNight = false;

function glassAt(key, fi) {
  const q = hsh(key, fi);
  if (fNight) return q < 0.42 ? cLit : cG;
  return q < 0.46 ? cG : q < 0.68 ? cGS : q < 0.85 ? cBl : cCu;
}
// per-pixel textures
function texel(x, zz, j) {
  const b = SC[j], d = SD[j], l = SL[j];
  switch (x) {
    case 1: return (zz % 0.24) < 0.045 ? d : b;                                     // lap siding
    case 2: { const r = Math.floor(zz / 0.32); return (zz - r * 0.32) < 0.05 || ((txU + r * 0.19) % 0.38) < 0.05 ? d : b; }   // shingles
    case 3: {                                                                        // brick: a tone per brick, mortar up close
      const r = Math.floor(zz / 0.16), c = Math.floor((txU + (r & 1) * 0.2) / 0.4), q = hsh(c * 7 + txS, r);
      if (txSeen && zz - r * 0.16 < 0.03) return l;
      return q < 0.3 ? d : q < 0.85 ? b : l;
    }
    case 4: { const r = zz % 0.42; return r < 0.07 ? d : txRib ? d : r > 0.34 ? l : b; }   // clay tile: courses and barrel ribs
    case 5: return (zz % 0.3) < 0.06 ? d : b;                                         // shingle courses
    case 6: {                                                                         // floors of a tower
      const q = (zz - tG0) / tFh, fi = Math.floor(q), fz = q - fi;
      if (tSpan) return fz < 0.3 ? d : (tMull ? d : (tRef && zz > tTop * 0.55 ? l : glassAt(txK, fi)));
      if (fz < 0.06) return d;
      return tWin && fz > tSill && fz < tHead ? (tMull ? d : glassAt(txK, fi)) : b;
    }
    case 7: return (zz % 0.52) < 0.06 ? d : b;                                        // garage door panels
    case 8: return (zz % 0.62) < 0.035 || txJ ? l : b;                                // terra cotta blocks, light joints
    case 9: return (zz % 0.6) < 0.09 ? d : b;                                         // rusticated base
    case 11: return txJ || (zz % 1.1) < 0.12 ? d : b;                                 // half-timbering
    case 12: { const r = Math.floor(zz / 0.26), q = hsh(Math.floor(txU / 0.55 + r * 0.37) + txS, r); return txSeen && zz - r * 0.26 < 0.035 ? d : q < 0.35 ? l : q < 0.7 ? b : d; }   // stone
    case 13: return (zz % 0.16) < 0.03 ? d : b;                                       // roll-up door slats
    case 14: return (zz % 0.6) < 0.03 ? d : b;                                        // board-formed concrete
    case 15: return (zz % 0.5) < 0.06 ? d : b;                                        // multi-pane industrial sash
  }
  return b;
}

// the windows of floors [z0, zTop) in this column; fu is the position across the bay
function floorsSpan(P, zTop, z0, fh, nf, fu, bw, key, ground) {
  for (let fi = nf - 1; fi >= 0; fi--) {
    const zb = z0 + fi * fh;
    if (zb >= zTop) continue;
    let wl = P.wl, wr = P.wr, sill = zb + P.sill * fh, head = zb + P.head * fh;
    let inWin = false, frame = false, mull = false;
    switch (P.win) {
      case 0: break;
      case 3: inWin = fu > wl && fu < wr; mull = Math.abs(fu - 0.5 - (wr - wl) / 6) < 0.012 || Math.abs(fu - 0.5 + (wr - wl) / 6) < 0.012; break;
      case 4: inWin = fu > 0.04 && fu < 0.96; mull = fu < 0.07 || fu > 0.93 || Math.abs(fu - 0.5) < 0.015; sill = zb + 0.22 * fh; head = zb + 0.88 * fh; break;
      case 5: inWin = fu > 0.16 && fu < 0.84; mull = Math.abs(fu - 0.5) < 0.02; sill = zb + 0.36 * fh; head = zb + 0.76 * fh; break;
      case 6: inWin = fu > Math.min(wl, 0.36) && fu < Math.max(wr, 0.64); sill = zb + 0.18 * fh; head = zb + 0.86 * fh;
        if (P.pair) { inWin = (fu > 0.18 && fu < 0.44) || (fu > 0.56 && fu < 0.82); } break;
      case 2: case 9: {
        inWin = fu > wl && fu < wr;
        if (inWin) { const x = (fu - (wl + wr) / 2) / ((wr - wl) / 2), hw = (wr - wl) / 2 * bw;
          head -= P.win === 2 ? hw * (1 - Math.sqrt(Math.max(0, 1 - x * x))) : hw * 1.2 * Math.abs(x); }
        break;
      }
      case 10: inWin = fu > wl && fu < wr; mull = ((fu * bw) % 0.42) < 0.05; break;
      default:
        inWin = fu > wl && fu < wr;
        if (P.pair) inWin = (fu > wl && fu < 0.47) || (fu > 0.53 && fu < wr);
        if (P.mull) mull = Math.abs(fu - 0.5) < 0.015;
    }
    if (inWin && bw * Math.min(fu - wl, wr - fu) < 0.07) frame = true;
    // balcony bays: a sliding door behind a rail
    const balc = P.balc > 0 && !ground && hsh(key, 77) < P.balc;
    if (balc) { inWin = fu > 0.1 && fu < 0.9; sill = zb + 0.04; head = zb + 0.82 * fh; mull = Math.abs(fu - 0.5) < 0.02; }
    const fire = P.fire && !ground && (key % 3 === 1) && fu > 0.08 && fu < 0.92;
    if (P.awn && fu > wl - 0.05 && fu < wr + 0.05) { sp(head + 0.5, wC, wD, wL, wX); sp(head + 0.04, ((txU % 0.5) < 0.25 ? cDr : cT), cDr, cDr, 0); }
    if (!inWin) {
      const sh = P.shut && (fu > wl - 0.11 && fu < wl - 0.01 || fu > wr + 0.01 && fu < wr + 0.11);
      if (sh) { sp(head, wC, wD, wL, wX); sp(sill, cTD, cTD, cTD, 0); }
      if (fire && fi > 0) { sp(zb + 1.0, wC, wD, wL, wX); sp(zb + 0.9, cSh, cSh, cSh, 0); sp(zb + 0.12, (txU % 0.5) < 0.06 ? cSh : wC, wD, wL, (txU % 0.5) < 0.06 ? 0 : wX); sp(zb, cSh, cSh, cSh, 0); }
      wallTo(P, zb, ground && fi === 0);
      continue;
    }
    sp(head + 0.1, wC, wD, wL, wX);
    if (frame || mull) { sp(head, cT, cT, cT, 0); sp(sill, cT, cT, cT, 0); }
    else {
      sp(head, cT, cT, cT, 0);
      let gc = P.stained ? shade(STAIN[(key + fi) & 3], Math.min(1, lightAt(0) * 1.1), 0) : glassAt(key, fi);
      if (P.bars && ground && txSeen && (txU % 0.13) < 0.025) gc = cSh;
      if (balc && txSeen && (txU % 0.12) < 0.02) gc = cT;
      if (balc) { sp(zb + 1.05, gc, gc, gc, 0); sp(zb + 0.98, cT, cT, cT, 0); sp(sill, txSeen && (txU % 0.15) < 0.03 ? cT : gc, gc, gc, 0); }
      else sp(sill + 0.06, gc, gc, gc, 0);
      sp(sill, cT, cT, cT, 0);
    }
    if (fire && fi > 0) { sp(zb + 0.9, wC, wD, wL, wX); sp(zb + 0.12, cSh, cSh, cSh, 0); }
    wallTo(P, zb, ground && fi === 0);
  }
}
// plain wall down to z; a ranch house's wainscot of brick or stone along the bottom
let cWa = 0, cWaD = 0, cWaL = 0;
function wallTo(P, z, ground) {
  if (ground && P.wain > 0) { sp(P.wain, wC, wD, wL, wX); sp(z, cWa, cWaD, cWaL, txSeen ? (P.wainC === BRICK ? 3 : 12) : 0); }
  else sp(z, wC, wD, wL, wX);
}

function drawFacade(T, i, b, t, u, kk, base, zt, y0, y1) {
  const P = T.bfa[b];
  const face = T.nx[i] * SUNX + T.ny[i] * SUNY;
  const L = wallLight(t, face), f = fogAt(t);
  const top = zt - base, h = P.h, fam = P.fam;
  const fr = T.sfront[i], Ls = T.len[i], sl = u - T.u0[i];
  const det = kk < 0.055 ? 2 : kk < 0.2 ? 1 : 0, fine = det === 2, mid = kk < 0.13;
  fNight = FX.night;
  cW = shade(P.wall, L, f); cWD = shade(P.wallD, L, f); cWL = shade(P.wallL, L, f);
  cT = shade(P.trim, L, f); cTD = shade(P.trimD, L, f); cSh = shade(SHADOW, L, f);
  cG = shade(GLASS, L, f); cGS = shade(SKYG, L, f); cCu = shade(CURT, L * 0.9, f); cBl = shade(BLIND, L * 0.9, f);
  cLit = litC(f); cDr = shade(P.acc, L, f);
  if (P.wain) { cWa = shade(P.wainC, L, f); cWaD = shade(darker(P.wainC, 0.8), L, f); cWaL = shade(lighter(P.wainC, 0.25), L, f); }
  txU = u; txS = P.seed; txSeen = det === 2; txJ = false;
  // the wall's own material for plain spans
  wC = cW; wD = cWD; wL = cWL; wX = 0;
  switch (P.mat) {
    case 1: wX = fine ? 1 : 0; break;
    case 2: wX = fine ? 2 : 0; break;
    case 3: wX = fine ? 3 : 0; wL = shade(lighter(P.wall, 0.35), L, f); break;
    case 4: if ((u % 0.45) < 0.07 && det) wC = cWL; break;
    case 5: if ((sl % 3.0) < 0.06 && det) wC = cWD; if (P.two && Math.floor(sl / (P.bay * 2)) % 2) { wC = shade(P.two, L, f); wD = shade(darker(P.two, 0.84), L, f); } break;
    case 6: if ((u % 0.2) < 0.08 && det) wC = cWD; else if ((u % 0.2) > 0.16 && det) wC = cWL; break;
    case 7: wX = fine ? 8 : 0; txJ = (u % 1.24) < 0.035; wL = shade(lighter(P.wall, 0.12), L, f); break;
    case 12: wX = fine ? 12 : 0; break;
    case 14: wX = fine ? 14 : 0; break;
  }
  const nb = Math.max(1, Math.round(Ls / P.bay)), bw = Ls / nb, bi = Math.min(nb - 1, Math.floor(sl / bw)), fu = sl / bw - bi;
  const key = (bi * 31 + i * 131 + P.seed) | 0;
  const wtop = P.wtop;
  nsp = 0;

  // ---- roof (pitched) or cap
  if (P.pitch) {
    if (top <= P.eave + 0.01) { /* a hip's corner: no roof above this column */ }
    else if (!T.sridge[i] && P.form !== F_HIP) {
      // a gable end: wall up to the roof's edge, a rake board along it, a vent at the peak
      sp(top - 0.2, cT, cT, cT, 0);
      if (P.timber) { txJ = (sl % 0.9) < 0.13; sp(P.eave, shade([236, 228, 206], L, f), shade(TRIM.brown, L, f), cW, mid ? 11 : 0); }
      else {
        const vent = Math.abs(sl - Ls / 2) < 0.35;
        if (vent) { const zr = P.h - P.eave; sp(P.eave + zr * 0.68, wC, wD, wL, wX); sp(P.eave + zr * 0.45, cSh, cSh, cSh, 0); }
        sp(P.eave, wC, wD, wL, wX);
      }
    } else {
      const rL = L * (0.9 + 0.12 * face);
      const cR = shade(P.roof, rL, f), cRD = shade(P.roofD, rL, f), cRL = shade(P.roofL, rL, f);
      txRib = P.rt === 1 && (u % 0.27) < 0.1;
      sp(P.eave + 0.14, cR, cRD, cRL, mid ? (P.rt === 1 ? 4 : 5) : 0);
      sp(P.eave, cRD, cRD, cRD, 0);
    }
    // the eaves' shadow; craftsman rafter tails
    if (P.rafters && det && !(!T.sridge[i] && P.form !== F_HIP)) sp(P.eave - 0.26, (u % 0.6) < 0.14 ? cT : cSh, cSh, cSh, 0);
    else sp(P.eave - 0.22, cSh, cSh, cSh, 0);
  } else {
    switch (P.cap) {
      case 1: sp(h - 0.3, cT, cTD, cT, 0); break;                                    // parapet cap
      case 2:                                                                           // cornice and frieze
        sp(h - 0.22, cT, cTD, cT, 0); sp(h - 0.5, det && (u % 0.32) < 0.12 ? cTD : cT, cTD, cT, 0);
        sp(h - 0.58, cSh, cSh, cSh, 0); sp(h - 0.9, wC, wD, wL, wX);
        if (P.crown && h > 30) { sp(h - 2.2, cW, cWD, cWL, 0); sp(h - 2.4, cT, cT, cT, 0); sp(h - 3.4, cW, cWD, cWL, 0); sp(h - 3.6, cT, cT, cT, 0); }
        break;
      case 3: {                                                                         // clay tile coping on a parapet
        const cR = shade(TILE_C, L, f), cRD = shade(darker(TILE_C, 0.76), L, f);
        txRib = (u % 0.27) < 0.1;
        sp(h - 0.34, cR, cRD, shade(lighter(TILE_C, 0.14), L, f), mid ? 4 : 0); sp(h - 0.42, cSh, cSh, cSh, 0);
        break;
      }
      case 4: sp(h - 1.2, cT, cTD, cT, 0); sp(h - 1.3, cTD, cTD, cTD, 0); break;      // deep fascia
      case 5: {                                                                         // faux mansard
        const rL = L * 0.95, cR = shade(P.roof, rL, f), cRD = shade(P.roofD, rL, f), cRL = shade(P.roofL, rL, f);
        txRib = P.rt === 1 && (u % 0.27) < 0.1;
        sp(h - 0.14, cT, cT, cT, 0); sp(h - 1.48, cR, cRD, cRL, mid ? (P.rt === 1 ? 4 : 5) : 0); sp(h - 1.6, cSh, cSh, cSh, 0);
        break;
      }
      case 6: sp(h - 0.34, cT, cTD, cT, 0); sp(h - 0.6, cSh, cSh, cSh, 0); break;      // flat roof with deep eaves
      default: sp(h - 0.12, cT, cTD, cT, 0);
    }
    if (P.crown && P.cap === 1 && h > 30) { sp(h - 1.2, cW, cWD, cWL, 0); sp(h - 1.35, cT, cT, cT, 0); sp(h - 2.0, cW, cWD, cWL, 0); sp(h - 2.15, cT, cT, cT, 0); }
    if (P.speed && det) { sp(h - 0.6, wC, wD, wL, wX); sp(h - 0.68, cT, cT, cT, 0); sp(h - 0.86, wC, wD, wL, wX); sp(h - 0.94, cT, cT, cT, 0); sp(h - 1.12, wC, wD, wL, wX); sp(h - 1.2, cT, cT, cT, 0); }
    if (P.stripe) { const zs = Math.max(4.4, h * 0.7), cs = shade(P.stripe, L, f); sp(zs + 0.7, wC, wD, wL, wX); sp(zs, cs, cs, cs, 0); }
  }

  // ---- the floors above the ground floor, then the ground floor itself
  if (fam === 1) houseColumn(T, i, P, fr, sl, Ls, fu, bw, key, det, L, f);
  else {
    const upperN = P.g0 > 0.5 ? Math.max(0, Math.round((wtop - P.g0) / P.fh)) : Math.max(1, Math.round((wtop - P.g0) / P.fh));
    // vertical fins between bays
    if (P.fins && det && (fu < 0.05 || fu > 0.95)) sp(P.g0, cT, cTD, cT, 0);
    if (P.name >= 0 && fr === 2 && upperN > 0) nameColumn(P, sl, Ls, L, f);
    if (P.accW && fr >= 1 && sl > Ls - 1.4 && upperN > 0) { const c = shade(P.accW, L, f); sp(P.g0, c, c, c, 0); }
    if (fam === 4 || (upperN > 6 && P.win !== 0)) {
      // towers: one span of floors, worked out per pixel
      tG0 = P.g0; tFh = P.fh; tSill = P.sill; tHead = P.head; tTop = h; tRef = P.reflect;
      tWin = P.win === 7 ? true : P.win === 8 ? (fu > 0.25 && fu < 0.75) : P.win === 4 ? fu > 0.04 && fu < 0.96 : P.pair ? ((fu > P.wl && fu < 0.47) || (fu > 0.53 && fu < P.wr)) : (fu > P.wl && fu < P.wr);
      tMull = P.win === 7 ? (fu < 0.04 || fu > 0.96) && det > 0 : false;
      tSpan = P.win === 7;
      if (P.win === 8) { tSpan = false; tSill = 0.12; tHead = 0.96; }
      txK = key;
      if (P.base2 && upperN > 3) {
        sp(P.g0 + P.fh * 2, P.win === 7 ? cG : wC, P.win === 7 ? cT : (P.win === 8 ? cWD : cTD), P.reflect ? cGS : wL, 6);
        const x0 = wX; wX = det ? 9 : 0;
        floorsSpan(P, P.g0 + P.fh * 2, P.g0, P.fh, 2, fu, bw, key, false);
        wX = x0;
      } else sp(P.g0, P.win === 7 ? cG : wC, P.win === 7 ? cT : (P.win === 8 ? cWD : cTD), P.reflect ? cGS : wL, 6);
    } else if (P.gf === 8 && upperN > 0) {
      for (let fi = upperN - 1; fi >= 0; fi--) motelFloor(P, P.g0 + (fi + 1) * P.fh, P.g0 + fi * P.fh, fr, sl, Ls, key, L, f, true);
    } else if (upperN > 0) floorsSpan(P, wtop, P.g0, P.fh, upperN, fu, bw, key, P.g0 <= 0.5);
    groundColumn(T, i, P, fr, sl, Ls, fu, bw, key, det, L, f);
  }
  sp(-1e9, shade(darker(P.wall, 0.7), L, f), cSh, cSh, 0);

  // ---- a shop's sign on this column
  let sgk = -1;
  if (T.ssign[i] >= 0) for (let k = T.ssign[i]; k >= 0; k = T.snext[k]) if (Math.abs(u - T.sgu[k]) <= T.sgw[k] / 2) { sgk = k; break; }
  let sz0 = 0, sz1 = 0, tz0 = 0, tz1 = 0, U = 1, mask = 0, cB = 0, cF = 0, cE = 0;
  if (sgk >= 0) {
    const text = T.sgtext[sgk], n = text.length, w = T.sgw[sgk];
    sz0 = P.sz0; sz1 = P.sz0 + P.sh;
    if (sz1 > top - 0.05) { sz1 = top - 0.05; sz0 = sz1 - P.sh; }
    const pal = T.sgcol[sgk];
    const kb = fNight ? 0.55 : 1, kf = fNight ? 1.25 : 1.05;
    cB = shade(pal[0], L * kb, f); cF = shade(pal[1], Math.min(1.3, L * kf), f); cE = shade(darker(pal[0], 0.6), L, f);
    U = Math.min((sz1 - sz0) * 0.66 / 7, (w - 0.5) / Math.max(1, 6 * n - 1));
    const tw = (6 * n - 1) * U, rel = (u - (T.sgu[sgk] - tw / 2)) / U;
    tz1 = (sz0 + sz1) / 2 + 3.5 * U; tz0 = tz1 - 7 * U;
    if (U / kk < 0.55) mask = -1;                                         // too far to read: a lighter band
    else if (rel >= 0 && rel < 6 * n - 1) {
      const ci = Math.floor(rel / 6), gx = Math.floor(rel) - ci * 6, gl = FCOL[text[ci]];
      mask = gx < 5 && gl ? gl[gx] : 0;
    }
    if (Math.abs(u - T.sgu[sgk]) > w / 2 - 0.07) { cB = cE; mask = 0; }
  }
  let j = 0;
  for (let y = y0, p = y0 * W + cx_; y < y1; y++, p += W) {
    if (depth[p] !== Infinity) continue;
    const zz = eye + (hor - y) * kk - base;
    while (j < nsp - 1 && zz < SZ[j]) j++;
    let c = SX[j] ? texel(SX[j], zz, j) : SC[j];
    if (sgk >= 0 && zz >= sz0 && zz < sz1) {
      if (zz - sz0 < 0.07 || sz1 - zz < 0.07) c = cE;
      else if (mask === -1) c = zz >= tz0 && zz < tz1 ? cF : cB;
      else if (zz >= tz0 && zz < tz1 && (mask >> Math.floor((tz1 - zz) / U) & 1)) c = cF;
      else c = cB;
    }
    px[p] = c; depth[p] = t;
  }
}

/* a house's column below the eaves: windows on every face; door, garage, porch and picture window on the front */
function houseColumn(T, i, P, fr, sl, Ls, fu, bw, key, det, L, f) {
  const wtop = P.wtop - (P.pitch || P.cap === 6 ? 0.22 : 0), g0 = P.g0;
  if (fr === 2 && Ls >= 3.2) {
    // garage: at one end of the front, attached houses only (older garages stand apart)
    let gw = P.garage === 2 ? 5.2 : P.garage === 1 ? 2.7 : 0;
    if (P.lk === 10) gw = Math.min(Ls - 0.8, Ls > 5.8 ? 5.0 : 2.6);
    if (gw > 0 && Ls < gw + (P.lk === 10 ? 0.6 : 3.2)) gw = P.lk === 10 ? Math.max(0, Ls - 0.6) : 0;
    const g1 = P.lk === 10 ? (Ls - gw) / 2 : P.gpos ? Ls - 0.4 - gw : 0.4;
    if (gw > 1.5 && sl > g1 && sl < g1 + gw) {
      const cg = shade(P.gcol, L, f), cgd = shade(darker(P.gcol, 0.8), L, f);
      sp(Math.min(wtop, 2.45), wC, wD, wL, wX);
      if (sl - g1 < 0.1 || g1 + gw - sl < 0.1) sp(0.1, cT, cT, cT, 0);
      else { sp(2.35, cT, cT, cT, 0); sp(0.08, cg, cgd, cg, det ? 7 : 0); }
      sp(0, cSh, cSh, cSh, 0);
      return;
    }
    // the front door; on a porch, the porch's shadow, posts and rail
    const free0 = gw > 1.5 ? (P.gpos ? 0 : g1 + gw) : 0, free1 = gw > 1.5 ? (P.gpos ? g1 : Ls) : Ls;
    const dx = free0 + (free1 - free0) * P.dpos;
    if (P.porch && P.lk !== 10) {
      const pw = Math.min(5.2, (free1 - free0) * 0.55), p0 = Math.max(free0 + 0.3, dx - pw / 2), p1 = Math.min(free1 - 0.3, p0 + pw);
      if (sl > p0 && sl < p1) {
        if (P.st >= 2) { floorsSpan(P, wtop, g0 + P.fh, P.fh, P.st - 1, fu, bw, key, false); sp(g0 + P.fh - 0.3, cT, cTD, cT, 0); }
        const post = sl - p0 < 0.32 || p1 - sl < 0.32;
        if (post) { sp(1.1, cT, cTD, cT, 0); sp(0.35, P.lk === 2 ? shade(STONE, L, f) : cT, cSh, cSh, P.lk === 2 && det === 2 ? 12 : 0); sp(0, cSh, cSh, cSh, 0); return; }
        const cP = shade(darker(P.wall, 0.45), L, f);
        if (Math.abs(sl - dx) < 0.48) { sp(2.5, cP, cP, cP, 0); sp(0.5, shade(darker(P.door, 0.7), L, f), cSh, cSh, 0); }
        else { sp(1.0, cP, cP, cP, 0); }
        sp(0.9, cT, cT, cT, 0); sp(0.5, txSeen && (txU % 0.16) < 0.04 ? cT : cP, cP, cP, 0); sp(0, cSh, cSh, cSh, 0);
        return;
      }
    }
    if (Math.abs(sl - dx) < 0.5 && P.lk !== 10) {
      const cd = shade(P.door, L, f), arch = P.lk === 3 || P.lk === 4;
      const dtop = arch ? 2.3 + 0.3 * Math.sqrt(Math.max(0, 1 - ((sl - dx) / 0.5) ** 2)) : 2.42;
      sp(dtop + 0.1, wC, wD, wL, wX);
      if (Math.abs(sl - dx) > 0.42) sp(g0, cT, cT, cT, 0);
      else { sp(dtop, cT, cT, cT, 0); sp(g0, cd, shade(darker(P.door, 0.8), L, f), cd, 0); }
      sp(0, shade([170, 168, 160], L, f), cSh, cSh, 0);
      return;
    }
    // a picture window beside the door
    if (P.picture && P.st <= 2) {
      const pc = dx + (dx - free0 > free1 - dx ? -1 : 1) * Math.min(2.6, (free1 - free0) * 0.28);
      const pw = Math.min(2.8, (free1 - free0) * 0.32);
      if (Math.abs(sl - pc) < pw / 2) {
        const arch = P.lk === 3 && P.win === 2, x = (sl - pc) / (pw / 2);
        const head = 2.35 - (arch ? pw / 2 * 0.55 * (1 - Math.sqrt(Math.max(0, 1 - x * x))) : 0), sill = 0.85;
        const zTop = P.st === 2 ? g0 + P.fh : wtop;
        if (P.st === 2) floorsSpan(P, wtop, g0 + P.fh, P.fh, 1, fu, bw, key, false);
        sp(Math.min(zTop, head + 0.12), wC, wD, wL, wX);
        if (pw / 2 - Math.abs(sl - pc) < 0.08 || (P.lk !== 7 && Math.abs(Math.abs(x) - 0.36) < 0.03)) sp(sill, cT, cT, cT, 0);
        else { sp(head, cT, cT, cT, 0); sp(sill + 0.06, glassAt(key, 9), cG, cG, 0); sp(sill, cT, cT, cT, 0); }
        wallTo(P, g0, true);
        sp(0, shade(darker(P.wall, 0.72), L, f), cSh, cSh, 0);
        return;
      }
    }
  }
  // modern houses: a panel of wood slats on the front
  if (P.slats && fr === 2 && sl > Ls * 0.62 && sl < Ls * 0.92) {
    const cs = shade(WOOD, L, f), csd = shade(darker(WOOD, 0.7), L, f);
    sp(g0, (txU % 0.14) < 0.05 && det ? csd : cs, csd, cs, 0);
    sp(0, shade(darker(P.wall, 0.72), L, f), cSh, cSh, 0);
    return;
  }
  // mid-century: walls of glass on the street side
  if (P.glassWall && fr >= 1 && (Math.floor(sl / bw) % 3 !== 2)) {
    sp(wtop - 0.05, cT, cT, cT, 0);
    sp(0.25, fu < 0.03 || fu > 0.97 ? cT : glassAt(key, 1), cG, cG, 0);
    sp(0, shade(darker(P.wall, 0.72), L, f), cSh, cSh, 0);
    return;
  }
  if (P.lk === 10) { sp(g0, wC, wD, wL, wX); sp(0, cSh, cSh, cSh, 0); return; }
  floorsSpan(P, wtop, g0, P.fh, P.st, fu, bw, key, true);
  sp(0, shade(darker(P.wall, 0.72), L, f), cSh, cSh, 0);
}

/* the ground floor of everything that is not a house */
function groundColumn(T, i, P, fr, sl, Ls, fu, bw, key, det, L, f) {
  const g0 = P.g0;
  if (g0 <= 0.5) { sp(0, shade(darker(P.wall, 0.72), L, f), cSh, cSh, 0); return; }
  const street = fr >= 1;
  switch (P.gf) {
    case 2: case 9:
      if (P.gf === 9) {
        // big box: one wide entrance on the front under a canopy, blank panels elsewhere
        if (fr === 2 && Math.abs(sl - Ls / 2) < Math.min(6, Ls * 0.2)) { sp(3.9, cT, cTD, cT, 0); sp(3.6, cSh, cSh, cSh, 0); sp(0.1, (txU % 1.8) < 0.08 ? cT : glassAt(key, 2), cG, cG, 0); }
        else sp(0.3, wC, wD, wL, wX);
        break;
      }
      if (!street) {
        // side and back walls of shops are blank; sometimes an old painted ad
        if (P.ad && Ls > 8 && sl > 1.5 && sl < Math.min(Ls - 1.5, 9)) {
          const ca = shade(lighter(P.acc, 0.35), L, f), cb = shade(lighter(P.wall, 0.4), L, f);
          sp(g0 + Math.min(2.5, P.fh), wC, wD, wL, wX); sp(g0 - 0.1, (Math.floor(txU / 0.9) % 2) ? ca : cb, ca, cb, 0);
        }
        if (Math.abs(sl - Ls * 0.7) < 0.5 && Ls > 4) { sp(2.25, wC, wD, wL, wX); sp(0.1, shade([96, 98, 100], L, f), cSh, cSh, 0); }
        sp(0.3, wC, wD, wL, wX);
        break;
      }
      {
        // storefront: sign band, transom, glass between mullions, a door, a kickplate
        const nbays = Math.max(1, Math.round(Ls / Math.min(P.bay, 6))), sbw = Ls / nbays, sb = Math.min(nbays - 1, Math.floor(sl / sbw)), sfu = sl / sbw - sb;
        const pier = sfu < 0.07 || sfu > 0.93;
        const door = !pier && hsh(sb + P.seed, 5) < 0.45 && Math.abs(sfu - 0.25) < 0.09;
        sp(g0 - 0.12, cT, cTD, cT, 0);
        sp(g0 - 1.14, shade(darker(P.trim, 0.86), L, f), cTD, cT, 0);              // sign band (signs draw over it)
        if (pier) { sp(0, P.mat === 3 || P.mat === 12 ? wC : wC, wD, wL, wX); break; }
        if (P.awn) sp(g0 - 1.6, (txU % 0.5) < 0.25 ? cDr : cT, cDr, cDr, 0);
        sp(g0 - 1.22, cT, cT, cT, 0);
        sp(g0 - 1.62, glassAt(key + 3, 3), cG, cG, 0);                               // transom
        sp(g0 - 1.7, cT, cT, cT, 0);
        if (door) { sp(0.05, Math.abs(sfu - 0.25) > 0.075 ? cT : shade([70, 74, 80], L, f), cT, cT, 0); break; }
        sp(0.48, (det && Math.abs(sfu - 0.5) < 0.008) ? cT : glassAt(key + sb, 4), cG, cG, 0);
        sp(0.05, cT, cTD, cT, 0);
      }
      break;
    case 3: {
      // dingbat carport: posts, a beam, the dark garage behind
      const nbays = Math.max(1, Math.round(Ls / 2.9)), cb = Ls / nbays, cu = (sl % cb) / cb;
      if (!street && fr === 0) { sp(0.3, wC, wD, wL, wX); break; }
      sp(g0 - 0.35, wC, wD, wL, wX);
      if (cu < 0.07 || cu > 0.93) { sp(0, shade([150, 150, 150], L, f), cSh, cSh, 0); break; }
      const cbi = Math.floor(sl / cb), cin = shade([46, 46, 50], L * 0.9, f);
      if (hsh(cbi + P.seed, 13) < 0.55 && cu > 0.16 && cu < 0.84) {
        // a parked car: body, a darker cabin, the gloom above it
        const car = CAR_COLS[(hsh(cbi + P.seed, 14) * CAR_COLS.length) | 0], cc = shade(car, L * 0.8, f);
        sp(1.4, cin, cin, cin, 0); sp(0.95, shade([40, 46, 54], L * 0.8, f), cSh, cSh, 0); sp(0.28, cc, cc, cc, 0); sp(0, shade([22, 22, 24], L, f), cSh, cSh, 0);
      } else sp(0, cin, cin, cin, 0);
      break;
    }
    case 4: {
      // apartments over parking: one garage mouth on the front, vents along the podium
      if (fr === 2 && Math.abs(sl - Ls * (0.25 + 0.5 * (P.seed % 2))) < Math.min(3.2, Ls * 0.25)) { sp(2.5, wC, wD, wL, wX); sp(0, shade([28, 28, 32], L, f), cSh, cSh, 0); }
      else if (street && (sl % 2.4) < 0.9) { sp(2.2, wC, wD, wL, wX); sp(1.9, cSh, cSh, cSh, 0); sp(0.3, wC, wD, wL, wX); }
      else sp(0.3, wC, wD, wL, wX);
      break;
    }
    case 5: {
      // tower lobby: columns, a recessed glass wall
      const nbays = Math.max(1, Math.round(Ls / 4.5)), cb = Ls / nbays, cu = (sl % cb) / cb;
      sp(g0 - 0.3, wC, wD, wL, wX);
      if (cu < 0.1 || cu > 0.9) sp(0, wC, wD, wL, wX);
      else { sp(g0 - 0.6, cSh, cSh, cSh, 0); sp(0.1, (txU % 1.5) < 0.06 ? cT : glassAt(key, 5), cG, cG, 0); }
      break;
    }
    case 6: {
      // loading docks and roll-up doors on the front
      const dock = fr === 2 && (sl % 12) > 3 && (sl % 12) < 7.2 && Ls > 8;
      if (dock) { sp(4.4, wC, wD, wL, wX); sp(4.25, cT, cT, cT, 0); const cd = shade([150, 154, 156], L, f); sp(0.9, cd, shade([110, 112, 116], L, f), cd, det ? 13 : 0); sp(0, cSh, cSh, cSh, 0); }
      else if (fr === 2 && sl < 3.6 && Ls > 10) { sp(2.6, wC, wD, wL, wX); sp(1.0, glassAt(key, 6), cG, cG, 0); sp(0.2, wC, wD, wL, wX); }
      else if (P.win === 10) floorsSpan(P, g0, 0.3, g0 - 0.3, 1, fu, bw, key, false);
      else sp(0.2, wC, wD, wL, wX);
      break;
    }
    case 7: {
      // arcade: arched openings on the front, deep shade behind
      if (fr === 2) {
        const nbays = Math.max(1, Math.round(Ls / 3.3)), cb = Ls / nbays, cu = (sl % cb) / cb, x = (cu - 0.5) / 0.38;
        if (Math.abs(x) < 1) {
          const ht = Math.min(g0 - 0.3, 2.3 + 0.6 * Math.sqrt(1 - x * x));
          sp(ht, wC, wD, wL, wX); sp(0, shade([46, 42, 40], L, f), cSh, cSh, 0); break;
        }
      }
      floorsSpan(P, g0, 0.3, g0 - 0.3, 1, fu, bw, key, true);
      sp(0, shade(darker(P.wall, 0.72), L, f), cSh, cSh, 0);
      break;
    }
    case 8: motelFloor(P, g0, 0, fr, sl, Ls, key, L, f, false); break;
    default: floorsSpan(P, g0, 0.3, g0 - 0.3, 1, fu, bw, key, true);
  }
  sp(0, shade(darker(P.wall, 0.72), L, f), cSh, cSh, 0);
}

/* a floor of motel rooms: a door and a window each; upstairs, a walkway rail in front */
function motelFloor(P, zTop, zb, fr, sl, Ls, key, L, f, upper) {
  const rn = Math.max(1, Math.round(Ls / 3.8)), rb = Ls / rn, ru = (sl % rb) / rb;
  if (fr === 0) { sp(zb + 0.3, wC, wD, wL, wX); return; }
  const door = ru > 0.12 && ru < 0.36, win = ru > 0.5 && ru < 0.86, cd = shade(P.door, L, f);
  const stop = upper ? zb + 1.05 : zb + 0.15;
  if (door) { sp(zb + 2.3, wC, wD, wL, wX); sp(stop, cd, cSh, cSh, 0); }
  else if (win) { sp(zb + 2.2, wC, wD, wL, wX); sp(Math.max(stop, zb + 1.0), glassAt(key + Math.floor(sl / rb), 8), cG, cG, 0); sp(stop, wC, wD, wL, wX); }
  else sp(stop, wC, wD, wL, wX);
  if (upper) {
    // the rail's top bar, its posts, and the walkway's edge
    sp(zb + 0.97, cT, cT, cT, 0);
    sp(zb + 0.14, txSeen && (txU % 1.2) < 0.06 ? cT : door ? cd : wC, wD, wL, 0);
    sp(zb, cT, cTD, cT, 0);
  }
}

/* a dingbat's name in big letters across its upper floor */
function nameColumn(P, sl, Ls, L, f) {
  const text = DINGBAT_NAMES[P.name], n = text.length, U = 0.11, tw = (6 * n - 1) * U;
  const x0 = Ls > tw + 1.5 ? 0.7 : (Ls - tw) / 2, rel = (sl - x0) / U;
  if (rel < 0 || rel >= 6 * n - 1) return;
  const ci = Math.floor(rel / 6), gx = Math.floor(rel) - ci * 6, m = gx < 5 && FCOL[text[ci]] ? FCOL[text[ci]][gx] : 0;
  if (!m) return;
  const z1 = P.g0 + P.fh * 0.95, c = shade([40, 40, 44], L, f);
  // spans only where the letter has ink, top row first
  for (let r = 0; r < 7; r++) {
    const zt = z1 - r * U, zb = zt - U;
    if (m >> r & 1) { sp(zt, wC, wD, wL, wX); sp(zb, c, c, c, 0); }
  }
}

/* ------------------------------------------------------------------ one column */
/* Ceilings. A raised part's underside is drawn as a ray leaves its footprint, between where the ray came in
   under it and where it goes out. A ray that starts under one (you are indoors, or under a stand's roof) never
   came in, so each frame finds the raised parts over the eye and every column starts with them already open. */
const CEIL = {n: 0, T: [null, null, null, null], b: new Int32Array(4)};
function ceilFind() {
  CEIL.n = 0;
  const T = tileAt(Math.floor(PX / TILE), Math.floor(PY / TILE));
  if (!T || T.void || !T.ns) return;
  const row = (Math.floor(PY / CELL) - T.ty * CELLS) * CELLS;
  for (let cc = row; cc < row + CELLS; cc++) for (let q = T.gs[cc]; q < T.gs[cc + 1]; q++) {
    const b = T.sb[T.gi[q]];
    if (T.bmin[b] <= 0.3 || T.bbase[b] + T.bmin[b] <= eye) continue;
    let dup = false;
    for (let k = 0; k < CEIL.n; k++) if (CEIL.b[k] === b) dup = true;
    if (dup || CEIL.n >= 4) continue;
    let inside = false;
    for (let k = T.bs0[b]; k < T.bs1[b]; k++) { const ay = T.ay[k], by = T.by[k]; if ((ay > PY) !== (by > PY) && PX < T.ax[k] + (PY - ay) * (T.bx[k] - T.ax[k]) / (by - ay)) inside = !inside; }
    if (inside) { CEIL.T[CEIL.n] = T; CEIL.b[CEIL.n] = b; CEIL.n++; }
  }
}
function castColumn(x, dx, dy, rx, ry) {
  const k = TH * (2 * (x + 0.5) / W - 1);
  rdx = dx + rx * k; rdy = dy + ry * k; cx_ = x;
  yTop = 0; yBot = H; mT = T_NEAR; nOpen = 0;
  if (standT && standZ < eye) {                       // standing on a deck or a row of seats: its top starts at the feet
    openK[0] = standT.bgid ? standT.bgid[standB] : standT.key * 65536 + standB; openT[0] = T_NEAR; openZ[0] = standZ; openB[0] = standB; openTile[0] = standT; openC[0] = 1e9; nOpen = 1;
  }
  for (let c = 0; c < CEIL.n; c++) {                   // under a roof: it is already overhead
    const cT = CEIL.T[c], cb = CEIL.b[c];
    openK[nOpen] = cT.bgid ? cT.bgid[cb] : cT.key * 65536 + cb; openT[nOpen] = T_NEAR; openZ[nOpen] = cT.bbase[cb] + cT.bh[cb]; openB[nOpen] = cb; openTile[nOpen] = cT; openC[nOpen] = -1e9; nOpen++;
  }
  hitSeg[x] = -1; hitTile[x] = null; hitT[x] = 0;
  let gx = Math.floor(PX / CELL), gy = Math.floor(PY / CELL);
  const sx = rdx > 0 ? 1 : -1, sy = rdy > 0 ? 1 : -1;
  const tdx = rdx ? Math.abs(CELL / rdx) : 1e30, tdy = rdy ? Math.abs(CELL / rdy) : 1e30;
  let tmx = rdx ? ((gx + (rdx > 0 ? 1 : 0)) * CELL - PX) / rdx : 1e30;
  let tmy = rdy ? ((gy + (rdy > 0 ? 1 : 0)) * CELL - PY) / rdy : 1e30;
  let tileX = Math.floor(gx / CELLS), tileY = Math.floor(gy / CELLS);
  let T = tileAt(tileX, tileY);
  let tcur = 0;
  const st = ++stamp;
  while (tcur < MAXD && yTop < yBot) {
    const tex = tmx < tmy ? tmx : tmy;
    if (T && !T.void && T.ns) {
      const cell = (gy - tileY * CELLS) * CELLS + (gx - tileX * CELLS);
      const gs = T.gs, gi = T.gi, seen = T.seen, AX = T.ax, AY = T.ay, BX = T.bx, BY = T.by, NX = T.nx, NY = T.ny;
      let nh = 0;
      for (let q = gs[cell], qe = gs[cell + 1]; q < qe; q++) {
        const i = gi[q];
        if (seen[i] === st) continue;
        const ex = BX[i] - AX[i], ey = BY[i] - AY[i], den = rdx * ey - rdy * ex;
        if (den === 0) { seen[i] = st; continue; }
        const wx = AX[i] - PX, wy = AY[i] - PY;
        const t = (wx * ey - wy * ex) / den, s = (wx * rdy - wy * rdx) / den;
        if (s < 0 || s > 1 || t < 0.05) { seen[i] = st; continue; }
        if (t > tex + 1e-6) continue;
        seen[i] = st;
        if (t < tcur - 1e-6) continue;
        // at a shared edge a back face sorts just before the front face: where one raised part ends and the
        // next begins (a stadium deck's bands), the first one's underside is drawn before the second one's face
        const fr = rdx * NX[i] + rdy * NY[i] < 0 ? 1 : 0, tk = fr ? t : t - 2e-4;
        let p = nh++;
        while (p > 0 && hT[p - 1] > tk) { hT[p] = hT[p - 1]; hS[p] = hS[p - 1]; hI[p] = hI[p - 1]; hF[p] = hF[p - 1]; p--; }
        hT[p] = tk; hS[p] = s; hI[p] = i; hF[p] = fr;
        if (nh >= 127) break;
      }
      for (let hh = 0; hh < nh && yTop < yBot; hh++) {
        // The roof of a footprint the ray is over comes first: seen from above, the ground under a low building
        // would otherwise be painted before its roof, and only a sliver of roof at the far wall was left.
        if (nOpen) { fillRoofs(hT[hh]); fillCeil(hT[hh]); }
        marchTo(hT[hh], T);
        wallSpan(T, hI[hh], hT[hh], hS[hh], hF[hh] === 1);
      }
    }
    if (nOpen) { fillRoofs(tex < MAXD ? tex : MAXD); fillCeil(tex < MAXD ? tex : MAXD); }
    marchTo(tex < MAXD ? tex : MAXD, T);
    tcur = tex;
    if (tmx < tmy) { tmx += tdx; gx += sx; } else { tmy += tdy; gy += sy; }
    const ntx = Math.floor(gx / CELLS), nty = Math.floor(gy / CELLS);
    if (ntx !== tileX || nty !== tileY) { tileX = ntx; tileY = nty; T = tileAt(tileX, tileY); }
  }
  if (yTop < yBot) farColumn(x);
  // sky: whatever is still open
  for (let y = yTop, p = yTop * W + x, su = skyU[x]; y < yBot; y++, p += W) if (depth[p] === Infinity) px[p] = skyTex[skyV[y] + su];
}

/* skyline DDA (250 m cells, tall buildings only) interleaved with the far terrain march */
function farColumn(x) {
  if (mT < MAXD) mT = MAXD;
  const S = world.sky;
  if (S) {
    const C = S.cell;
    let gx = Math.floor(PX / C), gy = Math.floor(PY / C);
    const sx = rdx > 0 ? 1 : -1, sy = rdy > 0 ? 1 : -1;
    const tdx = rdx ? Math.abs(C / rdx) : 1e30, tdy = rdy ? Math.abs(C / rdy) : 1e30;
    let tmx = rdx ? ((gx + (rdx > 0 ? 1 : 0)) * C - PX) / rdx : 1e30;
    let tmy = rdy ? ((gy + (rdy > 0 ? 1 : 0)) * C - PY) / rdy : 1e30;
    let tcur = 0;
    const st = ++stamp, seen = S.seen;
    while (tcur < SKY_MAXD && yTop < yBot && gx >= 0 && gy >= 0 && gx < S.gw && gy < S.gh) {
      const tex = tmx < tmy ? tmx : tmy;
      if (tex > MAXD) {
        const cell = gy * S.gw + gx;
        let nh = 0;
        for (let q = S.gs[cell], qe = S.gs[cell + 1]; q < qe; q++) {
          const i = S.gi[q];
          if (seen[i] === st) continue;
          const ex = S.bx[i] - S.ax[i], ey = S.by[i] - S.ay[i], den = rdx * ey - rdy * ex;
          if (den === 0) { seen[i] = st; continue; }
          const wx = S.ax[i] - PX, wy = S.ay[i] - PY;
          const t = (wx * ey - wy * ex) / den, s = (wx * rdy - wy * rdx) / den;
          if (s < 0 || s > 1 || t <= MAXD) { seen[i] = st; continue; }
          if (t > tex + 1e-6) continue;
          seen[i] = st;
          let p = nh++;
          while (p > 0 && hT[p - 1] > t) { hT[p] = hT[p - 1]; hI[p] = hI[p - 1]; hF[p] = hF[p - 1]; p--; }
          hT[p] = t; hI[p] = i; hF[p] = rdx * S.nx[i] + rdy * S.ny[i] < 0 ? 1 : 0;
          if (nh >= 127) break;
        }
        for (let hh = 0; hh < nh && yTop < yBot; hh++) {
          marchTo(hT[hh], null);
          skySpan(S, hI[hh], hT[hh], hF[hh] === 1);
        }
        marchTo(tex, null);
        if (hor - (FAR_ZMAX - eye) * F / mT >= yBot) return;
      }
      tcur = tex;
      if (tmx < tmy) { tmx += tdx; gx += sx; } else { tmy += tdy; gy += sy; }
    }
  }
  while (mT < FAR_MAXD && yTop < yBot) {
    const next = mT * 1.6 + 200;
    marchTo(next < FAR_MAXD ? next : FAR_MAXD, null);
    if (hor - (FAR_ZMAX - eye) * F / mT >= yBot) return;
  }
}

function skySpan(S, i, t, front) {
  const b = S.sb[i], base = S.base[b], zt = base + S.h[b], kk = t / F;
  const key = -1 - b;
  if (front) {
    const yT = hor - (zt - eye) / kk;
    const y0 = yT < yTop ? yTop : Math.ceil(yT), y1 = yBot;
    if (nOpen < 32) { openK[nOpen] = key; openT[nOpen] = t; nOpen++; }
    if (y0 < y1) {
      const ls = S.sty ? S.sty[b] : 0, sc = S.col ? S.col[b] : 0;
      const glass = ls ? (ls === 7 || ls === 9) : (b * 7) % 10 < 7 && S.h[b] > 60;
      const face = S.nx[i] * SUNX + S.ny[i] * SUNY;
      const L = wallLight(t, face), f = fogAt(t);
      let c0 = glass ? [74, 104, 124] : [176, 168, 154], c1 = glass ? [110, 140, 150] : [146, 140, 128];
      if (sc) { c0 = unpack(sc); c1 = darker(c0, 0.86); } else if (ls && LM_PAL[ls]) { c0 = LM_PAL[ls][0]; c1 = LM_PAL[ls][1]; }
      const ca = shade(c0, L, f), cb = shade(c1, L, f);
      for (let y = y0, p = y0 * W + cx_; y < y1; y++, p += W) {
        if (depth[p] !== Infinity) continue;
        const zz = eye + (hor - y) * kk - base;
        px[p] = (Math.floor(zz / 4) & 1) ? ca : cb; depth[p] = t;
      }
      yBot = y0;
    }
  } else if (eye > zt) {
    let t1 = -1;
    for (let k = nOpen - 1; k >= 0; k--) if (openK[k] === key) { t1 = openT[k]; openK[k] = openK[nOpen - 1]; openT[k] = openT[nOpen - 1]; nOpen--; break; }
    const y2 = hor - (zt - eye) / kk, y1f = t1 > 0 ? hor - (zt - eye) * F / t1 : 1e9;
    const y0 = y2 < yTop ? yTop : Math.ceil(y2), y1 = y1f > yBot ? yBot : Math.ceil(y1f);
    if (y0 < y1) {
      tintK(1);
      const col = shade([140, 138, 132], lightAt(t) * 0.9, fogAt(t));
      for (let y = y0, p = y0 * W + cx_; y < y1; y++, p += W) if (depth[p] === Infinity) { px[p] = col; depth[p] = t; }
      if (y1 >= yBot) yBot = y0;
    }
  }
}

/* ------------------------------------------------------------------ sprites */
const SPR = [mkPalm(), mkTree(), mkPine()], SPH = [13, 8, 11];
function mkPalm() {
  const w = 22, h = 64, d = new Uint32Array(w * h), set = (x, y, c) => { x |= 0; y |= 0; if (x >= 0 && y >= 0 && x < w && y < h) d[y * w + x] = c; };
  for (let y = 10; y < h; y++) { const x = 11 + Math.sin(y / 20) * 1.5, c = (y % 4) ? pk(126, 96, 62) : pk(92, 70, 46); set(x, y, c); set(x + 1, y, c); }
  for (let a = 0; a < 9; a++) { const an = Math.PI * (a / 8); let x = 11.5, y = 10, vx = Math.cos(an) * 1.1, vy = -Math.sin(an) * 1.1; for (let s = 0; s < 11; s++) { set(x, y, s % 2 ? pk(58, 112, 48) : pk(40, 82, 36)); set(x, y + 1, pk(40, 82, 36)); x += vx; y += vy; vy += 0.22; } }
  return {w, h, d};
}
function mkTree(seed, pal, narrow) {
  // a round crown on a short trunk; pal: shadow, body and lit greens; narrow: a taller, slimmer crown (eucalyptus)
  const w = 32, h = 40, d = new Uint32Array(w * h), R = rng(seed || 3), c = pal || [[46, 84, 40], [64, 110, 52], [94, 140, 70]];
  const rx = narrow ? 10.5 : 15, ry = narrow ? 15.5 : 13.5, cy = narrow ? 15.5 : 14;
  for (let y = 24; y < h; y++) for (let x = 15; x < 17; x++) d[y * w + x] = narrow ? pk(170, 160, 140) : pk(96, 72, 48);
  for (let y = 0; y < 31; y++) for (let x = 0; x < w; x++) {
    const e = ((x - 16) / rx) ** 2 + ((y - cy) / ry) ** 2;
    if (e < 1 - R() * 0.18) {
      // lit from the upper left: the lower right of the crown is in its own shade
      const g = R() + ((x - 16) / rx + (y - cy) / ry) * 0.18, k = g < 0.32 ? 0 : g < 0.82 ? 1 : 2;
      d[y * w + x] = pk(c[k][0], c[k][1], c[k][2]);
    }
  }
  return {w, h, d};
}
// broadleaf kinds by share: street-tree green, dark ficus and oak, olive, eucalyptus, and jacaranda in bloom
const TREEV = [mkTree(3), mkTree(11, [[30, 58, 34], [44, 80, 42], [66, 104, 54]]), mkTree(23, [[64, 78, 46], [90, 104, 62], [124, 136, 84]]),
  mkTree(31, [[70, 92, 80], [98, 122, 104], [136, 154, 128]], true), mkTree(41, [[84, 66, 128], [118, 96, 166], [150, 130, 196]])];
const TREEW = [0.42, 0.68, 0.82, 0.96, 1];
function mkPine() {
  const w = 24, h = 48, d = new Uint32Array(w * h), R = rng(9);
  for (let y = 36; y < h; y++) for (let x = 11; x < 13; x++) d[y * w + x] = pk(88, 64, 44);
  for (let y = 0; y < 40; y++) { const half = (y / 40) * 11; for (let x = 0; x < w; x++) if (Math.abs(x - 11.5) < half * (0.85 + R() * 0.2)) { const g = R(); d[y * w + x] = g < 0.4 ? pk(36, 66, 44) : pk(52, 90, 58); } }
  return {w, h, d};
}
/* street lamps and signals, placed by the worker. Their lit parts carry alpha 254, so they shine at night. */
const pkE = (r, g, b) => (0xfe000000 | (b << 16) | (g << 8) | r) >>> 0;
function mkLamp(kind, state) {
  const dims = [[13, 40], [9, 22], [5, 19], [11, 26]][kind], w = dims[0], h = dims[1], d = new Uint32Array(w * h);
  const set = (x, y, c) => { if (x >= 0 && y >= 0 && x < w && y < h) d[y * w + x] = c; };
  const pole = kind === 1 || kind === 2 ? pk(44, 60, 52) : pk(122, 126, 130), glow = pkE(255, 238, 190);
  if (kind === 0) {             // a cobra head on a long arm
    for (let y = 3; y < h; y++) set(2, y, pole);
    for (let x = 2; x <= 10; x++) set(x, x < 4 ? 3 : 2, pole);
    for (let x = 8; x <= 11; x++) { set(x, 2, pk(96, 100, 104)); set(x, 3, glow); }
  } else if (kind === 1) {      // two globes on a crossbar
    for (let y = 4; y < h; y++) set(4, y, pole);
    for (let x = 1; x <= 7; x++) set(x, 4, pole);
    for (const gx of [1, 6]) for (let y = 1; y <= 3; y++) for (let x = gx; x <= gx + 1; x++) set(x, y, pkE(255, 244, 214));
    set(4, 21, pk(30, 42, 36)); set(3, 21, pk(30, 42, 36)); set(5, 21, pk(30, 42, 36));
  } else if (kind === 2) {      // a lantern on a post
    for (let y = 4; y < h; y++) set(2, y, pole);
    for (let y = 1; y <= 3; y++) for (let x = 1; x <= 3; x++) set(x, y, pkE(255, 240, 200));
    set(2, 0, pole);
  } else {                      // a signal on a mast arm, and a second head on the pole
    for (let y = 2; y < h; y++) set(1, y, pole);
    for (let x = 1; x <= 9; x++) set(x, 3, pole);
    const head = (hx, hy) => {
      for (let y = hy; y < hy + 9; y++) for (let x = hx; x < hx + 3; x++) set(x, y, pk(28, 28, 30));
      const cols = [[60, 20, 18], [70, 60, 16], [18, 60, 30]], on = [pkE(255, 60, 50), pkE(255, 214, 60), pkE(70, 255, 130)];
      for (let k = 0; k < 3; k++) set(hx + 1, hy + 1 + k * 3, state === 2 - k ? on[k] : pk(cols[k][0], cols[k][1], cols[k][2]));
    };
    head(7, 4); head(0, 12);
  }
  return {w, h, d};
}
const LAMPS = [mkLamp(0), mkLamp(1), mkLamp(2)], LAMPH = [9.6, 5.3, 4.5, 6.3], SIGNALS = [mkLamp(3, 0), mkLamp(3, 1), mkLamp(3, 2)];
/* ------------------------------------------------------------------ street props
   Things OSM maps as points that are not buildings (pipeline/classify.py PR): power towers, pumpjacks, port cranes,
   lifeguard towers, billboards, flagpoles, fountains, masts, artworks, playgrounds, bus stops, water towers. And the
   posts the worker stands on the pitches it paints: goalposts, goals and hoops. All drawn here, pixel by pixel. */
function spr(w, h) { return {w, h, d: new Uint32Array(w * h)}; }
function sSet(S, x, y, c) { x |= 0; y |= 0; if (x >= 0 && y >= 0 && x < S.w && y < S.h) S.d[y * S.w + x] = c; }
function sRect(S, x0, y0, x1, y1, c) { for (let y = y0; y <= y1; y++) for (let x = x0; x <= x1; x++) sSet(S, x, y, c); }
function sLine(S, x0, y0, x1, y1, c) {
  const n = Math.max(Math.abs(x1 - x0), Math.abs(y1 - y0), 1);
  for (let k = 0; k <= n; k++) sSet(S, Math.round(x0 + (x1 - x0) * k / n), Math.round(y0 + (y1 - y0) * k / n), c);
}
function sText(S, x, y, text, c) {
  for (let i = 0; i < text.length; i++) { const m = FCOL[text[i]]; if (!m) continue; for (let gx = 0; gx < 5; gx++) for (let gy = 0; gy < 7; gy++) if (m[gx] >> gy & 1) sSet(S, x + i * 6 + gx, y + gy, c); }
}
const PSPR = (() => {
  const steel = pk(150, 154, 160), dark = pk(96, 100, 106), black = pk(34, 36, 40), white = pk(238, 238, 232), stone = pk(182, 176, 164);
  const P = {};
  { // 1: a lattice transmission tower
    const S = spr(24, 60);
    sLine(S, 3, 59, 10, 9, steel); sLine(S, 20, 59, 13, 9, steel); sLine(S, 10, 9, 11, 0, steel); sLine(S, 13, 9, 12, 0, steel);
    for (const [y, half] of [[11, 11], [20, 8], [29, 10]]) { sLine(S, 11 - half, y, 12 + half, y, steel); sSet(S, 11 - half, y + 1, dark); sSet(S, 12 + half, y + 1, dark); sSet(S, 11 - half, y + 2, dark); sSet(S, 12 + half, y + 2, dark); }
    for (let y = 14; y < 58; y += 8) { const a = 10 - (y - 9) * 0.14, b = 13 + (y - 9) * 0.14, a2 = 10 - (y - 1) * 0.14, b2 = 13 + (y - 1) * 0.14; sLine(S, Math.round(a), y, Math.round(b2), y + 8, dark); sLine(S, Math.round(b), y, Math.round(a2), y + 8, dark); }
    P[1] = {f: [S], h: 38};
  }
  { // 2: a pumpjack, nodding
    const f = [];
    for (const dy of [-2, 0, 2]) {
      const S = spr(30, 20), hd = pk(214, 120, 40);
      sRect(S, 3, 18, 27, 19, black);
      sLine(S, 12, 18, 15, 7, black); sLine(S, 18, 18, 15, 7, black); sLine(S, 13, 13, 17, 13, black);
      sLine(S, 4, 7 - dy, 25, 7 + dy, black); sLine(S, 4, 8 - dy, 25, 8 + dy, black);
      for (let k = -3; k <= 4; k++) { sSet(S, 26, 7 + dy + k, hd); sSet(S, 27, 7 + dy + k, hd); if (k > -3 && k < 4) sSet(S, 28, 7 + dy + k, hd); }
      sLine(S, 27, 11 + dy, 27, 18, dark);
      sRect(S, 4, 12 + dy, 8, 16 + dy, pk(120, 44, 40)); sLine(S, 5, 8 - dy, 6, 12 + dy, dark);
      f.push(S);
    }
    P[2] = {f: [f[0], f[1], f[2], f[1]], h: 5.2, rate: 2.2};
  }
  { // 3: a ship-to-shore crane
    const S = spr(44, 64), red = pk(206, 70, 44), red2 = pk(160, 52, 34);
    for (const x of [14, 15, 29, 30]) sLine(S, x, 22, x, 63, red);
    sLine(S, 14, 40, 30, 40, red2); sLine(S, 14, 58, 30, 58, red2); sLine(S, 15, 41, 29, 57, red2); sLine(S, 29, 41, 15, 57, red2);
    sRect(S, 1, 21, 42, 23, red);
    sLine(S, 22, 3, 15, 21, red); sLine(S, 22, 3, 29, 21, red); sLine(S, 22, 3, 3, 21, red2); sLine(S, 22, 3, 41, 21, red2);
    sRect(S, 33, 24, 37, 27, white); sLine(S, 35, 28, 35, 44, dark);
    P[3] = {f: [S], h: 72};
  }
  { // 4: a lifeguard tower
    const S = spr(20, 18), blue = pk(150, 204, 226), blue2 = pk(112, 168, 196);
    for (const x of [4, 15]) sLine(S, x, 10, x, 17, pk(214, 206, 190));
    sLine(S, 4, 11, 15, 17, pk(190, 182, 166)); sLine(S, 15, 11, 4, 17, pk(190, 182, 166));
    sRect(S, 2, 9, 17, 10, white); sRect(S, 4, 3, 15, 8, blue); sRect(S, 4, 7, 15, 8, blue2); sRect(S, 6, 4, 10, 6, pk(46, 60, 76)); sRect(S, 3, 2, 16, 2, white); sRect(S, 4, 1, 15, 1, pk(214, 214, 208));
    sLine(S, 17, 10, 19, 17, pk(214, 206, 190)); sSet(S, 1, 8, white); sSet(S, 1, 7, white); sSet(S, 1, 6, pk(214, 60, 50));
    P[4] = {f: [S], h: 4.6};
  }
  { // 5: billboards, a few different ones
    const ads = [['TACO', [200, 40, 30], [255, 240, 200]], ['CALL', [240, 200, 40], [24, 24, 24]], ['OPEN', [250, 250, 246], [30, 80, 160]], ['COLD', [30, 96, 116], [250, 250, 240]],
      ['KDVL', [44, 22, 66], [120, 255, 200]], ['SALE', [220, 40, 90], [255, 255, 255]], ['24HR', [24, 24, 30], [255, 200, 60]], ['SURF', [40, 150, 190], [255, 244, 200]]];
    P[5] = {v: ads.map(([t, bg, ink]) => {
      const S = spr(30, 26);
      sRect(S, 14, 12, 15, 25, dark); sRect(S, 1, 0, 28, 11, white);
      sRect(S, 2, 1, 27, 10, pkE(bg[0], bg[1], bg[2])); sText(S, 3, 2, t, pkE(ink[0], ink[1], ink[2]));
      return S;
    }), h: 10.5};
  }
  { // 6: a flag on a pole, waving
    const f = [];
    for (const ph of [0, 1]) {
      const S = spr(16, 44);
      sLine(S, 2, 2, 2, 43, steel); sSet(S, 2, 1, pk(220, 190, 90));
      for (let x = 3; x <= 14; x++) { const dy = ((x + ph * 3) % 6 < 3 ? 0 : 1); for (let y = 0; y < 8; y++) sSet(S, x, 3 + y + dy, x <= 7 && y < 4 ? pk(40, 60, 130) : y % 2 ? white : pk(196, 44, 48)); }
      f.push(S);
    }
    P[6] = {f, h: 9.5, rate: 2.5};
  }
  { // 7: a fountain
    const f = [];
    for (const ph of [0, 1]) {
      const S = spr(24, 14), w1 = pk(170, 214, 236), w2 = pk(120, 180, 214);
      sRect(S, 2, 11, 21, 13, stone); sRect(S, 3, 10, 20, 10, w2); sRect(S, 11, 5, 12, 9, stone);
      for (let k = 0; k < 6; k++) { const y = 4 + ((k + ph) % 3) * 2; sSet(S, 11 - k, Math.min(9, y + k * k * 0.18), w1); sSet(S, 12 + k, Math.min(9, y + k * k * 0.18), w1); }
      sSet(S, 11, 2 + ph, w1); sSet(S, 12, 3 - ph, w1);
      f.push(S);
    }
    P[7] = {f, h: 2.4, rate: 5};
  }
  { // 8: a broadcast mast, red and white, with a light on top
    const f = [];
    for (const on of [0, 1]) {
      const S = spr(9, 64);
      for (let y = 2; y < 64; y++) { const c = ((y >> 3) & 1) ? white : pk(200, 50, 40); sSet(S, 3, y, c); sSet(S, 5, y, c); if (y % 4 === 0) sSet(S, 4, y, c); }
      sSet(S, 4, 0, on ? pkE(255, 40, 30) : pk(110, 30, 26)); sSet(S, 4, 1, on ? pkE(255, 40, 30) : pk(110, 30, 26));
      f.push(S);
    }
    P[8] = {f, h: 46, rate: 1.1};
  }
  { // 9: public art: a bronze on a plinth, a red steel ring, an obelisk
    const A = spr(12, 18), B = spr(12, 18), C = spr(12, 18), br = pk(120, 96, 62), br2 = pk(84, 66, 44), rd = pk(204, 52, 44);
    sRect(A, 3, 13, 8, 17, stone); sRect(A, 5, 6, 6, 12, br); sRect(A, 5, 3, 6, 5, br2); sLine(A, 4, 7, 2, 10, br); sLine(A, 7, 7, 9, 4, br); sSet(A, 5, 13, br2);
    for (let a = 0; a < 20; a++) { const x = 5.5 + Math.cos(a / 20 * 6.283) * 4.5, y = 8 + Math.sin(a / 20 * 6.283) * 6; sSet(B, x, y, rd); sSet(B, x + 0.6, y, rd); } sRect(B, 3, 15, 8, 17, stone);
    for (let y = 2; y < 16; y++) sRect(C, 5 - (y > 10 ? 1 : 0), y, 6 + (y > 10 ? 1 : 0), y, white); sRect(C, 3, 16, 8, 17, stone); sSet(C, 5, 1, white);
    P[9] = {v: [A, B, C], h: 3.2};
  }
  { // 10: a playground: swings and a slide
    const S = spr(30, 14), bl = pk(50, 110, 190), rd = pk(214, 60, 50), yl = pk(236, 196, 50);
    sLine(S, 1, 13, 3, 1, bl); sLine(S, 14, 13, 12, 1, bl); sLine(S, 3, 1, 12, 1, bl);
    for (const x of [6, 10]) { sLine(S, x, 2, x, 9, dark); sRect(S, x - 1, 10, x + 1, 10, rd); }
    sRect(S, 18, 4, 22, 5, rd); sLine(S, 18, 5, 18, 13, bl); sLine(S, 22, 5, 22, 13, bl); sLine(S, 22, 4, 29, 13, yl); sLine(S, 23, 4, 29, 12, yl); sLine(S, 18, 8, 16, 13, dark);
    P[10] = {f: [S], h: 3.1};
  }
  { // 11: a bus stop
    const S = spr(12, 14), or_ = pk(240, 120, 30);
    sLine(S, 2, 1, 2, 13, steel); sRect(S, 1, 1, 4, 4, or_); sSet(S, 2, 2, white); sSet(S, 3, 3, white);
    sRect(S, 5, 9, 11, 9, pk(96, 110, 96)); sRect(S, 5, 7, 11, 7, pk(96, 110, 96)); sSet(S, 6, 10, dark); sSet(S, 10, 10, dark); sSet(S, 6, 11, dark); sSet(S, 10, 11, dark);
    P[11] = {f: [S], h: 2.6};
  }
  { // 12: a water tower
    const S = spr(22, 30), tk = pk(196, 200, 204), tk2 = pk(150, 156, 162);
    for (let y = 2; y <= 11; y++) { const hw = y < 4 ? 5 + (y - 2) * 2 : y > 9 ? 8 - (y - 10) * 2 : 9; sRect(S, 11 - hw, y, 10 + hw, y, y > 7 ? tk2 : tk); }
    sLine(S, 11, 0, 11, 1, tk2);
    for (const x of [4, 9, 12, 17]) sLine(S, x, 12, x + (x < 11 ? -1 : 1), 29, dark);
    sLine(S, 4, 14, 17, 26, dark); sLine(S, 17, 14, 4, 26, dark);
    P[12] = {f: [S], h: 22};
  }
  { // 13: a floodlight mast
    const S = spr(12, 44);
    sLine(S, 5, 6, 5, 43, steel); sLine(S, 6, 6, 6, 43, dark);
    sRect(S, 1, 0, 10, 5, pk(70, 72, 78));
    for (let y = 1; y <= 4; y += 2) for (let x = 2; x <= 9; x += 2) sSet(S, x, y, pkE(255, 250, 226));
    P[13] = {f: [S], h: 24};
  }
  { // furniture the worker places on pitches: 104 goalposts, 105 a goal, 106 a hoop
    const G = spr(16, 26), yl = pk(240, 208, 60);
    sRect(G, 7, 14, 8, 25, yl); sRect(G, 2, 13, 13, 13, yl); sLine(G, 2, 0, 2, 13, yl); sLine(G, 13, 0, 13, 13, yl);
    P[104] = {f: [G], h: 9.5};
    const S = spr(26, 9);
    sRect(S, 1, 0, 24, 0, white); sLine(S, 1, 0, 1, 8, white); sLine(S, 24, 0, 24, 8, white);
    for (let y = 1; y < 9; y++) for (let x = 2; x < 24; x++) if ((x + y) % 2 === 0) sSet(S, x, y, pk(206, 210, 214));
    P[105] = {f: [S], h: 2.5};
    const Hh = spr(10, 16), og = pk(236, 110, 40);
    sLine(Hh, 2, 4, 2, 15, steel); sLine(Hh, 2, 4, 6, 4, steel); sRect(Hh, 6, 1, 9, 5, white); sRect(Hh, 7, 3, 8, 4, pk(214, 60, 50)); sRect(Hh, 4, 6, 8, 6, og); sSet(Hh, 5, 7, white); sSet(Hh, 7, 7, white); sSet(Hh, 6, 8, white);
    P[106] = {f: [Hh], h: 3.9};
  }
  return P;
})();
const PDIST = {1: 1500, 2: 420, 3: 2500, 4: 420, 5: 520, 6: 420, 7: 260, 8: 2500, 9: 260, 10: 260, 11: 170, 12: 900, 13: 900};
function drawStreetProps(dx, dy, rx, ry) {
  const R = 1000, tx0 = Math.floor((PX - R) / TILE), tx1 = Math.floor((PX + R) / TILE), ty0 = Math.floor((PY - R) / TILE), ty1 = Math.floor((PY + R) / TILE);
  for (let ty = ty0; ty <= ty1; ty++) for (let tx = tx0; tx <= tx1; tx++) {
    const T = tileAt(tx, ty);
    if (!T || T.void) continue;
    const sp = T.sprops;
    if (sp) for (let i = 0; i < sp.length; i += 5) {
      const ox = sp[i] - PX, oy = sp[i + 1] - PY, dep = ox * dx + oy * dy, k = sp[i + 3], E = PSPR[k];
      if (!E || dep < 0.8 || dep > (PDIST[k] || 300)) continue;
      const hh = hsh(sp[i] | 0, sp[i + 1] | 0);
      const S = E.v ? E.v[(hh * E.v.length) | 0] : E.f[E.f.length > 1 ? Math.floor(sigT * E.rate + hh * 8) % E.f.length : 0];
      vis.push([dep, ox * rx + oy * ry, S, sp[i + 2], sp[i + 4] > 0 && (k === 8 || k === 1 || k === 3 || k === 12 || k === 13) ? sp[i + 4] * 2 : E.h * (0.92 + 0.16 * hh)]);
    }
  }
}

/* ------------------------------------------------------------------ landmark props */
let props = [];
const FOCI = [], VENUES = [];     // 'focus' props: where a stand's seats look; 'venue' props: the sights, and what happens at them
const GLYPH = {
  H: ['1...1', '1...1', '1...1', '11111', '1...1', '1...1', '1...1'], O: ['.111.', '1...1', '1...1', '1...1', '1...1', '1...1', '.111.'],
  L: ['1....', '1....', '1....', '1....', '1....', '1....', '11111'], Y: ['1...1', '1...1', '.1.1.', '..1..', '..1..', '..1..', '..1..'],
  W: ['1...1', '1...1', '1...1', '1.1.1', '1.1.1', '11.11', '1...1'], D: ['1111.', '1...1', '1...1', '1...1', '1...1', '1...1', '1111.']
};
const WHITE = [238, 238, 232], GONDOLA = [[214, 52, 44], [232, 196, 60], [60, 120, 196], [236, 236, 230]];
function mkWatts() {
  const w = 18, h = 72, d = new Uint32Array(w * h), R = rng(11);
  const tile = [pk(52, 112, 168), pk(70, 150, 96), pk(232, 226, 210), pk(196, 70, 58), pk(214, 186, 74)];
  for (let y = 0; y < h; y++) {
    const half = 0.6 + 7.4 * (y / h);
    for (const side of [-1, 1]) { const x = Math.round(9 + side * half); if (x >= 0 && x < w) d[y * w + x] = (y % 5) ? pk(150, 140, 126) : tile[(R() * 5) | 0]; }
    if (y % 9 === 0) for (let x = Math.round(9 - half); x <= Math.round(9 + half); x++) if (x >= 0 && x < w) d[y * w + x] = R() < 0.3 ? tile[(R() * 5) | 0] : pk(156, 146, 130);
    const dg = Math.round(9 - half + ((y % 9) / 9) * 2 * half);
    if (dg >= 0 && dg < w) d[y * w + dg] = pk(140, 130, 116);
    const dg2 = Math.round(9 + half - ((y % 9) / 9) * 2 * half);
    if (dg2 >= 0 && dg2 < w) d[y * w + dg2] = pk(140, 130, 116);
  }
  for (let y = 0; y < 3; y++) d[y * w + 9] = pk(150, 140, 126);
  return {w, h, d};
}
function mkDonut() {
  const w = 34, h = 34, d = new Uint32Array(w * h), R = rng(5), sp = [pk(236, 120, 170), pk(90, 170, 220), pk(240, 220, 90), pk(250, 250, 240)];
  for (let y = 0; y < h; y++) for (let x = 0; x < w; x++) {
    const r = Math.hypot(x - 16.5, y - 16.5);
    if (r > 16 || r < 6.2) continue;
    const top = y < 18 && r < 15 && r > 7;
    let c = r > 14.5 || r < 7 ? pk(150, 96, 46) : top ? pk(220, 168, 104) : pk(196, 134, 66);
    if (top && R() < 0.07) c = sp[(R() * 4) | 0];
    d[y * w + x] = c;
  }
  return {w, h, d};
}
const SPR_WATTS = mkWatts(), SPR_DONUT = mkDonut();
async function loadProps() {
  const m = world.manifest.props;
  if (!m) return;
  const r = await fresh(world.base + m.file);
  props = await r.json();
  FOCI.length = 0; VENUES.length = 0;
  const gatesOf = {};
  for (const p of props) {
    if (p.t === 'focus') FOCI.push(p);
    if (p.t === 'venue') VENUES.push(p);
    if (p.t === 'gates') gatesOf[p.vid] = p.gates;          // a stadium's walkways, where its builder is not the one that lists it
    if (p.t === 'sign') { p.txt = signText(p.text || ''); }
    if (p.t === 'watts') { p.img = SPR_WATTS; p.zb = p.z; p.wh = p.h; }
    else if (p.t === 'donut') { p.img = SPR_DONUT; p.zb = p.z - p.r; p.wh = 2 * p.r; }
    if (p.x0 !== undefined) p.span = Math.hypot(p.x1 - p.x0, p.y1 - p.y0);
  }
  for (const v of VENUES) if (gatesOf[v.id]) v.gates = gatesOf[v.id];
  for (let k = 0; k < world.grid.length; k++) { const T = world.grid[k]; if (T && !T.void) focusTile(T); }
  venuesReady();
}
const RAINBOW = [[228, 48, 46], [244, 140, 40], [250, 220, 60], [70, 180, 80], [50, 120, 210], [70, 70, 170], [130, 70, 160]];
const SHELLB = [206, 204, 196];
const SHELLC = [[244, 244, 238], [232, 232, 226], [220, 220, 214], [208, 208, 202], [196, 196, 190], [184, 184, 178]];
function propTexel(p, s, v, back) {
  if (p.t === 'sign') {                 // a board with a name on it in the sign font; it glows at night
    const n = p.txt.length, cols = 6 * n + 3, rows = 11, gx = Math.floor((back ? s : 1 - s) * cols), gy = Math.floor((1 - v) * rows);
    if (gx < 1 || gy < 1 || gx >= cols - 1 || gy >= rows - 1) return p.ink;
    const tx = gx - 2, ty = gy - 2, ci = Math.floor(tx / 6), cx = tx - ci * 6;
    if (tx >= 0 && ty >= 0 && ty < 7 && ci < n && cx < 5) { const m = FCOL[p.txt[ci]]; if (m && m[cx] >> ty & 1) return p.ink; }
    return p.bg;
  }
  if (p.t === 'rainbow') {              // the Rainbow at Sony Pictures: seven bands, red outermost
    const r = Math.hypot((s - 0.5) * 2, v);
    return r <= 1 && r > 0.79 ? RAINBOW[Math.min(6, ((1 - r) / 0.03) | 0)] : null;
  }
  if (p.t === 'shell') {                // one arch of the Hollywood Bowl's shell: a half ring
    const u = (s - 0.5) * 2, r = Math.hypot(u, v * p.h / (p.span / 2));
    return r > 1 ? null : r > 0.86 ? SHELLC[p.tone || 0] : p.fill ? SHELLB : null;       // fill: the shell's closed back
  }
  if (p.t === 'hexboard') {             // Dodger Stadium's hexagonal boards with a ball on top; steel bracing behind
    const u = (s - 0.5) * p.span, w = v * p.h, hb = p.hb, half = p.span / 2, au = Math.abs(u);
    if (w > hb) {
      const dy = w - hb - 1.9;
      if (Math.hypot(u, dy) > 1.9) return null;
      if (back) return [214, 214, 208];
      return (Math.abs(Math.hypot(u - 2.3, dy) - 1.6) < 0.17 || Math.abs(Math.hypot(u + 2.3, dy) - 1.6) < 0.17) ? [196, 44, 40] : WHITE;
    }
    const pt = hb * 0.55, lim = au > half - pt ? (half - au) / pt * hb / 2 : hb / 2, dz = Math.abs(w - hb / 2);
    if (dz > lim) return null;
    if (back) return ((u * 0.8 + w + 99) % 3 < 0.35 || (u * 0.8 - w + 99) % 3 < 0.35) ? [96, 100, 104] : [134, 138, 142];
    if (lim - dz < 0.55 || half - au < 0.8) return [236, 236, 232];
    // the screen: a headline over Dodger blue up top, a line score of lit cells below, navy between
    if (w > hb * 0.56) return (w < hb * 0.76 && w > hb * 0.64 && au < half * 0.46 && ((u + 40) * 1.6 | 0) % 3 !== 0) ? [240, 240, 236] : [36, 100, 188];
    if (w > 1.1 && w < hb * 0.46 && au < half - pt * 0.5) {
      const cu = Math.floor((u + 40) / 1.25), cw = Math.floor(w / 1.05), fu = (u + 40) / 1.25 - cu, fw = w / 1.05 - cw;
      if (fu > 0.18 && fw > 0.2 && hsh(cu + 7, cw + 3) < 0.55) return [244, 214, 96];
    }
    return [18, 32, 66];
  }
  if (p.t === 'letter') {
    const g = GLYPH[p.ch];
    if (!g || v < 0 || v >= 1) return null;
    const gx = Math.min(4, (s * 5) | 0), gy = Math.min(6, ((1 - v) * 7) | 0);
    return g[gy][gx] === '1' ? WHITE : null;
  }
  if (p.t === 'arch') {                 // Theme Building: two crossing parabolic arches
    const zc = 1 - (2 * s - 1) * (2 * s - 1), band = 2.6 / p.h * (1 + 1.5 * (1 - zc));
    return v <= zc && v >= zc - band ? WHITE : null;
  }
  if (p.t === 'cable') {                // suspension cable and suspenders: tower top sagging to just over the deck
    const w = v * p.h, deck = p.deck;
    const zc = p.sag ? deck + 2 + (p.h - deck - 2) * (1 - s) * (1 - s) : deck + 3 + (p.h - deck - 3) * (2 * s - 1) * (2 * s - 1);
    if (Math.abs(w - zc) < 0.9) return [76, 120, 100];
    if (w > deck && w < zc && (s * p.span) % 12 < 0.45) return [96, 140, 120];
    return null;
  }
  if (p.t === 'wheel') {                // Pacific Wheel: rim, spokes, gondolas, A-frame legs
    const u = (s - 0.5) * p.span, w = v * p.h, hub = 13.4, Rr = 11.8;
    const dy = w - hub, r = Math.hypot(u, dy);
    if (Math.abs(r - Rr) < 0.42 || r < 0.9) return WHITE;
    const a = Math.atan2(dy, u), k = Math.round(a / (Math.PI / 10)), off = a - k * Math.PI / 10;
    if (r < Rr && Math.abs(off) * r < 0.22) return [214, 214, 210];
    if (r > Rr + 0.2 && r < Rr + 2.1 && Math.abs(off) * r < 0.9) return GONDOLA[((k % 4) + 4) % 4];
    if (w < hub && Math.abs(Math.abs(u) - (hub - w) * 0.42) < 0.38) return [196, 196, 192];
    return null;
  }
  return null;
}
function drawPlanarProps(dx, dy, rx, ry) {
  tintK(0.7);
  for (const p of props) {
    if (p.x0 === undefined) continue;
    const mx = (p.x0 + p.x1) / 2 - PX, my = (p.y0 + p.y1) / 2 - PY;
    const dist = Math.hypot(mx, my);
    if (dist > (p.far || 9000) || mx * dx + my * dy < -p.span) continue;
    const lit = p.neon && NIGHTK > 0.3;
    const ex = p.x1 - p.x0, ey = p.y1 - p.y0, wx = p.x0 - PX, wy = p.y0 - PY;
    const back = ex * (PY - p.y0) - ey * (PX - p.x0) < 0;     // the face is on the left of x0 -> x1
    for (let x = 0; x < W; x++) {
      const k = TH * (2 * (x + 0.5) / W - 1), qx = dx + rx * k, qy = dy + ry * k, den = qx * ey - qy * ex;
      if (den === 0) continue;
      const t = (wx * ey - wy * ex) / den, s = (wx * qy - wy * qx) / den;
      if (s < 0 || s > 1 || t < 0.3) continue;
      const yt = hor - (p.z + p.h - eye) * F / t, yb = hor - (p.z - eye) * F / t;
      // far away the sign still reads as a bright row of pixels on the hill
      const y0 = Math.max(0, Math.ceil(yt)), y1 = Math.min(H, Math.max(Math.ceil(yb), Math.ceil(yt) + 1));
      if (y0 >= y1) continue;
      const kk = t / F, L = lightAt(t), f = fogAt(t);
      for (let y = y0, q = y0 * W + x; y < y1; y++, q += W) {
        if (t >= depth[q]) continue;
        const v = y1 - y0 === 1 ? 0.5 : (eye + (hor - y) * kk - p.z) / p.h;
        const c = propTexel(p, s, v, back);
        if (c) { px[q] = lit ? pk(c[0], c[1], c[2]) : shade(c, Math.max(L, 0.85), f * 0.8); depth[q] = t; }
      }
    }
  }
}

const vis = [];
let sigT = 0, CROWD = 0;            // CROWD: how full the stands are (0 empty), while a game is on nearby
const CROWDC = [[214, 60, 50], [60, 90, 170], [236, 232, 220], [40, 40, 46], [240, 200, 60], [120, 150, 190], [200, 160, 130], [150, 110, 90]];
const HAIR = [[38, 30, 26], [92, 62, 40], [196, 170, 120], [30, 30, 36]];
const AISLE = 7.5;                   // degrees between the aisles of a stand, seen from the middle of its field
function drawSprites(dx, dy, rx, ry) {
  vis.length = 0;
  for (const p of props) {
    if (!p.img) continue;
    const ox = p.x - PX, oy = p.y - PY, dep = ox * dx + oy * dy;
    if (dep > 0.6 && dep < 3000) vis.push([dep, ox * rx + oy * ry, p.img, p.zb, p.wh]);
  }
  extraSprites(dx, dy, rx, ry);
  const r = TREE_R, tx0 = Math.floor((PX - r) / TILE), tx1 = Math.floor((PX + r) / TILE), ty0 = Math.floor((PY - r) / TILE), ty1 = Math.floor((PY + r) / TILE);
  for (let ty = ty0; ty <= ty1; ty++) for (let tx = tx0; tx <= tx1; tx++) {
    const T = tileAt(tx, ty);
    if (!T || T.void || !T.nt) continue;
    const tr = T.trees;
    for (let i = 0; i < T.nt; i++) {
      const ox = tr[4 * i] - PX, oy = tr[4 * i + 1] - PY, dep = ox * dx + oy * dy;
      if (dep > 0.6 && dep < r) {
        // a tree's byte: kind in the low 2 bits, crown diameter in half metres above them (0: unknown)
        const tb = tr[4 * i + 3], dc = (tb >> 2) * 0.5, hh = hsh(Math.round(tr[4 * i] * 10), Math.round(tr[4 * i + 1] * 10));
        let type = tb & 3, S, ht;
        if (type === 3) type = hh < 0.4 ? 0 : 1;
        if (type === 0) { S = SPR[0]; ht = dc ? 9 + hh * 12 : SPH[0]; }
        else if (type === 2) { S = SPR[2]; ht = dc ? cl(1.7 * dc + 2, 6, 30) : SPH[2]; }
        else { let v = 0; while (hh > TREEW[v]) v++; S = TREEV[v]; ht = dc ? cl(1.15 * dc + 1.8, 4, 24) : SPH[1]; }
        // nothing within 3 m: a tree you stand under would fill the screen with trunk
        if (ht * F / dep < 1.5 || (dep < 3 && ox * ox + oy * oy < 9)) continue;
        vis.push([dep, ox * rx + oy * ry, S, tr[4 * i + 2], ht]);
      }
    }
    const lp = T.lamps;
    if (lp) for (let i = 0; i < lp.length; i += 4) {
      const ox = lp[i] - PX, oy = lp[i + 1] - PY, dep = ox * dx + oy * dy;
      if (dep < 0.8 || dep > 210) continue;
      const k = lp[i + 3];
      if (k >= 4) { const E = PSPR[100 + k]; if (E) vis.push([dep, ox * rx + oy * ry, E.f[0], lp[i + 2], E.h]); continue; }
      let S = LAMPS[k];
      if (k === 3) { const ph = (sigT + hsh(lp[i] | 0, lp[i + 1] | 0) * 46) % 46; S = SIGNALS[ph < 21 ? 0 : ph < 24 ? 1 : 2]; }
      vis.push([dep, ox * rx + oy * ry, S, lp[i + 2], LAMPH[k]]);
    }
  }
  drawStreetProps(dx, dy, rx, ry);
  // near to far: the depth buffer then turns away whatever a nearer sprite already covers
  vis.sort((a, b) => a[0] - b[0]);
  tintK(0.6);
  const glow = NIGHTK > 0.3;
  for (const [dep, side, S, zb, sh, ag] of vis) {
    const hp = sh * F / dep, wp = hp * S.w / S.h, cx = W / 2 + side * F / dep, top = hor - (zb + sh - eye) * F / dep;
    const L = lightAt(dep), f = fogAt(dep), m = L * (1 - f), mr = m * TR, mg = m * TG, mb = m * TB;
    const x0 = Math.max(0, Math.ceil(cx - wp / 2)), x1 = Math.min(W, cx + wp / 2), y0 = Math.max(0, Math.ceil(top)), y1 = Math.min(H, top + hp);
    if (ag && x1 > x0 && y1 > y0) drawnPeds.push({ag, dep, x0, x1, y0, y1});
    for (let x = x0; x < x1; x++) {
      const tx = Math.min(S.w - 1, ((x - (cx - wp / 2)) / wp * S.w) | 0);
      for (let y = y0, p = y0 * W + x; y < y1; y++, p += W) {
        if (dep >= depth[p]) continue;
        const c = S.d[Math.min(S.h - 1, ((y - top) / hp * S.h) | 0) * S.w + tx];
        // a pixel with alpha 254 is a light: it shines at night, whatever the light on the rest of the sprite
        if (c) { px[p] = glow && c >>> 24 === 254 ? c | 0xff000000 : pk((c & 255) * mr + HZL[0] * f | 0, (c >> 8 & 255) * mg + HZL[1] * f | 0, (c >> 16 & 255) * mb + HZL[2] * f | 0); depth[p] = dep; }
      }
    }
  }
}

/* ------------------------------------------------------------------ time of day and the sky
   One clock drives the light: where the sun stands (as on a late-April day at 34° N), the colours of the
   sky and the haze, the colour of sunlight and of shade, how long the shadows are, and when the lights
   come on. The sky is a panorama painted from that state: a gradient, the sun's glow and disc, the moon,
   stars, and clouds from a noise field laid out on a flat cloud deck, so they shrink toward the horizon. */
const TOD = {h: 14.4, mode: 'auto', sky: 'haze', applied: -99, appliedSky: '', sun: [215, 38], sv: [0, 0, 1], mv: [0, 0, 1], low: 0, hza: [0, 0, 0],
  glow: [0, 0, 0], disc: [255, 250, 224], cl: [250, 248, 240], cd: [176, 184, 200], cloud: 0.57, dark: 0, shadow: '', sk: 0, fog: [0.6, 8000]};
const TIMES = {morning: 7.7, noon: 12.5, golden: 17.6, sunset: 18.6, night: 22.5};
const SKIES = {clear: [0.32, 26000, 0.66], haze: [0.6, 8000, 0.57], smog: [0.9, 1400, 0.6], gloom: [0.74, 4200, 0.3]};
const LAT = 34.05 * Math.PI / 180, DECL = 12 * Math.PI / 180;
function sunAt(h) {     // [compass bearing, height over the horizon], degrees
  const H = (h - 12) * 15 * Math.PI / 180;
  const e = -Math.cos(DECL) * Math.sin(H), n = Math.cos(LAT) * Math.sin(DECL) - Math.sin(LAT) * Math.cos(DECL) * Math.cos(H);
  const u = Math.sin(LAT) * Math.sin(DECL) + Math.cos(LAT) * Math.cos(DECL) * Math.cos(H);
  return [(Math.atan2(e, n) * 180 / Math.PI + 360) % 360, Math.asin(u) * 180 / Math.PI];
}
// by the sun's height in degrees: horizon, land haze, sky, zenith, sunlight, skylight, light level, wall ambient, wall sun,
// the ground's light without the sun, glow around the sun, cloud lit, cloud dark, the sun's disc
const SKYKEY = [
  [-18, [50, 42, 54], [20, 20, 30], [16, 20, 42], [5, 7, 18], [0.74, 0.84, 1], [0.6, 0.7, 1], 0.36, 0.82, 0.12, 0.78, [0, 0, 0], [62, 54, 62], [28, 27, 38], [255, 120, 60]],
  [-7, [122, 82, 92], [44, 42, 60], [44, 52, 100], [14, 20, 52], [0.8, 0.8, 1], [0.7, 0.74, 1], 0.52, 0.82, 0.1, 0.72, [40, 14, 6], [150, 108, 118], [56, 52, 76], [255, 120, 60]],
  [-1, [250, 150, 80], [150, 108, 104], [150, 128, 168], [58, 76, 146], [1, 0.62, 0.4], [0.78, 0.76, 1], 0.8, 0.62, 0.38, 0.6, [110, 56, 10], [255, 160, 100], [112, 92, 124], [255, 150, 70]],
  [6, [244, 196, 134], [178, 150, 134], [118, 148, 196], [60, 96, 160], [1, 0.82, 0.58], [0.76, 0.82, 1], 0.95, 0.6, 0.4, 0.5, [70, 48, 16], [255, 228, 176], [150, 142, 164], [255, 214, 140]],
  [20, [222, 186, 146], [162, 150, 146], [96, 134, 184], [58, 92, 152], [1, 0.95, 0.86], [0.84, 0.9, 1], 1, 0.7, 0.3, 0.44, [40, 34, 20], [252, 246, 232], [172, 178, 196], [255, 244, 208]],
  [45, [214, 176, 138], [158, 148, 148], [92, 130, 178], [58, 92, 150], [1, 0.98, 0.94], [0.88, 0.93, 1], 1, 0.74, 0.26, 0.42, [30, 28, 20], [250, 248, 240], [176, 184, 200], [255, 250, 224]]
];
function applyTime() {
  const [az, el] = sunAt(TOD.h);
  let i = 0;
  while (i < SKYKEY.length - 2 && el > SKYKEY[i + 1][0]) i++;
  const A = SKYKEY[i], B = SKYKEY[i + 1], k = cl((el - A[0]) / (B[0] - A[0]), 0, 1);
  const mix3 = (dst, j) => { for (let c = 0; c < 3; c++) dst[c] = A[j][c] + (B[j][c] - A[j][c]) * k; };
  const mix1 = (j) => A[j] + (B[j] - A[j]) * k;
  mix3(HZ, 1); mix3(HZL, 2); mix3(SKYC, 3); mix3(SKYTOP, 4); mix3(SUNC, 5); mix3(AMBC, 6);
  NL = mix1(7); WAMB = mix1(8); WDIR = mix1(9); AMBG = mix1(10); SHK = 0.65;
  mix3(TOD.glow, 11); mix3(TOD.cl, 12); mix3(TOD.cd, 13); mix3(TOD.disc, 14);
  if (TOD.h < 12 && el < 12) {            // mornings are pinker and cooler than evenings
    const m = cl(1 - Math.abs(el) / 12, 0, 1) * 0.5;
    HZ[1] += (HZ[0] * 0.7 - HZ[1]) * m * 0.5; HZ[2] += (170 - HZ[2]) * m * 0.5; SUNC[2] += (0.7 - SUNC[2]) * m;
  }
  const sky = SKIES[TOD.sky] || SKIES.haze;
  FOGMAX = sky[0]; FOGD = FOGD0 = sky[1]; TOD.cloud = sky[2];
  if (TOD.sky === 'gloom' && el > -4) {    // the marine layer: a flat grey lid, soft shade, no sun
    const g = cl((el + 4) / 10, 0, 1), grey = (dst, v) => { for (let c = 0; c < 3; c++) dst[c] += (v[c] - dst[c]) * g; };
    grey(HZ, [186, 186, 184]); grey(SKYC, [168, 172, 176]); grey(SKYTOP, [150, 156, 164]); grey(HZL, [150, 152, 154]);
    grey(SUNC, [0.93, 0.94, 0.96]); grey(AMBC, [0.9, 0.92, 0.96]); grey(TOD.cl, [208, 210, 212]); grey(TOD.cd, [146, 150, 158]); grey(TOD.glow, [8, 8, 8]);
    WAMB += (0.88 - WAMB) * g; WDIR += (0.08 - WDIR) * g; AMBG += (0.8 - AMBG) * g; NL *= 1 - 0.1 * g;
  }
  if (TOD.sky === 'smog' && el > -4) { for (let c = 0; c < 3; c++) { HZ[c] += ([206, 160, 110][c] - HZ[c]) * 0.5; HZL[c] += ([170, 146, 120][c] - HZL[c]) * 0.5; } }
  SUNUP = cl((el + 1.5) / 3.5, 0, 1); NIGHTK = cl((-el - 1) / 5, 0, 1);
  FX.night = el < -3.5;
  const e = el * Math.PI / 180, a = az * Math.PI / 180;
  TOD.sun = [az, el];
  TOD.sv[0] = Math.cos(e) * Math.sin(a); TOD.sv[1] = Math.cos(e) * Math.cos(a); TOD.sv[2] = Math.sin(e);
  // the moon rides opposite the sun; it lights the night
  const mel = cl(-el * 1.2 + 6, 8, 58) * Math.PI / 180, ma = a + Math.PI;
  TOD.mv[0] = Math.cos(mel) * Math.sin(ma); TOD.mv[1] = Math.cos(mel) * Math.cos(ma); TOD.mv[2] = Math.sin(mel);
  if (el > -4) setSun(az, Math.max(el, 3)); else setSun((az + 180) % 360, 42);
  if (el <= -4) SUNUP = 0;
  lightTerms();
  // when the sun is low the horizon away from it goes lavender
  TOD.low = cl(1 - Math.abs(el - 1) / 11, 0, 1) * (TOD.sky === 'gloom' ? 0.2 : 1);
  TOD.hza[0] = HZ[0] + (150 - HZ[0]) * 0.75; TOD.hza[1] = HZ[1] + (134 - HZ[1]) * 0.75; TOD.hza[2] = HZ[2] + (176 - HZ[2]) * 0.75;
  // shadows: a direction and a length, in steps, so the ground is repainted only now and then
  if (el > 2.5 && TOD.sky !== 'gloom') {
    const len = Math.min(8, 1 / Math.tan(Math.max(el, 7) * Math.PI / 180)), qa = Math.round(az / 5) * 5, ql = Math.round(Math.log(len) / 0.14);
    TOD.shadow = qa + ':' + ql; TOD.sk = Math.exp(ql * 0.14);
    TOD.sux = -Math.sin(qa * Math.PI / 180); TOD.suy = -Math.cos(qa * Math.PI / 180);
  } else TOD.shadow = '';
  TOD.applied = TOD.h; TOD.appliedSky = TOD.sky;
}
/* advance the clock: an hour of daylight takes about 75 seconds, an hour of night about 25 */
function tickTime(dt) {
  if (TOD.mode === 'auto') TOD.h = (TOD.h + dt / (TOD.sun[1] > -6 ? 75 : 25)) % 24;
  else if (TOD.mode === 'live') {
    try {
      const p = new Intl.DateTimeFormat('en-US', {timeZone: 'America/Los_Angeles', hour12: false, hour: 'numeric', minute: 'numeric'}).formatToParts(new Date());
      TOD.h = (+p.find((q) => q.type === 'hour').value % 24) + +p.find((q) => q.type === 'minute').value / 60;
    } catch (e) { TOD.mode = 'auto'; }
  }
  if (Math.abs(TOD.h - TOD.applied) > 0.012 || TOD.sky !== TOD.appliedSky) applyTime();
}
function setTime(mode) {
  TOD.mode = TIMES[mode] !== undefined || mode === 'live' ? mode : 'auto';
  if (TIMES[mode] !== undefined) TOD.h = TIMES[mode];
  tickTime(0); applyTime(); skyAll = true; saveMood();
}
function setSky(name) { if (SKIES[name]) { TOD.sky = name; applyTime(); skyAll = true; saveMood(); } }
function saveMood() { try { localStorage.setItem('doomview-la-mood', JSON.stringify({time: TOD.mode, sky: TOD.sky})); } catch (e) { /* storage blocked */ } }
function clockText() { const h = Math.floor(TOD.h), m = Math.floor((TOD.h - h) * 60); return ((h + 11) % 12 + 1) + ':' + (m < 10 ? '0' : '') + m + (h < 12 ? ' am' : ' pm'); }

/* the panorama */
let skyDen = null, skyCol = 0, skyAll = true, waveT = 0;
const SKC = new Float32Array(SKW), SKS = new Float32Array(SKW), SKCE = new Float32Array(SKH), SKSE = new Float32Array(SKH), SKT = new Float32Array(SKH), SKT2 = new Float32Array(SKH), SKF = new Float32Array(SKH);
for (let c = 0; c < SKW; c++) { const a = (c + 0.5) / SKW * 2 * Math.PI; SKC[c] = Math.cos(a); SKS[c] = Math.sin(a); }
for (let r = 0; r < SKH; r++) {
  const el = (r + 0.5) / SKH * Math.PI / 2, u = Math.min(1, el / (Math.PI / 3));
  SKCE[r] = Math.cos(el); SKSE[r] = Math.sin(el); SKT[r] = Math.pow(u, 0.55); SKT2[r] = u * u;
  SKF[r] = cl((el * 180 / Math.PI - 7.8) / 6, 0, 1);      // the cloud deck fades out before its far edge blurs
}
// a far bank of cloud along parts of the horizon: its height in rows, by compass direction
const SKB = new Float32Array(SKW);
function vnoise(x, y) {
  const xi = Math.floor(x), yi = Math.floor(y), fx = x - xi, fy = y - yi, u = fx * fx * (3 - 2 * fx), v = fy * fy * (3 - 2 * fy);
  const a = hsh(xi, yi), b = hsh(xi + 1, yi), c = hsh(xi, yi + 1), d = hsh(xi + 1, yi + 1);
  return (a + (b - a) * u) * (1 - v) + (c + (d - c) * u) * v;
}
function skyNoise() {
  skyDen = new Uint8Array(SKW * SKH);
  for (let c = 0; c < SKW; c++) {
    const n = vnoise(SKC[c] * 3.1 + 10.3, SKS[c] * 3.1 + 4.7) * 0.6 + vnoise(SKC[c] * 9.7 + 2.2, SKS[c] * 9.7 + 8.8) * 0.28 + vnoise(SKC[c] * 31 + 5, SKS[c] * 31 + 1) * 0.12;
    SKB[c] = Math.max(0, n - 0.46) * 42;
  }
  for (let r = 0; r < SKH; r++) {
    const el = Math.max((r + 0.5) / SKH * Math.PI / 2, 0.04), d = Math.min(7.5, 1 / Math.tan(el)) * 1.9;
    for (let c = 0; c < SKW; c++) {
      const x = d * SKC[c] + 31.4, y = d * SKS[c] + 17.9;
      let n = 0, amp = 0.5, f = 1;
      for (let o = 0; o < 4; o++) { n += amp * vnoise(x * f, y * f * 1.25); amp *= 0.5; f *= 2.03; }
      skyDen[c * SKH + r] = cl(n / 0.9375 * 255, 0, 255);
    }
  }
}
function skyBake(c0, c1) {
  const S = TOD.sv, Mv = TOD.mv, low = TOD.low, gl = TOD.glow, lit = TOD.cl, drk = TOD.cd, th = TOD.cloud, nk = NIGHTK, dsc = TOD.disc;
  const starK = nk > 0.15 ? (0.0016 + 0.009 * TOD.dark) * nk : 0, sh = Math.hypot(S[0], S[1]) || 1;
  const rot = Math.floor(performance.now() / 2400) % SKW, sunOut = S[2] > -0.035, bankK = TOD.sky === 'clear' ? 0.35 : TOD.sky === 'gloom' ? 2.2 : 1;
  for (let c = c0; c < c1; c++) {
    const ca = SKC[c], sa = SKS[c], hs = ca * S[0] + sa * S[1], hm = ca * Mv[0] + sa * Mv[1];
    const w = low * (0.5 - 0.5 * hs / sh);
    const hr = HZ[0] + (TOD.hza[0] - HZ[0]) * w, hg = HZ[1] + (TOD.hza[1] - HZ[1]) * w, hb = HZ[2] + (TOD.hza[2] - HZ[2]) * w;
    const dc = (c + rot) & (SKW - 1), bank = SKB[dc] * bankK;
    for (let r = 0; r < SKH; r++) {
      const ce = SKCE[r], se = SKSE[r], t = SKT[r], t2 = SKT2[r];
      let R = hr + (SKYC[0] - hr) * t + (SKYTOP[0] - SKYC[0]) * t2, G = hg + (SKYC[1] - hg) * t + (SKYTOP[1] - SKYC[1]) * t2, B = hb + (SKYC[2] - hb) * t + (SKYTOP[2] - SKYC[2]) * t2;
      const cg = ce * hs + se * S[2];
      if (cg > 0) { const c2 = cg * cg, c4 = c2 * c2, c16 = c4 * c4 * c4 * c4, g = c4 * 0.3 + c16 * c16 * 0.7; R += gl[0] * g; G += gl[1] * g; B += gl[2] * g; }
      if (starK > 0 && r > 5 && hsh(c * 3 + 11, r * 7 + 5) < starK) { const v = (100 + 155 * hsh(c, r)) * nk; if (v > R) { R = v; G = v; B = v * (0.86 + 0.28 * hsh(r, c)); } }
      if (sunOut && cg > 0.99962) { const k = cg > 0.99986 ? 1 : (cg - 0.99962) / 0.00024; R += (dsc[0] - R) * k; G += (dsc[1] - G) * k; B += (dsc[2] - B) * k; }
      if (nk > 0.1) { const cm = ce * hm + se * Mv[2]; if (cm > 0.99976) { const v = (232 - 30 * hsh(c >> 1, r >> 1)) * nk; R = Math.max(R, v); G = Math.max(G, v); B = Math.max(B, v * 0.93); } }
      if (r < bank) {      // the far bank: soft-topped, greyed by the haze
        const a = Math.min(1, (bank - r) / 2.2) * 0.8;
        R += ((lit[0] * 0.6 + drk[0] * 0.4) * 0.72 + hr * 0.28 - R) * a; G += ((lit[1] * 0.6 + drk[1] * 0.4) * 0.72 + hg * 0.28 - G) * a; B += ((lit[2] * 0.6 + drk[2] * 0.4) * 0.72 + hb * 0.28 - B) * a;
      }
      const n = skyDen[dc * SKH + r] / 255;
      if (n > th) {
        let a = (n - th) / 0.1; if (a > 1) a = 1; a *= SKF[r];
        const s = cl((n - th - 0.02) / 0.26, 0, 1);
        R += (lit[0] + (drk[0] - lit[0]) * s - R) * a; G += (lit[1] + (drk[1] - lit[1]) * s - G) * a; B += (lit[2] + (drk[2] - lit[2]) * s - B) * a;
      }
      skyTex[c * SKH + r] = pk(R > 255 ? 255 : R | 0, G > 255 ? 255 : G | 0, B > 255 ? 255 : B | 0);
    }
  }
}
let skyAt = 0;
function skyStep() {
  if (!skyDen) skyNoise();
  if (skyAll) { skyBake(0, SKW); skyAll = false; skyAt = performance.now(); return; }
  // The sky is repainted a slice at a time. By day it changes slowly and a pass every four seconds will do. With
  // the clock running and the sun low it changes by the second: a slow pass then leaves one side of the sky a
  // different colour from the other, and the slower the machine the wider the difference (it used to be four
  // columns a frame whatever the frame rate). So the pass is timed, not counted, and is quick when the light is going.
  const now = performance.now(), dt = Math.min(0.25, (now - skyAt) / 1000);
  skyAt = now;
  const pass = TOD.mode === 'auto' && TOD.sun[1] < 12 ? 0.5 : 4;      // seconds for the whole sky
  const n = Math.max(4, Math.min(SKW, Math.ceil(SKW * dt / pass)));
  const end = skyCol + n;
  skyBake(skyCol, Math.min(SKW, end));
  if (end > SKW) skyBake(0, end - SKW);
  skyCol = end % SKW;
}

/* shadows: buildings and trees throw them along the sun's direction onto the ground raster. Each ground cell
   keeps two shadow bits; a tile is repainted into the idle bit a little each frame, then the bits swap. */
const SHD = {era: null, job: null, cap: 110};
const shX = new Float64Array(4096), shI = new Float64Array(256);
function fillBits(g, bit, ne) {           // even-odd fill of the edges in shX (ax, ay, bx, by in raster cells)
  let ylo = 1e9, yhi = -1e9;
  for (let k = 0; k < ne; k++) { const a = shX[4 * k + 1], b = shX[4 * k + 3]; if (a < ylo) ylo = a; if (b < ylo) ylo = b; if (a > yhi) yhi = a; if (b > yhi) yhi = b; }
  ylo = Math.max(0, Math.floor(ylo)); yhi = Math.min(GN - 1, Math.ceil(yhi));
  for (let y = ylo; y <= yhi; y++) {
    const yc = y + 0.5;
    let ni = 0;
    for (let k = 0; k < ne; k++) {
      const y1 = shX[4 * k + 1], y2 = shX[4 * k + 3];
      if ((y1 <= yc) === (y2 <= yc)) continue;
      if (ni < 256) shI[ni++] = shX[4 * k] + (yc - y1) * (shX[4 * k + 2] - shX[4 * k]) / (y2 - y1);
    }
    if (ni < 2) continue;
    for (let i = 1; i < ni; i++) { const v = shI[i]; let j = i - 1; while (j >= 0 && shI[j] > v) { shI[j + 1] = shI[j]; j--; } shI[j + 1] = v; }
    const row = y * GN;
    for (let k = 0; k + 1 < ni; k += 2) {
      let xa = Math.ceil(shI[k] - 0.5), xb = Math.floor(shI[k + 1] - 0.5);
      if (xa < 0) xa = 0; if (xb > GN - 1) xb = GN - 1;
      for (let x = xa; x <= xb; x++) g[row + x] |= bit;
    }
  }
}
/* building b of tile S, cast into tile T's raster */
function castBuilding(T, S, b, bit) {
  const s0 = S.bs0[b], s1 = S.bs1[b], ne = s1 - s0;
  if (ne < 3 || ne > 1000) return;
  const h = S.bh[b], m = S.bmin[b];
  let l1 = h * TOD.sk, l0 = m * TOD.sk;
  if (l1 > SHD.cap) { l0 = Math.max(0, l0 - (l1 - SHD.cap)); l1 = SHD.cap; }
  if (l1 < 0.8) return;
  const ux = TOD.sux, uy = TOD.suy, ox = ux * l1, oy = uy * l1, px0 = ux * l0, py0 = uy * l0;
  let x0 = 1e9, y0 = 1e9, x1 = -1e9, y1 = -1e9;
  for (let k = s0; k < s1; k++) { const x = S.ax[k], y = S.ay[k]; if (x < x0) x0 = x; if (x > x1) x1 = x; if (y < y0) y0 = y; if (y > y1) y1 = y; }
  if (Math.max(x1, x1 + ox) < T.x0 || Math.min(x0, x0 + ox) > T.x0 + TILE || Math.max(y1, y1 + oy) < T.y0 || Math.min(y0, y0 + oy) > T.y0 + TILE) return;
  const g = T.ground, tx = T.x0, ty = T.y0;
  // the roof's outline, moved along the shadow
  for (let k = s0, e = 0; k < s1; k++, e += 4) { shX[e] = (S.ax[k] + ox - tx) * 2; shX[e + 1] = (S.ay[k] + oy - ty) * 2; shX[e + 2] = (S.bx[k] + ox - tx) * 2; shX[e + 3] = (S.by[k] + oy - ty) * 2; }
  fillBits(g, bit, ne);
  if (m > 0.3) {       // a raised part: its underside's outline too
    for (let k = s0, e = 0; k < s1; k++, e += 4) { shX[e] = (S.ax[k] + px0 - tx) * 2; shX[e + 1] = (S.ay[k] + py0 - ty) * 2; shX[e + 2] = (S.bx[k] + px0 - tx) * 2; shX[e + 3] = (S.by[k] + py0 - ty) * 2; }
    fillBits(g, bit, ne);
  }
  // the walls that face away from the sun sweep the rest
  for (let k = s0; k < s1; k++) {
    if (S.nx[k] * ux + S.ny[k] * uy <= 0) continue;
    const ax = (S.ax[k] - tx) * 2, ay = (S.ay[k] - ty) * 2, bx = (S.bx[k] - tx) * 2, by = (S.by[k] - ty) * 2, qx0 = px0 * 2, qy0 = py0 * 2, qx1 = ox * 2, qy1 = oy * 2;
    shX[0] = ax + qx0; shX[1] = ay + qy0; shX[2] = bx + qx0; shX[3] = by + qy0;
    shX[4] = bx + qx0; shX[5] = by + qy0; shX[6] = bx + qx1; shX[7] = by + qy1;
    shX[8] = bx + qx1; shX[9] = by + qy1; shX[10] = ax + qx1; shX[11] = ay + qy1;
    shX[12] = ax + qx1; shX[13] = ay + qy1; shX[14] = ax + qx0; shX[15] = ay + qy0;
    fillBits(g, bit, 4);
  }
}
function castTree(T, i, bit) {
  const tr = T.trees, x = tr[4 * i], y = tr[4 * i + 1], tb = tr[4 * i + 3], dc = (tb >> 2) * 0.5 || 5, type = tb & 3;
  const ht = type === 0 ? 13 : type === 2 ? cl(1.7 * dc + 2, 6, 30) : cl(1.15 * dc + 1.8, 4, 24), rad = type === 0 ? 1.7 : Math.max(1.3, dc * 0.46);
  const g = T.ground, long = TOD.sk > 1.6 ? 2 : 1;
  for (let q = 0; q < long; q++) {
    const L = Math.min(SHD.cap, ht * (q ? 0.95 : 0.7) * TOD.sk), cx = (x + TOD.sux * L - T.x0) * 2, cy = (y + TOD.suy * L - T.y0) * 2, r = rad * 2 * (q ? 0.8 : 1);
    const ya = Math.max(0, Math.ceil(cy - r)), yb = Math.min(GN - 1, Math.floor(cy + r));
    for (let yy = ya; yy <= yb; yy++) {
      const dx = Math.sqrt(r * r - (yy - cy) * (yy - cy)), xa = Math.max(0, Math.ceil(cx - dx)), xb = Math.min(GN - 1, Math.floor(cx + dx)), row = yy * GN;
      for (let xx = xa; xx <= xb; xx++) g[row + xx] |= bit;
    }
  }
}
function nbMask(T) {      // which of a tile's eight neighbours are loaded
  let m = 0, k = 0;
  for (let j = -1; j <= 1; j++) for (let i = -1; i <= 1; i++, k++) { const S = tileAt(T.tx + i, T.ty + j); if (S && !S.void) m |= 1 << k; }
  return m;
}
function shadowTick(budget) {
  if (!world.grid) return;
  const era = TOD.shadow, t0 = performance.now();
  if (era !== SHD.era) { SHD.era = era; SHD.job = null; }
  for (let guard = 0; guard < 40; guard++) {
    let J = SHD.job;
    if (J && world.grid[J.T.ty * world.NTX + J.T.tx] !== J.T) J = SHD.job = null;       // the tile left while we worked
    if (!J) {
      // the nearest loaded tile whose shadows are out of date. Shadows cross tile edges, so a tile next to you is
      // also out of date when a neighbour has arrived since it was painted
      const ptx = Math.floor(P.x / TILE), pty = Math.floor(P.y / TILE);
      let best = null, bd = 1e18;
      for (let ty = pty - 4; ty <= pty + 4; ty++) for (let tx = ptx - 4; tx <= ptx + 4; tx++) {
        const T = tileAt(tx, ty);
        if (!T || T.void) continue;
        const d = (tx - ptx) * (tx - ptx) + (ty - pty) * (ty - pty);
        if (T.shEra === era && (!era || d > 2 || T.shNb === nbMask(T))) continue;
        if (d < bd) { bd = d; best = T; }
      }
      if (!best) return;
      if (!era) { best.shBit = 0; best.shEra = era; continue; }
      const bit = best.shBit === 64 ? 128 : 64, src = [];
      for (let j = -1; j <= 1; j++) for (let i = -1; i <= 1; i++) { const S = tileAt(best.tx + i, best.ty + j); if (S && !S.void && S.ns) src.push(S); }
      J = SHD.job = {T: best, bit, src, phase: 0, at: 0, si: 0, nb: nbMask(best)};
    }
    const T = J.T, g = T.ground;
    if (J.phase === 0) {             // wipe the idle bit
      const keep = ~J.bit & 255, end = Math.min(g.length, J.at + 250000);
      for (let k = J.at; k < end; k++) g[k] &= keep;
      J.at = end;
      if (end >= g.length) { J.phase = 1; J.at = 0; }
    } else if (J.phase === 1) {      // buildings, this tile's and its neighbours'
      const S = J.src[J.si];
      if (!S) { J.phase = 2; J.at = 0; }
      else {
        const end = Math.min(S.nb, J.at + 24);
        for (let b = J.at; b < end; b++) if ((S.bkind[b] & 15) !== 12) castBuilding(T, S, b, J.bit);
        J.at = end;
        if (end >= S.nb) { J.si++; J.at = 0; }
      }
    } else if (J.phase === 2) {      // trees
      const end = Math.min(T.nt, J.at + 160);
      for (let i = J.at; i < end; i++) castTree(T, i, J.bit);
      J.at = end;
      if (end >= T.nt) { T.shBit = J.bit; T.shEra = era; T.shNb = J.nb; SHD.job = null; }
    }
    if (performance.now() - t0 > budget) return;
  }
}

/* ------------------------------------------------------------------ frame */
function render() {
  const t0 = performance.now();
  if (SHOW) { showDraw(); ctx.putImageData(img, 0, 0); return; }
  if (RIDE && RIDE.tunnel) { drawTunnel(RIDE); ctx.putImageData(img, 0, 0); return; }
  let ca = P.a, cp = P.pitch;
  if (FX.quake > 0) { const k = Math.min(1, FX.quake / 2); ca += (Math.random() - 0.5) * 0.025 * k; cp += (Math.random() - 0.5) * 7 * k; }
  hor = H / 2 + cp;
  sigT = performance.now() / 1000;
  eye = eyeZ + Math.sin(bobPh) * bobAmp;
  PX = P.x; PY = P.y;
  // from high in the air the haze thins, or the whole county would be one grey
  FOGD = SOAR.on || (RIDE && RIDE.air) ? FOGD0 * (1 + Math.min(4, Math.max(0, eyeZ - groundZ(PX, PY) - 60) / 250)) : FOGD0;
  if (selfie) {   // the phone at arm's length, looking back at you
    PX = P.x + Math.cos(P.a) * 2.4; PY = P.y + Math.sin(P.a) * 2.4; ca = P.a + Math.PI;
    eye = Math.max(eyeZ - 0.12, groundZ(PX, PY) + 1.2);
  }
  const dx = Math.cos(ca), dy = Math.sin(ca), rx = dy, ry = -dx;
  // the sky: each screen row's row of the panorama (by elevation) and each column's column (by compass direction)
  skyStep();
  for (let y = 0; y < H; y++) { const el = Math.atan((hor - y) / F); skyV[y] = el <= 0 ? 0 : Math.min(SKH - 1, (el * SKH / (Math.PI / 2)) | 0); }
  for (let x = 0; x < W; x++) { const a = (ca - Math.atan(TH * (2 * (x + 0.5) / W - 1))) / (2 * Math.PI); skyU[x] = (Math.floor((a - Math.floor(a)) * SKW) & (SKW - 1)) * SKH; }
  depth.fill(Infinity);
  ceilFind();
  for (let x = 0; x < W; x++) castColumn(x, dx, dy, rx, ry);
  drawPlanarProps(dx, dy, rx, ry);
  drawSprites(dx, dy, rx, ry);
  drawPlanes(dx, dy, rx, ry);
  if (RIDE && RIDE.draw) RIDE.draw();
  if (BINO.on) binoMask();
  meltDraw();
  ctx.putImageData(img, 0, 0);
  stats.renderMs = stats.renderMs * 0.9 + (performance.now() - t0) * 0.1;
  stats.lastRenderMs = performance.now() - t0;
}

/* ------------------------------------------------------------------ streaming */
function tileKey(tx, ty) { return tx * 65536 + ty; }
function distToTile(tx, ty) {
  const x0 = tx * TILE, y0 = ty * TILE;
  const dx = PX < x0 ? x0 - PX : PX > x0 + TILE ? PX - x0 - TILE : 0, dy = PY < y0 ? y0 - PY : PY > y0 + TILE ? PY - y0 - TILE : 0;
  return Math.hypot(dx, dy);
}
let lastStream = 0;
function stream(force) {
  if (!world.manifest || !worker) return;
  PX = P.x; PY = P.y;
  if (!force && ++lastStream % 8) return;
  const want = [];
  const r = PREFETCH_R, tx0 = Math.floor((PX - r) / TILE), tx1 = Math.floor((PX + r) / TILE), ty0 = Math.floor((PY - r) / TILE), ty1 = Math.floor((PY + r) / TILE);
  for (let ty = ty0; ty <= ty1; ty++) for (let tx = tx0; tx <= tx1; tx++) {
    if (tx < 0 || ty < 0 || tx >= world.NTX || ty >= world.NTY) continue;
    const d = distToTile(tx, ty);
    if (d > r) continue;
    const T = world.grid[ty * world.NTX + tx];
    if (T) { T.used = tick; continue; }
    const key = tileKey(tx, ty);
    if (world.pending.has(key)) continue;
    want.push([d, key]);
  }
  if (want.length) {
    want.sort((a, b) => a[0] - b[0]);
    const keys = want.map((w) => w[1]);
    for (const k of keys) world.pending.set(k, tick);
    worker.post({t: 'need', keys});
  }
  // evict far, least recently used tiles
  if (world.count > MAX_TILES) {
    const loaded = [];
    for (let k = 0; k < world.grid.length; k++) { const T = world.grid[k]; if (T && !T.void && !T.dev) loaded.push(T); }
    loaded.sort((a, b) => a.used - b.used);
    for (const T of loaded) {
      if (world.count <= MAX_TILES) break;
      if (distToTile(T.tx, T.ty) < KEEP_R || nearMapCentre(T)) continue;
      world.grid[T.ty * world.NTX + T.tx] = undefined; world.count--;
    }
  }
}
function missingWithin(r) {
  let miss = 0;
  const tx0 = Math.floor((P.x - r) / TILE), tx1 = Math.floor((P.x + r) / TILE), ty0 = Math.floor((P.y - r) / TILE), ty1 = Math.floor((P.y + r) / TILE);
  for (let ty = ty0; ty <= ty1; ty++) for (let tx = tx0; tx <= tx1; tx++) {
    if (tx < 0 || ty < 0 || tx >= world.NTX || ty >= world.NTY) continue;
    if (distToTile(tx, ty) <= r && !world.grid[ty * world.NTX + tx]) miss++;
  }
  return miss;
}
const rec = {on: false, frames: [], arrivals: []};
function onTile(T) {
  world.pending.delete(T.key);
  if (rec.on) rec.arrivals.push({key: T.key, d: Math.round(distToTile(T.tx, T.ty)), t: performance.now()});
  const idx = T.ty * world.NTX + T.tx;
  const had = world.grid[idx];
  if (had && had.dev && !T.dev) return;
  T.seen = new Int32Array(T.ns);
  T.used = tick;
  T.shBit = 0; T.shEra = null; T.shNb = 0;
  styleBuildings(T);
  if (!had || had.void) world.count++;
  world.grid[idx] = T;
  stats.tilesLoaded++;
  if (T.zmax > world.zmaxNear) world.zmaxNear = T.zmax;
}

/* ------------------------------------------------------------------ worker plumbing */
let worker = null;
function startWorker(onmsg) {
  const viaThread = () => {
    const h = self.DVWorker((m) => setTimeout(() => onmsg(m), 0));
    return {post: (m) => setTimeout(() => h(m), 0), kind: 'main thread'};
  };
  return new Promise((resolve) => {
    let w;
    try { w = new Worker('worker.js'); } catch (e) { resolve(fallback()); return; }
    let ok = false;
    const timer = setTimeout(() => { if (!ok) { try { w.terminate(); } catch (e) { /* noop */ } resolve(fallback()); } }, 4000);
    w.onmessage = (e) => { if (!ok) { ok = true; clearTimeout(timer); resolve({post: (m) => w.postMessage(m), kind: 'worker'}); } onmsg(e.data); };
    w.onerror = () => { if (!ok) { clearTimeout(timer); resolve(fallback()); } };
    w.postMessage({t: 'ping'});
    function fallback() {
      if (self.DVWorker) return viaThread();
      const s = document.createElement('script');
      s.src = 'worker.js';
      return new Promise((res) => { s.onload = () => res(viaThread()); document.head.appendChild(s); });
    }
  });
}
function onWorker(m) {
  if (m.t === 'tile') onTile(m.tile);
  else if (m.t === 'void' || m.t === 'fail') {
    world.pending.delete(m.key);
    const tx = Math.floor(m.key / 65536), ty = m.key % 65536;
    if (tx < world.NTX && ty < world.NTY && !world.grid[ty * world.NTX + tx]) world.grid[ty * world.NTX + tx] = VOID;
    if (m.t === 'fail') { stats.errors.push(m.msg); console.error('tile', tx, ty, m.msg); }
  } else if (m.t === 'progress') { stats.bytes = m.got; stats.pendingBytes = m.pending; stats.progressLabel = m.label; }
  else if (m.t === 'ready') { GP = m.palette; world.gcodes = m.codes; }
  else if (m.t === 'far') { world.far = m; if (!eyeReady) snapEye(); }
  else if (m.t === 'sky') { m.sky.seen = new Int32Array(m.sky.ns); world.sky = m.sky; }
  else if (m.t === 'error') { stats.errors.push(m.msg); console.error(m.msg); }
  else if (m.t === 'devdone') { msg('Loaded ' + m.n + ' tiles from the pasted data.'); }
}

/* ------------------------------------------------------------------ collision */
function blocked(x, y, r) {
  const cx = Math.floor(x / CELL), cy = Math.floor(y / CELL);
  const footZ = eyeZ - EYE;
  for (let j = cy - 1; j <= cy + 1; j++) for (let i = cx - 1; i <= cx + 1; i++) {
    const tx = Math.floor(i / CELLS), ty = Math.floor(j / CELLS), T = tileAt(tx, ty);
    if (!T || T.void || !T.ns) continue;
    const c = (j - ty * CELLS) * CELLS + (i - tx * CELLS);
    for (let q = T.gs[c]; q < T.gs[c + 1]; q++) {
      const s = T.gi[q], b = T.sb[s];
      if ((T.bkind[b] & 15) === 11 || T.bmin[b] > 2.2 || T.bbase[b] + T.bh[b] < footZ + 0.4 || T.bbase[b] > footZ + 2.5) continue;
      if (T.bsty[b] === 23 && T.bbase[b] + T.bh[b] <= footZ + SEATSTEP) continue;
      if (segDist(x, y, T.ax[s], T.ay[s], T.bx[s], T.by[s]) < r) return true;
    }
  }
  return false;
}
function segDist(px_, py_, ax_, ay_, bx_, by_) {
  const ex = bx_ - ax_, ey = by_ - ay_, l2 = ex * ex + ey * ey;
  let t = l2 ? ((px_ - ax_) * ex + (py_ - ay_) * ey) / l2 : 0;
  t = cl(t, 0, 1);
  return Math.hypot(px_ - ax_ - t * ex, py_ - ay_ - t * ey);
}
/* Bridge and pier decks, and rows of stadium seats: the highest top under a point that is within a step of
   the feet. A row of seats that stands on the ground is solid, so whoever is inside its outline is on top of
   it; a row that hangs (an upper deck's lip, the roof of a walkway) can also be walked under. deckT and deckB
   say which part was chosen. */
const SEATSTEP = 2.3;
let deckT = null, deckB = -1;
function deckTop(x, y, footZ, any) {
  deckT = null; deckB = -1;
  const T = tileAt(Math.floor(x / TILE), Math.floor(y / TILE));
  if (!T || T.void || !T.decks || !T.decks.length) return null;
  const D = T.decks;
  let best = null;
  for (let k = 0; k < D.length; k += 5) {
    if (x < D[k + 1] || x > D[k + 3] || y < D[k + 2] || y > D[k + 4]) continue;
    const b = D[k];
    let inside = false;
    for (let q = T.bs0[b]; q < T.bs1[b]; q++) {
      const ay = T.ay[q], by = T.by[q];
      if ((ay > y) !== (by > y) && x < T.ax[q] + (y - ay) * (T.bx[q] - T.ax[q]) / (by - ay)) inside = !inside;
    }
    if (!inside) continue;
    const top = T.bbase[b] + T.bh[b];
    const ok = any || ((T.bkind[b] & 15) === 11 ? top <= footZ + 1.3 && top > footZ - 6 : T.bmin[b] <= 2.2 || top <= footZ + SEATSTEP);
    if (ok && (best === null || top > best)) { best = top; deckT = T; deckB = b; }
  }
  return best;
}
// the part underfoot, for the renderer: its top is drawn from the feet outward
let standT = null, standB = -1, standZ = 0;
function standOn(dk) { if (dk !== null && deckT) { standT = deckT; standB = deckB; standZ = dk; } else standT = null; }
let onDeck = false;
function insideBuilding(x, y) {
  // Which footprints could hold the point: any with a wall in the point's row of cells. Each is then tested
  // whole, against all of its walls. (Counting crossings along the row alone goes wrong for a building that
  // runs on past the tile's edge, a mall say: its far wall is not in this tile's cells.)
  const T = tileAt(Math.floor(x / TILE), Math.floor(y / TILE));
  if (!T || T.void || !T.ns) return false;
  const row = (Math.floor(y / CELL) - T.ty * CELLS) * CELLS, seen = new Set();
  for (let cc = row; cc < row + CELLS; cc++) for (let q = T.gs[cc]; q < T.gs[cc + 1]; q++) {
    const b = T.sb[T.gi[q]];
    if (seen.has(b)) continue;
    seen.add(b);
    if (T.bmin[b] >= 2.2) continue;
    let inside = false;
    for (let k = T.bs0[b]; k < T.bs1[b]; k++) {
      const ay = T.ay[k], by = T.by[k];
      if ((ay > y) !== (by > y) && x < T.ax[k] + (y - ay) * (T.bx[k] - T.ax[k]) / (by - ay)) inside = !inside;
    }
    if (inside) return true;
  }
  return false;
}
function freeSpot(x, y) {
  if (!blocked(x, y, 0.5) && !insideBuilding(x, y)) return [x, y];
  for (let r = 2; r <= 160; r += 2) {
    const n = Math.max(8, Math.round(r * 1.5));
    for (let k = 0; k < n; k++) {
      const a = k / n * 2 * Math.PI, qx = x + Math.cos(a) * r, qy = y + Math.sin(a) * r;
      if (!blocked(qx, qy, 0.5) && !insideBuilding(qx, qy)) return [qx, qy];
    }
  }
  return [x, y];
}

/* ------------------------------------------------------------------ HUD */
const DIRS = ['N', 'NE', 'E', 'SE', 'S', 'SW', 'W', 'NW'];
function nearestRoad() {
  let best = null, bd = 24;
  for (let ty = Math.floor((P.y - 30) / TILE); ty <= Math.floor((P.y + 30) / TILE); ty++)
    for (let tx = Math.floor((P.x - 30) / TILE); tx <= Math.floor((P.x + 30) / TILE); tx++) {
      const T = tileAt(tx, ty);
      if (!T || T.void || !T.nr) continue;
      const lx = Math.floor((P.x - T.x0) / 50), ly = Math.floor((P.y - T.y0) / 50);
      if (lx < 0 || ly < 0 || lx > 9 || ly > 9) continue;
      const c = ly * 10 + lx;
      for (let q = T.rgs[c]; q < T.rgs[c + 1]; q++) {
        const k = T.rseg[2 * q], i = T.rseg[2 * q + 1], kind = T.rkind[i];
        if (kind >= 30 || ((T.rflags[i] & 2) !== 0) !== onDeck) continue;
        const veh = kind < 20, d = segDist(P.x, P.y, T.rxy[2 * k], T.rxy[2 * k + 1], T.rxy[2 * k + 2], T.rxy[2 * k + 3]);
        const lim = veh ? T.rw[i] / 2 + 6 : T.rw[i] / 2 + 2, score = d - (veh ? 2 : 0) - (T.rname[i] >= 0 ? 1.5 : 0);
        if (d < lim && score < bd) { bd = score; best = {T, i, veh}; }
      }
    }
  return best;
}
const KINDNAME = {1: 'Freeway', 2: 'Highway', 3: 'Avenue', 4: 'Street', 5: 'Street', 6: 'Street', 7: 'Service road', 8: 'Street', 9: 'Fire road',
  20: 'Plaza', 21: 'Footpath', 22: 'Trail', 23: 'Bike path', 24: 'Steps', 25: 'Crosswalk', 26: 'Sidewalk'};
function hud() {
  const r = nearestRoad();
  if (r) {
    const nm = r.T.rname[r.i] >= 0 ? r.T.names[r.T.rname[r.i]] : (KINDNAME[r.T.rkind[r.i]] || 'Unnamed road');
    $('st').textContent = nm;
  } else $('st').textContent = 'Off street';
  const ll = UTM.inv(P.x + world.manifest.origin[0], P.y + world.manifest.origin[1]);
  $('st2').textContent = place(P.x, P.y);
  const deg = ((90 - P.a * 180 / Math.PI) % 360 + 360) % 360;
  $('hd').textContent = DIRS[Math.round(deg / 45) % 8] + ' ' + Math.round(deg) + '°';
  $('hd2').textContent = ll[0].toFixed(5) + ', ' + ll[1].toFixed(5) + ' · ' + Math.round(eyeZ - EYE) + ' m';
  const c = W >> 1, T = hitTile[c];
  if (T && hitSeg[c] >= 0) {
    const b = T.sb[hitSeg[c]], name = T.bname[b] >= 0 ? T.names[T.bname[b]] : '', h = T.bh[b];
    $('ah').textContent = Math.round(hitT[c]) + ' m';
    // stadiums have stands, not floors: their parts just say whose they are
    const ls = T.bstyle_[b] - 100, stands = ls === 11 || ls === 14 || (ls >= 23 && ls <= 26) || (ls >= 27 && (T.bkind[b] & 32) !== 0);
    if (T.bstyle_[b] >= 200) {
      const sg = signAt(T, hitSeg[c], hitU[c]), yr = T.byear[b] ? T.byear[b] + 1800 : 0, parts = [];
      if (sg) parts.push(sg);
      if (name && name !== sg) parts.push(name);
      parts.push(LOOK_NAME[T.blook[b]] || 'Building');
      if (yr) parts.push('built ' + yr);
      if (h >= 20) parts.push(Math.round(h) + ' m');
      $('ah2').textContent = parts.join(' · ');
    } else $('ah2').textContent = stands && name ? name : (name ? name + ' · ' : '') + Math.round(h) + ' m tall, ~' + Math.max(1, Math.round((h - 1.5) / 3.5)) + ' floors';
  } else { $('ah').textContent = 'Open'; $('ah2').textContent = 'No building within ' + MAXD + ' m'; }
  $('bmood').textContent = clockText();
  const miss = missingWithin(150);
  const tag = $('tag');
  if (miss && stats.pendingBytes > 0) tag.textContent = 'Loading map ' + (stats.bytes / 1048576).toFixed(1) + ' MB…';
  else if (miss) tag.textContent = 'Loading map…';
  else tag.textContent = GAME && GAME.msg ? GAME.msg : place(P.x, P.y, true);
}
// the business on the face under the crosshair, or any on the same building
function signAt(T, seg, u) {
  if (!T.nsg) return '';
  for (let k = T.ssign[seg]; k >= 0; k = T.snext[k]) if (T.sgw[k] > 0 && Math.abs(u - T.sgu[k]) <= T.sgw[k] / 2 + 1) return T.names[T.sgname[k]];
  const b = T.sb[seg];
  for (let q = T.bs0[b]; q < T.bs1[b]; q++) for (let k = T.ssign[q]; k >= 0; k = T.snext[k]) if (T.sgw[k] > 0) return T.names[T.sgname[k]];
  return '';
}
let placesIdx = null, cities = null, regions = null;
function place(x, y, long) {
  let city = '';
  if (regions) {
    const i = Math.floor(x / regions.cell), j = Math.floor(y / regions.cell);
    if (i >= 0 && j >= 0 && i < regions.w && j < regions.h) { const id = regions.ids[j * regions.w + i]; if (id) city = regions.names[id - 1]; }
  }
  let nb = null, nbd = 1e18, tn = null, tnd = 1e18;
  if (cities) for (const p of cities) {
    const d = (p[1] - x) ** 2 + (p[2] - y) ** 2;
    if (p[3] === 3 && d < nbd && !/Council|Historic/.test(p[0])) { nbd = d; nb = p; }
    if (p[3] <= 1 && d < tnd) { tnd = d; tn = p; }
  }
  if (!city) city = tn && tnd < 4000 * 4000 ? tn[0] : 'Unincorporated LA County';
  if (nb && nbd < 1200 * 1200 && nb[0] !== city) return long ? nb[0] + ', ' + city : nb[0] + ' · ' + city;
  return city;
}
async function loadRegions() {
  const m = world.manifest.regions;
  if (!m) return;
  const u8 = await fetchBin(m.file);
  const dv = new DataView(u8.buffer, u8.byteOffset);
  regions = {w: dv.getUint16(4, true), h: dv.getUint16(6, true), cell: dv.getFloat32(8, true), ids: u8.subarray(12), names: m.names};
}

/* ------------------------------------------------------------------ binary files beside the page */
// The map's files are asked for afresh on every visit: a conditional request, which the host answers with
// "unchanged" when it is. A republished map then never hides behind a copy the browser kept.
function fresh(url) { return fetch(url, {cache: 'no-cache'}); }
const TD8 = new TextDecoder();
async function fetchBin(file) {
  // .wasm: bytes in a WebAssembly custom section (newer builds); .txt: base64; either may be up mid-republish
  let r = await fresh(world.base + file);
  if (!r.ok) {
    const alt = /\.txt$/.test(file) ? file.replace(/\.txt$/, '.wasm') : /\.wasm$/.test(file) ? file.replace(/\.wasm$/, '.txt') : null;
    if (alt) { const r2 = await fresh(world.base + alt); if (r2.ok) { r = r2; file = alt; } }
    if (!r.ok) throw new Error(file + ': ' + r.status);
  }
  let u8 = new Uint8Array(await r.arrayBuffer());
  if (/\.wasm$/.test(file)) {
    let p = 9;
    const uleb = () => { let v = 0, s = 0, b; do { b = u8[p++]; v += (b & 127) * Math.pow(2, s); s += 7; } while (b & 128); return v; };
    const size = uleb(), start = p, nl = uleb();
    p += nl;
    u8 = u8.subarray(p, start + size);
  } else if (/\.txt$/.test(file)) { const bin = atob(TD8.decode(u8)); u8 = new Uint8Array(bin.length); for (let i = 0; i < bin.length; i++) u8[i] = bin.charCodeAt(i); }
  if (u8[0] === 0x1f && u8[1] === 0x8b) u8 = new Uint8Array(await new Response(new Blob([u8]).stream().pipeThrough(new DecompressionStream('gzip'))).arrayBuffer());
  return u8;
}
// little-endian fields and LEB128 varints, as the pipeline writes them
function rdr(u8, p) {
  return {
    p,
    u32() { const v = (u8[this.p] | u8[this.p + 1] << 8 | u8[this.p + 2] << 16 | u8[this.p + 3] << 24) >>> 0; this.p += 4; return v; },
    vu() { let r = 0, s = 0, b; do { b = u8[this.p++]; r += (b & 127) * Math.pow(2, s); s += 7; } while (b & 128); return r; },
    vs() { const r = this.vu(); return r % 2 ? -(r + 1) / 2 : r / 2; },
    str() { const n = this.vu(), s = TD8.decode(u8.subarray(this.p, this.p + n)); this.p += n; return s; },
    bytes(n) { const v = u8.subarray(this.p, this.p + n); this.p += n; return v; }
  };
}

/* ------------------------------------------------------------------ map: county streets and relief */
let mapRoads = null, mapRoadsP = null;
function loadMapRoads() {
  if (mapRoadsP) return mapRoadsP;
  const m = world.manifest && world.manifest.mapRoads;
  if (!m) return Promise.resolve(null);
  mapRoadsP = fetchBin(m.file).then((u8) => {
    const R = rdr(u8, 4), nN = R.u32(), nL = R.u32(), names = [];
    for (let i = 0; i < nN; i++) names.push(shortStreet(R.str()));
    const kind = R.bytes(nL).slice(), name = new Int32Array(nL), off = new Uint32Array(nL + 1);
    for (let i = 0; i < nL; i++) name[i] = R.vu() - 1;
    for (let i = 0; i < nL; i++) off[i + 1] = off[i] + R.vu();
    const n = off[nL], xy = new Float32Array(n * 2), u = m.unit || 2;
    let x = 0, y = 0;
    for (let k = 0; k < n; k++) { x += R.vs(); y += R.vs(); xy[2 * k] = x * u; xy[2 * k + 1] = y * u; }
    const G = 2000, grid = new Map();
    for (let i = 0; i < nL; i++) {
      let x0 = 1e9, y0 = 1e9, x1 = -1e9, y1 = -1e9;
      for (let k = off[i]; k < off[i + 1]; k++) { const a = xy[2 * k], b = xy[2 * k + 1]; if (a < x0) x0 = a; if (a > x1) x1 = a; if (b < y0) y0 = b; if (b > y1) y1 = b; }
      for (let gy = Math.floor(y0 / G); gy <= Math.floor(y1 / G); gy++) for (let gx = Math.floor(x0 / G); gx <= Math.floor(x1 / G); gx++) {
        const key = gx * 4096 + gy; let l = grid.get(key); if (!l) grid.set(key, l = []); l.push(i);
      }
    }
    mapRoads = {names, kind, name, off, xy, grid, G, stamp: new Uint32Array(nL), tick: 0};
    return mapRoads;
  }).catch((e) => { console.warn('map roads', e); mapRoadsP = null; return null; });
  return mapRoadsP;
}
// "West Sunset Boulevard" -> "W Sunset Blvd": names that fit along a street on a phone
const SHORT = [[/\bBoulevard\b/g, 'Blvd'], [/\bAvenue\b/g, 'Ave'], [/\bStreet\b/g, 'St'], [/\bDrive\b/g, 'Dr'], [/\bRoad\b/g, 'Rd'],
  [/\bPlace\b/g, 'Pl'], [/\bLane\b/g, 'Ln'], [/\bCourt\b/g, 'Ct'], [/\bParkway\b/g, 'Pkwy'], [/\bHighway\b/g, 'Hwy'], [/\bFreeway\b/g, 'Fwy'],
  [/\bTerrace\b/g, 'Ter'], [/\bCircle\b/g, 'Cir'], [/^North\b/, 'N'], [/^South\b/, 'S'], [/^East\b/, 'E'], [/^West\b/, 'W']];
function shortStreet(s) { for (const [a, b] of SHORT) s = s.replace(a, b); return s; }

// shaded relief and land cover from the 100 m far grid, drawn once into an offscreen canvas
let reliefC = null;
function relief() {
  if (reliefC || !world.far || !world.far.cover) return reliefC;
  const Fd = world.far, nx = Fd.nx, ny = Fd.ny, z = Fd.z, cov = Fd.cover, st = Fd.step;
  const c = document.createElement('canvas'); c.width = nx; c.height = ny;
  const g = c.getContext('2d'), im = g.createImageData(nx, ny), d = new Uint32Array(im.data.buffer);
  const COV = [[22, 38, 60], [70, 66, 62], [60, 58, 55], [50, 52, 47], [46, 50, 38]];
  for (let j = 0; j < ny; j++) for (let i = 0; i < nx; i++) {
    const k = j * nx + i, zz = z[k];
    const gx = (z[i < nx - 1 ? k + 1 : k] - z[i > 0 ? k - 1 : k]) / (2 * st), gy = (z[j < ny - 1 ? k + nx : k] - z[j > 0 ? k - nx : k]) / (2 * st);
    const cv = cov[k];
    let col = COV[cv] || COV[4];
    if (cv === 4) { const t = Math.min(1, Math.max(0, zz / 1800)); col = [col[0] + 30 * t, col[1] + 10 * t, col[2] + 8 * t]; }
    const sh = cv === 0 ? 1 : Math.max(0.45, Math.min(1.5, 0.92 + (gx - gy) * 2.4));
    d[(ny - 1 - j) * nx + i] = pk(Math.min(255, col[0] * sh) | 0, Math.min(255, col[1] * sh) | 0, Math.min(255, col[2] * sh) | 0);
  }
  g.putImageData(im, 0, 0);
  reliefC = c;
  return c;
}

/* ------------------------------------------------------------------ map: view, gestures */
// centre in local metres, metres per CSS pixel; follow keeps you at the centre
const MAP = {cx: 0, cy: 0, mpp: 0.7, follow: true, gest: new Map(), pinch: null, lastStream: 0, ui: -1};
const MAP_MIN = 0.12, MAP_MAX = 180;
function mapZoom(f, sx, sy) {
  // zoom by f around a point on screen (CSS px from the view's top left), keeping that spot still
  const r = view.getBoundingClientRect();
  if (sx == null) { sx = r.width / 2; sy = r.height / 2; }
  const m0 = MAP.mpp, m1 = cl(m0 * f, MAP_MIN, MAP_MAX);
  if (m1 === m0) return;
  const wx = MAP.cx + (sx - r.width / 2) * m0, wy = MAP.cy - (sy - r.height / 2) * m0;
  if (sx !== r.width / 2 || sy !== r.height / 2) MAP.follow = false;
  MAP.mpp = m1;
  if (!MAP.follow) { MAP.cx = wx - (sx - r.width / 2) * m1; MAP.cy = wy + (sy - r.height / 2) * m1; }
}
function mapDown(e) {
  const r = view.getBoundingClientRect();
  MAP.gest.set(e.pointerId, {x: e.clientX - r.left, y: e.clientY - r.top, x0: e.clientX, y0: e.clientY});
  if (MAP.gest.size === 2) {
    const [a, b] = [...MAP.gest.values()];
    MAP.pinch = {d: Math.hypot(a.x - b.x, a.y - b.y) || 1, mpp: MAP.mpp};
  }
}
function mapMove(e) {
  const p = MAP.gest.get(e.pointerId);
  if (!p) return;
  const r = view.getBoundingClientRect(), x = e.clientX - r.left, y = e.clientY - r.top;
  if (MAP.gest.size === 1) {
    if (MAP.follow && Math.hypot(e.clientX - p.x0, e.clientY - p.y0) > 6) { MAP.follow = false; MAP.cx = P.x; MAP.cy = P.y; }
    if (!MAP.follow) { MAP.cx -= (x - p.x) * MAP.mpp; MAP.cy += (y - p.y) * MAP.mpp; }
    p.x = x; p.y = y;
  } else if (MAP.gest.size === 2 && MAP.pinch) {
    p.x = x; p.y = y;
    const [a, b] = [...MAP.gest.values()], d = Math.hypot(a.x - b.x, a.y - b.y) || 1;
    mapZoom(MAP.pinch.mpp * MAP.pinch.d / d / MAP.mpp, (a.x + b.x) / 2, (a.y + b.y) / 2);
  }
}
function mapUp(e) { MAP.gest.delete(e.pointerId); if (MAP.gest.size < 2) MAP.pinch = null; }
view.addEventListener('wheel', (e) => {
  if (!mapOn) return;
  e.preventDefault();
  const r = view.getBoundingClientRect();
  mapZoom(Math.exp(e.deltaY * (e.deltaMode === 1 ? 0.05 : 0.0018)), e.clientX - r.left, e.clientY - r.top);
}, {passive: false});
function mapGoHere() {
  const x = MAP.cx, y = MAP.cy;
  toggleMap();
  meltStart();
  P.x = x; P.y = y; P.pitch = 0; eyeReady = false;
  jumpTarget = {x, y, settled: false, t: performance.now(), fixed: false};
  MAP.follow = true;
  stream(true);
}
// tiles around the map's centre when you scroll away and zoom in, so the street map fills in
function streamAround(x, y, r) {
  if (!world.manifest || !worker) return;
  const want = [];
  for (let ty = Math.floor((y - r) / TILE); ty <= Math.floor((y + r) / TILE); ty++) for (let tx = Math.floor((x - r) / TILE); tx <= Math.floor((x + r) / TILE); tx++) {
    if (tx < 0 || ty < 0 || tx >= world.NTX || ty >= world.NTY) continue;
    const T = world.grid[ty * world.NTX + tx];
    if (T) { T.used = tick; continue; }
    const key = tileKey(tx, ty);
    if (world.pending.has(key)) continue;
    want.push([Math.hypot(tx * TILE + 250 - x, ty * TILE + 250 - y), key]);
  }
  if (!want.length) return;
  want.sort((a, b) => a[0] - b[0]);
  const keys = want.slice(0, 16).map((w) => w[1]);
  for (const k of keys) world.pending.set(k, tick);
  worker.post({t: 'need', keys});
}
function nearMapCentre(T) { return mapOn && !MAP.follow && Math.hypot(T.x0 + 250 - MAP.cx, T.y0 + 250 - MAP.cy) < 1800; }

/* ------------------------------------------------------------------ map: drawing */
const MAPCOL = {1: '#e8a440', 2: '#dcc066', 3: '#cfcabe', 4: '#aaa79e', 5: '#8e8b84', 6: '#6c6a66'};
const MAPW = {1: 3.2, 2: 2.8, 3: 2.4, 4: 2.0, 5: 1.6, 6: 1.2};
const textWs = new Map();
function drawMap() {
  const r = view.getBoundingClientRect(), dpr = Math.min(2, devicePixelRatio || 1), Wc = Math.round(r.width * dpr), Hc = Math.round(r.height * dpr);
  if (am.width !== Wc || am.height !== Hc) { am.width = Wc; am.height = Hc; }
  if (MAP.follow) { MAP.cx = P.x; MAP.cy = P.y; }
  if (MAP.ui !== (MAP.follow ? 1 : 0)) { MAP.ui = MAP.follow ? 1 : 0; $('mcenter').hidden = MAP.follow; $('mgo').hidden = MAP.follow; }
  const mpp = MAP.mpp / dpr, cx = Wc / 2, cy = Hc / 2, Z = MAP.mpp;
  const X = (x) => cx + (x - MAP.cx) / mpp, Y = (y) => cy - (y - MAP.cy) / mpp;
  const vx0 = MAP.cx - cx * mpp, vx1 = MAP.cx + cx * mpp, vy0 = MAP.cy - cy * mpp, vy1 = MAP.cy + cy * mpp;
  const g = actx;
  g.setTransform(1, 0, 0, 1, 0, 0);
  g.fillStyle = '#060606'; g.fillRect(0, 0, Wc, Hc);
  if (!mapRoads) loadMapRoads();
  const rc = relief();
  if (rc) {
    const Fd = world.far, s = Fd.step / mpp;
    g.imageSmoothingEnabled = Z > 30;
    g.globalAlpha = Z < 1.2 ? 0.35 : Z < 4 ? 0.6 : 0.85;
    g.drawImage(rc, X(Fd.x0 - Fd.step / 2), Y(Fd.y0 + (Fd.ny - 0.5) * Fd.step), Fd.nx * s, Fd.ny * s);
    g.globalAlpha = 1;
  }
  g.lineCap = 'round'; g.lineJoin = 'round';
  const labels = [];
  // streets from the tiles that are loaded (zoomed in), with buildings and trees
  const tilesOn = Z < 2.4;
  if (!MAP.follow && tilesOn && performance.now() - MAP.lastStream > 250) {
    MAP.lastStream = performance.now();
    streamAround(MAP.cx, MAP.cy, Math.min(1500, Math.max(vx1 - vx0, vy1 - vy0) * 0.6));
  }
  const tiles = [];
  if (tilesOn) {
    for (let ty = Math.floor(vy0 / TILE); ty <= Math.floor(vy1 / TILE); ty++) for (let tx = Math.floor(vx0 / TILE); tx <= Math.floor(vx1 / TILE); tx++) {
      const T = tileAt(tx, ty); if (T && !T.void) tiles.push(T);
    }
  }
  const covered = (x, y) => { const T = tileAt(Math.floor(x / TILE), Math.floor(y / TILE)); return T && !T.void; };
  // county streets: everywhere when zoomed out, and where no tile is loaded when zoomed in
  if (mapRoads && Z >= 0.5) {
    const M = mapRoads, G = M.G, st = ++M.tick;
    const maxKind = Z > 60 ? 3 : Z > 22 ? 4 : Z > 7 ? 5 : 6;
    const paths = {};
    for (let gy = Math.floor(vy0 / G); gy <= Math.floor(vy1 / G); gy++) for (let gx = Math.floor(vx0 / G); gx <= Math.floor(vx1 / G); gx++) {
      const l = M.grid.get(gx * 4096 + gy);
      if (!l) continue;
      for (const i of l) {
        if (M.stamp[i] === st || M.kind[i] > maxKind) continue;
        M.stamp[i] = st;
        const k = M.kind[i];
        let p = paths[k]; if (!p) p = paths[k] = new Path2D();
        let best = null, acc = 0, bl = 0;
        for (let q = M.off[i]; q < M.off[i + 1]; q++) {
          const xx = M.xy[2 * q], yy = M.xy[2 * q + 1], sx = X(xx), sy = Y(yy);
          if (q === M.off[i]) p.moveTo(sx, sy);
          else {
            p.lineTo(sx, sy);
            if (M.name[i] >= 0) {
              const ax = X(M.xy[2 * q - 2]), ay = Y(M.xy[2 * q - 1]), L = Math.hypot(sx - ax, sy - ay);
              if (tilesOn && covered((xx + M.xy[2 * q - 2]) / 2, (yy + M.xy[2 * q - 1]) / 2)) continue;
              acc += L;
              if (L > bl && ax > -50 && ax < Wc + 50 && ay > -50 && ay < Hc + 50) { bl = L; best = [ax, ay, sx, sy, L]; }
              if (acc > 420 * dpr && best) { labels.push(lab(best, M.names[M.name[i]], k, dpr)); best = null; bl = 0; acc = 0; }
            }
          }
        }
        if (best) labels.push(lab(best, M.names[M.name[i]], k, dpr));
      }
    }
    for (let k = 6; k >= 1; k--) if (paths[k]) {
      g.strokeStyle = MAPCOL[k]; g.lineWidth = MAPW[k] * dpr * (Z < 2 ? 1.6 : 1);
      g.globalAlpha = k === 6 ? 0.8 : 1;
      g.stroke(paths[k]);
    }
    g.globalAlpha = 1;
  }
  if (tilesOn) {
    for (const T of tiles) {
      for (let i = 0; i < T.nr; i++) {
        const k = T.rkind[i];
        if (k >= 40) continue;
        g.strokeStyle = k <= 2 ? 'rgba(232,164,64,.75)' : k < 20 ? 'rgba(170,168,160,.6)' : k >= 30 ? 'rgba(150,110,90,.55)' : 'rgba(190,170,120,.45)';
        g.lineWidth = Math.max(1, T.rw[i] / mpp);
        g.beginPath();
        let best = null, bl = 0;
        for (let q = T.roff[i]; q < T.roff[i + 1]; q++) {
          const sx = X(T.rxy[2 * q]), sy = Y(T.rxy[2 * q + 1]);
          if (q === T.roff[i]) g.moveTo(sx, sy);
          else {
            g.lineTo(sx, sy);
            const ax = X(T.rxy[2 * q - 2]), ay = Y(T.rxy[2 * q - 1]), L = Math.hypot(sx - ax, sy - ay);
            if (L > bl && ax > -50 && ax < Wc + 50 && ay > -50 && ay < Hc + 50) { bl = L; best = [ax, ay, sx, sy, L]; }
          }
        }
        g.stroke();
        if (best && T.rname[i] >= 0 && k < 30) labels.push(lab(best, shortStreet(T.names[T.rname[i]]), k < 20 ? Math.min(6, Math.max(1, k)) : 7, dpr));
      }
    }
    if (Z < 1.3) {
      // buildings in the automap's red, trees as their crowns
      g.strokeStyle = '#d42a1e'; g.lineWidth = Math.max(1, 1.4 * dpr * Math.min(1, 0.7 / Z)); g.beginPath();
      for (const T of tiles) for (let i = 0; i < T.ns; i++) { g.moveTo(X(T.ax[i]), Y(T.ay[i])); g.lineTo(X(T.bx[i]), Y(T.by[i])); }
      g.stroke();
      g.fillStyle = 'rgba(70,160,60,.75)';
      for (const T of tiles) for (let i = 0; i < T.nt; i++) {
        const tb = T.trees[4 * i + 3], d = (tb >> 2) * 0.5 || 6, rr = Math.max(1.2 * dpr, d / 2 / mpp);
        g.beginPath(); g.arc(X(T.trees[4 * i]), Y(T.trees[4 * i + 1]), rr, 0, 6.2832); g.fill();
      }
    }
  }
  if (hike) {
    g.strokeStyle = '#f47a20'; g.lineWidth = 3 * dpr; g.setLineDash([6 * dpr, 4 * dpr]); g.beginPath();
    hike.h.path.forEach((q, k) => (k ? g.lineTo(X(q[0]), Y(q[1])) : g.moveTo(X(q[0]), Y(q[1]))));
    g.stroke(); g.setLineDash([]);
  }
  // place names first (they win collisions), then street names
  const boxes = [];
  if (placesIdx) {
    g.textAlign = 'center'; g.textBaseline = 'middle';
    for (const p of placesIdx) {
      const k = p[3];
      if (!((k <= 1 && Z >= 5) || (k === 3 && Z >= 1.2 && Z <= 40))) continue;
      if (p[1] < vx0 || p[1] > vx1 || p[2] < vy0 || p[2] > vy1) continue;
      const fs = (k <= 1 ? 15 : 12) * dpr, sx = X(p[1]), sy = Y(p[2]);
      g.font = fs + 'px Silkscreen, monospace';
      const w = g.measureText(p[0]).width, hw = w / 2 + 4, hh = fs * 0.7;
      if (boxes.some((b) => Math.abs(b[0] - sx) < b[2] + hw && Math.abs(b[1] - sy) < b[3] + hh)) continue;
      boxes.push([sx, sy, hw, hh]);
      g.lineWidth = 3 * dpr; g.strokeStyle = 'rgba(0,0,0,.9)'; g.strokeText(p[0], sx, sy);
      g.fillStyle = k <= 1 ? '#f1eee8' : '#ffcf6a'; g.fillText(p[0], sx, sy);
      if (boxes.length > 60) break;
    }
  }
  placeStreetLabels(g, labels, boxes, dpr);
  // a stadium's walkways, once the map is close enough to tell them apart: yellow lines with a dot at the street end
  if (Z < 2.2) for (const v of VENUES) {
    if (!v.gates || v.x < vx0 - 300 || v.x > vx1 + 300 || v.y < vy0 - 300 || v.y > vy1 + 300) continue;
    g.strokeStyle = '#f4cc3a'; g.fillStyle = '#f4cc3a'; g.lineWidth = Math.max(1.5 * dpr, 4 / mpp);
    for (const q of v.gates) {
      g.beginPath(); g.moveTo(X(q[0]), Y(q[1])); g.lineTo(X(q[2]), Y(q[3])); g.stroke();
      g.beginPath(); g.arc(X(q[0]), Y(q[1]), Math.max(2.5 * dpr, 4.5 / mpp), 0, 2 * Math.PI); g.fill();
    }
  }
  // the Metro: each line in its colour along its real track, with its stops once the map is close
  if (METRO) for (const L of METRO.lines) {
    g.strokeStyle = L.css; g.lineWidth = Math.max(2 * dpr, 5 / mpp); g.lineJoin = 'round'; g.beginPath();
    let pen = false;
    for (const p of L.path) {
      if (p[0] < vx0 - 200 || p[0] > vx1 + 200 || p[1] < vy0 - 200 || p[1] > vy1 + 200) { pen = false; continue; }
      if (pen) g.lineTo(X(p[0]), Y(p[1])); else { g.moveTo(X(p[0]), Y(p[1])); pen = true; }
    }
    g.stroke();
    if (Z < 12) { g.fillStyle = '#fff'; g.lineWidth = Math.max(1.5 * dpr, 2 / mpp); for (const s of L.stations) { if (s.x < vx0 || s.x > vx1 || s.y < vy0 || s.y > vy1) continue; g.beginPath(); g.arc(X(s.x), Y(s.y), Math.max(3 * dpr, 7 / mpp), 0, 2 * Math.PI); g.fill(); g.stroke(); } }
  }
  // you
  const px_ = X(P.x), py_ = Y(P.y), a = P.a, Lr = 14 * dpr;
  g.strokeStyle = '#fff'; g.lineWidth = 2.5 * dpr; g.beginPath();
  const tip = [px_ + Math.cos(a) * Lr, py_ - Math.sin(a) * Lr];
  g.moveTo(px_ - Math.cos(a) * Lr * 0.6, py_ + Math.sin(a) * Lr * 0.6); g.lineTo(tip[0], tip[1]);
  for (const d of [2.5, -2.5]) { g.moveTo(tip[0], tip[1]); g.lineTo(tip[0] + Math.cos(a + d) * Lr * 0.6, tip[1] - Math.sin(a + d) * Lr * 0.6); }
  g.stroke();
  if (!MAP.follow) {
    g.strokeStyle = '#ffcf6a'; g.lineWidth = 2 * dpr; g.beginPath();
    g.moveTo(cx - 9 * dpr, cy); g.lineTo(cx + 9 * dpr, cy); g.moveTo(cx, cy - 9 * dpr); g.lineTo(cx, cy + 9 * dpr); g.stroke();
  }
  // scale bar
  const target = 110 * MAP.mpp, steps = [5, 10, 20, 50, 100, 200, 500, 1000, 2000, 5000, 10000, 20000, 50000];
  let sm = steps[0]; for (const s_ of steps) if (s_ <= target) sm = s_;
  const sw = sm / mpp, sy0 = Hc - 16 * dpr;
  g.strokeStyle = '#fff'; g.lineWidth = 2 * dpr; g.beginPath(); g.moveTo(12 * dpr, sy0 - 5 * dpr); g.lineTo(12 * dpr, sy0); g.lineTo(12 * dpr + sw, sy0); g.lineTo(12 * dpr + sw, sy0 - 5 * dpr); g.stroke();
  g.fillStyle = '#fff'; g.font = (12 * dpr) + 'px Silkscreen, monospace'; g.textAlign = 'left'; g.textBaseline = 'alphabetic';
  g.fillText((sm >= 1000 ? sm / 1000 + ' km' : sm + ' m') + '   N ↑', 12 * dpr, sy0 - 9 * dpr);
}
function lab(seg, text, kind, dpr) {
  let [ax, ay, bx, by, L] = seg;
  let an = Math.atan2(by - ay, bx - ax);
  if (an > Math.PI / 2) an -= Math.PI; else if (an < -Math.PI / 2) an += Math.PI;
  return {x: (ax + bx) / 2, y: (ay + by) / 2, a: an, text, kind, len: L};
}
function placeStreetLabels(g, labels, boxes, dpr) {
  labels.sort((p, q) => p.kind - q.kind || q.len - p.len);
  const fs = 11 * dpr, h = fs * 1.1, seen = new Map();
  g.font = fs + 'px Silkscreen, monospace'; g.textAlign = 'center'; g.textBaseline = 'middle';
  let n = 0;
  for (const L of labels) {
    if (n >= 140) break;
    let w = textWs.get(L.text);
    if (w == null) { w = g.measureText(L.text).width / dpr; textWs.set(L.text, w); }
    w *= dpr;
    if (w > L.len * 1.05) continue;
    const prev = seen.get(L.text);
    if (prev && prev.some((q) => (q[0] - L.x) ** 2 + (q[1] - L.y) ** 2 < (240 * dpr) ** 2)) continue;
    const c = Math.abs(Math.cos(L.a)), s = Math.abs(Math.sin(L.a)), hw = (w * c + h * s) / 2 + 2, hh = (w * s + h * c) / 2 + 2;
    if (boxes.some((b) => Math.abs(b[0] - L.x) < b[2] + hw && Math.abs(b[1] - L.y) < b[3] + hh)) continue;
    boxes.push([L.x, L.y, hw, hh]);
    if (prev) prev.push([L.x, L.y]); else seen.set(L.text, [[L.x, L.y]]);
    g.save(); g.translate(L.x, L.y); g.rotate(L.a);
    g.lineWidth = 3 * dpr; g.strokeStyle = 'rgba(0,0,0,.9)'; g.strokeText(L.text, 0, 0);
    g.fillStyle = L.kind <= 2 ? '#ffd890' : L.kind <= 4 ? '#ece8de' : '#c9c5bc'; g.fillText(L.text, 0, 0);
    g.restore();
    n++;
  }
}

/* ------------------------------------------------------------------ addresses (Census TIGER/Line ranges) */
let addrIx = null, addrP = null;
const ADIR = {n: 'n', north: 'n', s: 's', south: 's', e: 'e', east: 'e', w: 'w', west: 'w', ne: 'ne', northeast: 'ne', nw: 'nw', northwest: 'nw', se: 'se', southeast: 'se', sw: 'sw', southwest: 'sw'};
const ASUF = {street: 'st', st: 'st', str: 'st', avenue: 'ave', ave: 'ave', av: 'ave', boulevard: 'blvd', blvd: 'blvd', drive: 'dr', dr: 'dr',
  road: 'rd', rd: 'rd', place: 'pl', pl: 'pl', court: 'ct', ct: 'ct', lane: 'ln', ln: 'ln', way: 'way', terrace: 'ter', ter: 'ter',
  parkway: 'pkwy', pkwy: 'pkwy', highway: 'hwy', hwy: 'hwy', circle: 'cir', cir: 'cir', trail: 'trl', trl: 'trl', square: 'sq', sq: 'sq',
  plaza: 'plz', plz: 'plz', alley: 'aly', aly: 'aly', walk: 'walk', mall: 'mall', row: 'row', loop: 'loop', path: 'path', crescent: 'cres',
  cres: 'cres', freeway: 'fwy', fwy: 'fwy', expressway: 'expy', expy: 'expy', canyon: 'cyn', cyn: 'cyn', point: 'pt', pt: 'pt', vista: 'vis',
  vis: 'vis', view: 'vw', vw: 'vw', heights: 'hts', hts: 'hts', grove: 'grv', grv: 'grv', glen: 'gln', gln: 'gln', ridge: 'rdg', rdg: 'rdg',
  hill: 'hl', hl: 'hl', hills: 'hls', hls: 'hls', cove: 'cv', cv: 'cv', crest: 'crst', crst: 'crst', pass: 'pass', bend: 'bnd', bnd: 'bnd',
  mews: 'mews', oval: 'oval', green: 'grn', grn: 'grn', park: 'park', mountain: 'mtn', mtn: 'mtn', creek: 'crk', crk: 'crk'};
const AORD = {first: '1st', second: '2nd', third: '3rd', fourth: '4th', fifth: '5th', sixth: '6th', seventh: '7th', eighth: '8th', ninth: '9th',
  tenth: '10th', eleventh: '11th', twelfth: '12th', saint: 'st', mount: 'mt', fort: 'ft'};
function aTokens(s) {
  return s.toLowerCase().normalize('NFKD').replace(/[̀-ͯ]/g, '').replace(/[^a-z0-9 ]/g, ' ').split(/\s+/).filter(Boolean).map((t) => AORD[t] || t);
}
function aKey(t) {
  t = t.slice();
  let dir = '', suf = '';
  if (t.length > 1 && ADIR[t[0]]) dir = ADIR[t.shift()];
  if (t.length > 1 && ASUF[t[t.length - 1]]) suf = ASUF[t.pop()];
  else if (t.length > 2 && ADIR[t[t.length - 1]] && ASUF[t[t.length - 2]]) { t.pop(); suf = ASUF[t.pop()]; }
  return {dir, core: t.join(' '), suf};
}
function loadAddresses() {
  if (addrP) return addrP;
  const m = world.manifest && world.manifest.addresses;
  if (!m) return Promise.reject(new Error('This build has no address index.'));
  addrP = fetchBin(m.file).then((u8) => {
    const R = rdr(u8, 4), nN = R.u32(), nZ = R.u32(), nS = R.u32();
    const names = [], keys = [];
    for (let i = 0; i < nN; i++) { const s = R.str(); names.push(s); keys.push(aKey(aTokens(s))); }
    const zips = []; for (let i = 0; i < nZ; i++) zips.push(R.vu());
    const nm = new Int32Array(nS); { let a = 0; for (let i = 0; i < nS; i++) { a += R.vu(); nm[i] = a; } }
    const sides = R.bytes(nS).slice();
    const A = new Float64Array(nS); { let a = 0; for (let i = 0; i < nS; i++) { a += R.vs(); A[i] = a; } }
    const lspan = new Int32Array(nS), roff = new Int32Array(nS), rspan = new Int32Array(nS);
    for (let i = 0; i < nS; i++) lspan[i] = R.vs();
    for (let i = 0; i < nS; i++) roff[i] = R.vs();
    for (let i = 0; i < nS; i++) rspan[i] = R.vs();
    const lz = new Uint16Array(nS), rz = new Uint16Array(nS);
    for (let i = 0; i < nS; i++) lz[i] = R.vu();
    for (let i = 0; i < nS; i++) rz[i] = R.vu();
    const pc = new Uint32Array(nS); for (let i = 0; i < nS; i++) pc[i] = R.vu();
    const off = new Uint32Array(nS + 1); for (let i = 0; i < nS; i++) off[i + 1] = off[i] + (pc[i] >> 1);
    const xy = new Float32Array(off[nS] * 2);
    let x = 0, y = 0;
    for (let i = 0; i < nS; i++) {
      let k = off[i];
      if (pc[i] & 1) { xy[2 * k] = x; xy[2 * k + 1] = y; k++; }
      for (; k < off[i + 1]; k++) { x += R.vs(); y += R.vs(); xy[2 * k] = x; xy[2 * k + 1] = y; }
    }
    const lf = new Int32Array(nS), lt = new Int32Array(nS), rf = new Int32Array(nS), rt = new Int32Array(nS);
    for (let i = 0; i < nS; i++) {
      if (sides[i] & 1) { lf[i] = A[i]; lt[i] = A[i] + lspan[i]; }
      if (sides[i] & 2) { rf[i] = sides[i] & 1 ? lf[i] + roff[i] : A[i]; rt[i] = rf[i] + rspan[i]; }
    }
    const segOf = new Int32Array(nN + 1).fill(-1), byCore = new Map();
    for (let i = nS - 1; i >= 0; i--) segOf[nm[i]] = i;
    const segEnd = new Int32Array(nN);
    for (let i = 0; i < nS; i++) segEnd[nm[i]] = i + 1;
    for (let i = 0; i < nN; i++) { const c = keys[i].core; let l = byCore.get(c); if (!l) byCore.set(c, l = []); l.push(i); }
    addrIx = {names, keys, zips, sides, lf, lt, rf, rt, lz, rz, off, xy, segOf, segEnd, byCore};
    return addrIx;
  });
  addrP.catch(() => { addrP = null; });
  return addrP;
}
// "1234 W Sunset Blvd, Los Angeles 90026" -> places to stand, best first
function findAddress(q) {
  const A = addrIx;
  const m = q.match(/^\s*(\d+)(?:[a-z](?=[\s,]))?[\s,]+(.*)$/i);   // "1234" or "1234A", then the street
  if (!A || !m) return [];
  const num = parseInt(m[1], 10);
  const parts = m[2].split(',');
  let street = parts[0], rest = parts.slice(1).join(' ');
  const zm = (street + ' ' + rest).match(/\b(9\d{4})\b/);
  const zip = zm ? parseInt(zm[1], 10) : 0;
  street = street.replace(/\b9\d{4}\b/, '').replace(/\b(ca|california)\b\s*$/i, '');
  rest = rest.replace(/\b9\d{4}\b/, '').replace(/\b(ca|california|usa)\b/gi, '').trim().toLowerCase();
  const toks = aTokens(street);
  let qk = aKey(toks);
  if (!qk.core) return [];
  let cands = A.byCore.get(qk.core) || [];
  // the city typed after the street with no comma: "100 Main St Santa Monica"
  for (let cut = 1; !cands.length && cut <= 4 && cut < toks.length; cut++) {
    const k2 = aKey(toks.slice(0, toks.length - cut)), c2 = k2.core ? A.byCore.get(k2.core) : null;
    if (c2 && c2.length) { cands = c2; qk = k2; rest = (toks.slice(toks.length - cut).join(' ') + ' ' + rest).trim(); }
  }
  if (!cands.length) {
    // the street's name typed in part ("1234 sunse")
    for (const [c, l] of A.byCore) if (c.startsWith(qk.core)) { cands = cands.concat(l); if (cands.length > 60) break; }
  }
  const out = [];
  for (const ni of cands) {
    const k = A.keys[ni];
    let score = 0;
    if (qk.dir) { if (k.dir && k.dir !== qk.dir) continue; score += k.dir === qk.dir ? 2 : 0; }
    if (qk.suf) { if (k.suf && k.suf !== qk.suf) score -= 3; else score += 1; }
    if (A.segOf[ni] < 0) continue;
    for (let i = A.segOf[ni]; i < A.segEnd[ni]; i++) {
      for (const side of [1, 2]) {
        if (!(A.sides[i] & side)) continue;
        const f = side === 1 ? A.lf[i] : A.rf[i], t = side === 1 ? A.lt[i] : A.rt[i];
        if (num < Math.min(f, t) || num > Math.max(f, t)) continue;
        if ((f & 1) === (t & 1) && (num & 1) !== (f & 1)) continue;
        const fr = t === f ? 0.5 : (num - f) / (t - f);
        const pt = alongSeg(A, i, fr);
        if (!pt) continue;
        const nx = side === 1 ? -pt[3] : pt[3], ny = side === 1 ? pt[2] : -pt[2];
        const zp = A.zips[(side === 1 ? A.lz[i] : A.rz[i]) - 1] || 0;
        let s = score;
        if (zip) s += zp === zip ? 4 : -2;
        const where = place(pt[0], pt[1], true);
        if (rest) s += where.toLowerCase().indexOf(rest) >= 0 ? 4 : -1;
        out.push({s, label: num + ' ' + A.names[ni], where: where + (zp ? ' ' + zp : ''), x: pt[0] + nx * 14, y: pt[1] + ny * 14, a: Math.atan2(ny, nx)});
      }
    }
  }
  // ties go to the nearer match: "111 S Grand Ave, Los Angeles" from Silver Lake means downtown, not San Pedro
  out.sort((p, q) => q.s - p.s || Math.hypot(p.x - P.x, p.y - P.y) - Math.hypot(q.x - P.x, q.y - P.y));
  const seen = new Set(), res = [];
  for (const o of out) { const key = o.label + '|' + o.where; if (seen.has(key)) continue; seen.add(key); res.push(o); if (res.length >= 12) break; }
  // house numbers are spread evenly along a block, which can be several doors off. A place on the list under
  // the address's own name (a landmark known by its address) says where it really is.
  for (const o of res) {
    const p = placeNamed(o.label);
    if (p && Math.hypot(p[1] - o.x, p[2] - o.y) < 400) { o.place = p; o.x = p[1]; o.y = p[2]; }
  }
  return res;
}
let placeNames = null;
function placeNamed(name) {
  if (!placesIdx) return null;
  if (!placeNames) { placeNames = new Map(); for (const p of placesIdx) { const k = p[0].toLowerCase(); if (!placeNames.has(k)) placeNames.set(k, p); } }
  return placeNames.get(name.toLowerCase()) || null;
}
// the point a fraction of the way along a segment, and the unit direction there
function alongSeg(A, i, fr) {
  const k0 = A.off[i], k1 = A.off[i + 1];
  if (k1 - k0 < 2) return null;
  let tot = 0;
  for (let k = k0; k < k1 - 1; k++) tot += Math.hypot(A.xy[2 * k + 2] - A.xy[2 * k], A.xy[2 * k + 3] - A.xy[2 * k + 1]);
  let d = cl(fr, 0, 1) * tot;
  for (let k = k0; k < k1 - 1; k++) {
    const ex = A.xy[2 * k + 2] - A.xy[2 * k], ey = A.xy[2 * k + 3] - A.xy[2 * k + 1], L = Math.hypot(ex, ey) || 1;
    if (d <= L || k === k1 - 2) { const t = Math.min(1, d / L); return [A.xy[2 * k] + ex * t, A.xy[2 * k + 1] + ey * t, ex / L, ey / L]; }
    d -= L;
  }
  return null;
}
function goAddress(o) {
  // stand across the street from the house, looking at it
  if (o.place) jumpTo(o.place, o.a, true); else jumpTo([o.label, o.x, o.y], o.a, true);
  toast(o.label, o.where, 4200);
}

/* ------------------------------------------------------------------ sound (web/sound.js)
   The page tells the sound engine what the world is like around you a few times a second: which scene the
   music should be in, how fast you move, and how loud the surf, wind, traffic, birds and crickets are. */
const SND = window.DVSound || null;
const snd = (name, a) => { if (SND) SND.fx(name, a); };
const ENV = {water: 0, dense: 0, open: 0, ocean: 0, spd: 0, lx: 0, ly: 0, t: 0, scene: 'sun', crowd: 0};
function surroundings() {
  // the far grid's land cover (100 m cells: 0 water, 1 dense city ... 4 open land) within 1.5 km, and how near water is
  const Fd = world.far;
  if (!Fd) return;
  const gx = Math.round((P.x - Fd.x0) / Fd.step), gy = Math.round((P.y - Fd.y0) / Fd.step);
  let n = 0, water = 0, dense = 0, open = 0, wnear = 99;
  for (let j = -15; j <= 15; j += 3) for (let i = -15; i <= 15; i += 3) {
    const x = gx + i, y = gy + j;
    if (x < 0 || y < 0 || x >= Fd.nx || y >= Fd.ny) continue;
    const c = Fd.cover[y * Fd.nx + x];
    n++;
    if (c === 0) water++; else if (c === 1) dense++; else if (c === 4) open++;
  }
  for (let j = -4; j <= 4; j++) for (let i = -4; i <= 4; i++) {
    const x = gx + i, y = gy + j;
    if (x >= 0 && y >= 0 && x < Fd.nx && y < Fd.ny && Fd.cover[y * Fd.nx + x] === 0) wnear = Math.min(wnear, Math.hypot(i, j));
  }
  n = n || 1;
  ENV.water = water / n; ENV.dense = dense / n; ENV.open = open / n;
  ENV.ocean = ENV.water > 0.1 ? cl(1.15 - wnear / 3.5, 0, 1) : 0;         // the sea, not a lake: a lot of water nearby
  TOD.dark = cl(ENV.open * 1.4 + ENV.water * 0.8 - ENV.dense * 2.5, 0, 1);
}
function soundTick(dt) {
  const d = Math.hypot(P.x - ENV.lx, P.y - ENV.ly);
  ENV.lx = P.x; ENV.ly = P.y;
  if (d < 60) ENV.spd += (d / Math.max(dt, 1e-3) - ENV.spd) * Math.min(1, dt * 3);
  if ((ENV.t += dt) < 0.3) return;
  ENV.t = 0;
  surroundings();
  if (!SND) return;
  const T = tileAt(Math.floor(P.x / TILE), Math.floor(P.y / TILE)), trees = T && !T.void ? cl(T.nt / 500, 0, 1) : 0;
  const night = FX.night, up = eyeZ - EYE - groundZ(P.x, P.y), high = cl((eyeZ - 500) / 900, 0, 1);
  let cars = 0;
  for (const a of agents) if (a.car && Math.abs(a.x - P.x) + Math.abs(a.y - P.y) < 90) cars++;
  ENV.scene = night ? 'night' : ENV.ocean > 0.4 ? 'beach' : ENV.open > 0.5 || (hike && !hike.h.walk && !night) ? 'canyon' : ENV.dense > 0.45 ? 'city' : 'sun';
  SND.scene({scene: ENV.scene, move: ENV.spd < 0.4 ? 0 : ENV.spd < 9 ? 1 : 2,
    ocean: ENV.ocean, gulls: night ? 0 : ENV.ocean * 0.8, wind: Math.max(FX.fly || up > 40 ? 0.75 : 0, high * 0.7, ENV.open > 0.5 ? 0.22 : 0),
    city: cl(ENV.dense * 0.5 + cars * 0.07, 0, 1) * (up > 60 ? 0.4 : 1), birds: night ? 0 : Math.max(trees * 0.9, ENV.open * 0.5) * (1 - ENV.dense * 0.6),
    crickets: night ? cl(trees + ENV.open, 0, 1) * 0.8 : 0, crowd: ENV.crowd});
}
// what is underfoot, for the sound of a step: 0 pavement, 1 grass, 2 sand, 3 boards, 4 dirt
function surfaceAt(x, y) {
  const T = tileAt(Math.floor(x / TILE), Math.floor(y / TILE));
  if (!T || T.void) return 4;
  if (onDeck) return ENV.water > 0.2 ? 3 : 0;
  const c = T.ground[cl(((y - T.y0) * 2) | 0, 0, GN - 1) * GN + cl(((x - T.x0) * 2) | 0, 0, GN - 1)] & 31;
  return c === 11 ? 2 : c === 0 || (c >= 5 && c <= 9) || c === 14 || c === 15 ? 1 : c === 10 || c === 19 || c === 22 || c === 25 ? 4 : 0;
}
if (SND) {
  // Browsers only let sound start from a tap or a key press, and on a touch screen a finger going DOWN is not
  // one: only its lifting is (pointerup, touchend, click). Listening for pointerdown alone left a phone silent
  // until a setting was tapped. Every one of these tries again until the sound is running.
  const unlock = () => SND.unlock();
  for (const ev of ['pointerdown', 'pointerup', 'touchend', 'click', 'keydown']) addEventListener(ev, unlock, true);
  document.addEventListener('click', (e) => { if (e.target.closest && e.target.closest('button')) snd('click'); }, true);
}

/* the Doom screen melt, for arriving somewhere new: the old view slides down off the new one in ragged columns */
const calm = matchMedia('(prefers-reduced-motion: reduce)').matches;
let melt = null, bobPh = 0, bobAmp = 0;
function meltStart() {
  // going somewhere else ends whatever was happening here
  if (SHOW) showEnd();
  if (RIDE) { RIDE = null; cap(); }
  if (GAME) gameEnd();
  if (BINO.on) setBino(false);
  if (hike && hike.h.walk) endHike();          // going somewhere else by teleport ends the walk there
  nearV = null; $('act').hidden = true;
  if (!px || calm || !eyeReady) return;
  const y = new Float32Array(W);
  let v = -((Math.random() * 16) | 0);
  for (let x = 0; x < W; x++) { v = cl(v + ((Math.random() * 3) | 0) - 1, -15, 0); y[x] = v; }
  melt = {src: px.slice(), W, H, y, t0: 0, hold: performance.now()};
  snd('jump');
}
function meltDraw() {
  const m = melt;
  if (!m) return;
  if (m.W !== W || m.H !== H) { melt = null; return; }
  const now = performance.now();
  if (!m.t0) {
    // hold the old view until the new place has its tiles (or two and a half seconds have gone by)
    if (((jumpTarget && !jumpTarget.settled) || missingWithin(60) || !eyeReady) && now - m.hold < 2500) { px.set(m.src); return; }
    m.t0 = now;
  }
  const e = (now - m.t0) / 1000 * H * 1.7;
  let done = true;
  for (let x = 0; x < W; x++) {
    const off = Math.floor(e + m.y[x] * H / 26);
    if (off >= H) continue;
    done = false;
    if (off <= 0) { for (let yy = 0, p = x; yy < H; yy++, p += W) px[p] = m.src[p]; continue; }
    for (let yy = H - 1, p = (H - 1) * W + x; yy >= off; yy--, p -= W) px[p] = m.src[p - off * W];
  }
  if (done) melt = null;
}

/* ------------------------------------------------------------------ input */
const keys = {}, ptr = new Map(), stick = $('stick'), knob = $('knob'), stick2 = $('stick2'), knob2 = $('knob2');
// two thumbs: mv is the walking stick (left), lk the looking stick (right). LOOKMODE 'drag' keeps the old way,
// where the picture follows the finger.
let mv = null, lk = null, mapOn = false, LOOKMODE = 'stick';
try { if (localStorage.getItem('doomview-la-look') === 'drag') LOOKMODE = 'drag'; } catch (e) { /* storage blocked */ }
function sticksOff() { mv = null; lk = null; stick.style.display = 'none'; stick2.style.display = 'none'; ptr.clear(); }
function lookTick(dt) {
  if (!lk) return;
  const dz = 0.12, cv = (v) => { const a = Math.abs(v); return a < dz ? 0 : Math.sign(v) * Math.pow((a - dz) / (1 - dz), 1.6); };
  P.a -= cv(lk.dx) * 2.9 * (TH / TH0) * dt;                                        // push right, turn right
  P.pitch = cl(P.pitch - cv(lk.dy) * H * 1.1 * dt, -H * 0.75, H * 0.75);           // push up, look up
}
addEventListener('keydown', (e) => {
  if (e.target.closest && e.target.closest('input,textarea')) return;
  const k = e.key.toLowerCase();
  keys[k] = true;
  if (k === 'm') toggleMap();
  if (k === 'f' && !e.shiftKey && !SHOW && !mapOn) setSoar(!SOAR.on);
  if (k === 'b' && !SHOW && !mapOn) setBino(!BINO.on);
  if (k === ' ' && SOAR.on) e.preventDefault();
  if (mapOn && (k === '+' || k === '=')) mapZoom(1 / 1.3);
  if (mapOn && (k === '-' || k === '_')) mapZoom(1.3);
  if (SHOW) { if (k === 'escape') showEnd(); else if (k === 'a' || k === 'arrowleft') arcadeInput(-1); else if (k === 'd' || k === 'arrowright') arcadeInput(1); else if (k === ' ' || k === 'enter') arcadeInput(0); return; }
  if (k === 'e' && nearV && ACT[nearV.kind] && !$('act').hidden) $('act').click();
  if (k === 'g' || k === '/') { e.preventDefault(); openSearch(); }
  if (k === 'n' && SND) { SND.setMusic(!SND.prefs.music); if (SND.prefs.music) SND.unlock(); toast(SND.prefs.music ? 'MUSIC ON' : 'MUSIC OFF', ''); }
  if (k === 't') { const order = ['auto', 'morning', 'noon', 'golden', 'sunset', 'night'], v = order[(order.indexOf(TOD.mode) + 1) % order.length]; setTime(v); toast(v === 'auto' ? 'THE CLOCK RUNS' : v.toUpperCase(), clockText()); }
  hint(false);
});
addEventListener('keyup', (e) => { keys[e.key.toLowerCase()] = false; });
addEventListener('blur', () => { for (const k in keys) keys[k] = false; });
view.addEventListener('pointerdown', (e) => {
  if (e.target.closest('button')) return;
  if (SHOW && SHOW.kind === 'surf') { const r = view.getBoundingClientRect(); surfInput(e.clientY - r.top < r.height / 2 ? 1 : -1); return; }
  if (SHOW) { const r = view.getBoundingClientRect(); arcadeInput(e.clientX - r.left < r.width / 2 ? -1 : 1); return; }
  if (mapOn) { try { view.setPointerCapture(e.pointerId); } catch (_) { /* noop */ } mapDown(e); hint(false); return; }
  const r = view.getBoundingClientRect();
  const touch = e.pointerType !== 'mouse', left = (e.clientX - r.left) < r.width * 0.5;
  const kind = !touch ? 'look' : !mv && (left || lk) ? 'move' : LOOKMODE === 'drag' ? 'look' : lk ? 'tap' : 'aim';
  try { view.setPointerCapture(e.pointerId); } catch (_) { /* noop */ }
  ptr.set(e.pointerId, {kind, x0: e.clientX, y0: e.clientY, x: e.clientX, y: e.clientY, t0: performance.now()});
  if (kind === 'move') { mv = {dx: 0, dy: 0}; stick.style.display = 'block'; stick.style.left = (e.clientX - r.left) + 'px'; stick.style.top = (e.clientY - r.top) + 'px'; knob.style.transform = ''; }
  if (kind === 'aim') { lk = {dx: 0, dy: 0}; stick2.style.display = 'block'; stick2.style.left = (e.clientX - r.left) + 'px'; stick2.style.top = (e.clientY - r.top) + 'px'; knob2.style.transform = ''; }
  hint(false);
});
view.addEventListener('pointermove', (e) => {
  if (mapOn) { mapMove(e); return; }
  const p = ptr.get(e.pointerId);
  if (!p) return;
  const r = view.getBoundingClientRect();
  if (p.kind === 'look') { P.a += (e.clientX - p.x) * FOV / r.width; P.pitch = cl(P.pitch + (e.clientY - p.y) * H / r.height, -H * 0.75, H * 0.75); }
  else if (p.kind === 'aim') {
    let ddx = e.clientX - p.x0, ddy = e.clientY - p.y0;
    const l = Math.hypot(ddx, ddy);
    if (l > 48) { ddx *= 48 / l; ddy *= 48 / l; }
    lk = {dx: ddx / 48, dy: ddy / 48};
    knob2.style.transform = 'translate(' + ddx + 'px,' + ddy + 'px)';
  } else if (p.kind === 'move') {
    let ddx = e.clientX - p.x0, ddy = e.clientY - p.y0;
    const l = Math.hypot(ddx, ddy);
    if (l > 48) { ddx *= 48 / l; ddy *= 48 / l; }
    mv = {dx: ddx / 48, dy: ddy / 48, run: l > 44};
    knob.style.transform = 'translate(' + ddx + 'px,' + ddy + 'px)';
  }
  p.x = e.clientX; p.y = e.clientY;
});
const up = (e) => {
  if (SHOW && SHOW.kind === 'surf') surfInput(0);
  if (MAP.gest.has(e.pointerId)) mapUp(e);
  const p = ptr.get(e.pointerId);
  if (p && p.kind === 'move') { mv = null; stick.style.display = 'none'; }
  if (p && p.kind === 'aim') { lk = null; stick2.style.display = 'none'; }
  if (p && e.type === 'pointerup' && Math.hypot(e.clientX - p.x0, e.clientY - p.y0) < 9 && performance.now() - p.t0 < 400) tapAt(e.clientX, e.clientY);
  ptr.delete(e.pointerId);
};
view.addEventListener('pointerup', up);
view.addEventListener('pointercancel', up);

function update(dt) {
  if (SHOW) { showStep(dt); return; }
  lookTick(dt);
  if (RIDE) { rideStep(dt); if (keys.arrowleft) P.a += 2.2 * dt; if (keys.arrowright) P.a -= 2.2 * dt; soundTick(dt); stepFun(dt); return; }
  const k = keys;
  let fw = 0, st = 0, turn = 0;
  if (k.w || k.arrowup) fw += 1;
  if (k.s || k.arrowdown) fw -= 1;
  if (k.a || k.q) st -= 1;
  if (k.d || k.e) st += 1;
  if (k.arrowleft) turn += 1;
  if (k.arrowright) turn -= 1;
  if (mv) { fw -= mv.dy; st += mv.dx; }
  P.a += turn * 2.2 * dt;
  const run = k.shift || (mv && mv.run);
  // soaring: faster the higher you are, so the county can be crossed and a street can still be followed
  const sp = (SOAR.on ? (run ? 70 : 26) * (1 + Math.max(0, SOAR.z - groundZ(P.x, P.y)) / 150) : run ? 14 : 5.5) * dt * (auto.on || (hike && hike.auto) ? 0 : 1), dx = Math.cos(P.a), dy = Math.sin(P.a);
  const mx = (dx * fw + dy * st) * sp, my = (dy * fw - dx * st) * sp;
  const bx0 = P.x, by0 = P.y;
  if (mx || my) {
    if (FX.fly || !blocked(P.x + mx, P.y + my, 0.35)) { P.x += mx; P.y += my; }
    else if (!blocked(P.x + mx, P.y, 0.35)) P.x += mx;
    else if (!blocked(P.x, P.y + my, 0.35)) P.y += my;
    saveLater();
  }
  // the view bobs with each step, and each step is heard
  const walked = FX.fly ? 0 : Math.hypot(P.x - bx0, P.y - by0), st0 = Math.floor(bobPh / Math.PI);
  bobPh += walked / (run ? 1.25 : 0.78) * Math.PI;
  bobAmp += ((walked > 0 && !calm ? (run ? 0.05 : 0.032) : 0) - bobAmp) * Math.min(1, dt * 8);
  if (walked > 0 && Math.floor(bobPh / Math.PI) !== st0) snd('step', surfaceAt(P.x, P.y));
  if (auto.on) { P.x += Math.cos(auto.a) * auto.v * dt; P.y += Math.sin(auto.a) * auto.v * dt; }
  const gz = groundZ(P.x, P.y);
  if (SOAR.on) {
    // up and down by the buttons (Space and C), and by flying where you look: forward with the nose up climbs
    const alt = Math.max(0, SOAR.z - gz), vk = (k[' '] || SOAR.btn > 0 ? 1 : 0) - (k.c || SOAR.btn < 0 ? 1 : 0);
    SOAR.z += vk * Math.min(90, 12 + alt * 0.22) * dt + fw * sp * cl(P.pitch / F, -1.2, 1.2);
    SOAR.z = cl(SOAR.z, gz + 2.5, 3600);
    onDeck = false; standOn(null);
    eyeZ += (SOAR.z - eyeZ) * Math.min(1, dt * 5);
    if (eyeZ < gz + 2) eyeZ = gz + 2;
  } else {
    const dk = deckTop(P.x, P.y, eyeZ - EYE);
    onDeck = dk !== null && dk > gz + 0.4;
    standOn(onDeck ? dk : null);
    const target = (onDeck ? dk : gz) + EYE;
    eyeZ += (target - eyeZ) * Math.min(1, dt * (target < eyeZ - 3 ? 2.2 : 9));
  }
  soundTick(dt);
  stepFun(dt);
}
const auto = {on: false, a: 0, v: 0};
/* Soar: fly anywhere. z is the height held (above sea level, so hills rise under you); btn is a held climb or
   descend button. Nothing is solid from the air; landing puts you down on the nearest free ground. */
const SOAR = {on: false, z: 0, btn: 0};
/* Binoculars: the same view through a long lens. The picture narrows to a quarter of its angle, streets and
   buildings are drawn as far out as the Distance setting reaches from the air, and a mask rounds the frame. */
const BINO = {on: false, z: 4, mask: null, mw: 0, mh: 0};
function setBino(on) {
  if (on === BINO.on || SHOW) return;
  BINO.on = on;
  TH = on ? TH0 / BINO.z : TH0; FOV = 2 * Math.atan(TH); F = (W / 2) / TH;
  P.pitch = cl(P.pitch * (on ? BINO.z : 1 / BINO.z), -H * 0.75, H * 0.75);
  $('bbino').classList.toggle('on', on);
  rangeTick();
  if (on && !SHOWN.bino) { SHOWN.bino = 1; toast('BINOCULARS', 'Four times closer. Tap Binocs again to put them down.', 3500); }
}
const SHOWN = {};
function binoMask() {
  if (BINO.mw !== W || BINO.mh !== H) {
    const m = BINO.mask = new Uint8Array(W * H), wide = W > H * 1.25;
    const r = wide ? Math.min(H * 0.47, W / 3.3) : Math.min(W, H) * 0.485, r2 = r * r, ri = (r - 2) * (r - 2), cy = H / 2, c0 = W / 2 - (wide ? r * 0.6 : 0), c1 = W / 2 + (wide ? r * 0.6 : 0);
    for (let y = 0; y < H; y++) for (let x = 0; x < W; x++) {
      const dy = y - cy, d = Math.min((x - c0) * (x - c0) + dy * dy, (x - c1) * (x - c1) + dy * dy);
      m[y * W + x] = d > r2 ? 2 : d > ri ? 1 : 0;
    }
    BINO.mw = W; BINO.mh = H;
  }
  const m = BINO.mask;
  for (let i = 0; i < m.length; i++) if (m[i]) px[i] = m[i] === 2 ? 0xff000000 : 0xff1c1c1c;
}
function setSoar(on, quiet) {
  if (on === SOAR.on || SHOW || RIDE) return;
  SOAR.on = on; SOAR.btn = 0; FX.fly = on;
  if (on) { SOAR.z = eyeZ + 28; hint(false); }
  else { const [fx, fy] = freeSpot(P.x, P.y); P.x = fx; P.y = fy; }
  $('bsoar').textContent = on ? 'Land' : 'Soar'; $('bsoar').classList.toggle('on', on);
  $('bup').hidden = $('bdown').hidden = $('alt').hidden = !on;
  if (!quiet) { snd('whoosh'); toast(on ? 'SOAR' : 'LAND', on ? (matchMedia('(pointer:fine)').matches ? 'Fly where you look. Space climbs, C descends, F lands.' : 'Fly where you look. The arrows climb and descend.') : 'Back on the ground.', 4200); }
}
function soarHud() { if (SOAR.on) $('alt').textContent = Math.round(Math.max(0, eyeZ - groundZ(P.x, P.y)) * 3.281 / 10) * 10 + ' FT'; }
$('bsoar').onclick = () => { setSoar(!SOAR.on); $('bsoar').blur(); };
$('bbino').onclick = () => { setBino(!BINO.on); $('bbino').blur(); };
for (const [id, dir] of [['bup', 1], ['bdown', -1]]) {
  const b = $(id), off = () => { SOAR.btn = 0; };
  b.addEventListener('pointerdown', (e) => { e.preventDefault(); SOAR.btn = dir; try { b.setPointerCapture(e.pointerId); } catch (_) { /* noop */ } });
  b.addEventListener('pointerup', off); b.addEventListener('pointercancel', off); b.addEventListener('lostpointercapture', off);
  b.addEventListener('contextmenu', (e) => e.preventDefault());
}
// lift: how far above the ground to look for a deck or a row of seats to land on (a standpoint in an upper deck)
function snapEye(lift) {
  const g = groundZ(P.x, P.y), d = deckTop(P.x, P.y, g + 0.5 + (lift || 0)), on = d !== null && d > g;
  standOn(on ? d : null);
  eyeZ = (on ? d : g) + EYE; eyeReady = true;
}

let hintT = 0;
function hint(on) { $('hint').classList.toggle('off', !on); clearTimeout(hintT); if (on) hintT = setTimeout(() => hint(false), 7000); }
if (matchMedia('(pointer:fine)').matches) $('hint').textContent = 'WASD walk · drag to look · Shift runs · M map · G go to · F soars';
function toggleMap() {
  mapOn = !mapOn; view.classList.toggle('map', mapOn); $('bmap').textContent = mapOn ? 'View' : 'Map';
  MAP.gest.clear(); MAP.pinch = null;
  if (mapOn) {
    MAP.follow = true; MAP.ui = -1;
    sticksOff();
    loadMapRoads(); loadPlaces().catch(() => {});
  }
}
$('mzin').onclick = () => mapZoom(1 / 1.6);
$('mzout').onclick = () => mapZoom(1.6);
$('mcenter').onclick = () => { MAP.follow = true; };
$('mgo').onclick = mapGoHere;
$('bmap').onclick = toggleMap;

/* ------------------------------------------------------------------ mood: the clock, the sky, the music */
function moodRender() {
  const on = (seg, v) => { for (const b of $(seg).children) b.classList.toggle('on', b.dataset.v === v); };
  on('seg-time', TOD.mode); on('seg-sky', TOD.sky);
  on('seg-music', SND && SND.prefs.music ? SND.prefs.station : 'off');
  on('seg-sfx', SND && SND.prefs.sfx ? 'on' : 'off');
  on('seg-pix', PIX); on('seg-range', RANGE); on('seg-look', LOOKMODE);
  $('clock').textContent = 'It is ' + clockText() + (TOD.mode === 'auto' ? '; a day takes about twenty minutes.' : TOD.mode === 'live' ? ' in Los Angeles right now.' : ' and holding.');
  $('nosound').hidden = !!(SND && SND.available);
}
$('bmood').onclick = () => { $('sheet-mood').hidden = false; moodRender(); };
$('moodclose').onclick = () => { $('sheet-mood').hidden = true; };
$('sheet-mood').addEventListener('click', (e) => { if (e.target.id === 'sheet-mood') $('sheet-mood').hidden = true; });
$('seg-time').onclick = (e) => { const v = e.target.dataset && e.target.dataset.v; if (v) { setTime(v); moodRender(); } };
$('seg-sky').onclick = (e) => { const v = e.target.dataset && e.target.dataset.v; if (v) { setSky(v); moodRender(); } };
$('seg-look').onclick = (e) => { const v = e.target.dataset && e.target.dataset.v; if (v) { LOOKMODE = v; sticksOff(); try { localStorage.setItem('doomview-la-look', v); } catch (_) { /* storage blocked */ } moodRender(); } };
$('seg-pix').onclick = (e) => { const v = e.target.dataset && e.target.dataset.v; if (v) { setPix(v); moodRender(); } };
$('seg-range').onclick = (e) => { const v = e.target.dataset && e.target.dataset.v; if (v) { setRange(v); moodRender(); } };
$('seg-music').onclick = (e) => {
  const v = e.target.dataset && e.target.dataset.v;
  if (!v || !SND) return;
  if (v === 'off') SND.setMusic(false); else { SND.setStation(v); SND.setMusic(true); SND.unlock(); }
  moodRender();
};
$('seg-sfx').onclick = (e) => { const v = e.target.dataset && e.target.dataset.v; if (v && SND) { SND.setSfx(v === 'on'); if (v === 'on') SND.unlock(); moodRender(); } };
/* The sound check: every sound the game makes, one to a row. Play plays it alone; On / Off keeps it or silences it.
   It is here because a sound that bothers someone is hard to describe and easy to point at. */
function sndRender() {
  const ul = $('sndlist');
  ul.textContent = '';
  $('sndmsg').textContent = '';
  if (!SND || !SND.available) { $('sndmsg').textContent = 'This browser cannot play the sound.'; return; }
  for (const [group, items] of SND.parts) {
    const h = document.createElement('li'); h.className = 'gh'; h.textContent = group.toUpperCase(); ul.appendChild(h);
    for (const [key, label] of items) {
      const li = document.createElement('li'), n = document.createElement('span'), play = document.createElement('button'), sw = document.createElement('button');
      li.className = 'sr'; n.className = 'pn'; n.textContent = label;
      play.type = 'button'; play.textContent = 'Play'; play.dataset.k = key;
      sw.type = 'button'; sw.dataset.k = key;
      const show = () => { const off = SND.isMuted(key); sw.textContent = off ? 'Off' : 'On'; sw.classList.toggle('off', off); sw.setAttribute('aria-pressed', off ? 'false' : 'true'); sw.setAttribute('aria-label', label + (off ? ': off' : ': on')); };
      play.onclick = () => {
        const r = SND.hear(key);
        $('sndmsg').textContent = r === 'ok' ? 'Playing: ' + label + '.' : r === 'absent' ? 'That part is not in the music where you are standing. Try it at the place in its name.' : 'The sound has not started yet. Tap Play once more.';
      };
      sw.onclick = () => { SND.mute(key, !SND.isMuted(key)); show(); $('sndmsg').textContent = label + (SND.isMuted(key) ? ' is off.' : ' is back on.'); };
      show();
      li.appendChild(n); li.appendChild(play); li.appendChild(sw); ul.appendChild(li);
    }
  }
}
$('bcheck').onclick = () => { $('sheet-mood').hidden = true; $('sheet-snd').hidden = false; sndRender(); $('sheet-snd').querySelector('.panel').scrollTop = 0; };
$('sndclose').onclick = () => { $('sheet-snd').hidden = true; };
$('sheet-snd').addEventListener('click', (e) => { if (e.target.id === 'sheet-snd') $('sheet-snd').hidden = true; });

/* ------------------------------------------------------------------ sizing */
/* The picture is drawn small and scaled up. Chunky is the original size (240 columns on a phone); Crisp and
   Sharp draw 1.5 and 2 times as many columns and rows. More pixels cost frame rate, so a picture that takes
   too long to draw for a few seconds running steps down a size, for this visit only. */
const PIXK = {chunky: 1, crisp: 1.5, sharp: 2};
let PIX = 'crisp', pixSlow = 0, forcedW = 0;
try { const v = localStorage.getItem('doomview-la-pix'); if (PIXK[v]) PIX = v; } catch (e) { /* storage blocked */ }
function setPix(v, own) {
  if (!PIXK[v] || v === PIX) return;
  PIX = v; pixSlow = 0;
  if (!own) try { localStorage.setItem('doomview-la-pix', v); } catch (e) { /* storage blocked */ }
  resize();
}
function pixWatch(ms) {            // once a second, with the time a frame takes to draw
  if (forcedW || forcedRange || ms < 30 || (PIX === 'chunky' && RANGE === 'near')) { pixSlow = 0; return; }
  if (++pixSlow < 4) return;
  pixSlow = 0;
  // the distance gives way first: on the ground it is the less missed of the two
  if (RANGE !== 'near') { setRange(RANGE === 'farthest' ? 'far' : 'near', true); toast('DISTANCE: ' + RANGE.toUpperCase(), 'Drawing less far to keep the walk smooth.', 3500); }
  else { setPix(PIX === 'sharp' ? 'crisp' : 'chunky', true); toast('PICTURE: ' + PIX.toUpperCase(), 'Stepped down to keep the walk smooth.', 3500); }
  if (!$('sheet-mood').hidden) moodRender();
}
/* How far the full map is drawn: [metres on the ground, metres from high in the air, how far trees are drawn].
   The reach grows with height while soaring, where there is more to see and less in the way. Each step out
   means more tiles fetched and kept, and more to draw when the view is open. */
const RANGES = {near: [500, 900, 240], far: [900, 1400, 360], farthest: [1400, 2000, 520]};
let RANGE = 'far', forcedRange = 0;
try { const v = localStorage.getItem('doomview-la-range'); if (RANGES[v]) RANGE = v; } catch (e) { /* storage blocked */ }
function setRange(v, own) {
  if (!RANGES[v] || v === RANGE) return;
  RANGE = v; pixSlow = 0;
  if (!own) try { localStorage.setItem('doomview-la-range', v); } catch (e) { /* storage blocked */ }
  rangeTick(); stream(true);
}
function rangeTick() {
  if (forcedRange) return;
  const b = RANGES[RANGE], up = BINO.on ? 1 : (SOAR.on || (RIDE && RIDE.air)) && eyeReady ? cl((eyeZ - groundZ(P.x, P.y) - 20) / 280, 0, 1) : 0;
  const d = Math.round((b[0] + (b[1] - b[0]) * up) / 50) * 50;
  if (d !== MAXD) {
    MAXD = d; PREFETCH_R = d + 450; KEEP_R = d + 900;
    MAX_TILES = Math.max(72, Math.ceil(Math.PI * (KEEP_R + 350) * (KEEP_R + 350) / 250000) + 10);
  }
  TREE_R = Math.round(b[2] * (1 + up * 0.5));
}
function resize() {
  const r = view.getBoundingClientRect();
  if (r.width < 2 || r.height < 2) return;
  const W0 = W, k = PIXK[PIX];
  W = forcedW || Math.round(cl(r.width / 2.4, 240, 400) * k);
  H = Math.round(cl(W * r.height / r.width, 140, 720 * (forcedW ? Math.max(1, forcedW / 240) : k)));
  if (W0 !== W) P.pitch *= W / W0;                    // the look up or down is counted in rows of the picture
  cv.width = W; cv.height = H;
  img = ctx.createImageData(W, H); px = new Uint32Array(img.data.buffer); depth = new Float32Array(W * H);
  F = (W / 2) / TH;
  hitT = new Float32Array(W); hitSeg = new Int32Array(W).fill(-1); hitTile = new Array(W).fill(null); hitU = new Float32Array(W);
  P.pitch = cl(P.pitch, -H * 0.75, H * 0.75);
}
new ResizeObserver(resize).observe(view);

/* ------------------------------------------------------------------ places and jump-to */
async function loadPlaces() {
  if (placesIdx) return placesIdx;
  const r = await fresh(world.base + world.manifest.places.file);
  placesIdx = await r.json();
  cities = placesIdx.filter((p) => p[3] <= 1 || p[3] === 3);
  return placesIdx;
}
const KINDS = ['City', 'Town', 'Island', 'Neighborhood', 'Landmark', 'Stadium', 'Station', 'Airport', 'Park', 'Peak', 'Beach', 'Campus', 'Museum', 'Tower', 'Mall', 'Civic', 'Hospital', 'Library', 'Place'];
const slug = (s) => s.toLowerCase().normalize('NFKD').replace(/[^\w\s-]/g, '').trim().replace(/[\s_]+/g, '-').replace(/-+/g, '-');
function search(q) {
  q = q.trim().toLowerCase();
  if (!q || !placesIdx) return [];
  const out = [];
  for (const p of placesIdx) {
    const n = p[0].toLowerCase(), i = n.indexOf(q);
    if (i < 0) continue;
    out.push([n === q ? -1 : i === 0 ? 0 : n.indexOf(' ' + q) >= 0 ? 1 : 2, p[3], -p[5], p]);
  }
  out.sort((a, b) => a[0] - b[0] || a[1] - b[1] || a[2] - b[2]);
  return out.slice(0, 40).map((r) => r[3]).concat(starSearch(q));
}
function openSearch() {
  $('sheet-go').hidden = false;
  goHome();
  loadPlaces().then(() => { renderResults(); renderCats(); }).catch((e) => { $('gomsg').textContent = 'Could not load the place list: ' + e.message; });
  loadHikes().then(() => { renderHikes(); renderCats(); }).catch(() => {});
  if (matchMedia('(pointer:fine)').matches) setTimeout(() => $('q').focus(), 30);      // on a phone the keyboard would cover the categories
}
let addrQ = '';
function renderAddresses(q) {
  const list = $('results');
  addrQ = q;
  $('gomsg').textContent = addrIx ? '' : 'Loading the address index…';
  Promise.all([loadAddresses(), loadPlaces().catch(() => null)]).then(() => {
    if (addrQ !== q) return;
    const res = findAddress(q);
    list.textContent = '';
    $('gomsg').textContent = res.length ? '' : 'No address matches. Try "6801 Hollywood Blvd" or add the city: "100 Main St, Santa Monica".';
    for (const o of res) {
      const li = document.createElement('li'), b = document.createElement('button');
      b.type = 'button';
      b.innerHTML = '<span class="pn"></span><span class="pk"></span>';
      b.firstChild.textContent = o.label;
      b.lastChild.textContent = o.where;
      b.onclick = () => goChoice({name: o.label, sub: o.where, x: o.x, y: o.y, go: () => goAddress(o)});
      li.appendChild(b); list.appendChild(li);
    }
  }).catch((e) => { if (addrQ === q) $('gomsg').textContent = 'Could not load addresses: ' + e.message; });
}
function renderResults() {
  if (/^\s*\d+\s+\S/.test($('q').value)) { goBrowse(false); renderAddresses($('q').value); return; }
  const list = $('results'), res = search($('q').value);
  list.textContent = '';
  goBrowse(!$('q').value.trim());
  if (!$('q').value.trim()) { $('gomsg').textContent = placesIdx ? placesIdx.length.toLocaleString() + ' places, landmarks and stations across LA County, or type an address.' : ''; }
  else $('gomsg').textContent = res.length ? '' : 'No match. Try a neighborhood, landmark, park or station name.';
  for (const p of res) {
    const li = document.createElement('li'), b = document.createElement('button');
    b.type = 'button';
    b.innerHTML = '<span class="pn"></span><span class="pk"></span>';
    b.firstChild.textContent = p[0];
    b.lastChild.textContent = KINDS[p[3]] + (p[4] ? ' · ' + p[4] : '');
    b.onclick = () => goChoice({name: p[0], sub: KINDS[p[3]] + (p[4] ? ' · ' + p[4] : ''), x: p[1], y: p[2], go: () => jumpTo(p)});
    li.appendChild(b); list.appendChild(li);
  }
}
$('q').addEventListener('input', renderResults);
$('q').addEventListener('keydown', (e) => {
  if (e.key === 'Enter') {
    if (tryCode($('q').value)) { $('q').value = ''; $('sheet-go').hidden = true; return; }
    if (/^\s*\d+\s+\S/.test($('q').value)) {
      const q = $('q').value;
      Promise.all([loadAddresses(), loadPlaces().catch(() => null)]).then(() => { const r = findAddress(q); if (r[0]) { $('sheet-go').hidden = true; goAddress(r[0]); } }).catch(() => {});
      return;
    }
    const r = search($('q').value);
    if (r[0]) { $('sheet-go').hidden = true; jumpTo(r[0]); }
  }
  if (e.key === 'Escape') $('sheet-go').hidden = true;
});
$('bgo').onclick = openSearch;
$('goclose').onclick = () => { $('sheet-go').hidden = true; };
$('sheet-go').addEventListener('click', (e) => { if (e.target.id === 'sheet-go') $('sheet-go').hidden = true; });

let jumpTarget = null;
function jumpTo(p, heading, noHash) {
  // stand back from the target so a building lands in view, then settle on a free spot once tiles arrive;
  // some landmarks carry a hand-picked standpoint instead (p[6]: x, y, heading, pitch)
  const a = heading != null ? heading : P.a;
  let sp = p[6];
  setSoar(false, true);
  if (!sp) for (const v of VENUES) if (v.stand && (v.kind === 'football' || v.kind === 'soccer' || v.kind === 'baseball' || v.kind === 'stage') && Math.hypot(p[1] - v.x, p[2] - v.y) < 70) { sp = v.stand; break; }    // a stadium: into its seats
  meltStart();
  if (sp) { P.x = sp[0]; P.y = sp[1]; P.a = headingToA(sp[2]); P.pitch = (sp[3] || 0) * W / 240; }
  else { P.x = p[1] - Math.cos(a) * 25; P.y = p[2] - Math.sin(a) * 25; P.a = a; P.pitch = 0; }
  jumpTarget = {x: p[1], y: p[2], name: p[0], settled: false, t: performance.now(), fixed: !!sp, lift: sp ? sp[4] || 0 : 0};
  eyeReady = false;
  stream(true);
  if (!noHash) try { history.replaceState(null, '', '#' + slug(p[0])); } catch (e) { /* sandboxed */ }
}
function settleJump() {
  if (!jumpTarget || jumpTarget.settled) return;
  if (missingWithin(60) && performance.now() - jumpTarget.t < 15000) return;
  if (jumpTarget.fixed) { snapEye(jumpTarget.lift); jumpTarget.settled = true; return; }
  const [fx, fy] = freeSpot(P.x, P.y);
  P.x = fx; P.y = fy;
  const d = Math.hypot(jumpTarget.x - P.x, jumpTarget.y - P.y);
  if (d > 3) P.a = Math.atan2(jumpTarget.y - P.y, jumpTarget.x - P.x);
  snapEye();
  jumpTarget.settled = true;
}

/* ------------------------------------------------------------------ persistence */
let saveT = 0;
function saveLater() {
  if (saveT) return;
  saveT = setTimeout(() => { saveT = 0; try { localStorage.setItem('doomview-la-pos', JSON.stringify({x: P.x, y: P.y, a: P.a})); } catch (e) { /* storage blocked */ } }, 1500);
}

/* ------------------------------------------------------------------ Overpass developer loader */
function query() { const b = $('bbox').value.split(',').map((s) => s.trim()).join(','); return '[out:json][timeout:25];\n(\n  way["building"](' + b + ');\n  relation["building"](' + b + ');\n  way["highway"](' + b + ');\n  node["natural"="tree"](' + b + ');\n);\nout geom;'; }
function refreshQ() { const q = query(); $('qtext').textContent = q; $('l1').href = 'https://overpass-api.de/api/interpreter?data=' + encodeURIComponent(q); $('l2').href = 'https://overpass-turbo.eu/?Q=' + encodeURIComponent(q) + '&R'; }
$('bbox').addEventListener('input', refreshQ);
refreshQ();
const msg = (t) => { $('msg').textContent = t; };
function num(v) { if (v == null) return NaN; const s = String(v); let f = parseFloat(s); if (/'|ft/.test(s)) f *= 0.3048; return f; }
const VEH = {motorway: 1, motorway_link: 1, trunk: 2, trunk_link: 2, primary: 3, primary_link: 3, secondary: 4, secondary_link: 4, tertiary: 5, tertiary_link: 5, unclassified: 6, residential: 6, road: 6, service: 7, living_street: 8, track: 9};
const FOOT = {pedestrian: 20, footway: 21, path: 22, cycleway: 23, steps: 24};
const RWD = {1: 14.5, 2: 13, 3: 14, 4: 12, 5: 10.5, 6: 9.5, 7: 5, 8: 6, 9: 3.5, 20: 6, 21: 2.5, 22: 1.8, 23: 2.5, 24: 2.5};
function fromOverpass(js) {
  const els = js && js.elements;
  if (!Array.isArray(els)) throw new Error('That is not Overpass JSON: there is no "elements" array.');
  const [E0, N0] = world.manifest.origin, pj = (g) => { const u = UTM.fwd(g.lat, g.lon); return [u[0] - E0, u[1] - N0]; };
  const tiles = new Map(), tileOf = (tx, ty) => { const k = tx * 65536 + ty; if (!tiles.has(k)) tiles.set(k, {tx, ty, B: [], R: [], T: []}); return tiles.get(k); };
  const height = (t) => { let h = num(t.height); if (!(h > 0)) { const lv = num(t['building:levels']); h = lv > 0 ? lv * 3.5 + 1.5 : ({house: 7, detached: 7, residential: 9, garage: 3.5, garages: 3.5, shed: 3}[t.building] || 10); } return cl(h, 2.5, 400); };
  const skipB = (t) => /^(roof|carport|no)$/.test(t.building || '') || t.location === 'underground';
  const addPoly = (g, t) => {
    let pts = g.filter(Boolean).map(pj);
    if (pts.length > 1 && pts[0][0] === pts[pts.length - 1][0] && pts[0][1] === pts[pts.length - 1][1]) pts.pop();
    if (pts.length < 3) return;
    let ar = 0; for (let k = 0; k < pts.length; k++) { const a = pts[k], b = pts[(k + 1) % pts.length]; ar += a[0] * b[1] - b[0] * a[1]; }
    if (Math.abs(ar) < 8) return;
    if (ar < 0) pts.reverse();
    const xs = pts.map((p) => p[0]), ys = pts.map((p) => p[1]);
    for (let ty = Math.floor(Math.min(...ys) / TILE); ty <= Math.floor(Math.max(...ys) / TILE); ty++)
      for (let tx = Math.floor(Math.min(...xs) / TILE); tx <= Math.floor(Math.max(...xs) / TILE); tx++) tileOf(tx, ty).B.push({pts, h: height(t), name: t.name || ''});
  };
  for (const e of els) {
    const t = e.tags || {};
    if (e.type === 'way' && e.geometry) {
      if (t.building && !skipB(t)) addPoly(e.geometry, t);
      else if (t.highway && t.area !== 'yes' && t.tunnel !== 'yes' && t.covered !== 'yes' && !(num(t.layer) < 0)) {
        const kind = VEH[t.highway] || FOOT[t.highway];
        if (!kind) continue;
        let w = num(t.width);
        if (!(w > 0)) w = num(t.lanes) > 0 && kind < 20 ? num(t.lanes) * 3.4 + 2 : RWD[kind];
        const pts = e.geometry.filter(Boolean).map(pj);
        const xs = pts.map((p) => p[0]), ys = pts.map((p) => p[1]);
        const r = {pts, kind, w: cl(w, 1.5, 40), flags: (t.oneway === 'yes' ? 1 : 0) | (t.bridge && t.bridge !== 'no' ? 2 : 0), name: t.name || t.ref || ''};
        for (let ty = Math.floor((Math.min(...ys) - 20) / TILE); ty <= Math.floor((Math.max(...ys) + 20) / TILE); ty++)
          for (let tx = Math.floor((Math.min(...xs) - 20) / TILE); tx <= Math.floor((Math.max(...xs) + 20) / TILE); tx++) tileOf(tx, ty).R.push(r);
      }
    } else if (e.type === 'relation' && t.building && !skipB(t) && e.members) {
      for (const m of e.members) if (m.role !== 'inner' && m.geometry) addPoly(m.geometry, t);
    } else if (e.type === 'node' && t.natural === 'tree') {
      const p = pj(e), palm = /palm|Washingtonia|Phoenix|Syagrus/i.test((t.genus || '') + (t.species || '') + (t.taxon || ''));
      tileOf(Math.floor(p[0] / TILE), Math.floor(p[1] / TILE)).T.push([p[0], p[1], palm ? 0 : 3]);
    }
  }
  // flatten into the worker's tile layout; terrain comes from the loaded tile, else the horizon grid
  const out = [];
  for (const f of tiles.values()) {
    const x0 = f.tx * TILE, y0 = f.ty * TILE, real = tileAt(f.tx, f.ty);
    let Z;
    if (real && !real.void) Z = {n: real.zn, step: real.zstep, z: real.z.slice(), water: real.water ? real.water.slice() : null};
    else { const n = 51, z = new Float32Array(n * n); for (let j = 0; j < n; j++) for (let i = 0; i < n; i++) z[j * n + i] = farZ(x0 + i * 10, y0 + j * 10); Z = {n, step: 10, z, water: null}; }
    const zAt = (x, y) => { const s = Z.step, n = Z.n; const gx = cl((x - x0) / s, 0, n - 1.001), gy = cl((y - y0) / s, 0, n - 1.001), ix = gx | 0, iy = gy | 0, fx = gx - ix, fy = gy - iy, i = iy * n + ix; return (Z.z[i] * (1 - fx) + Z.z[i + 1] * fx) * (1 - fy) + (Z.z[i + n] * (1 - fx) + Z.z[i + n + 1] * fx) * fy; };
    const names = [], nameIx = new Map(), nm = (s) => { if (!s) return -1; if (!nameIx.has(s)) { nameIx.set(s, names.length); names.push(s); } return nameIx.get(s); };
    const nb = f.B.length, B = {n: nb, ringCount: new Uint16Array(nb).fill(1), ringSize: new Uint32Array(nb), kind: new Uint8Array(nb), h: new Float32Array(nb), minh: new Float32Array(nb), base: new Float32Array(nb), name: new Int32Array(nb)};
    const bxy = [];
    f.B.forEach((b, i) => { B.ringSize[i] = b.pts.length; B.h[i] = b.h; B.name[i] = nm(b.name); let mn = Infinity; for (const p of b.pts) { bxy.push(p[0], p[1]); mn = Math.min(mn, zAt(p[0], p[1])); } B.base[i] = mn; });
    B.xy = Float64Array.from(bxy);
    const nr = f.R.length, R = {n: nr, npts: new Uint32Array(nr), kind: new Uint8Array(nr), flags: new Uint8Array(nr), w: new Float32Array(nr), name: new Int32Array(nr)};
    const rxy = [];
    f.R.forEach((r, i) => { R.npts[i] = r.pts.length; R.kind[i] = r.kind; R.flags[i] = r.flags; R.w[i] = r.w; R.name[i] = nm(r.name); for (const p of r.pts) rxy.push(p[0], p[1]); });
    R.xy = Float64Array.from(rxy);
    const nt = f.T.length, Tt = {n: nt, type: Uint8Array.from(f.T.map((t) => t[2])), xy: Float64Array.from(f.T.flatMap((t) => [t[0], t[1]]))};
    out.push({tx: f.tx, ty: f.ty, names, Z, B, R, T: Tt, A: {n: 0}});
  }
  return out;
}
function loadText(txt) {
  try {
    const tiles = fromOverpass(JSON.parse(txt));
    if (!tiles.length) throw new Error('No buildings, roads or trees in that data.');
    msg('Building ' + tiles.length + ' tiles…');
    worker.post({t: 'build', tiles});
    // walk to the middle of the pasted area
    let sx = 0, sy = 0;
    for (const t of tiles) { sx += t.tx * TILE + 250; sy += t.ty * TILE + 250; }
    jumpTo(['Pasted area', sx / tiles.length, sy / tiles.length, 4, '', 0]);
    $('sheet').hidden = true;
  } catch (e) { msg(e.message || String(e)); }
}
$('bload').onclick = () => { $('sheet-go').hidden = true; $('sheet').hidden = false; msg(''); };
$('cls').onclick = () => { $('sheet').hidden = true; };
$('sheet').addEventListener('click', (e) => { if (e.target.id === 'sheet') $('sheet').hidden = true; });
$('go').onclick = () => loadText($('ta').value);
$('file').onchange = (e) => { const f = e.target.files[0]; if (!f) return; msg('Reading ' + Math.round(f.size / 1024) + ' KB…'); f.text().then(loadText, (err) => msg(String(err))); };
$('cp').onclick = () => { navigator.clipboard.writeText(query()).then(() => msg('Query copied.'), () => msg('Copy was blocked here. Select the query text instead.')); };

/* ------------------------------------------------------------------ boot */
const DEFAULT = {name: '2nd St & Grand Ave', lat: 34.05428, lon: -118.24932, heading: 300};
function llToLocal(lat, lon) { const u = UTM.fwd(lat, lon); return [u[0] - world.manifest.origin[0], u[1] - world.manifest.origin[1]]; }
function headingToA(deg) { return (90 - deg) * Math.PI / 180; }

async function start(hotData) {
  resize();
  const mr = await fresh('d/manifest.json');
  if (!mr.ok) throw new Error('Could not load the map manifest (' + mr.status + ').');
  world.manifest = await mr.json();
  if (world.manifest.looks) { WALLP = world.manifest.looks.wall; ROOFP = world.manifest.looks.roof; }
  world.NTX = world.manifest.grid[0]; world.NTY = world.manifest.grid[1];
  world.grid = new Array(world.NTX * world.NTY);
  try {
    const m = JSON.parse(localStorage.getItem('doomview-la-mood') || 'null');
    if (m && SKIES[m.sky]) TOD.sky = m.sky;
    if (m && (TIMES[m.time] !== undefined || m.time === 'live')) { TOD.mode = m.time; if (TIMES[m.time] !== undefined) TOD.h = TIMES[m.time]; }
  } catch (e) { /* storage blocked */ }
  applyTime();
  rangeTick();
  worker = await startWorker(onWorker);
  worker.post({t: 'init', manifest: world.manifest, base: new URL('.', location.href).href});
  // where to stand: viewer hot-reload state, a #place link, the last position, or downtown
  let placed = false;
  if (hotData && hotData.x) { P.x = hotData.x; P.y = hotData.y; P.a = hotData.a; P.pitch = hotData.pitch || 0; placed = true; }
  const h = decodeURIComponent(location.hash.slice(1));
  if (!placed && h) {
    try {
      await loadPlaces();
      const p = placesIdx.find((q) => slug(q[0]) === h);
      if (p) { jumpTo(p); placed = true; }
    } catch (e) { /* place list unavailable */ }
  }
  if (ATTRACT) {
    const q = new URLSearchParams(location.search), num = (k) => +q.get(k) || 0;
    if (q.get('lat')) { attract({id: q.get('id'), lat: num('lat'), lon: num('lon'), hd: num('hd'), pitch: num('pitch'), up: num('up'), w: num('w'), zoom: num('zoom'), hour: num('hour'), time: q.get('time'), sky: q.get('sky'), range: q.get('range')}); placed = true; }
  }
  if (!placed) {
    try { const s = JSON.parse(localStorage.getItem('doomview-la-pos') || 'null'); if (s && isFinite(s.x)) { P.x = s.x; P.y = s.y; P.a = s.a; placed = true; } } catch (e) { /* storage blocked */ }
  }
  if (!placed) { const [x, y] = llToLocal(DEFAULT.lat, DEFAULT.lon); P.x = x; P.y = y; P.a = headingToA(DEFAULT.heading); }
  stream(true);
  loadPlaces().catch(() => {});
  loadRegions().catch((e) => console.warn('regions', e));
  loadProps().catch((e) => console.warn('props', e)).then(extrasInit);
  fresh(world.base + 'd/air.json').then((r) => (r.ok ? r.json() : null)).then((j) => { if (j) AIR = airInit(j); }).catch(() => {});
  loadHikes().catch(() => {});
  if (window.claude && typeof window.claude.use === 'function') window.claude.use('downloads').then((d) => { downloads = d; }, () => {});
  hint(!ATTRACT);
  if (window.claude && window.claude.hot && window.claude.hot.snapshot) window.claude.hot.snapshot(() => ({x: P.x, y: P.y, a: P.a, pitch: P.pitch}));
  let last = performance.now(), acc = 0, nfr = 0;
  function loop(now) {
    const dt = Math.min(0.05, (now - last) / 1000);
    stats.frameMs = stats.frameMs * 0.9 + (now - last) * 0.1;
    acc += now - last; nfr++;
    if (acc > 1000) { stats.fps = nfr * 1000 / acc; acc = 0; nfr = 0; pixWatch(stats.renderMs || 0); }
    last = now; tick++;
    if (img && world.grid) try {
      if (!eyeReady && world.far) snapEye();
      settleJump();
      tickTime(dt);
      waveT = Math.floor(now / 280);
      update(dt);
      stream(false);
      shadowTick(stats.frameMs > 19 ? 0.9 : 2.2);
      render();
      if (rec.on) rec.frames.push([now, stats.lastRenderMs, missingWithin(300), P.x, P.y]);
      if (mapOn) drawMap();
      if (tick % 6 === 0) hud();
      if (dbgOn && tick % 10 === 0) $('dbg').textContent = stats.fps.toFixed(0) + ' fps · render ' + stats.renderMs.toFixed(1) + ' ms · W ' + W + ' · tiles ' + world.count + ' · ' + (stats.bytes / 1048576).toFixed(1) + ' MB';
    } catch (e) {
      // one bad frame must not stop the world: drop whatever show or game was running and carry on
      if (stats.errors.length < 20) { stats.errors.push(String(e && e.stack || e)); console.error(e); }
      try { if (SHOW) showEnd(); if (GAME) gameEnd(); RIDE = null; melt = null; } catch (e2) { SHOW = null; GAME = null; }
    }
    requestAnimationFrame(loop);
  }
  requestAnimationFrame(loop);
}
let dbgOn = false;
addEventListener('keydown', (e) => { if (e.key === 'F' && e.shiftKey) { dbgOn = !dbgOn; $('dbg').hidden = !dbgOn; } });

/* ================================================================== fun: cars, people, photos, hikes, secrets, codes */

/* ---------- sprite builders ---------- */
function fillPoly(d, w, h, xs, ys, col) {
  const y0 = Math.max(0, Math.floor(Math.min.apply(null, ys))), y1 = Math.min(h - 1, Math.ceil(Math.max.apply(null, ys)));
  for (let y = y0; y <= y1; y++) {
    const yc = y + 0.5;
    let xl = 1e9, xr = -1e9;
    for (let k = 0; k < xs.length; k++) {
      const j = (k + 1) % xs.length, ya = ys[k], yb = ys[j];
      if (ya === yb || (ya - yc) * (yb - yc) > 0) continue;
      const x = xs[k] + (yc - ya) * (xs[j] - xs[k]) / (yb - ya);
      if (x < xl) xl = x;
      if (x > xr) xr = x;
    }
    if (xl > xr) continue;
    for (let x = Math.max(0, Math.ceil(xl - 0.5)); x <= Math.min(w - 1, Math.floor(xr - 0.5)); x++) d[y * w + x] = col;
  }
}
const CAR_COLOURS = [[232, 232, 228], [190, 194, 198], [40, 42, 46], [120, 124, 128], [170, 40, 36], [44, 76, 140], [40, 84, 60], [204, 186, 150], [228, 196, 52], [96, 40, 44]];
function carBoxes(type) {
  const B = [];
  const wheels = (fx, bx, y) => { for (const x of [fx, bx]) { B.push(['dark', x - 0.36, x + 0.36, -y, -y + 0.16, 0, 0.66], ['dark', x - 0.36, x + 0.36, y - 0.16, y, 0, 0.66]); } };
  if (type === 'sedan') {
    B.push(['paint', -2.3, 2.3, -0.9, 0.9, 0.3, 1.0], ['glass', -1.25, 0.95, -0.8, 0.8, 1.0, 1.42], ['paint', -1.15, 0.85, -0.78, 0.78, 1.42, 1.47]);
    wheels(1.45, -1.45, 0.94);
    B.push(['head', 2.29, 2.34, -0.82, -0.5, 0.6, 0.78], ['head', 2.29, 2.34, 0.5, 0.82, 0.6, 0.78], ['tail', -2.34, -2.29, -0.86, -0.56, 0.68, 0.86], ['tail', -2.34, -2.29, 0.56, 0.86, 0.68, 0.86]);
  } else if (type === 'suv') {
    B.push(['paint', -2.4, 2.4, -0.95, 0.95, 0.4, 1.22], ['glass', -2.15, 1.05, -0.88, 0.88, 1.22, 1.78], ['paint', -2.1, 0.95, -0.86, 0.86, 1.78, 1.84]);
    wheels(1.55, -1.55, 1.0);
    B.push(['head', 2.39, 2.44, -0.86, -0.52, 0.8, 0.98], ['head', 2.39, 2.44, 0.52, 0.86, 0.8, 0.98], ['tail', -2.44, -2.39, -0.9, -0.6, 0.85, 1.05], ['tail', -2.44, -2.39, 0.6, 0.9, 0.85, 1.05]);
  } else if (type === 'bus') {
    B.push(['silver', -6, 6, -1.27, 1.27, 0.35, 3.05], ['glass', -5.6, 5.6, -1.3, 1.3, 1.2, 2.5], ['glass', 5.96, 6.03, -1.15, 1.15, 1.05, 2.65], ['orange', -6.02, 6.02, -1.29, 1.29, 0.82, 1.08]);
    wheels(4.2, -3.8, 1.3);
  } else {           // the taco truck
    B.push(['white', -3, 1.3, -1.1, 1.1, 0.45, 3.0], ['white', 1.3, 3.0, -1.05, 1.05, 0.45, 1.9], ['glass', 1.6, 3.03, -1.0, 1.0, 1.25, 1.85],
      ['red', -3.03, 1.32, -1.13, 1.13, 0.95, 1.3], ['yellow', -3.03, 1.32, -1.13, 1.13, 1.3, 1.55], ['glass', -2.4, 0.6, -1.14, 1.14, 1.75, 2.5]);
    wheels(2.2, -2.0, 1.1);
  }
  return B;
}
const carCache = new Map();
function carSprites(type, ci) {
  const key = type + ci;
  if (carCache.has(key)) return carCache.get(key);
  const MAT = {paint: CAR_COLOURS[ci], glass: [56, 68, 82], dark: [26, 26, 28], head: [244, 240, 214], tail: [200, 30, 26], white: [236, 236, 230],
    red: [200, 46, 40], yellow: [236, 196, 50], orange: [232, 120, 30], silver: [204, 206, 206]};
  const boxes = carBoxes(type), S = 8, out = [];
  for (let r = 0; r < 8; r++) {
    const ph = r * Math.PI / 4, vx = -Math.cos(ph), vy = -Math.sin(ph), rxv = -Math.sin(ph), ryv = Math.cos(ph);
    const faces = [];
    for (const [m, x0, x1, y0, y1, z0, z1] of boxes) {
      const col = MAT[m], cs = [[x0, y0], [x1, y0], [x1, y1], [x0, y1]], ns = [[0, -1], [1, 0], [0, 1], [-1, 0]];
      for (let k = 0; k < 4; k++) {
        const [nx, ny] = ns[k];
        if (nx * vx + ny * vy >= 0) continue;
        const a = cs[k], b = cs[(k + 1) & 3];
        faces.push({p: [[a[0], a[1], z0], [b[0], b[1], z0], [b[0], b[1], z1], [a[0], a[1], z1]], col, l: m === 'head' || m === 'tail' ? 1 : 0.74 + 0.26 * Math.max(0, nx * 0.55 - ny * 0.84), e: m === 'head' || m === 'tail'});
      }
      faces.push({p: [[x0, y0, z1], [x1, y0, z1], [x1, y1, z1], [x0, y1, z1]], col, l: 1.08});
    }
    let mnx = 1e9, mxx = -1e9, mny = 1e9, mxy = -1e9;
    for (const f of faces) {
      f.s = f.p.map(([x, y, z]) => { const dp = x * vx + y * vy; return [x * rxv + y * ryv, z + dp * 0.22, dp]; });
      f.dep = f.s.reduce((a, q) => a + q[2], 0) / 4;
      for (const q of f.s) { if (q[0] < mnx) mnx = q[0]; if (q[0] > mxx) mxx = q[0]; if (q[1] < mny) mny = q[1]; if (q[1] > mxy) mxy = q[1]; }
    }
    const w = Math.ceil((mxx - mnx) * S) + 2, h = Math.ceil((mxy - mny) * S) + 2, d = new Uint32Array(w * h);
    faces.sort((a, b) => b.dep - a.dep);
    for (const f of faces) {
      const c = f.col.map((v) => Math.min(255, v * f.l | 0));
      fillPoly(d, w, h, f.s.map((q) => (q[0] - mnx) * S + 1), f.s.map((q) => (mxy - q[1]) * S + 1), f.e ? pkE(c[0], c[1], c[2]) : pk(c[0], c[1], c[2]));
    }
    out.push({w, h, d, wh: (mxy - mny) + 2 / S});
  }
  carCache.set(key, out);
  return out;
}
/* ---------- people: Doom-style 2D sprites ----------
   An original cast of Angelenos, painted in code the way Doom's sprites were painted: chunky pixels in four
   tones lit from the upper left, dark edges, eight rotations (five drawn, three mirrored), a four-frame walk
   and a standing frame. */
const FIG_W = 28, FIG_H = 60;
const SKINS = [[244, 202, 164], [228, 176, 130], [200, 138, 98], [152, 100, 66], [106, 68, 46]];
const HAIRS = [[34, 26, 22], [88, 58, 34], [198, 158, 86], [156, 156, 156], [130, 50, 32]];
const CAST = [
  {top: [244, 244, 240], sleeve: [30, 86, 168], bot: [52, 72, 120], shoe: [240, 240, 236], hat: 'cap', hatC: [30, 86, 168], jersey: true,
    lines: ['Nine-run lead or not, I stay till the last out.', 'Best view in baseball is the top deck. Fight me.']},
  {top: [70, 176, 170], arms: 'bare', bot: [236, 128, 40], legs: 'shorts', hair: 'shaggy', hairC: [214, 180, 100],
    lines: ['Waves were glassy at sunrise. You missed it.', 'Zuma, County Line, then tacos. That is the whole plan.']},
  {top: [236, 72, 136], arms: 'bare', bot: [36, 36, 42], shoe: [140, 232, 80], hair: 'ponytail', band: [140, 232, 80],
    lines: ['Mile nine. Do not talk to me. Okay, talk to me.', 'The stairs in Santa Monica will humble you.']},
  {top: [120, 124, 130], arms: 'long', hood: true, bot: [176, 150, 108], legs: 'shorts', shoe: [30, 30, 32], hat: 'beanie', hatC: [200, 60, 44], extra: 'deck',
    lines: ['Venice skatepark at golden hour. Trust me.', 'Every ledge downtown has a security guard now.']},
  {top: [40, 48, 70], arms: 'long', suit: [190, 40, 40], bot: [40, 48, 70], shoe: [24, 22, 22], hair: 'short',
    lines: ['Call at three, pitch at four, and the 10 between them.', 'Downtown is back. I say that every year.']},
  {top: [214, 64, 60], aloha: true, bot: [196, 176, 132], legs: 'shorts', shoe: [244, 244, 240], hat: 'bucket', hatC: [232, 224, 196], extra: 'camera',
    lines: ['Which way to the Hollywood Sign? Wait, that is it?', 'Is it always this sunny? It is always this sunny.']},
  {top: [196, 160, 226], crop: true, bot: [70, 96, 150], shoe: [244, 244, 240], hair: 'long', hairC: [60, 36, 24], extra: 'phone', shades: true,
    lines: ['Hold on, the light is perfect right now.', 'Content first, brunch second. Okay, brunch first.']},
  {top: [110, 128, 70], bot: [176, 156, 112], shoe: [110, 74, 44], hat: 'sunhat', hatC: [212, 196, 150], extra: 'pack', packC: [196, 86, 40],
    lines: ['Did Echo Mountain at dawn. Saw a deer and a guy in a cape.', 'Bring more water than you think.']},
  {top: [170, 110, 150], arms: 'long', buttons: true, bot: [120, 120, 128], legs: 'skirt', shoe: [60, 40, 30], hair: 'bun', hairC: [206, 206, 206], extra: 'purse',
    lines: ['This was all orange groves once. Well, my mother remembers.', 'You look hungry. There is a bakery two blocks down.']},
  {top: [28, 28, 32], bot: [56, 70, 104], shoe: [24, 22, 22], hair: 'long', hairC: [24, 20, 18], extra: 'guitar',
    lines: ['Played the Troubadour once. Well, the parking lot.', 'The Sunset Strip still has some teeth.']},
  {top: [244, 244, 240], apron: [196, 50, 44], bot: [40, 40, 46], shoe: [24, 22, 22], hat: 'cap', hatC: [196, 50, 44],
    lines: ['Al pastor, extra pineapple. You are welcome.', 'Best salsa in the county is in my truck.']},
  {top: [196, 176, 120], bot: [70, 84, 56], shoe: [92, 64, 40], hat: 'ranger', hatC: [120, 96, 60],
    lines: ['Stay on the trail. The rattlesnakes are not kidding.', 'Fire danger is high. Every day. Forever.']},
  {top: [176, 40, 40], arms: 'long', flannel: true, bot: [44, 56, 92], shoe: [120, 76, 40], hair: 'short', beard: true,
    lines: ['This coffee is single-origin. So am I.', 'Silver Lake was better before. Before what? Before.']},
  {top: [244, 204, 40], bot: [60, 110, 190], legs: 'shorts', shoe: [236, 64, 60], hair: 'short', kid: true,
    lines: ['Did you see the giant donut? IT IS A DONUT.', 'I am going to be a pitcher. Or a dinosaur.']},
  {top: [214, 40, 36], arms: 'bare', bot: [214, 40, 36], legs: 'shorts', hair: 'short', hairC: [220, 190, 120], shades: true,
    lines: ['Swim near a tower. That is the whole tip.', 'Rip currents look calm. That is the trick.']},
  {top: [60, 130, 110], arms: 'long', hood: true, bot: [40, 40, 46], shoe: [240, 240, 236], hair: 'ponytail', extra: 'dog',
    lines: ['Five dogs, one leash budget.', 'Every dog in Los Feliz knows me by name.']}
];
const tone4 = (c) => [pk(Math.min(255, c[0] * 1.16 + 12 | 0), Math.min(255, c[1] * 1.16 + 12 | 0), Math.min(255, c[2] * 1.16 + 12 | 0)),
  pk(c[0], c[1], c[2]), pk(c[0] * 0.72 | 0, c[1] * 0.72 | 0, c[2] * 0.72 | 0), pk(c[0] * 0.48 | 0, c[1] * 0.48 | 0, c[2] * 0.48 | 0)];
const toneOf = (s) => s > 0.45 ? 0 : s > -0.08 ? 1 : s > -0.52 ? 2 : 3;
let figSkin = null;   // the figure being painted's skin tones: cloth gets texture noise, skin stays clean
const grain = (T, x, y) => T === figSkin ? 0 : hsh(x * 31 + y, y * 17 - x) < 0.06 ? 1 : 0;
function fPlot(S, x, y, c) { x |= 0; y |= 0; if (x >= 0 && y >= 0 && x < S.w && y < S.h) S.d[y * S.w + x] = c; }
// a ball lit from the upper left
function fBlob(S, cx, cy, rx, ry, T, dim) {
  for (let y = Math.floor(cy - ry); y <= cy + ry; y++) for (let x = Math.floor(cx - rx); x <= cx + rx; x++) {
    const nx = (x + 0.5 - cx) / rx, ny = (y + 0.5 - cy) / ry, q = nx * nx + ny * ny;
    if (q <= 1) fPlot(S, x, y, T[Math.min(3, toneOf(-0.6 * nx - 0.42 * ny + 0.3 * (1 - q)) + (dim | 0))]);
  }
}
// a tapered capsule (an arm, a leg), its upper-left side lit
function fLimb(S, x0, y0, x1, y1, r0, r1, T, dim) {
  const dx = x1 - x0, dy = y1 - y0, L2 = dx * dx + dy * dy || 1e-6, rm = Math.max(r0, r1) + 1;
  for (let y = Math.floor(Math.min(y0, y1) - rm); y <= Math.max(y0, y1) + rm; y++) for (let x = Math.floor(Math.min(x0, x1) - rm); x <= Math.max(x0, x1) + rm; x++) {
    const ax = x + 0.5 - x0, ay = y + 0.5 - y0, t = Math.max(0, Math.min(1, (ax * dx + ay * dy) / L2));
    const ex = ax - t * dx, ey = ay - t * dy, r = r0 + (r1 - r0) * t;
    if (ex * ex + ey * ey <= r * r) fPlot(S, x, y, T[Math.min(3, toneOf((-0.66 * ex - 0.44 * ey) / r + 0.12) + (dim | 0) + grain(T, x, y))]);
  }
}
// a torso, shoulders to hips, shaded as a cylinder
function fTorso(S, cx, y0, y1, w0, w1, T, dim, pat) {
  for (let y = Math.floor(y0); y < y1; y++) {
    const k = y + 0.5 - y0, f = k / (y1 - y0);
    const hw = w0 + (w1 - w0) * f - (k < 2 ? (2 - k) * 0.9 : 0);
    for (let x = Math.floor(cx - hw); x < cx + hw; x++) {
      const nx = (x + 0.5 - cx) / hw;
      if (Math.abs(nx) > 1) continue;
      let t = Math.min(3, toneOf(-0.66 * nx + 0.2 - 0.3 * f) + (dim | 0) + grain(T, x, y));
      if (pat) t = pat(x, y, t);
      if (t >= 0) fPlot(S, x, y, T[t]);
    }
  }
}
function fOutline(S) {
  const {w, h, d} = S, o = d.slice();
  for (let y = 0; y < h; y++) for (let x = 0; x < w; x++) {
    if (d[y * w + x]) continue;
    const n = (x > 0 && d[y * w + x - 1]) || (x < w - 1 && d[y * w + x + 1]) || (y > 0 && d[(y - 1) * w + x]) || (y < h - 1 && d[(y + 1) * w + x]) || 0;
    if (n) o[y * w + x] = pk((n & 255) * 0.3 | 0, (n >> 8 & 255) * 0.3 | 0, (n >> 16 & 255) * 0.3 | 0);
  }
  S.d = o;
  return S;
}
function fMirror(S) {
  const {w, h, d} = S, o = new Uint32Array(w * h);
  for (let y = 0; y < h; y++) for (let x = 0; x < w; x++) o[y * w + x] = d[y * w + w - 1 - x];
  return {w, h, d: o};
}
const DIGITS = {3: ['111', '..1', '111', '..1', '111'], 4: ['1.1', '1.1', '111', '..1', '..1']};
/* one figure: view 0 front, 1 front three-quarter, 2 profile, 3 back three-quarter, 4 back (1-3 face screen
   left); frame 0-3 walking (left foot forward, passing, right foot forward, passing), 4 standing */
function figure(c, view, frame, selfie) {
  const S = {w: FIG_W, h: FIG_H, d: new Uint32Array(FIG_W * FIG_H)};
  const T = {skin: tone4(c.skinC), top: tone4(c.top), sleeve: tone4(c.sleeve || c.top), bot: tone4(c.bot), shoe: tone4(c.shoe || c.skinC),
    hair: tone4(c.hairC), hat: c.hatC ? tone4(c.hatC) : null, dark: tone4([34, 30, 30])};
  figSkin = T.skin;
  const turn = [0, 0.55, 1, 0.55, 0][view], back = view >= 3, faceOn = view <= 1, prof = view === 2;
  const cx = 14, dir = view === 0 || view === 4 ? 0 : -1, D = dir || 1;
  const walk = frame < 4, A = walk ? [1, 0, -1, 0][frame] : 0, up = walk ? [0, 1, 0, -1][frame] : 0;
  const yHead = c.kid ? 9 : 8, ySh = 15.5, yHip = 31, yKnee = 43.5, yAnk = 54.5;
  const shW = 7.4 - 3.0 * turn, hipW = 5.4 - 1.5 * turn, legDX = 2.8 - 2.3 * turn;
  const headRX = (c.kid ? 5.4 : 4.8) - 0.3 * turn, headRY = c.kid ? 6 : 5.5, hx = cx + dir * 0.7 * turn;
  // legs and arms: index 0 is the far one in profile (drawn first, in shade)
  const legs = [0, 1].map((i) => {
    const sw = i ? -A : A, lifted = (up === 1 && i === 1) || (up === -1 && i === 0);
    const hipX = cx + (i ? 1 : -1) * legDX;
    let kx = hipX + dir * sw * 2.6 * turn, ky = yKnee, ax = hipX + dir * sw * 5.2 * turn, ay = yAnk;
    if (!prof) ay += (faceOn ? 1 : -1) * sw * 0.8 * (1 - turn);
    if (lifted) { kx = hipX + D * -0.4 + dir * 2.4 * turn; ky -= 2; ax = hipX - dir * 1.2 * turn; ay -= 4 * (0.5 + 0.5 * turn); }
    return {hipX, kx, ky, ax, ay, dim: turn > 0.5 && i === 0 ? 1 : 0};
  });
  const arms = [0, 1].map((i) => {
    const sw = -(i ? -A : A);
    const shX = prof ? cx + dir * 0.2 : cx + (i ? 1 : -1) * (shW - 0.9);
    let hX = shX + (i ? 0.6 : -0.6) * (1 - turn) + dir * sw * 4.2 * turn, hY = yHip - 1.2 - Math.abs(sw) * 1.1 * turn + (faceOn ? -1 : 1) * sw * 0.7 * (1 - turn);
    let eX = (shX + hX) / 2 - dir * 0.8 * turn * Math.abs(sw), eY = (ySh + hY) / 2 + 0.6;
    if (selfie && i === 0) { hX = 2.5; hY = 1.5; eX = 4.5; eY = 8.5; }
    return {shX, shY: ySh + 0.8, eX, eY, hX, hY, dim: turn > 0.5 && i === 0 ? 1 : 0};
  });
  const pants = c.legs !== 'shorts' && c.legs !== 'skirt';
  const drawLeg = (L) => {
    const thigh = pants || c.legs === 'shorts' ? T.bot : T.skin;
    fLimb(S, L.hipX, yHip, L.kx, L.ky, 2.8, 2.4, thigh, L.dim);
    fLimb(S, L.kx, L.ky, L.ax, L.ay, 2.3, 1.9, pants ? T.bot : T.skin, L.dim);
    if (c.legs === 'shorts') fLimb(S, L.hipX, yHip, L.hipX + (L.kx - L.hipX) * 0.55, yHip + (L.ky - yHip) * 0.55, 3.0, 2.7, T.bot, L.dim);
    if (c.shoe) fBlob(S, L.ax + dir * 1.3 * turn, L.ay + 1.6, 2.1 + 0.6 * turn, 1.5, T.shoe, L.dim);
    else fBlob(S, L.ax + dir * 1.0 * turn, L.ay + 1.4, 1.8 + 0.5 * turn, 1.2, T.skin, L.dim);
  };
  const drawArm = (R) => {
    const upper = c.arms === 'bare' ? T.skin : T.sleeve, lower = c.arms === 'long' || c.suit ? T.sleeve : T.skin;
    fLimb(S, R.shX, R.shY, R.eX, R.eY, 2.3, 1.9, upper, R.dim);
    fLimb(S, R.eX, R.eY, R.hX, R.hY, 1.9, 1.5, lower, R.dim);
    fBlob(S, R.hX, R.hY + 0.6, 1.7, 1.7, T.skin, R.dim);
  };
  const extraBack = () => {           // things carried on the back: drawn under the torso from the front, over it from behind
    if (c.extra === 'pack') { const pT = tone4(c.packC); if (back) fTorso(S, cx + dir * 0.5, ySh + 1, yHip - 3, shW - 1.2, shW - 0.6, pT, 0); else if (turn > 0.2) fBlob(S, cx - dir * (shW + 1.6), ySh + 7, 3.2, 7, pT, 1); }
    if (c.extra === 'guitar') {
      const gT = tone4([150, 92, 48]);
      if (back) { fLimb(S, cx + 4, ySh - 6, cx - 1, yHip - 2, 0.9, 0.9, tone4([60, 40, 26]), 0); fBlob(S, cx - 2, yHip - 1, 4.2, 5.2, gT, 0); fBlob(S, cx - 2, yHip - 1, 1.2, 1.2, T.dark, 0); }
      else if (turn > 0.2) { fLimb(S, cx - dir * 4, ySh - 6, cx - dir * 4.5, yHip, 0.9, 0.9, tone4([60, 40, 26]), 1); fBlob(S, cx - dir * 4.6, yHip - 1, 2.6, 5, gT, 1); }
      else fLimb(S, cx + 5, ySh - 6, cx + 4, ySh + 1, 0.8, 0.8, tone4([60, 40, 26]), 0);
    }
    if (c.hood && (back || turn > 0.5)) fBlob(S, hx - dir * 2.4 * turn, ySh - 0.5, 4.4, 2.6, T.top, 1);
  };
  // ---- paint, back to front
  if (c.hair === 'long' && !back) fTorso(S, hx, yHead - 2, ySh + 4, headRX + 0.4, headRX + 0.8, T.hair, 1);
  if (!back) extraBack();
  if (prof || turn > 0.5) drawArm(arms[0]);
  drawLeg(legs[0]); drawLeg(legs[1]);
  if (c.legs === 'skirt') fTorso(S, cx, yHip - 1, yKnee - 1, hipW + 0.4, hipW + 2.2, T.bot, 0);
  else fTorso(S, cx, yHip - 2, yHip + 3, hipW + 0.2, hipW + 0.5, T.bot, 0);
  const pat = c.flannel ? (x, y, t) => ((x % 4 === 0) || (y % 4 === 0)) ? Math.min(3, t + 1) : t
    : c.aloha ? (x, y, t) => hsh(x * 3 + view, y * 5) < 0.12 ? 0 : t : null;
  fTorso(S, cx, ySh - 1, c.crop ? yHip - 5 : yHip + 1, shW, hipW, T.top, 0, pat);
  if (c.crop) fTorso(S, cx, yHip - 5, yHip - 2, hipW - 0.2, hipW, T.skin, 0);
  if (faceOn) {                       // fronts of shirts
    const fx = cx + dir * 1.2 * turn;
    if (c.suit) { for (let y = ySh; y < ySh + 8; y++) { const wv = (ySh + 8 - y) * 0.35; for (let x = fx - wv; x <= fx + wv; x++) fPlot(S, x, y, pk(236, 236, 230)); } for (let y = ySh + 1; y < ySh + 10; y++) fPlot(S, fx, y, pk(...c.suit)); }
    if (c.apron) fTorso(S, fx, ySh + 3, yHip + 7, shW - 2.2, hipW + 0.2, tone4(c.apron), 0);
    if (c.jersey || c.buttons) for (let y = ySh; y < yHip; y += c.buttons ? 3 : 1) fPlot(S, fx, y, c.buttons ? pk(236, 226, 200) : T.sleeve[1]);
    if (c.extra === 'camera') { fLimb(S, cx - shW + 1.5, ySh, fx, ySh + 7, 0.5, 0.5, T.dark, 0); fBlob(S, fx, ySh + 8, 2.2, 1.6, T.dark, 0); fPlot(S, fx, ySh + 8, pk(120, 150, 190)); }
    if (c.extra === 'pack' && turn < 0.5) { fLimb(S, cx - 3, ySh, cx - 3.4, ySh + 9, 0.6, 0.6, tone4(c.packC), 0); fLimb(S, cx + 3, ySh, cx + 3.4, ySh + 9, 0.6, 0.6, tone4(c.packC), 0); }
  }
  if (back && c.jersey) {             // a number on the back of the jersey
    [3, 4].forEach((dg, k) => DIGITS[dg].forEach((row, yy) => [...row].forEach((ch, xx) => { if (ch === '1') fPlot(S, cx - 4 + k * 4 + xx + dir * 0.6, ySh + 3 + yy * 1.4, T.sleeve[1]); })));
  }
  if (back) extraBack();
  drawArm(arms[1]);
  if (!prof && turn <= 0.5) drawArm(arms[0]);
  if (c.extra === 'deck') { const bx = prof ? cx + dir * 0.5 : cx + shW + 1.8; if (prof) fLimb(S, bx - dir * 4, yHip - 9, bx + dir * 4, yHip + 3, 1.1, 1.1, tone4([60, 48, 40]), 0); else fLimb(S, bx, yHip - 9, bx, yHip + 4, 1.1, 1.1, tone4([60, 48, 40]), 0); }
  if (c.extra === 'purse') fBlob(S, cx + (prof ? -dir * 2 : shW + 0.5), yHip + 1, 2.4, 2, tone4([120, 60, 44]), 0);
  if (c.extra === 'phone' && !back) fLimb(S, arms[1].hX + D * 0.5, arms[1].hY - 2, arms[1].hX + D * 0.5, arms[1].hY + 0.5, 0.9, 0.9, T.dark, 0);
  // head, face, hair, hat
  fLimb(S, cx + dir * 0.3 * turn, yHead + 4, cx, ySh, 1.7, 1.9, T.skin, 0);
  fBlob(S, hx, yHead, headRX, headRY, back ? T.hair : T.skin, 0);
  if (!back) {
    if (c.hair !== 'none') for (let y = yHead - headRY; y < yHead - 1.4; y++) for (let x = hx - headRX; x <= hx + headRX; x++) {
      const nx = (x + 0.5 - hx) / headRX, ny = (y + 0.5 - yHead) / headRY;
      if (nx * nx + ny * ny <= 1) fPlot(S, x, y, T.hair[toneOf(-0.6 * nx - 0.4 * ny)]);
    }
    if (prof || turn > 0.5) fBlob(S, hx - dir * headRX * 0.55, yHead - 0.4, headRX * 0.55, headRY * 0.8, T.hair, 0);
    const ex = hx + dir * 1.6 * turn, eyeC = pk(36, 28, 26);
    if (c.shades) for (let x = ex - (prof ? 1 : 3); x <= ex + (prof ? 1 : 2); x++) { fPlot(S, x - (prof ? 1 : 0), yHead, eyeC); fPlot(S, x - (prof ? 1 : 0), yHead + 1, eyeC); }
    else if (prof) fPlot(S, hx + dir * 2.2, yHead, eyeC);
    else { fPlot(S, ex - 1.8, yHead, eyeC); fPlot(S, ex + 1.4 - turn, yHead, eyeC); }
    if (prof) fPlot(S, hx + dir * (headRX + 0.4), yHead + 1, T.skin[1]);
    if (c.beard) for (let y = yHead + 1.5; y <= yHead + headRY; y++) for (let x = hx - headRX + 0.6; x <= hx + headRX - 0.6; x++) {
      const nx = (x + 0.5 - hx) / headRX, ny = (y + 0.5 - yHead) / headRY;
      if (nx * nx + ny * ny <= 1 && !(Math.abs(x + 0.5 - ex) < 1.2 && y < yHead + 3.5) && (!prof || (x - hx) * dir > -1)) fPlot(S, x, y, T.hair[1]);
    }
    else if (faceOn) fPlot(S, ex, yHead + 3, T.skin[3]);
  }
  if (c.hair === 'ponytail') { if (back) fLimb(S, hx, yHead + 2, hx, yHead + 8, 1.3, 1, T.hair, 0); else if (turn > 0.2) fLimb(S, hx - dir * (headRX + 0.5), yHead - 1, hx - dir * (headRX + 1.5), yHead + 6, 1.2, 0.9, T.hair, 0); }
  if (c.hair === 'bun') fBlob(S, hx - dir * 1.5 * turn, yHead - headRY + (back ? 1.5 : 0.5), 2.2, 2, T.hair, 0);
  if (c.hair === 'long' && back) fTorso(S, hx, yHead, ySh + 4, headRX + 0.2, headRX + 0.8, T.hair, 0);
  if (c.hair === 'shaggy') for (let x = hx - headRX; x <= hx + headRX; x++) fPlot(S, x, yHead - 1 + (hsh(x | 0, 7) < 0.5 ? 0 : 1), T.hair[1]);
  if (c.band) for (let x = hx - headRX; x <= hx + headRX; x++) fPlot(S, x, yHead - 2.5, pk(...c.band));
  if (T.hat) {
    const top = yHead - headRY;
    if (c.hat === 'cap' || c.hat === 'beanie' || c.hat === 'bucket' || c.hat === 'ranger' || c.hat === 'sunhat') fBlob(S, hx, yHead - 1.8, headRX + 0.3, headRY * 0.72, T.hat, 0);
    for (let y = yHead - 1.4; y < yHead + 4; y++) for (let x = hx - headRX - 1; x <= hx + headRX + 1; x++) if (S.d[(y | 0) * S.w + (x | 0)] === T.hat[0] || S.d[(y | 0) * S.w + (x | 0)] === T.hat[1] || S.d[(y | 0) * S.w + (x | 0)] === T.hat[2] || S.d[(y | 0) * S.w + (x | 0)] === T.hat[3]) S.d[(y | 0) * S.w + (x | 0)] = 0;
    if (!back) fBlob(S, hx, yHead - 0.6, headRX - 0.2, 1.2, T.skin, 0);
    if (c.hat === 'cap') { if (prof || turn > 0.5) fLimb(S, hx + dir * headRX * 0.4, yHead - 1.6, hx + dir * (headRX + 3.2), yHead - 1.2, 0.8, 0.7, T.hat, 1); else if (!back) fLimb(S, hx - headRX + 1, yHead - 1.4, hx + headRX - 1, yHead - 1.4, 0.9, 0.9, T.hat, 1); }
    if (c.hat === 'beanie') for (let x = hx - headRX; x <= hx + headRX; x++) fPlot(S, x, yHead - 2, T.hat[2]);
    if (c.hat === 'bucket') fLimb(S, hx - headRX - 1.6, yHead - 1.4, hx + headRX + 1.6, yHead - 1.4, 1, 1, T.hat, 1);
    if (c.hat === 'sunhat' || c.hat === 'ranger') fLimb(S, hx - headRX - 3, yHead - 1.6, hx + headRX + 3, yHead - 1.6, 0.9, 0.9, T.hat, c.hat === 'ranger' ? 1 : 0);
    if (c.hat === 'ranger') { fPlot(S, hx, top + 0.6, 0); fPlot(S, hx - 1, top + 1, T.hat[2]); fPlot(S, hx + 1, top + 1, T.hat[2]); }
  }
  if (c.extra === 'dog') {             // a small dog trotting alongside
    const dx0 = prof ? cx + dir * 8.5 : cx + 9.5, dT = tone4([176, 120, 64]), st = walk ? (frame & 1) : 0;
    fBlob(S, dx0, 52.5, prof ? 3.8 : 2.6, 2.4, dT, 0);
    fBlob(S, dx0 + dir * (prof ? 3.6 : 0), 49.5, 2, 2, dT, 0);
    for (const lx of prof ? [-2.4, 2.4] : [-1.4, 1.4]) fLimb(S, dx0 + lx, 53.5, dx0 + lx + (st ? 0.6 : -0.6) * turn, 57, 0.7, 0.7, dT, 1);
    fLimb(S, arms[1].hX, arms[1].hY + 1, dx0 + dir * 2, 49.5, 0.4, 0.4, tone4([200, 40, 40]), 0);
  }
  return fOutline(S);
}
// a cast member in every rotation and frame: [8 views][5 frames]; views 5-7 mirror 3-1
function mkCast(c) {
  const drawn = [0, 1, 2, 3, 4].map((v) => [0, 1, 2, 3, 4].map((f) => figure(c, v, f)));
  return [drawn[0], drawn[1], drawn[2], drawn[3], drawn[4], drawn[3].map(fMirror), drawn[2].map(fMirror), drawn[1].map(fMirror)];
}
const PEOPLE = [], PEOPLE_H = [], PEOPLE_LINES = [];
for (let i = 0; i < 24; i++) {
  const R = rng(i * 7919 + 5), base = CAST[i % CAST.length];
  const c = Object.assign({}, base, {skinC: SKINS[(R() * SKINS.length) | 0], hairC: base.hairC || HAIRS[(R() * HAIRS.length) | 0]});
  if (!c.hair && !c.hat) c.hair = 'short';
  PEOPLE.push(mkCast(c)); PEOPLE_H.push(c.kid ? 1.3 : 1.66 + R() * 0.16); PEOPLE_LINES.push(base.lines);
}
// you, for selfies: Dodger-blue cap, red tee, one arm up holding the phone
const AVATAR = figure({top: [214, 40, 32], bot: [48, 66, 110], shoe: [240, 240, 236], hat: 'cap', hatC: [30, 86, 168], skinC: [228, 176, 130], hairC: [60, 40, 26]}, 0, 4, true);
function mkFlag() {
  const w = 8, h = 18, d = new Uint32Array(w * h);
  for (let y = 2; y < h; y++) d[y * w + 1] = pk(120, 100, 80);
  for (let y = 2; y < 8; y++) for (let x = 2; x < 8 - ((y - 2) >> 1); x++) d[y * w + x] = pk(244, 122, 32);
  return {w, h, d};
}
const FLAG = mkFlag();

/* ---------- traffic and pedestrians ---------- */
const agents = [];
const CAR_V = {1: 27, 2: 22, 3: 14, 4: 13, 5: 11, 6: 9, 7: 5, 8: 4, 9: 4};
let agentClock = 0, gridlock = false;
const MAX_CARS = 30, MAX_PEDS = 24;
function laneFor(ag) {
  const T = ag.T, i = ag.i, w = T.rw[i];
  if (!ag.car) return ag.onRoad ? (w / 2 + 1.8) * ag.side : (Math.random() - 0.5) * Math.min(1.2, w * 0.4);
  if (T.rflags[i] & 1) { const n = Math.max(1, Math.round(w / 3.4)); return (-w / 2 + (((Math.random() * n) | 0) + 0.5) * w / n); }
  return Math.min(w / 4, 2.0);
}
function placeAgent(ag) {
  const T = ag.T, o = T.roff[ag.i] + ag.k;
  const ax = T.rxy[2 * o], ay = T.rxy[2 * o + 1], bx = T.rxy[2 * o + 2], by = T.rxy[2 * o + 3];
  const x = ax + (bx - ax) * ag.f, y = ay + (by - ay) * ag.f;
  let hx = (bx - ax) * ag.dir, hy = (by - ay) * ag.dir;
  const L = Math.hypot(hx, hy) || 1;
  hx /= L; hy /= L;
  ag.x = x + hy * ag.off; ag.y = y - hx * ag.off; ag.a = Math.atan2(hy, hx);
  const g = groundZ(ag.x, ag.y);
  if (T.rflags[ag.i] & 2) { const dk = deckTop(ag.x, ag.y, ag.z); ag.z = dk !== null ? dk : ag.z; }
  else ag.z = g;
}
function spawnAgent(car) {
  const ang = Math.random() * Math.PI * 2, dist = 50 + Math.random() * 210;
  const x = P.x + Math.cos(ang) * dist, y = P.y + Math.sin(ang) * dist, T = tileAt(Math.floor(x / TILE), Math.floor(y / TILE));
  if (!T || T.void || !T.nr) return;
  const c = cl(Math.floor((y - T.y0) / 50), 0, 9) * 10 + cl(Math.floor((x - T.x0) / 50), 0, 9), n = T.rgs[c + 1] - T.rgs[c];
  if (!n) return;
  const q = T.rgs[c] + ((Math.random() * n) | 0), k = T.rseg[2 * q], i = T.rseg[2 * q + 1], kind = T.rkind[i];
  const foot = kind >= 20 && kind <= 26 && kind !== 24 && kind !== 25, street = kind >= 3 && kind <= 6;
  if (car ? !(kind >= 1 && kind <= 8) || (T.rflags[i] & 2) : !(foot || street)) return;
  const ag = {car, T, i, k: k - T.roff[i], f: Math.random(), dir: car && (T.rflags[i] & 1) ? 1 : (Math.random() < 0.5 ? 1 : -1), v: 0, z: 0, walk: Math.random() * 2,
    onRoad: !car && street, side: Math.random() < 0.5 ? 1 : -1, type: car ? (Math.random() < 0.08 && kind <= 5 ? 'bus' : Math.random() < 0.38 ? 'suv' : 'sedan') : null,
    ci: (Math.random() * CAR_COLOURS.length) | 0, pv: (Math.random() * PEOPLE.length) | 0};
  if (ag.k < 0 || ag.k >= T.roff[i + 1] - T.roff[i] - 1) return;
  ag.off = laneFor(ag);
  ag.vmax = car ? (CAR_V[kind] || 9) * (0.85 + Math.random() * 0.3) : 1.05 + Math.random() * 0.55;
  ag.z = groundZ(x, y);
  placeAgent(ag);
  if (Math.hypot(ag.x - P.x, ag.y - P.y) < 30) return;
  agents.push(ag);
}
function junction(ag, ex, ey) {
  const hx = Math.cos(ag.a), hy = Math.sin(ag.a), cands = [];
  const T0 = tileAt(Math.floor(ex / TILE), Math.floor(ey / TILE));
  if (!T0 || T0.void || !T0.nr) return false;
  const c = cl(Math.floor((ey - T0.y0) / 50), 0, 9) * 10 + cl(Math.floor((ex - T0.x0) / 50), 0, 9);
  for (let q = T0.rgs[c]; q < T0.rgs[c + 1]; q++) {
    const k = T0.rseg[2 * q], i = T0.rseg[2 * q + 1];
    if (T0 === ag.T && i === ag.i) continue;
    const kind = T0.rkind[i];
    if (ag.car ? !(kind >= 1 && kind <= 8) : !(kind >= 20 && kind <= 26 && kind !== 25) && !(kind >= 3 && kind <= 6)) continue;
    if (!ag.car && ag.onRoad !== (kind >= 3 && kind <= 6)) continue;
    const ax = T0.rxy[2 * k], ay = T0.rxy[2 * k + 1], bx = T0.rxy[2 * k + 2], by = T0.rxy[2 * k + 3];
    const ux = bx - ax, uy = by - ay, l2 = ux * ux + uy * uy;
    if (!l2) continue;
    const t = cl(((ex - ax) * ux + (ey - ay) * uy) / l2, 0, 1), d = Math.hypot(ax + ux * t - ex, ay + uy * t - ey);
    if (d > 3.5) continue;
    const L = Math.sqrt(l2);
    for (const dir of [1, -1]) {
      if (ag.car && dir < 0 && (T0.rflags[i] & 1)) continue;
      if ((dir > 0 && t > 0.98) || (dir < 0 && t < 0.02)) continue;
      const turn = Math.acos(cl((ux * dir * hx + uy * dir * hy) / L, -1, 1));
      if (turn < 2.0) cands.push({T: T0, i, k: k - T0.roff[i], f: t, dir, w: turn < 0.35 ? 5 : 1});
    }
  }
  if (!cands.length) return false;
  let r = Math.random() * cands.reduce((a, b) => a + b.w, 0), pick = cands[0];
  for (const cnd of cands) { r -= cnd.w; if (r <= 0) { pick = cnd; break; } }
  ag.T = pick.T; ag.i = pick.i; ag.k = pick.k; ag.f = pick.f; ag.dir = pick.dir;
  ag.off = laneFor(ag);
  return true;
}
function advance(ag, dist) {
  let guard = 0;
  while (dist > 1e-4 && guard++ < 12) {
    const T = ag.T, o = T.roff[ag.i] + ag.k, n = T.roff[ag.i + 1] - T.roff[ag.i];
    const L = Math.hypot(T.rxy[2 * o + 2] - T.rxy[2 * o], T.rxy[2 * o + 3] - T.rxy[2 * o + 1]) || 0.01;
    const rem = (ag.dir > 0 ? 1 - ag.f : ag.f) * L;
    if (dist < rem) { ag.f += ag.dir * dist / L; return; }
    dist -= rem;
    if (ag.dir > 0 && ag.k + 1 < n - 1) { ag.k++; ag.f = 0; continue; }
    if (ag.dir < 0 && ag.k > 0) { ag.k--; ag.f = 1; continue; }
    const e = ag.dir > 0 ? o + 1 : o, ex = T.rxy[2 * e], ey = T.rxy[2 * e + 1];
    ag.f = ag.dir > 0 ? 1 : 0;
    if (!junction(ag, ex, ey)) { ag.dir = -ag.dir; if (ag.car) ag.off = laneFor(ag); return; }
  }
}
function stepAgents(dt) {
  agentClock += dt;
  if (agentClock > 0.25) {
    agentClock = 0;
    let nc = 0, np = 0;
    for (const a of agents) a.car ? nc++ : np++;
    const maxc = gridlock ? 70 : MAX_CARS;
    for (let k = 0; k < 4 && nc < maxc; k++) { spawnAgent(true); nc++; }
    for (let k = 0; k < 3 && np < MAX_PEDS; k++) { spawnAgent(false); np++; }
  }
  for (let j = agents.length - 1; j >= 0; j--) {
    const ag = agents[j];
    const far = Math.hypot(ag.x - P.x, ag.y - P.y);
    if (far > 330 || world.grid[ag.T.ty * world.NTX + ag.T.tx] !== ag.T) { agents.splice(j, 1); continue; }
    let target = gridlock && ag.car ? 0.6 : ag.vmax;
    if (ag.car) {
      const hx = Math.cos(ag.a), hy = Math.sin(ag.a);
      const px_ = P.x - ag.x, py_ = P.y - ag.y, ahead = px_ * hx + py_ * hy, lat = Math.abs(-px_ * hy + py_ * hx);
      if (ahead > 0 && ahead < 10 && lat < 2.4) target = 0;
      for (const o of agents) {
        if (o === ag || !o.car) continue;
        const ox = o.x - ag.x, oy = o.y - ag.y, a2 = ox * hx + oy * hy;
        if (a2 > 0 && a2 < 14 && Math.abs(-ox * hy + oy * hx) < 1.8 && Math.cos(o.a - ag.a) > 0.5) target = Math.min(target, Math.max(0, (a2 - 6) * 0.9));
      }
    }
    ag.v += cl(target - ag.v, -7 * dt, 3 * dt);
    if (ag.v > 0.01) { advance(ag, ag.v * dt); placeAgent(ag); }
    ag.walk += ag.v * dt * 1.6;
  }
}

/* ---------- people talk ----------
   Tap someone and they say something; tap again and they say something else. A person has a few things in
   them: a line of their own, a tip, a joke. The first three taps go through those in a shuffled order, and
   after that it is the luck of the draw. A tip is worked out on the spot from what is really near: a place
   of the kind that person would send you to, how far and which way, a hike, a rumour of a secret not yet
   found, or something the game can do. A tip about a place makes the bubble a button: tap it and Go opens
   on that place, to teleport or to walk there. Now and then someone you pass says a word without being
   asked (no sound: a bubble only), so that it is plain they talk. */
const LINES = ['Traffic on the 405 is moving today. Must be a holiday.', "I'm not an actor. I'm a creative.", 'Have you tried the tacos on this block? Life-changing.',
  'June gloom, then fire season. Those are the seasons.', 'I moved here for six months. That was 2009.', 'You walk? In LA? Respect.',
  'That building was in a movie. They all were.', 'It is always earthquake weather.', "I'm training for the marathon. Mostly I'm training for brunch.",
  'The sunsets are smog, but they are beautiful smog.', 'Griffith Observatory is free. Best deal in town.', 'Nobody here is from here.',
  "I took the Metro once. It was actually great?", 'Parking is the real blockbuster.', 'Seventy-two and sunny again. Ugh.',
  'Everything is twenty minutes away. Everything.', 'I know a guy who knows a guy. Everybody here does.',
  'The jacarandas are purple for two weeks and a mess for ten.', 'That is not a mountain lion. That is a very confident cat.',
  'In January you can see snow from the beach. Nobody believes it until they do.', 'I have been to every taco truck on this street. For research.',
  'The ocean is that way. So is the traffic.', 'Wild parrots. They live in Pasadena and they are loud.', 'My commute is a podcast and a half.',
  'They are filming on my street again. I am an extra in my own driveway.'];
// one-liners, and [the setup, the rest]
const QUIPS = ['I told my GPS to avoid traffic. It suggested Nevada.', 'My screenplay is almost done. It just needs a beginning, a middle and an end.',
  'I do my own stunts. Mostly parallel parking.', 'The 405 is not a freeway. It is a parking lot with ambition.',
  'I gave up coffee for a week. Longest hour of my life.', 'My dog has an agent. My dog books more work than I do.',
  'I walked to the store once. The neighbors called to check on me.', 'I am twenty minutes away. I am always twenty minutes away.',
  'I know a shortcut. It takes longer, but you feel smart.', 'A palm tree is just a telephone pole on vacation.',
  'The beach is twelve miles away. So: two hours.', 'I saw a celebrity today. Pretty sure. He had sunglasses and everything.',
  'My place has a view of the Hollywood Sign. If you lean. And believe.', 'I love hiking. I love telling people I went hiking even more.',
  'Was that an earthquake? It is always a truck. Until it is not.', 'I have a convertible. The top has been stuck since March. Up.',
  ['Why did the tourist cross Hollywood Boulevard?', 'To get a photo of the other side.'],
  ['What is the fastest way across LA at five o\'clock?', 'Leave at two.'],
  ['Why do the palm trees never get lost?', 'They just follow the boulevard, like everybody else.'],
  ['Knock knock.', 'Nobody answers. Everyone is stuck on the 101.'],
  ['What did the seagull say to the surfer?', 'Nothing. It just took his fries.'],
  ['How do you find the best taco truck?', 'Look for the longest line. Then stand in it.'],
  ['Why did the freeway go to therapy?', 'Trouble merging.'],
  ['What do you call a sunny day in LA?', 'Tuesday. Also the other six.'],
  ['Why is the Hollywood Sign so calm?', 'It has seen every drama there is.'],
  ['I asked a mountain lion for directions once.', 'Just kidding. I ran.'],
  ['What did one lane say to the other lane?', 'Nothing. Nobody lets anybody in.'],
  ['Why did the kid bring a ladder to the donut shop?', 'The donut is on the roof. Go and look.'],
  ['Is that smog or fog?', 'Yes.'],
  ['Why did the pelican get kicked off the pier?', 'He kept sticking his bill in everything.'],
  ['What do you call a dinosaur stuck in traffic?', 'A tar pit regular.'],
  ['How does the ocean say hello?', 'It waves. I will see myself out.']];
// things the game can do, said the way a local would
const HOWTO = ['Tap Binocs and you see four times closer. Try it from a rooftop.', 'Tap Soar and you fly. The arrows climb and descend.',
  'Pick a place in Go, then Walk there. Green arrows show you the way.', 'Photo saves a picture. Flip the camera and you are in it.',
  'Mood changes the time of day. Sunset on demand. Only in LA.', 'You can ride the Metro. Find a station in Go, under Metro.',
  'Look up now and then. Those planes are landing at LAX.', 'There are hikes in Go. Bring water. I mean it.',
  'The stars on Hollywood Boulevard have names. Type one into Go.', 'Helicopter tours leave from rooftops. Look under Attractions in Go.',
  'You can surf here. Find a break in Go, under Attractions.', 'Push the stick all the way and you run.',
  'Map shows where you are. Pinch it to zoom.', 'Type TACOS into Go and press enter. Trust me.',
  'Type QUAKE into Go and press enter. You did not hear it from me.', 'Type GOLDEN into Go and press enter. Golden hour, any time you like.',
  'Type GRIDLOCK into Go and press enter. Then apologize to everyone.', 'Walk into a stadium and sit down. There is usually a game on.',
  'Every arcade has a cabinet you can play. Walk up to it.', 'Tap people more than once. We have layers.'];
// said in passing, unasked
const BARKS = ['Hey there.', 'Nice day for it.', 'On your left!', 'Love the hat.', 'Lost? Tap me. I know things.', 'Psst. Want a tip? Tap me.',
  'Careful. They do not stop for walkers.', 'Beautiful out, right?', 'Coming through.', 'Go Dodgers.', 'You look like you need a taco.', 'Tap me. I have a joke.'];
// where each of the cast would send you: venue kinds, in the order of CAST
const TASTES = [['baseball', 'football', 'soccer', 'hoops'], ['surf'], ['sight', 'telescope'], ['arcade', 'sight', 'hoops'], ['metro', 'heli', 'lounge'],
  ['sight', 'wheel', 'telescope', 'cinema'], ['sight', 'wheel', 'food'], ['telescope', 'sight'], ['orch', 'stage', 'cinema', 'sight'], ['rock', 'jazz', 'lounge'],
  ['food'], ['telescope', 'sight'], ['comedy', 'lounge', 'food', 'cinema'], ['arcade', 'wheel', 'food'], ['surf', 'wheel'], ['sight', 'food']];
// {n} the name, {w} how far and which way
const TIPS = {
  food: ['Hungry? {n} is {w}.', '{n}, {w}. Order what the person ahead of you orders.', 'You have not eaten until you have eaten at {n}. {w}.'],
  arcade: ['{n} has a cabinet you can play, {w}.', 'Got quarters? {n}, {w}.'],
  sight: ['Have you seen {n}? It is {w}.', '{n} is {w}. Worth the walk.', 'Everybody should see {n} once. {w}.'],
  surf: ['The break at {n} is working. {w}. Grab a board.', 'Paddle out at {n}, {w}. Watch for the buoys.'],
  heli: ['Helicopter tours leave from the {n}, {w}.', 'Want to see it all at once? Take a helicopter from the {n}, {w}.'],
  metro: ['{n} station is {w}. You can ride the train from there.', 'Skip the traffic. The Metro stops at {n}, {w}.'],
  wheel: ['Ride the wheel at {n}, {w}. Once around.'], telescope: ['Look through the telescope at {n}, {w}. It is free.'],
  baseball: ['There is a game on at {n}, {w}. Sit anywhere.'], football: ['There is a game on at {n}, {w}. Sit anywhere.'], soccer: ['There is a match on at {n}, {w}. Sit anywhere.'],
  hoops: ['There is a game on at {n}, {w}. Sit anywhere.'], stage: ['The orchestra is playing at {n}, {w}. Find a bench.'], orch: ['The orchestra is playing at {n}, {w}.'],
  rock: ['{n} has a band on, {w}. Loud. Good loud.', 'Go and hear the band at {n}, {w}.'], jazz: ['{n} has a trio on, {w}. Sit near the bass.'], lounge: ['{n} has a band on, {w}.'],
  comedy: ['Open mic at {n}, {w}. Some of it is even funny.'], cinema: ['{n} is showing something, {w}. Get the popcorn.']
};
const RUMOUR = {dodger: 'on the field at Dodger Stadium', vincent: 'high over the harbor bridge in San Pedro', pier: 'at the very end of the Santa Monica Pier',
  baldy: 'on top of Mount Baldy', sign: 'right under the Hollywood Sign', randys: 'at the giant donut in Inglewood', griffith: 'up at Griffith Observatory',
  watts: 'at the Watts Towers', theme: 'at that space-age building in the middle of LAX', stack: 'where the freeways stack up downtown',
  queenmary: 'by the old ocean liner in Long Beach', avalon: 'across the water on Catalina'};
const TALK = {said: [], told: [], bark: 20, ag: null, dest: null, t2: 0, seenT: 0, sx: 0, sy: 0, press: 0};
const pickOf = (a) => a[(Math.random() * a.length) | 0];
// one of the list not said lately
function fresh1(list) {
  for (let k = 0; k < 8; k++) { const s = pickOf(list), key = typeof s === 'string' ? s : s[0]; if (!TALK.said.includes(key)) { TALK.said.push(key); if (TALK.said.length > 40) TALK.said.shift(); return s; } }
  return pickOf(list);
}
function whichWay(x, y) {
  const m = Math.hypot(x - P.x, y - P.y), d = ['east', 'north-east', 'north', 'north-west', 'west', 'south-west', 'south', 'south-east'][Math.round(Math.atan2(y - P.y, x - P.x) / (Math.PI / 4)) & 7];
  return m < 120 ? 'just ' + d + ' of here' : fmtDist(m) + ' ' + d + ' of here';
}
function tipPlace(ci) {
  // a place of a kind this person likes, the nearer the likelier, places not yet visited first
  const kinds = Math.random() < 0.75 ? TASTES[ci] : Object.keys(TIPS);
  let c = VENUES.filter((v) => kinds.includes(v.kind) && TIPS[v.kind] && Math.hypot(v.x - P.x, v.y - P.y) > v.r * 1.5);
  if (!c.length) return null;
  const untold = c.filter((v) => !TALK.told.includes(v.id));           // not the place somebody just told you about
  if (untold.length) c = untold;
  const unseen = c.filter((v) => !seen.has(v.id));
  if (unseen.length) c = unseen;
  c.sort((a, b) => Math.hypot(a.x - P.x, a.y - P.y) - Math.hypot(b.x - P.x, b.y - P.y));
  const v = c[Math.min(c.length - 1, (Math.random() * Math.random() * 5) | 0)];
  TALK.told.push(v.id); if (TALK.told.length > 10) TALK.told.shift();
  let text = pickOf(TIPS[v.kind]).replace('{n}', v.name).replace('{w}', whichWay(v.x, v.y));
  if (v.blurb && v.kind !== 'arcade' && text.length + v.blurb.length < 118) text += ' ' + v.blurb;
  return {text, dest: venueDest(v, KINDLAB[v.kind] || 'Sight')};
}
function tipFor(ci) {
  const r = Math.random();
  if (r < 0.5) { const t = tipPlace(ci); if (t) return t; }
  if (r < 0.62 && hikes && hikes.length) {
    const left = hikes.filter((h) => !doneHikes.has(h.id)), h = pickOf(left.length ? left : hikes);
    return {text: 'Try the ' + h.name + ' trail in ' + h.area + ': ' + h.km + ' km, ' + h.gain + ' m up.', dest: {name: h.name, sub: 'Hike · ' + h.area, x: h.path[0][0], y: h.path[0][1], go: () => startHike(h)}};
  }
  if (r < 0.74) {
    const left = SECRETS.filter((s) => !found.has(s.id) && RUMOUR[s.id]);
    if (left.length) return {text: 'I heard there is a secret ' + RUMOUR[pickOf(left).id] + '. ' + found.size + ' of ' + SECRETS.length + ' found so far.'};
  }
  return {text: fresh1(HOWTO)};
}
function chatFor(ag) {
  // their own line, or something about the hour, the sky or the part of town
  const own = PEOPLE_LINES[ag.pv] || [], h = TOD.h, c = [];
  if (h >= 20.5 || h < 5) c.push('Out late? The city looks better with the lights on.', 'The coyotes come down at night. They are polite, mostly.');
  else if (h >= 17 && h < 19.5) c.push('Look at that sky. That is why the rent is like this.', 'Golden hour. Everybody looks like a movie star for forty minutes.');
  else if (h < 9) c.push('Morning. The marine layer burns off by noon, they say.', 'Up early. You are either a surfer or a baker.');
  if (TOD.sky === 'smog') c.push('You can taste the air today. Vintage.');
  if (TOD.sky === 'gloom') c.push('June gloom. Then May gray. Then No-Sky July.');
  if (TOD.sky === 'clear') c.push('You can see Catalina today. That almost never happens.');
  if (ENV.ocean > 0.3) c.push('Smell that? Salt, sunscreen and somebody else\'s fries.', 'The water is colder than it looks. It is always colder than it looks.');
  if (eyeReady && groundZ(P.x, P.y) > 500) c.push('Thin air up here. Great views, bad cell service.');
  const hood = place(P.x, P.y).split(' · ')[0];
  if (hood && hood.length < 26) c.push('This is ' + hood + '. Everybody says it is up and coming.', 'Welcome to ' + hood + '. Good luck parking.', hood + ', born and raised. Well, raised. Well, since March.');
  const r = Math.random();
  return r < 0.45 && own.length ? fresh1(own) : r < 0.75 && c.length ? fresh1(c) : fresh1(LINES);
}
// the next thing this person says: {text, more (the second half of a joke), dest (a place to offer)}
function talkPick(ag) {
  const ci = ag.pv % CAST.length;
  if (!ag.deck) {
    const r = Math.random(), first = r < 0.45 ? 'chat' : r < 0.8 ? 'tip' : 'joke';
    ag.deck = [first].concat(['chat', 'tip', 'joke'].filter((k) => k !== first).sort(() => Math.random() - 0.5));
  }
  const r = Math.random(), kind = ag.deck.length ? ag.deck.shift() : r < 0.4 ? 'tip' : r < 0.72 ? 'joke' : 'chat';
  if (kind === 'tip') return tipFor(ci);
  if (kind === 'joke') { const j = fresh1(QUIPS); return typeof j === 'string' ? {text: j} : {text: j[0], more: j[1]}; }
  return {text: chatFor(ag)};
}
const drawnPeds = [];
let bubbleT = 0;
function bubblePut(sx, sy) {
  // over the head, and wholly on the screen however long the line is (the bubble hangs up and left of its point)
  const b = $('bubble'), r = view.getBoundingClientRect(), half = b.offsetWidth / 2 + 6;
  TALK.sx = sx; TALK.sy = sy;
  b.style.left = cl(sx / W * r.width, half, Math.max(half, r.width - half)) + 'px';
  b.style.top = Math.max(b.offsetHeight + 8, sy / H * r.height - 14) + 'px';
}
function bubbleText(text, dest) {
  const b = $('bubble');
  b.textContent = text;
  TALK.dest = dest || null; TALK.press = 0;
  b.classList.toggle('go', !!dest);
  if (dest) { const s = document.createElement('span'); s.className = 'bgo'; s.textContent = 'TAP FOR THE WAY ▸'; b.appendChild(s); }
}
// say: a string or {text, more, dest}; ag: who says it, so that the bubble can stay over their head
function sayAt(sx, sy, say, ag) {
  const b = $('bubble'), o = typeof say === 'string' ? {text: say} : say;
  const hold = (s) => cl(1900 + s.length * 58, 2800, 7500);
  bubbleText(o.text, o.more ? null : o.dest);
  b.hidden = false;
  bubblePut(sx, sy);
  TALK.ag = ag || null; TALK.seenT = performance.now();
  clearTimeout(bubbleT); clearTimeout(TALK.t2);
  let ms = hold(o.text) + (o.dest && !o.more ? 2500 : 0);
  if (o.more) {
    const first = Math.min(ms, 2600);
    TALK.t2 = setTimeout(() => { bubbleText(o.more, o.dest); bubblePut(TALK.sx, TALK.sy); snd('talk'); }, first);
    ms = first + hold(o.more) + (o.dest ? 2500 : 0);
  }
  bubbleT = setTimeout(bubbleHide, ms);
}
function bubbleHide() { $('bubble').hidden = true; TALK.ag = null; TALK.dest = null; clearTimeout(bubbleT); clearTimeout(TALK.t2); }
// The bubble takes a tap only if the finger went down on it. The tap that made someone speak is followed by
// its own click, and when the bubble has come up under that finger the click must not count as "take me there".
$('bubble').addEventListener('pointerdown', (e) => { if (TALK.dest) { e.stopPropagation(); TALK.press = performance.now(); } });
$('bubble').addEventListener('click', (e) => {
  const d = TALK.dest, pressed = performance.now() - TALK.press < 1500;
  TALK.press = 0;
  if (!d || !pressed) return;
  e.stopPropagation();
  bubbleHide();
  $('sheet-go').hidden = false; $('q').value = '';
  goHome(); goChoice(d);
  loadPlaces().then(renderCats).catch(() => {});
});
function tapAt(clientX, clientY) {
  const r = view.getBoundingClientRect(), x = (clientX - r.left) / r.width * W, y = (clientY - r.top) / r.height * H;
  let best = null;
  for (const d of drawnPeds) {
    const mx = Math.max(3, (12 - (d.x1 - d.x0)) / 2), my = Math.max(3, (20 - (d.y1 - d.y0)) / 2);
    if (x >= d.x0 - mx && x <= d.x1 + mx && y >= d.y0 - my && y <= d.y1 + my && (!best || d.dep < best.dep)) best = d;
  }
  if (!best) return false;
  if (!hikes) loadHikes().catch(() => {});          // so that a later tip can name a trail
  sayAt((best.x0 + best.x1) / 2, best.y0, talkPick(best.ag), best.ag);
  TALK.bark = Math.max(TALK.bark, 25);              // you are in a conversation: nobody else butts in
  snd('talk');
  return true;
}
// every frame, after the people are drawn: the bubble stays over the head of whoever is talking, and now and
// then someone close by says a word of their own
function talkTick(dt) {
  const b = $('bubble');
  if (!b.hidden && TALK.ag) {
    const d = drawnPeds.find((q) => q.ag === TALK.ag);
    if (d) { bubblePut((d.x0 + d.x1) / 2, d.y0); TALK.seenT = performance.now(); }
    else if (performance.now() - TALK.seenT > 1500 && !TALK.dest) bubbleHide();      // they walked out of sight
  }
  TALK.bark -= dt;
  if (TALK.bark > 0 || !b.hidden || SHOW || RIDE || GAME || SOAR.on || mapOn || FX.fly || !eyeReady) return;
  if (!$('sheet-go').hidden || !$('sheet-mood').hidden || !$('toast').classList.contains('off')) return;      // not over a notice
  let best = null;
  for (const d of drawnPeds) if (!d.ag.barked && d.dep < 5.5 && d.x1 > W * 0.18 && d.x0 < W * 0.82 && (!best || d.dep < best.dep)) best = d;
  if (!best) return;
  best.ag.barked = true;
  TALK.bark = 40 + Math.random() * 35;
  const h = TOD.h, text = h < 10 && h >= 5 && Math.random() < 0.3 ? 'Morning!' : (h >= 20.5 || h < 5) && Math.random() < 0.3 ? 'Evening.' : fresh1(BARKS);
  sayAt((best.x0 + best.x1) / 2, best.y0, text, best.ag);
}

/* ---------- aeroplanes ----------
   Traffic at the county's airports and a few airliners crossing high overhead. Nothing is stored: every
   flight is worked out from the clock, so two people looking at the same minute see the same aeroplane.
   Each runway (d/air.json: two ends and their heights) has a flow, west or south as on most LA days.
   An arrival comes down a three-degree slope from 18 km out, touches down and rolls out; a departure
   rolls, lifts off and climbs away on the runway heading. LAX lands on its outer runways and takes off
   from the inner pair, a movement every 150 s on each; the small fields see one every ten minutes or so. */
let AIR = null;
const AIRCLK = {off: 0, fix: 0}, HEARD = new Set();
const LIVERY = [[[236, 236, 240], [40, 70, 160]], [[236, 236, 240], [190, 40, 40]], [[226, 229, 233], [30, 32, 44]], [[240, 240, 238], [228, 140, 34]], [[204, 209, 216], [56, 120, 92]], [[244, 244, 240], [22, 112, 172]]];
// [length, span, approach speed, lift-off speed, roll acceleration, climb slope]
const ACTYPE = {prop: [9, 11, 34, 33, 1.7, 0.1], biz: [20, 19, 58, 62, 2.6, 0.17], regional: [30, 26, 66, 70, 2.4, 0.16], narrow: [38, 35, 72, 78, 2.3, 0.16], wide: [64, 60, 76, 84, 2.0, 0.14]};
function mkPlaneSide(lv) {
  const w = 72, h = 22, d = new Uint32Array(w * h), [B, T] = LIVERY[lv], body = pk(B[0], B[1], B[2]), shade = pk(B[0] * 0.5 | 0, B[1] * 0.5 | 0, B[2] * 0.56 | 0), tail = pk(T[0], T[1], T[2]);
  for (let x = 4; x < 68; x++) {
    const nose = x < 12 ? Math.sqrt((x - 4) / 8) : 1, top = 12 - 3 * nose, bot = x > 54 ? 15 - (x - 54) * 0.22 : 12 + 3 * nose;
    for (let y = Math.round(top); y < Math.round(bot); y++) d[y * w + x] = y >= 13 ? shade : body;
    if (x > 13 && x < 53 && x % 2 === 0) d[11 * w + x] = pk(40, 60, 90);
    if (x > 8 && x < 60) d[12 * w + x] = tail;
  }
  d[10 * w + 7] = d[10 * w + 8] = pk(40, 60, 90);                                   // the cockpit
  for (let x = 54; x < 69; x++) for (let y = 1; y < 10; y++) if (y > 9 - (x - 54) * 0.75 && y > (x - 62) * 1.1 && x - 54 < 14) d[y * w + x] = tail;       // the fin
  for (let x = 27; x < 44; x++) { d[13 * w + x] = pk(78, 82, 92); if (x < 40) d[14 * w + x] = pk(58, 62, 72); }                                  // the wing, edge on
  for (let x = 25; x < 33; x++) for (let y = 15; y < 18; y++) d[y * w + x] = x === 25 ? pk(24, 26, 30) : pk(104, 108, 116);                            // an engine
  d[9 * w + 30] = 0xfe0000ff | 0;                                                    // the beacon (alpha 254: a light)
  return {w, h, d};
}
function mkPlaneFront(lv) {
  const w = 72, h = 22, d = new Uint32Array(w * h), [B, T] = LIVERY[lv], body = pk(B[0], B[1], B[2]), shade = pk(B[0] * 0.5 | 0, B[1] * 0.5 | 0, B[2] * 0.56 | 0), tail = pk(T[0], T[1], T[2]), wing = pk(74, 78, 88);
  for (let x = 3; x < 69; x++) { const y = 13 - Math.abs(x - 36) * 0.06; d[Math.round(y) * w + x] = wing; if (Math.abs(x - 36) < 20) d[(Math.round(y) + 1) * w + x] = pk(54, 58, 68); }
  for (const ex of [24, 48]) for (let y = 14; y < 18; y++) for (let x = ex - 2; x <= ex + 2; x++) if (Math.hypot(x - ex, y - 15.5) < 2.4) d[y * w + x] = Math.hypot(x - ex, y - 15.5) < 1.3 ? pk(22, 24, 28) : pk(110, 114, 122);
  for (let y = 7; y < 18; y++) for (let x = 31; x < 42; x++) { const r = Math.hypot(x - 36, y - 12); if (r < 4.6) d[y * w + x] = y > 13 ? shade : body; }
  for (let x = 34; x < 39; x++) d[10 * w + x] = pk(40, 60, 90);
  for (let y = 1; y < 8; y++) d[y * w + 36] = tail;
  for (let x = 28; x < 45; x++) d[7 * w + x] = tail;
  d[13 * w + 3] = 0xfe0000ff | 0; d[13 * w + 68] = 0xfe00ff00 | 0;                  // red on its left wingtip, green on its right
  return {w, h, d};
}
function mkPlanePlan(lv, ang) {     // from below, nose toward `ang` (x right, y down)
  const w = 48, h = 48, d = new Uint32Array(w * h), [B, T] = LIVERY[lv], belly = pk(B[0] * 0.62 | 0, B[1] * 0.62 | 0, B[2] * 0.68 | 0), wing = pk(86, 90, 100), tail = pk(T[0], T[1], T[2]);
  const ca = Math.cos(ang), sa = Math.sin(ang);
  for (let y = 0; y < h; y++) for (let x = 0; x < w; x++) {
    const X = x - 23.5, Y = y - 23.5, u = X * ca + Y * sa, v = Math.abs(-X * sa + Y * ca);
    let c = 0;
    const le = 5 - 0.5 * v;
    if (v < 22 && u < le && u > le - (8 - 0.24 * v)) c = wing;
    const tl = -16 - 0.45 * v;
    if (v < 8.5 && u < tl && u > tl - 4.5) c = tail;
    if (v > 7 && v < 9.6 && u > 1 && u < 7) c = pk(70, 72, 78);
    if (u > -22 && u < 22 && v < (u > 16 ? 2.4 * Math.sqrt((22 - u) / 6) : 2.4)) c = belly;
    if (c) d[y * w + x] = c;
  }
  return {w, h, d};
}
const PLANE_SIDE = LIVERY.map((_, i) => mkPlaneSide(i)), PLANE_FRONT = LIVERY.map((_, i) => mkPlaneFront(i)), PLANE_PLAN = LIVERY.map((_, i) => Array.from({length: 16}, (_, k) => mkPlanePlan(i, k * Math.PI / 8)));
function airInit(j) {
  const rws = [];
  j.airports.forEach((A, ai) => {
    const list = A.runways.map((r) => {
      let ax = r[0], ay = r[1], az = r[2], bx = r[3], by = r[4], bz = r[5];
      const ex = bx - ax, ey = by - ay;
      // the flow: west, or south for a runway that runs north and south
      if (Math.abs(ex) >= 0.6 * Math.abs(ey) ? ex > 0 : ey > 0) { [ax, ay, az, bx, by, bz] = [bx, by, bz, ax, ay, az]; }
      const len = Math.hypot(bx - ax, by - ay);
      return {x: ax, y: ay, z: az, z1: bz, ux: (bx - ax) / len, uy: (by - ay) / len, len, my: (ay + by) / 2};
    }).sort((p, q) => p.my - q.my);
    list.forEach((r, i) => {
      r.ai = ai; r.i = i; r.every = A.every; r.size = A.size; r.code = A.code; r.phase = hsh(ai * 31 + 7, i * 17 + 3) * A.every;
      r.role = A.code === 'LAX' && list.length === 4 ? (i === 0 || i === 3 ? 1 : 2) : 0;      // 1 lands, 2 takes off, 0 both
      rws.push(r);
    });
  });
  return {rws};
}
function planeType(r, k) {
  const h = hsh(k * 13 + r.i, r.ai * 101 + 5);
  if (r.size === 1) return 'prop';
  if (r.size === 2) return h < 0.75 ? 'biz' : 'prop';
  if (r.code === 'LAX') return h < 0.58 ? 'narrow' : h < 0.88 ? 'wide' : 'regional';
  return h < 0.55 ? 'narrow' : h < 0.8 ? 'biz' : 'regional';
}
function activePlanes() {
  const out = [];
  if (!AIR) return out;
  const t = AIRCLK.fix || Date.now() / 1000 + AIRCLK.off;          // fix: a held moment, for tests and photos
  for (const r of AIR.rws) {
    const K = Math.floor((t - r.phase) / r.every);
    for (let k = K; k > K - 4; k--) {
      const tau = t - r.phase - k * r.every, ty = planeType(r, k), [len, span, va, vr, acc, climb] = ACTYPE[ty];
      const arr = r.role ? r.role === 1 : hsh(k * 7 + 1, r.ai * 53 + r.i) < 0.5;
      if (r.len < (ty === 'prop' ? 600 : ty === 'biz' ? 1300 : 1700)) { if (ty !== 'prop' && k === K && tau < 0) continue; if (ty !== 'prop') continue; }
      let u, z;
      if (arr) {
        const D0 = 18000, tt = (D0 + 300) / va;                    // touchdown 300 m past the end
        if (tau < tt) { u = -D0 + va * tau; z = r.z + Math.max(0, 300 - u) * 0.0524; }
        else {
          const dec = ty === 'prop' ? 1.6 : 2.1, ts = Math.min(tau - tt, (va - 9) / dec);
          u = 300 + va * ts - 0.5 * dec * ts * ts + 9 * Math.max(0, tau - tt - ts); z = r.z;
          if (u > r.len - 60 || tau - tt > (va - 9) / dec + 14) continue;                          // it turns off the runway
        }
      } else {
        const tr = vr / acc, ur = 60 + 0.5 * acc * tr * tr;
        if (tau < 4) { u = 60; z = r.z; }
        else if (tau - 4 < tr) { u = 60 + 0.5 * acc * (tau - 4) * (tau - 4); z = r.z; }
        else { u = ur + vr * 1.3 * (tau - 4 - tr); z = r.z + (u - ur) * climb; if (u > 24000) continue; }
      }
      out.push({id: r.ai * 1e6 + r.i * 1e5 + (k % 1e5), x: r.x + r.ux * u, y: r.y + r.uy * u, z: z + (ty === 'prop' ? 1.2 : 2.6), a: Math.atan2(r.uy, r.ux), len, span, lv: (hsh(k, r.ai * 7 + r.i) * LIVERY.length) | 0, arr, size: ty === 'prop' ? 1 : ty === 'biz' ? 2 : 3, hi: false});
    }
  }
  // high traffic: one airliner every four minutes or so, crossing at 10 km with a contrail
  const S = 240, K = Math.floor(t / S);
  for (let k = K; k > K - 3; k--) {
    if (hsh(k, 911) > 0.75) continue;
    const a0 = hsh(k, 17) * Math.PI * 2, cx = 75000 + (hsh(k, 29) - 0.5) * 60000, cy = 150000 + (hsh(k, 31) - 0.5) * 60000;
    const ha = a0 + Math.PI + (hsh(k, 37) - 0.5) * 0.5, tau = t - k * S, v = 235, u = v * tau;
    if (u > 130000) continue;
    out.push({id: 9e7 + (k % 1e5), x: cx + Math.cos(a0) * 65000 + Math.cos(ha) * u, y: cy + Math.sin(a0) * 65000 + Math.sin(ha) * u, z: 9500 + hsh(k, 41) * 2200, a: ha, len: 64, span: 60, lv: (hsh(k, 43) * LIVERY.length) | 0, arr: false, size: 3, hi: true});
  }
  return out;
}
function drawPlanes(dx, dy, rx, ry) {
  if (!AIR) return;
  const night = NIGHTK > 0.3, tb = performance.now() / 1000;
  for (const pl of activePlanes()) {
    const ox = pl.x - PX, oy = pl.y - PY, dz = pl.z - eye, hd = Math.hypot(ox, oy), sl = Math.hypot(hd, dz);
    if (sl > 45000) continue;
    if (sl < 1500 && pl.size > 1 && !pl.hi && !HEARD.has(pl.id) && !SHOW) { HEARD.add(pl.id); if (HEARD.size > 60) HEARD.clear(); snd('jet', cl(1.35 - sl / 1500, 0.3, 1)); }
    const dep = ox * dx + oy * dy;
    if (dep < 30) continue;
    const k = F / dep, cx = W / 2 + (ox * rx + oy * ry) * k, cy = hor - dz * k;
    const hx = Math.cos(pl.a), hy = Math.sin(pl.a);
    if (pl.hi && !night) {             // the contrail: 6 km of it, thinning out behind
      const bx = ox - hx * 6000, by = oy - hy * 6000, bd = bx * dx + by * dy;
      if (bd > 30) {
        const ex = W / 2 + (bx * rx + by * ry) * F / bd, ey = hor - dz * F / bd, n = Math.min(400, Math.ceil(Math.hypot(ex - cx, ey - cy)));
        for (let i = 0; i <= n; i++) {
          const q = i / (n || 1), X = Math.round(cx + (ex - cx) * q), Y = Math.round(cy + (ey - cy) * q);
          if (X < 0 || X >= W || Y < 0 || Y >= H) continue;
          const p = Y * W + X;
          if (depth[p] !== Infinity) continue;
          const al = 0.62 * (1 - q) * (1 - q * 0.5), c = px[p];
          px[p] = pk((c & 255) + (250 - (c & 255)) * al | 0, (c >> 8 & 255) + (250 - (c >> 8 & 255)) * al | 0, (c >> 16 & 255) + (252 - (c >> 16 & 255)) * al | 0);
        }
      }
    }
    if (cx < -60 || cx > W + 60 || cy < -60 || cy > H + 60) continue;
    let S, wp, flip = false;
    const el = Math.atan2(dz, hd), r8 = ((Math.round((Math.atan2(-oy, -ox) - pl.a) / (Math.PI / 4)) % 8) + 8) % 8;       // where you are, seen from the aeroplane
    if (el > 0.72) { const th = Math.atan2(hx * dx + hy * dy, hx * rx + hy * ry); S = PLANE_PLAN[pl.lv][((Math.round(th / (Math.PI / 8)) % 16) + 16) % 16]; wp = pl.len * 1.6 * k; }
    else if (r8 === 0 || r8 === 4) { S = PLANE_FRONT[pl.lv]; wp = pl.span * 1.6 * k; }
    else { S = PLANE_SIDE[pl.lv]; wp = pl.len * 1.6 * k * (r8 & 1 ? 0.74 : 1); flip = r8 > 4; }
    wp = Math.max(3, wp);
    const hp = Math.max(1, wp * S.h / S.w), x0 = Math.round(cx - wp / 2), y0 = Math.round(cy - hp * (S === PLANE_SIDE[pl.lv] || S === PLANE_FRONT[pl.lv] ? 0.6 : 0.5));
    const f = Math.min(0.5, fogAt(sl) * 0.55), m = (night ? 0.22 : 1) * (1 - f);
    for (let X = Math.max(0, x0), X1 = Math.min(W, x0 + Math.ceil(wp)); X < X1; X++) {
      let tx = Math.min(S.w - 1, ((X - x0) / wp * S.w) | 0);
      if (flip) tx = S.w - 1 - tx;
      for (let Y = Math.max(0, y0), Y1 = Math.min(H, y0 + Math.ceil(hp)), p = Y * W + X; Y < Y1; Y++, p += W) {
        if (dep >= depth[p]) continue;
        const c = S.d[Math.min(S.h - 1, ((Y - y0) / hp * S.h) | 0) * S.w + tx];
        if (!c) continue;
        if (c >>> 24 === 254) { if (night || wp > 30) px[p] = c | 0xff000000; continue; }
        px[p] = pk((c & 255) * m + HZL[0] * f | 0, (c >> 8 & 255) * m + HZL[1] * f | 0, (c >> 16 & 255) * m + HZL[2] * f | 0);
        depth[p] = dep;
      }
    }
    // lights: a white strobe twice a second, and the landing light of an aeroplane coming at you
    const lx = Math.round(cx), ly = Math.round(cy);
    if (lx >= 1 && lx < W - 1 && ly >= 1 && ly < H - 1 && dep < depth[ly * W + lx] + 1) {
      if ((night || wp < 6) && ((tb * 1.1 + (pl.id % 97) * 0.13) % 1) < (night ? 0.12 : 0.05)) px[ly * W + lx] = 0xffffffff;
      if (pl.arr && (r8 === 0 || r8 === 1 || r8 === 7) && sl < 14000) { px[ly * W + lx] = 0xfff0ffff; if (night || sl < 5000) { px[ly * W + lx + 1] = 0xfff0ffff; if (night) px[(ly + 1) * W + lx] = 0xffe0f0ff; } }
    }
  }
}

/* ================================================================== round 11: surf breaks, helicopter tours, the Metro
   Three kinds of venue the page adds itself (they are not in props.json): a surf break on the sand (a game),
   a helipad on a tall roof (a tour flown for you), and every Metro Rail station (a ride along the real track,
   from d/metro.json). MARKS are their sprites: boards in the sand, a helicopter on the roof, a station pylon. */
const MARKS = [];
let METRO = null;
const angDiff = (a, b) => Math.atan2(Math.sin(a - b), Math.cos(a - b));
function roofAt(x, y) {                    // the top of the building that holds the point, or null
  const T = tileAt(Math.floor(x / TILE), Math.floor(y / TILE));
  if (!T || T.void || !T.ns) return null;
  const row = (Math.floor(y / CELL) - T.ty * CELLS) * CELLS, done = new Set();
  let top = null;
  for (let cc = row; cc < row + CELLS; cc++) for (let q = T.gs[cc]; q < T.gs[cc + 1]; q++) {
    const b = T.sb[T.gi[q]];
    if (done.has(b)) continue;
    done.add(b);
    let inside = false;
    for (let k = T.bs0[b]; k < T.bs1[b]; k++) { const ay = T.ay[k], by = T.by[k]; if ((ay > y) !== (by > y) && x < T.ax[k] + (y - ay) * (T.bx[k] - T.ax[k]) / (by - ay)) inside = !inside; }
    if (inside) top = Math.max(top === null ? -1e9 : top, T.bbase[b] + T.bh[b]);
  }
  return top;
}
function tallestNear(x, y, r) {            // the highest roof within r: [x, y, z] or null
  let best = null;
  for (let oy = -r; oy <= r; oy += 8) for (let ox = -r; ox <= r; ox += 8) { const z = roofAt(x + ox, y + oy); if (z !== null && (!best || z > best[2] + 0.5 || (z > best[2] - 0.5 && ox * ox + oy * oy < best[3]))) best = [x + ox, y + oy, z, ox * ox + oy * oy]; }
  return best;
}
function mkBoards() {
  const w = 30, h = 40, d = new Uint32Array(w * h), cols = [pk(244, 240, 226), pk(240, 196, 60), pk(70, 170, 200)];
  for (let i = 0; i < 3; i++) { const cx = 6 + i * 9, top = 2 + i * 3; for (let y = top; y < h; y++) { const q = (y - top) / (h - top), hw = 3.4 * Math.sin(Math.min(1, q * 1.5 + 0.12) * Math.PI / 2) * (q > 0.9 ? 1 - (q - 0.9) * 4 : 1); for (let x = Math.round(cx - hw); x <= Math.round(cx + hw); x++) d[y * w + x] = x === cx ? pk(150, 120, 90) : cols[i]; } }
  return {w, h, d};
}
function mkPylon() {
  const w = 14, h = 44, d = new Uint32Array(w * h);
  for (let y = 12; y < h; y++) for (let x = 5; x < 9; x++) d[y * w + x] = x === 5 ? pk(60, 62, 68) : pk(96, 98, 104);
  for (let y = 0; y < 14; y++) for (let x = 0; x < w; x++) { const r = Math.hypot(x - 6.5, y - 6.5); if (r < 7) d[y * w + x] = r > 5.6 ? pk(240, 240, 236) : pk(20, 20, 24); }
  for (const [x, y] of [[4, 4], [4, 5], [4, 6], [4, 7], [4, 8], [4, 9], [5, 5], [6, 6], [7, 6], [8, 5], [9, 4], [9, 5], [9, 6], [9, 7], [9, 8], [9, 9]]) d[y * w + x] = pk(250, 250, 244);
  return {w, h, d};
}
function mkHeli() {
  const w = 44, h = 18, d = new Uint32Array(w * h), body = pk(206, 40, 36), dark = pk(30, 32, 38), glass = pk(120, 170, 200);
  for (let x = 2; x < 42; x++) d[1 * w + x] = pk(60, 62, 68);                                   // the rotor
  for (let y = 2; y < 5; y++) d[y * w + 14] = dark;
  for (let y = 4; y < 13; y++) for (let x = 5; x < 24; x++) { const r = Math.hypot((x - 14) / 9.5, (y - 8.5) / 4.6); if (r < 1) d[y * w + x] = x < 12 && y < 10 ? glass : body; }
  for (let x = 22; x < 41; x++) for (let y = 7; y < 10; y++) if (y - 7 < 3 - (x - 22) * 0.06) d[y * w + x] = body;
  for (let y = 3; y < 10; y++) d[y * w + 40] = dark;
  for (let x = 4; x < 26; x++) d[15 * w + x] = dark;
  for (const x of [9, 20]) for (let y = 12; y < 15; y++) d[y * w + x] = dark;
  return {w, h, d};
}
const BOARDS = mkBoards(), PYLON = mkPylon(), HELI = mkHeli();
// [id, name, lat, lon, compass heading out to sea, blurb]
const SURF_SPOTS = [
  ['leo', 'Leo Carrillo', 34.0437, -118.9343, 200, 'A cobble point and a kelp cove at the county line.'],
  ['zuma', 'Zuma Beach', 34.0153, -118.8221, 215, 'Two miles of sand and a shorebreak that hits hard.'],
  ['malibu', 'Surfrider Beach', 34.0348, -118.6790, 185, 'First Point, Malibu: the wave that made the longboard famous.'],
  ['topanga', 'Topanga Beach', 34.0381, -118.5822, 185, 'A right point break where the canyon meets the sea.'],
  ['baystreet', 'Bay Street, Santa Monica', 34.0045, -118.4905, 235, 'The Inkwell, where Nick Gabaldon paddled out.'],
  ['venice', 'Venice Breakwater', 33.9853, -118.4752, 235, 'A sandbar behind the rocks, with the boardwalk for a crowd.'],
  ['elporto', 'El Porto', 33.9020, -118.4217, 255, 'An offshore canyon bends the swell in. Always a foot bigger.'],
  ['manhattan', 'Manhattan Beach Pier', 33.8846, -118.4128, 255, 'Peaks on both sides of the pier, volleyball behind you.'],
  ['hermosa', 'Hermosa Beach Pier', 33.8617, -118.4040, 255, 'The Strand, the pier, and a beach break out front.'],
  ['redondo', 'Redondo Breakwall', 33.8452, -118.3975, 265, 'Big on a winter swell. George Freeth surfed here in 1907.'],
  ['pvcove', 'Palos Verdes Cove', 33.7925, -118.4085, 270, 'A long, soft wave under the cliffs.'],
  ['cabrillo', 'Cabrillo Beach', 33.7080, -118.2800, 180, 'The southernmost break in the county, outside the harbor wall.']];
// a tour: the roof it leaves from, then [lat, lon, height above the sea in metres, what the pilot says]
const TOURS = [
  {id: 'usbank', name: 'US Bank Tower helipad', pad: [34.05105, -118.25435], tour: 'THE DOWNTOWN LOOP', blurb: 'The highest pad in town. The downtown loop: Dodger Stadium, Griffith, the Sign, Hollywood.',
    way: [[34.0739, -118.2400, 480, 'Dodger Stadium, 1962. Blue Heaven on Earth.'], [34.1184, -118.3004, 620, 'Griffith Observatory. Free since 1935.'], [34.1341, -118.3215, 780, 'The Hollywood Sign. It said HOLLYWOODLAND until 1949.'],
      [34.1016, -118.3300, 540, 'Hollywood Boulevard, and the Capitol Records tower at Vine.'], [34.0620, -118.3090, 480, 'Wilshire Boulevard through Koreatown.'], [34.0430, -118.2673, 480, 'The arena, and home.']]},
  {id: 'foxplaza', name: 'Fox Plaza helipad', pad: [34.05530, -118.41310], tour: 'THE WESTSIDE LOOP', blurb: 'Century City, on the tower from a certain Christmas movie. The Westside loop: Beverly Hills, the Getty, the pier, Venice.',
    way: [[34.0736, -118.4004, 420, 'Beverly Hills. City Hall, and Rodeo Drive below.'], [34.0780, -118.4741, 560, 'The Getty Center, on its hill above the 405.'], [34.0100, -118.4960, 380, 'Santa Monica Pier and the Pacific Wheel.'],
      [33.9850, -118.4725, 350, 'Venice Beach. The boardwalk, the skatepark, the canals.'], [33.9780, -118.4400, 380, 'Marina del Rey.'], [34.0250, -118.3950, 420, 'Culver City and the studios, and home.']]},
  {id: 'sunset', name: 'Sunset and Vine tower helipad', pad: [34.09763, -118.32638], tour: 'THE HOLLYWOOD LOOP', blurb: 'The tower at Sunset and Vine. The Hollywood loop: the Bowl, Universal, the Sign, Griffith, Silver Lake.',
    way: [[34.1122, -118.3391, 560, 'The Hollywood Bowl, 1922.'], [34.1381, -118.3534, 640, 'Universal City and the back lots.'], [34.1341, -118.3215, 800, 'The Hollywood Sign, from behind and above.'],
      [34.1184, -118.3004, 640, 'Griffith Observatory.'], [34.0980, -118.2620, 500, 'Silver Lake and its reservoir, and home.']]},
  {id: 'universal', name: 'Universal City Plaza helipad', pad: [34.13850, -118.36170], tour: 'THE VALLEY LOOP', blurb: 'The black tower at Universal City. The Valley loop: the studios, Burbank airport, Griffith Park, the Sign.',
    way: [[34.1500, -118.3400, 540, 'Burbank. The water tower and the sound stages.'], [34.2007, -118.3587, 640, 'Hollywood Burbank Airport.'], [34.1485, -118.2840, 620, 'Griffith Park: the zoo and the old merry-go-round.'],
      [34.1341, -118.3215, 800, 'The Hollywood Sign.'], [34.1122, -118.3391, 580, 'The Hollywood Bowl, and home over the pass.']]},
  {id: 'longbeach', name: 'Long Beach World Trade Center helipad', pad: [33.76760, -118.19984], tour: 'THE HARBOR LOOP', blurb: 'The harbor loop: the Queen Mary, the port cranes, the Vincent Thomas Bridge, Point Fermin.',
    way: [[33.7527, -118.1903, 300, 'The Queen Mary, tied up here since 1967.'], [33.7400, -118.2300, 340, 'The busiest port in the Americas. Cranes like giraffes.'], [33.7490, -118.2716, 360, 'The Vincent Thomas Bridge.'],
      [33.7055, -118.2930, 380, 'Point Fermin and its lighthouse.'], [33.7700, -118.2400, 340, 'Back over the terminals, and home.']]}];
let extrasDone = false;
function extrasInit() {
  if (extrasDone) return;
  extrasDone = true;
  for (const [id, name, lat, lon, hd, blurb] of SURF_SPOTS) {
    const [x, y] = llToLocal(lat, lon), v = {id: 'surf-' + id, name, kind: 'surf', x, y, r: 48, blurb, sea: headingToA(hd), shore: false};
    v.mark = {x, y, img: BOARDS, h: 2.6};
    VENUES.push(v); MARKS.push(v.mark);
  }
  for (const t of TOURS) {
    const [x, y] = llToLocal(t.pad[0], t.pad[1]), v = {id: 'heli-' + t.id, name: t.name, kind: 'heli', x, y, r: 85, blurb: t.blurb, tour: t};
    v.mark = {x, y, img: HELI, h: 3.4, roof: true};
    VENUES.push(v); MARKS.push(v.mark);
  }
  venuesReady();
  fresh(world.base + 'd/stars.json').then((r) => (r.ok ? r.json() : null)).then((j) => { if (j) starsInit(j); }).catch((e) => console.warn('stars', e));
  fresh(world.base + 'd/metro.json').then((r) => (r.ok ? r.json() : null)).then((j) => { if (j) metroInit(j); }).catch((e) => console.warn('metro', e));
}
// every twenty frames: slide a surf spot you are near onto dry sand by the water (down to the sea, then back
// up the beach), since its listed point may sit in the shallows or on the bike path
function extrasTick() {
  for (const v of VENUES) {
    if (v.kind !== 'surf' || v.shore || Math.abs(v.x - P.x) + Math.abs(v.y - P.y) > 900) continue;
    const T = tileAt(Math.floor(v.x / TILE), Math.floor(v.y / TILE));
    if (!T || T.void) continue;
    const cx = Math.cos(v.sea), cy = Math.sin(v.sea);
    let x = v.x, y = v.y, n = 0;
    while (groundZ(x, y) > 3 && n++ < 50) { x += cx * 8; y += cy * 8; }
    n = 0;
    while (groundZ(x, y) < 1.2 && n++ < 80) { x -= cx * 4; y -= cy * 4; }
    v.x = x; v.y = y; v.mark.x = x - cx * 4; v.mark.y = y - cy * 4; v.shore = true;
  }
}
function markSprites(dx, dy, rx, ry) {
  for (const m of MARKS) {
    const ox = m.x - PX, oy = m.y - PY;
    if (Math.abs(ox) + Math.abs(oy) > 900) continue;
    const dep = ox * dx + oy * dy;
    if (dep < 1 || dep > 600) continue;
    if (m.roof && m.z === undefined) { const t = tallestNear(m.x, m.y, 48); if (!t) continue; m.x = t[0]; m.y = t[1]; m.z = t[2]; }
    vis.push([dep, ox * rx + oy * ry, m.img, m.z !== undefined ? m.z : groundZ(m.x, m.y), m.h, null]);
  }
}

/* ---------- surfing ----------
   One wave, ridden to the right. The top half of the screen (or the up arrow) climbs the face, the bottom half
   drops. The wave's pocket, the bright band, wanders up and down: in it you are fast and pull away from the
   foam; out of it the foam gains. Hit the lip with speed for a turn off the top; hit it slow and you go over
   the falls. Kelp and buoys end the ride, a dolphin is worth a hundred. */
function surfReset(S) { S.g = {on: false, over: false, t: 0, y: 0.45, vy: 0, sp: 1, gap: 0.6, score: 0, pk: 0.5, obs: [], next: 3, hold: 0, msg: '', mt: 0, why: '', sc: 0, won: false, best: HI.surf || 0}; cap(); }
function surfInput(dir) {
  const g = SHOW && SHOW.kind === 'surf' && SHOW.g;
  if (!g) return;
  if (dir && (!g.on || g.over)) { if (g.over && g.t < 0.9) return; surfReset(SHOW); SHOW.g.on = true; SHOW.g.hold = dir; snd('splash'); return; }
  g.hold = dir;
}
function surfEnd(g, why, bonus) {
  g.over = true; g.t = 0; g.why = why; g.won = !!bonus; g.score += bonus || 0;
  if (g.score > (HI.surf || 0)) { HI.surf = Math.round(g.score); saveHi(); }
  g.best = HI.surf || 0;
  if (bonus) snd('cheer', 0.6); else { snd('splash'); snd('over'); }
}
function surfStep(S, dt) {
  const g = S.g;
  if (SND) SND.scene({scene: 'beach', move: g.on && !g.over ? 2 : 0, ocean: 1, gulls: 0.5, wind: 0.2, city: 0, birds: 0, crickets: 0, crowd: 0});
  const kd = (keys.arrowup || keys.w ? 1 : 0) - (keys.arrowdown || keys.s ? 1 : 0);
  g.sc += g.sp * 150 * (W / 240) * dt;
  if (!g.on || g.over) { g.t += dt; if (kd || keys[' '] || keys.enter) surfInput(kd || 1); return; }
  g.t += dt;
  if (g.mt > 0) g.mt -= dt;
  const up = g.hold || kd, pace = Math.min(0.3, g.t / 200);
  g.vy += (up * 3.6 - 0.9) * dt; g.vy *= Math.exp(-1.7 * dt);
  g.y += g.vy * dt;
  if (g.y < 0) { g.y = 0; g.vy = Math.max(0, g.vy); }
  g.pk = 0.5 + 0.29 * Math.sin(g.t * 0.55) + 0.12 * Math.sin(g.t * 1.3 + 2);
  const off = Math.abs(g.y - g.pk), inP = off < 0.16;
  g.sp += ((inP ? 1.36 : off < 0.3 ? 0.98 : 0.62) - g.sp) * Math.min(1, dt * 2.2);
  g.gap = Math.min(1, g.gap + (g.sp - 1 - pace) * 0.24 * dt);
  g.score += dt * 20 * (inP ? 3 : 1) * (1 + pace * 2);
  if (g.gap <= 0) { surfEnd(g, 'THE FOAM GOT YOU'); return; }
  if (g.y > 1) {
    if (g.sp > 1.12) { g.y = 1; g.vy = -1.5; g.score += 150; g.msg = 'OFF THE LIP  150'; g.mt = 1.4; snd('whoosh'); }
    else { surfEnd(g, 'OVER THE FALLS'); return; }
  }
  g.next -= dt;
  if (g.next <= 0) { const r = Math.random(); g.obs.push({x: 1.25, y: 0.12 + Math.random() * 0.76, k: r < 0.22 ? 2 : r < 0.6 ? 0 : 1}); g.next = Math.max(1.1, 3.2 - g.t / 40) * (0.7 + Math.random() * 0.6); }
  for (const o of g.obs) {
    o.x -= g.sp * 0.42 * dt;
    if (!o.hit && Math.abs(o.x) < 0.035 && Math.abs(o.y - g.y) < 0.1) {
      o.hit = true;
      if (o.k === 2) { g.score += 100; g.msg = 'DOLPHIN  100'; g.mt = 1.2; snd('blip', 880); } else { surfEnd(g, o.k ? 'YOU HIT A BUOY' : 'TANGLED IN KELP'); return; }
    }
  }
  g.obs = g.obs.filter((o) => o.x > -0.7 && !(o.hit && o.k === 2));
  if (g.t > 75) surfEnd(g, 'RIDDEN TO THE SAND  500', 500);
}
function drawSurf(S) {
  const g = S.g, k = txtK(), u = W / 240, yl = Math.round(H * 0.27), yt = Math.round(H * 0.84), sx = Math.round(W * 0.46), live = g.on && !g.over;
  for (let y = 0; y < yl; y++) { const q = y / yl; px.fill(pk(118 + 96 * q | 0, 168 + 56 * q | 0, 228 - 34 * q | 0), y * W, y * W + W); }
  disc(W * 0.8, H * 0.09, 9 * u, pk(255, 246, 206));
  for (let y = yl; y < H; y++) {
    const q = (y - yl) / (yt - yl), face = q <= 1, n = 1 - q;
    let r = 14, gg = 70, b = 112;
    if (face) { r = 22 + 58 * n * n; gg = 92 + 84 * n; b = 132 + 52 * n; if (live && Math.abs(n - g.pk) < 0.16) { r += 18; gg += 24; b += 18; } }
    const row = y * W, sh = Math.floor(g.sc * (face ? 1 : 0.55)) + y * 3, c0 = pk(r | 0, gg | 0, b | 0), c1 = pk(Math.min(255, r + 46) | 0, Math.min(255, gg + 44) | 0, Math.min(255, b + 36) | 0);
    for (let x = 0; x < W; x++) px[row + x] = hsh((x + sh) >> 3, y >> 1) < 0.1 ? c1 : c0;
  }
  // the lip, and the foam coming along behind
  for (let x = 0; x < W; x += 2) { const yy = yl + Math.sin(x * 0.07 / u + S.t * 3) * 1.5 * u; fillR(x, yy - 2 * u, x + 2, yy + u, pk(244, 250, 252)); }
  const fr = sx - (0.1 + g.gap * 0.42) * W, ft = (S.t * 40) | 0;
  for (let y = Math.max(0, yl - Math.round(7 * u)); y < Math.min(H, yt + Math.round(5 * u)); y++) {
    const n = cl(1 - (y - yl) / (yt - yl), 0, 1), xf = Math.round(fr + Math.sin(n * Math.PI) * 0.07 * W + (hsh(y >> 2, ft >> 3) - 0.5) * 6 * u), row = y * W;
    for (let x = 0; x < Math.min(W, xf); x++) { const h = hsh((x + ft) >> 2, y >> 2); px[row + x] = xf - x < 3 * u ? pk(176, 212, 230) : pk(238 - 44 * h | 0, 246 - 30 * h | 0, 252); }
  }
  for (const o of g.obs) {
    const ox = sx + o.x * W * 0.9, oy = yt - o.y * (yt - yl);
    if (ox < -10 || ox > W + 10) continue;
    if (o.k === 0) { disc(ox, oy, 4 * u, pk(64, 86, 38)); disc(ox + 3 * u, oy - 2 * u, 3 * u, pk(98, 114, 52)); disc(ox - 3 * u, oy + u, 2.5 * u, pk(80, 98, 44)); }
    else if (o.k === 1) { fillR(ox - 2.5 * u, oy - 7 * u, ox + 2.5 * u, oy, pk(214, 44, 36)); fillR(ox - 2.5 * u, oy - 4.5 * u, ox + 2.5 * u, oy - 3 * u, pk(244, 244, 238)); fillR(ox - u * 0.5, oy - 10 * u, ox + u * 0.5, oy - 7 * u, pk(40, 40, 44)); }
    else { disc(ox, oy - 2 * u, 4.5 * u, pk(120, 134, 150)); fillR(ox - 6 * u, oy - 2 * u, ox + 6 * u, oy + u, pk(120, 134, 150)); fillR(ox - u, oy - 9 * u, ox + 1.5 * u, oy - 5 * u, pk(96, 108, 124)); fillR(ox - 7 * u, oy, ox + 7 * u, oy + 3 * u, pk(60, 120, 160)); }
  }
  const ys = yt - g.y * (yt - yl), tilt = cl(-g.vy * 2.4, -3, 3) * u;
  if (g.over && !g.won) { for (let i = 0; i < 9; i++) disc(sx + (hsh(i, 3) - 0.5) * 26 * u, ys - hsh(i, 9) * Math.min(1, g.t * 2) * 22 * u, (2 + hsh(i, 5) * 3) * u, pk(244, 250, 252)); }
  else {
    for (let i = 0; i < 10; i++) fillR(sx - (11 + i * 3) * u, ys - (i * 0.9 + hsh(i, (S.t * 30) | 0) * 4) * u, sx - (9 + i * 3) * u, ys - (i * 0.9 + hsh(i, (S.t * 30) | 0) * 4 - 2) * u, pk(244, 250, 252));
    for (let i = -2; i <= 2; i++) fillR(sx + (i * 4 - 2) * u, ys + i * tilt * 0.5 - u, sx + (i * 4 + 2) * u, ys + i * tilt * 0.5 + u, i === 2 ? pk(226, 60, 50) : pk(250, 246, 232));
    fillR(sx - 2 * u, ys - 6 * u, sx + 2 * u, ys - u, pk(20, 24, 30)); fillR(sx - 2.5 * u, ys - 12 * u, sx + 2.5 * u, ys - 6 * u, pk(26, 32, 42));
    fillR(sx - 7 * u, ys - 11 * u, sx + 7 * u, ys - 9.5 * u, pk(26, 32, 42)); disc(sx + 0.5 * u, ys - 14 * u, 2.2 * u, pk(224, 172, 128));
  }
  const white = pk(255, 255, 255), gold = pk(255, 236, 120), mid = (s, y, c, sc) => drawTxt(Math.round(W / 2 - txtW(s, sc) / 2), y, s, c, sc);
  drawTxt(4 * k, 4 * k, 'SCORE ' + Math.round(g.score), white, k);
  const bs = 'BEST ' + (g.best || 0);
  drawTxt(W - txtW(bs, k) - 4 * k, 4 * k + (H > W ? 22 * k : 0), bs, gold, k);
  if (!g.on) { mid(S.v.name.toUpperCase(), H * 0.34, white, k); mid('TAP TO PADDLE OUT', H * 0.42, gold, k * 2 > 2 || W < 300 ? k : k * 2); mid('TOP OF THE SCREEN CLIMBS', H * 0.52, white, k); mid('BOTTOM OF THE SCREEN DROPS', H * 0.52 + 10 * k, white, k); mid('RIDE THE BRIGHT BAND', H * 0.52 + 24 * k, gold, k); mid('STAY AHEAD OF THE FOAM', H * 0.52 + 34 * k, gold, k); }
  else if (g.over) { mid(g.won ? 'WHAT A WAVE' : 'WIPEOUT', H * 0.36, gold, k * 2); mid(g.why, H * 0.36 + 20 * k, white, k); mid('SCORE ' + Math.round(g.score), H * 0.36 + 34 * k, white, k); if (g.t > 0.9) mid('TAP TO GO AGAIN', H * 0.36 + 50 * k, gold, k); }
  else if (g.mt > 0) mid(g.msg, H * 0.2, gold, k);
}

/* ---------- rides along a path: the helicopter and the train ---------- */
function pathPrep(pts) {         // [[x, y, z?], ...] -> cumulative lengths
  const cum = new Float64Array(pts.length);
  for (let i = 1; i < pts.length; i++) cum[i] = cum[i - 1] + Math.hypot(pts[i][0] - pts[i - 1][0], pts[i][1] - pts[i - 1][1]);
  return cum;
}
function pathAt(pts, cum, d) {    // [x, y, ux, uy, z] at distance d
  let lo = 0, hi = cum.length - 1;
  d = cl(d, 0, cum[hi]);
  while (hi - lo > 1) { const m = (lo + hi) >> 1; if (cum[m] <= d) lo = m; else hi = m; }
  const a = pts[lo], b = pts[hi], L = cum[hi] - cum[lo] || 1, t = (d - cum[lo]) / L;
  return [a[0] + (b[0] - a[0]) * t, a[1] + (b[1] - a[1]) * t, (b[0] - a[0]) / L, (b[1] - a[1]) / L, a.length > 2 ? a[2] + (b[2] - a[2]) * t : 0];
}
function rideBegin(R, label, t1, t2) {
  if (SOAR.on) setSoar(false, true);
  if (BINO.on) setBino(false);
  if (GAME) gameEnd();
  RIDE = Object.assign({t: 0, x: P.x, y: P.y, a: P.a}, R);
  sticksOff();
  $('act').hidden = false; $('act').textContent = label;
  nearV = null;
  toast(t1, t2, Math.max(4500, 2500 + (t2 || '').length * 45));        // a longer notice stays up longer
}
function heliStart(v) {
  const t = v.tour, pad = tallestNear(v.x, v.y, 48) || [v.x, v.y, groundZ(v.x, v.y) + 200];
  // a smooth loop through the tour's points: out from the roof, round, and back down onto it
  const key = [[pad[0], pad[1], pad[2] + 2.2]];
  for (const w of t.way) { const [x, y] = llToLocal(w[0], w[1]); key.push([x, y, w[2], w[3]]); }
  key.push([pad[0], pad[1], pad[2] + 2.2]);
  const pts = [], n = key.length;
  for (let i = 0; i < n - 1; i++) {
    const p0 = key[Math.max(0, i - 1)], p1 = key[i], p2 = key[i + 1], p3 = key[Math.min(n - 1, i + 2)], steps = Math.max(4, Math.ceil(Math.hypot(p2[0] - p1[0], p2[1] - p1[1]) / 60));
    for (let s = 0; s < steps; s++) {
      const q = s / steps, q2 = q * q, q3 = q2 * q, cr = (a, b, c, d) => 0.5 * (2 * b + (c - a) * q + (2 * a - 5 * b + 4 * c - d) * q2 + (3 * b - 3 * c + d - a) * q3);
      pts.push([cr(p0[0], p1[0], p2[0], p3[0]), cr(p0[1], p1[1], p2[1], p3[1]), p1[2] + (p2[2] - p1[2]) * (q2 * (3 - 2 * q))]);
    }
  }
  pts.push(key[n - 1].slice(0, 3));
  const cum = pathPrep(pts), q0 = pathAt(pts, cum, 30);
  rideBegin({kind: 'heli', air: true, pts, cum, d: 0, v: 0, ha: Math.atan2(q0[3], q0[2]), key, said: 0, capT: 0, snd: 0, tour: t, step: heliStep, draw: heliDraw}, 'Land', t.tour, 'Sit back. Look around with your right thumb.');
  P.x = pad[0]; P.y = pad[1]; eyeZ = pad[2] + 2.2; eyeReady = true; P.a = RIDE.ha; P.pitch = -H * 0.12;
}
function heliStep(R, dt) {
  const total = R.cum[R.cum.length - 1], left = total - R.d;
  R.t += dt;
  R.v = Math.min(85, R.v + 9 * dt, 6 + left * 0.35);
  R.d += R.v * dt;
  if (left < 1.5) { rideEnd(); toast('TOUCHDOWN', 'Mind the rotor.', 3000); return; }
  const q = pathAt(R.pts, R.cum, R.d), qa = pathAt(R.pts, R.cum, R.d + 120), ha = Math.atan2(qa[1] - q[1], qa[0] - q[0]);
  if (left > 150) { P.a += angDiff(ha, R.ha); R.ha = ha; }
  P.x = q[0]; P.y = q[1];
  const want = Math.max(q[4], groundZ(P.x, P.y) + (left < 400 || R.d < 400 ? 0 : 90));
  eyeZ += (want - eyeZ) * Math.min(1, dt * (R.d < 300 ? 4 : 1.5));
  if ((R.snd -= dt) <= 0) { snd('heli', 0.8); R.snd = 5.5; }
  // the pilot points things out as they come up
  const nx = R.key[R.said + 1];
  if (nx && nx[3] && Math.hypot(nx[0] - P.x, nx[1] - P.y) < 1700) { cap(R.tour.tour, nx[3]); R.capT = 9; R.said++; }
  else if (nx && !nx[3]) R.said = R.key.length;
  if (R.capT > 0 && (R.capT -= dt) <= 0) cap();
}
function heliDraw() {             // the cockpit: a dark dash along the bottom, three dials, the blades overhead
  const u = W / 240, y0 = Math.round(H - 26 * u), dark = pk(22, 22, 26);
  for (let x = 0; x < W; x++) { const yy = y0 + Math.round(Math.pow(Math.abs(x - W / 2) / (W / 2), 2.2) * 12 * u); fillR(x, yy, x + 1, H, dark); px[Math.min(H - 1, yy) * W + x] = pk(70, 70, 78); }
  for (const [cx, col] of [[W / 2 - 34 * u, pk(250, 206, 56)], [W / 2, pk(238, 240, 234)], [W / 2 + 34 * u, pk(120, 220, 140)]]) { disc(cx, H - 11 * u, 7 * u, pk(8, 8, 10)); const a = performance.now() / 900 + cx; fillR(cx - u * 0.5 + Math.cos(a) * 4 * u, H - 11.5 * u + Math.sin(a) * 4 * u, cx + u * 0.5 + Math.cos(a) * 4 * u + u, H - 10.5 * u + Math.sin(a) * 4 * u + u, col); fillR(cx - u * 0.5, H - 11.5 * u, cx + u * 0.5, H - 10.5 * u, col); }
  if ((performance.now() / 45 | 0) & 1) for (let y = 0; y < Math.round(3 * u); y++) for (let x = 0; x < W; x++) { const c = px[y * W + x]; px[y * W + x] = pk((c & 255) * 0.55 | 0, (c >> 8 & 255) * 0.55 | 0, (c >> 16 & 255) * 0.55 | 0); }
}
function metroInit(j) {
  const by = new Map();
  for (const L of j.lines) {
    L.cum = pathPrep(L.path); L.len = L.cum[L.cum.length - 1]; L.css = 'rgb(' + L.color.join(',') + ')';
    for (const s of L.stations) {
      let v = by.get(s.name);
      if (!v || Math.hypot(v.x - s.x, v.y - s.y) > 600) {      // one venue for a station that several lines share
        v = {id: 'metro-' + slug(s.name), name: s.name, kind: 'metro', x: s.x, y: s.y, r: 55, blurb: '', stops: []};
        by.set(s.name, v); VENUES.push(v); MARKS.push({x: s.x, y: s.y, img: PYLON, h: 5.4});
      }
      v.stops.push({L, s}); s.v = v;
    }
  }
  for (const v of by.values()) v.blurb = 'Metro ' + v.stops.map((q) => q.L.id).join(', ') + (v.stops.length > 1 ? ' Lines. ' : ' Line. ') + 'Ride from here to any stop on the line.';
  METRO = j;
  venuesReady();
}
// Transfer points: the other lines that call at a stop (a station that several lines share is one venue).
const transfers = (L, s) => (s.v ? s.v.stops.filter((q) => q.L !== L).map((q) => q.L) : []);
function changeText(L, s) {
  const t = transfers(L, s).map((l) => l.id);
  return t.length ? ' Change here for the ' + (t.length > 1 ? t.slice(0, -1).join(', ') + ' and ' + t[t.length - 1] + ' Lines.' : t[0] + ' Line.') : '';
}
// one stop in the list: its name, a chip in its own colour for each line you can change to there, how far and how long
function metroItem(ul, L, t, sub, fn) {
  const li = document.createElement('li'), b = document.createElement('button'), l = document.createElement('span'), n = document.createElement('span'), k = document.createElement('span');
  const tx = transfers(L, t);
  b.type = 'button'; l.className = 'pl'; n.className = 'pn'; k.className = 'pk'; n.textContent = t.name; k.textContent = sub;
  l.appendChild(n);
  for (const o of tx) {
    const c = document.createElement('i');
    c.className = 'tx'; c.textContent = o.id; c.style.background = o.css;
    c.style.color = o.color[0] * 0.3 + o.color[1] * 0.59 + o.color[2] * 0.11 > 150 ? '#141414' : '#fff';
    l.appendChild(c);
  }
  if (tx.length) b.setAttribute('aria-label', t.name + ', ' + sub.replace(' · ', ', ') + ', change for the ' + tx.map((o) => o.id).join(', ') + (tx.length > 1 ? ' Lines' : ' Line'));
  b.append(l, k); b.onclick = fn; li.appendChild(b); ul.appendChild(li);
}
// choose where to ride to: the Go sheet lists this station's lines, stop by stop
function metroPick(v) {
  $('sheet-go').hidden = false; $('q').value = ''; $('results').textContent = '';
  GO.cat = 'ride'; GO.dest = null;
  const ul = $('gol');
  $('gocath').textContent = 'Ride from ' + v.name;
  ul.textContent = ''; ul.hidden = false; $('hikes').hidden = true;
  $('gocatp').hidden = false; $('gocatp').textContent = 'A coloured letter after a stop is a line you can change to there.';
  for (const {L, s} of v.stops) {
    goHead(ul, L.name + ' · ' + L.ends[0] + ' to ' + L.ends[1]);
    for (const t of L.stations) {
      if (t === s) continue;
      const km = Math.abs(t.d - s.d) / 1000;
      metroItem(ul, L, t, km.toFixed(1) + ' km · ' + Math.max(1, Math.round(km * 1000 / 70 / 60 + 0.3)) + ' min', () => { $('sheet-go').hidden = true; GO.cat = null; metroStart(L, s, t); });
    }
  }
  goBrowse(true);
  $('sheet-go').querySelector('.panel').scrollTop = 0;
}
function metroStart(L, s, t) {
  const dir = t.d > s.d ? 1 : -1, q = pathAt(L.path, L.cum, s.d);
  // the transfer points on the way, in the order the train reaches them
  const ahead = L.stations.filter((q) => (q.d - s.d) * dir > 0 && (t.d - q.d) * dir >= 0 && transfers(L, q).length).sort((a, b) => (a.d - b.d) * dir);
  const list = ahead.slice(0, 3).map((q) => q.name + ' (' + transfers(L, q).map((l) => l.id).join(' ') + ')').join(', ') + (ahead.length > 3 ? ' and ' + (ahead.length - 3) + ' more' : '');
  rideBegin({kind: 'metro', L, d: s.d, d0: s.d, d1: t.d, dir, v: 0, to: t, nxt: null, ha: Math.atan2(q[3] * dir, q[2] * dir), tunnel: false, step: metroStep, end: metroEnd}, 'Get off here', L.name.toUpperCase(),
    'To ' + t.name + '. Doors closing.' + (ahead.length ? ' Transfers: ' + list + '.' : ''));
  P.x = q[0]; P.y = q[1]; P.a = RIDE.ha; P.pitch = 0;
  snd('crossing');
}
const inSpan = (spans, d) => { for (const s of spans) if (d >= s[0] && d <= s[1]) return true; return false; };
function metroStep(R, dt) {
  const L = R.L, left = Math.abs(R.d1 - R.d);
  R.t += dt;
  R.v = Math.min(78, R.v + 6 * dt, Math.sqrt(2 * 5 * left) + 1.5);
  R.d += R.dir * R.v * dt;
  if ((R.d1 - R.d) * R.dir <= 0.6) { R.d = R.d1; R.arrived = true; rideEnd(); return; }
  const q = pathAt(L.path, L.cum, R.d), ha = Math.atan2(q[3] * R.dir, q[2] * R.dir);
  P.a += angDiff(ha, R.ha); R.ha = ha;
  P.x = q[0]; P.y = q[1];
  R.tunnel = inSpan(L.under, R.d);
  const want = groundZ(P.x, P.y) + (inSpan(L.over, R.d) ? 9.5 : 3.3);
  eyeZ += (want - eyeZ) * Math.min(1, dt * 3);
  let nx = null;
  for (const s of L.stations) if ((s.d - R.d) * R.dir > 0 && (!nx || (s.d - nx.d) * R.dir < 0)) nx = s;
  if (nx !== R.nxt) { R.nxt = nx; if (nx) cap(L.name.toUpperCase() + ' TO ' + R.to.name.toUpperCase(), (nx === R.to ? 'Next stop: ' + nx.name + '.' : 'Passing ' + nx.name + '.') + changeText(L, nx)); }
}
// A station can have a hall of its own: a prop of type "portal" with the station's name says where a ride ends
// (inside) and is a second place to board from. Union Station has one (pipeline/union.py).
function portalOf(name) { return (props || []).find((p) => p.t === 'portal' && p.name === name) || null; }
function metroEnd(R) {
  // you have been to this station now: tick it off, so that its own first-visit notice does not cover the arrival one
  if (R.arrived && R.to.v && !seen.has(R.to.v.id)) { seen.add(R.to.v.id); keep('doomview-la-sights', seen); renderSights(); }
  const hall = R.arrived ? portalOf(R.to.name) : null;
  if (hall) {
    P.x = hall.x; P.y = hall.y; P.a = headingToA(hall.hd); P.pitch = 0;
    jumpTarget = {x: hall.x, y: hall.y, name: R.to.name, settled: false, t: performance.now(), fixed: true, lift: 0};
    stream(true);
    toast(R.to.name.toUpperCase(), 'You are inside the station. ' + R.L.name + '.' + changeText(R.L, R.to) + ' The front door is straight ahead.', 6500);
    return;
  }
  const q = pathAt(R.L.path, R.L.cum, R.d);
  P.x = q[0]; P.y = q[1];
  jumpTarget = {x: q[0], y: q[1], name: R.to.name, settled: false, t: performance.now(), fixed: false};
  stream(true);
  toast(R.arrived ? R.to.name.toUpperCase() : 'OFF THE TRAIN', R.arrived ? 'This is ' + R.to.name + '. ' + R.L.name + '.' + changeText(R.L, R.to) : 'Somewhere along the ' + R.L.name + '.', R.arrived && transfers(R.L, R.to).length ? 6000 : 4500);
}
function drawTunnel(R) {          // underground: the tunnel's ribs and lamps coming at you out of the dark
  px.fill(pk(6, 6, 9));
  const s = Math.abs(R.d - R.d0), cx = W / 2 - cl(Math.tan(cl(angDiff(R.ha, P.a), -1.2, 1.2)), -3, 3) * F, cy = H / 2 + P.pitch, sp = 8;
  for (let k = 26; k >= 0; k--) {
    const z = k * sp + sp - (s % sp);
    if (z < 0.7) continue;
    const hw = 3.3 * F / z, top = cy - 3.1 * F / z, bot = cy + 1.6 * F / z, v = cl(1.25 - z / 190, 0.06, 1), c = pk(60 * v | 0, 62 * v | 0, 72 * v | 0), t = Math.max(1, 0.5 * F / z);
    fillR(cx - hw, top, cx + hw, top + t, c); fillR(cx - hw, top, cx - hw + t, bot, c); fillR(cx + hw - t, top, cx + hw, bot, c);
    fillR(cx - hw, bot, cx + hw, bot + Math.max(1, t * 0.5), pk(34 * v | 0, 30 * v | 0, 28 * v | 0));
    fillR(cx - 0.9 * F / z, bot - t * 0.4, cx - 0.7 * F / z, bot + t * 0.3, pk(150 * v | 0, 150 * v | 0, 160 * v | 0)); fillR(cx + 0.7 * F / z, bot - t * 0.4, cx + 0.9 * F / z, bot + t * 0.3, pk(150 * v | 0, 150 * v | 0, 160 * v | 0));
    if (((k + Math.floor(s / sp)) & 3) === 0) fillR(cx - hw + t * 1.5, top + t * 1.6, cx - hw + t * 2.6, top + t * 2.4, pk(255 * v | 0, 236 * v | 0, 170 * v | 0));
  }
  const k = txtK(), s1 = R.L.name.toUpperCase();
  drawTxt(Math.round(W / 2 - txtW(s1, k) / 2), Math.round(H * 0.08), s1, pk(R.L.color[0], R.L.color[1], R.L.color[2]), k);
}

/* ---------- the Hollywood Walk of Fame ----------
   d/stars.json lists every star: where it lies on the sidewalk, which way the street runs there, its category
   and its name. Each is painted on the ground as it is in life: a charcoal terrazzo square, a coral star with
   a brass rim and a brass emblem in the middle. Stand on one and the caption names it; Go finds a star by name.
   STARS is the lookup grid (one-metre cells) while you are on or near the Walk, and null everywhere else. */
let STARDATA = null, STARS = null, starOn = -1;
function starsInit(j) {
  const s = j.stars;
  let x0 = 1e9, y0 = 1e9, x1 = -1e9, y1 = -1e9;
  for (const q of s) { x0 = Math.min(x0, q[0]); y0 = Math.min(y0, q[1]); x1 = Math.max(x1, q[0]); y1 = Math.max(y1, q[1]); }
  x0 = Math.floor(x0) - 2; y0 = Math.floor(y0) - 2;
  const nx = Math.ceil(x1 - x0) + 3, ny = Math.ceil(y1 - y0) + 3, grid = new Int16Array(nx * ny);
  s.forEach((q, i) => { for (let cy = Math.floor(q[1] - 0.55 - y0); cy <= Math.floor(q[1] + 0.55 - y0); cy++) for (let cx = Math.floor(q[0] - 0.55 - x0); cx <= Math.floor(q[0] + 0.55 - x0); cx++) if (!grid[cy * nx + cx]) grid[cy * nx + cx] = i + 1; });
  STARDATA = {s, cats: j.cats, x0, y0, nx, ny, grid};
  KINDS[19] = 'Walk of Fame star';
}
function starHit(D, wx, wy) {            // the index of the star whose square holds the point, or -1
  const gx = Math.floor(wx - D.x0), gy = Math.floor(wy - D.y0);
  if (gx < 0 || gy < 0 || gx >= D.nx || gy >= D.ny) return -1;
  const i = D.grid[gy * D.nx + gx] - 1;
  if (i < 0) return -1;
  for (let d = 0; d < 5; d++) {          // the cell's own star, then its neighbours along the sidewalk
    const k = i + (d === 0 ? 0 : d === 1 ? -1 : d === 2 ? 1 : d === 3 ? -2 : 2), q = D.s[k];
    if (!q) continue;
    const dx = wx - q[0], dy = wy - q[1];
    if (dx > 0.75 || dx < -0.75 || dy > 0.75 || dy < -0.75) continue;
    const lx = dx * q[2] + dy * q[3], ly = dy * q[2] - dx * q[3];
    if (lx < 0.5 && lx > -0.5 && ly < 0.5 && ly > -0.5) return k;
  }
  return -1;
}
function starAt(wx, wy, t, fl) {
  const D = STARS, k = starHit(D, wx, wy);
  if (k < 0) return 0;
  const q = D.s[k], dx = wx - q[0], dy = wy - q[1], lx = dx * q[2] + dy * q[3], ly = dy * q[2] - dx * q[3], r = Math.sqrt(lx * lx + ly * ly);
  let cr = 58, cg = 56, cb = 60;
  if (hsh((wx * 9) | 0, (wy * 9) | 0) < 0.22) { cr = 84; cg = 80; cb = 82; }
  if (r < 0.44) {
    const tm = (((Math.atan2(ly, lx) - Math.PI / 2) % 1.2566371) + 1.2566371) % 1.2566371, ph = tm < 0.6283185 ? tm : 1.2566371 - tm;
    const s = -0.291 * (r * Math.sin(ph)) - 0.101 * (r * Math.cos(ph) - 0.43);
    if (s > 0) { if (s < 0.007 || r < 0.085) { cr = 204; cg = 168; cb = 86; } else { cr = 224; cg = 130; cb = 120; } }
  }
  const f = fogAt(t), m = (1 - 0.5 * NIGHTK) * (fl & 1 ? 0.78 : 1) * (1 - f);
  return pk(cr * m + HZL[0] * f | 0, cg * m + HZL[1] * f | 0, cb * m + HZL[2] * f | 0);
}
function starsTick() {
  const D = STARDATA;
  if (!D) return;
  const near = P.x > D.x0 - 60 && P.x < D.x0 + D.nx + 60 && P.y > D.y0 - 60 && P.y < D.y0 + D.ny + 60 && !SOAR.on;
  STARS = near || (P.x > D.x0 - 400 && P.x < D.x0 + D.nx + 400 && P.y > D.y0 - 400 && P.y < D.y0 + D.ny + 400 && (BINO.on || SOAR.on)) ? D : null;
  if (SHOW || RIDE) return;
  // the star a step ahead, the one you are reading; failing that, the one under your feet
  let k = near ? starHit(D, P.x + Math.cos(P.a) * 1.5, P.y + Math.sin(P.a) * 1.5) : -1;
  if (k < 0 && near) k = starHit(D, P.x, P.y);
  if (k !== starOn) {
    starOn = k;
    if (k >= 0) cap('WALK OF FAME', D.s[k][5] + ' · ' + D.cats[D.s[k][4]]); else cap();
  }
}
function starSearch(q) {                 // stars by name, as Go results
  if (!STARDATA || q.length < 3) return [];
  const out = [];
  for (const s of STARDATA.s) {
    if (s[5].toLowerCase().indexOf(q) < 0) continue;
    out.push([s[5], s[0], s[1], 19, STARDATA.cats[s[4]], 0, [s[0] - s[2] * 1.7, s[1] - s[3] * 1.7, 90 - Math.atan2(s[3], s[2]) * 180 / Math.PI, -150]]);
    if (out.length >= 8) break;
  }
  return out;
}

/* ---------- walk there: directions on foot ----------
   Go offers "Walk there" beside "Teleport". The route comes from route.js (DVRoute), which loads the county's
   street graph (d/route.wasm) the first time it is asked. It is then walked like a hike: the bar at the top
   shows the next turn and how far is left, Auto walks it for you, and green chevrons are painted on the
   ground along the way (WALKSEG: the straight pieces of the route around you). Stray far and it finds a new way. */
let WALKSEG = null, routeP = null;
const WALKC = [84, 236, 140];
function loadRouter() {
  if (typeof DVRoute === 'undefined') return Promise.reject(new Error('the router is missing'));
  if (!routeP) routeP = DVRoute.load(world.base + 'd/route.wasm').catch((e) => { routeP = null; throw e; });
  return routeP;
}
const fmtDist = (m) => (m < 950 ? Math.max(10, Math.round(m / 10) * 10) + ' m' : (m / 1000).toFixed(m < 9950 ? 1 : 0) + ' km');
function walkTo(d, again) {
  if (!again) toast('DIRECTIONS', 'Finding the way to ' + d.name + '.', 8000);
  loadRouter().then(() => {
    const r = DVRoute.find(P.x, P.y, d.x, d.y, {maxSnap: 1500});
    if (!r || !r.pts || r.pts.length < 2) { toast('NO WAY THERE ON FOOT', 'No streets join here to ' + d.name + '. Teleport instead.', 6000); return; }
    // a point every 6 m, so progress along a long straight block is smooth
    const path = [[r.pts[0][0], r.pts[0][1], 0]], cum = [0];
    for (let k = 1; k < r.pts.length; k++) {
      const a = r.pts[k - 1], b = r.pts[k], L = Math.hypot(b[0] - a[0], b[1] - a[1]), n = Math.max(1, Math.ceil(L / 6));
      for (let i = 1; i <= n; i++) { path.push([a[0] + (b[0] - a[0]) * i / n, a[1] + (b[1] - a[1]) * i / n, 0]); cum.push(cum[cum.length - 1] + L / n); }
    }
    const total = cum[cum.length - 1];
    if (SOAR.on) setSoar(false, true);
    hike = {h: {id: 'walk', name: 'To ' + d.name, path, km: (total / 1000).toFixed(1), gain: 0, top: 0, walk: true, steps: r.steps || [], dest: d}, cum, total, idx: 0, auto: !!again && again.auto, s: 0, marks: [], done: false, t0: performance.now()};
    $('hikebar').hidden = false; $('hkname').textContent = 'To ' + d.name; $('hkauto').textContent = hike.auto ? 'Stop' : 'Auto';
    walkSegs();
    if (!again) toast('WALK THERE', fmtDist(total) + ' to ' + d.name + '. Follow the green arrows, or tap Auto and be walked.', 6500);
  }).catch((e) => toast('DIRECTIONS', 'Could not load the streets for walking: ' + e.message, 6000));
}
function walkSegs() {            // the route from just behind you to 150 m ahead, as straight pieces
  const p = hike.h.path, c = hike.cum, out = [], lim = c[hike.idx] + 150;
  let k = Math.max(1, hike.idx - 6);
  while (k < p.length && c[k - 1] < lim && out.length < 28) {
    const ux0 = p[k][0] - p[k - 1][0], uy0 = p[k][1] - p[k - 1][1], l0 = Math.hypot(ux0, uy0) || 1;
    let j = k;
    while (j + 1 < p.length && c[j] < lim) { const ux = p[j + 1][0] - p[j][0], uy = p[j + 1][1] - p[j][1], l = Math.hypot(ux, uy) || 1; if ((ux * ux0 + uy * uy0) / (l * l0) < 0.9995) break; j++; }
    const L = Math.hypot(p[j][0] - p[k - 1][0], p[j][1] - p[k - 1][1]) || 1;
    out.push([p[k - 1][0], p[k - 1][1], (p[j][0] - p[k - 1][0]) / L, (p[j][1] - p[k - 1][1]) / L, L, c[k - 1]]);
    k = j + 1;
  }
  WALKSEG = out;
}
function walkAt(wx, wy) {        // is this spot of ground part of a chevron pointing along the route?
  for (let k = 0; k < WALKSEG.length; k++) {
    const g = WALKSEG[k], dx = wx - g[0], dy = wy - g[1], a = dx * g[2] + dy * g[3];
    if (a < 0 || a > g[4]) continue;
    const lat = dy * g[2] - dx * g[3], al = lat < 0 ? -lat : lat;
    if (al > 0.85) continue;
    const q = (g[5] + a + al * 1.3) % 6;
    return q > 1 && q < 1.75;
  }
  return false;
}
function walkCol(t, fl) { const f = fogAt(t), m = (1 - 0.35 * NIGHTK) * (fl & 1 ? 0.8 : 1) * (1 - f); return pk(WALKC[0] * m + HZL[0] * f | 0, WALKC[1] * m + HZL[1] * f | 0, WALKC[2] * m + HZL[2] * f | 0); }
function walkHud(left) {         // the next turn, in the bar
  const s = hike.cum[hike.idx], st = hike.h.steps;
  let nx = null, cur = null;
  for (const q of st) { if (q.d0 <= s + 4) cur = q; else { nx = q; break; } }
  const on = cur && cur.name ? cur.name : 'the path';
  let txt;
  if (!nx || nx.turn === 'arrive') txt = 'On ' + on + ' · arrive in ' + fmtDist(left);
  else { const w = nx.turn === 'straight' ? 'Carry on' : nx.turn.charAt(0).toUpperCase() + nx.turn.slice(1); txt = w + (nx.name ? ' on ' + nx.name : '') + ' in ' + fmtDist(nx.d0 - s); }
  if ($('hkname').textContent !== txt) $('hkname').textContent = txt;
}

/* ---------- toasts, night, smog, quake, fly ---------- */
let toastT = 0;
function toast(t1, t2, ms, fx) {
  snd(fx || 'toast');
  $('toast1').textContent = t1; $('toast2').textContent = t2 || '';
  $('toast').classList.remove('off');
  clearTimeout(toastT);
  toastT = setTimeout(() => $('toast').classList.add('off'), ms || 4200);
}
const FX = {night: false, quake: 0, fly: false};
const CODES = {
  NIGHT: () => { setTime(FX.night ? 'noon' : 'night'); toast(FX.night ? 'NIGHT' : 'DAY', FX.night ? 'The city lights come on.' : 'Back to the sun.'); },
  DAWN: () => { setTime('morning'); toast('MORNING', 'Pink light on the San Gabriels.'); },
  NOON: () => { setTime('noon'); toast('NOON', 'Short shadows. Find a tree.'); },
  GOLDEN: () => { setTime('golden'); toast('GOLDEN HOUR', 'Every director of photography is outside right now.'); },
  SUNSET: () => { setTime('sunset'); toast('SUNSET', 'The smog does this. You are welcome.'); },
  CLOCK: () => { setTime('auto'); toast('THE CLOCK RUNS', 'A day takes about twenty minutes.'); },
  SMOG: () => { setSky('smog'); toast('SMOG', 'A classic 1970s afternoon.'); },
  CLEAR: () => { setSky('clear'); toast('CLEAR', 'The morning after the Santa Anas. You can see Catalina.'); },
  HAZE: () => { setSky('haze'); toast('HAZE', 'Normal LA.'); },
  GLOOM: () => { setSky('gloom'); toast('JUNE GLOOM', 'The marine layer is in. It burns off by noon. Usually.'); },
  QUAKE: () => { FX.quake = 6; snd('crash'); toast('QUAKE', 'Just a little one. Probably a 4.2.'); },
  FLY: () => { setSoar(!SOAR.on); },
  TACOS: () => {
    const tx = P.x + Math.cos(P.a) * 9 + Math.sin(P.a) * 4, ty = P.y + Math.sin(P.a) * 9 - Math.cos(P.a) * 4;
    const ag = {car: true, T: null, type: 'truck', ci: 0, v: 0, vmax: 0, z: groundZ(tx, ty), x: tx, y: ty, a: P.a + Math.PI / 2, parked: true, walk: 0};
    tacoTrucks.push(ag);
    toast('TACOS', 'A taco truck pulls up. Al pastor, obviously.');
  },
  GRIDLOCK: () => { gridlock = !gridlock; toast('GRIDLOCK', gridlock ? 'Welcome to the 405 at 5 pm.' : 'Traffic clears. Somehow.'); }
};
const tacoTrucks = [];
let codeBuf = '';
function tryCode(s) {
  const c = s.trim().toUpperCase().replace(/[^A-Z]/g, '');
  if (CODES[c]) { CODES[c](); return true; }
  return false;
}

/* ---------- secrets ---------- */
const SECRETS = [
  {id: 'dodger', lat: 34.07372, lon: -118.24021, r: 40, t: 'On the field at Dodger Stadium', d: 'Dodger Stadium opened in 1962.'},
  {id: 'vincent', lat: 33.74928, lon: -118.27161, r: 120, minUp: 30, t: 'High over the Main Channel', d: 'The Vincent Thomas Bridge opened in 1963.'},
  {id: 'pier', lat: 34.00745, lon: -118.50090, r: 45, t: 'The end of the pier', d: 'The Santa Monica Pier has been here since 1909.'},
  {id: 'baldy', lat: 34.28912, lon: -117.64640, r: 60, t: 'Mount San Antonio', d: '3,068 m: the highest point in LA County.'},
  {id: 'sign', lat: 34.13412, lon: -118.32165, r: 55, t: 'Right under the letters', d: 'The Hollywood Sign went up in 1923. It said HOLLYWOODLAND.'},
  {id: 'randys', lat: 33.96185, lon: -118.37038, r: 30, t: "Randy's Donuts", d: 'That donut has been on the roof since 1953.'},
  {id: 'griffith', lat: 34.11843, lon: -118.30040, r: 55, t: 'Griffith Observatory', d: 'It opened in 1935, and it is still free.'},
  {id: 'watts', lat: 33.93872, lon: -118.24105, r: 35, t: 'Watts Towers', d: 'Simon Rodia built them by hand from 1921 to 1954.'},
  {id: 'theme', lat: 33.94414, lon: -118.40248, r: 55, t: 'The Theme Building', d: 'The space-age heart of LAX opened in 1961.'},
  {id: 'stack', lat: 34.06290, lon: -118.24850, r: 70, t: 'The Four Level', d: 'Opened in 1953, the first stack interchange in the world.'},
  {id: 'queenmary', lat: 33.75286, lon: -118.18971, r: 170, t: 'The Queen Mary', d: 'Docked in Long Beach since 1967.'},
  {id: 'avalon', lat: 33.34280, lon: -118.32780, r: 300, t: 'Avalon, Catalina Island', d: 'You made it about 35 km across the water.'}
];
let found = new Set();
try { found = new Set(JSON.parse(localStorage.getItem('doomview-la-secrets') || '[]')); } catch (e) { /* storage blocked */ }
function checkSecrets() {
  if (!world.manifest) return;
  for (const s of SECRETS) {
    if (found.has(s.id)) continue;
    if (s.x === undefined) [s.x, s.y] = llToLocal(s.lat, s.lon);
    if (Math.hypot(P.x - s.x, P.y - s.y) > s.r) continue;
    if (s.minUp && eyeZ - groundZ(P.x, P.y) < s.minUp) continue;
    found.add(s.id);
    try { localStorage.setItem('doomview-la-secrets', JSON.stringify([...found])); } catch (e) { /* storage blocked */ }
    toast('SECRET FOUND  ' + found.size + ' / ' + SECRETS.length, s.t + '. ' + s.d, 6000, 'secret');
  }
}

/* ---------- hikes ---------- */
let hikes = null, hike = null;
async function loadHikes() {
  const m = world.manifest.hikes;
  if (!m) return [];
  if (hikes) return hikes;
  const r = await fresh(world.base + m.file);
  hikes = await r.json();
  return hikes;
}
let doneHikes = new Set();
try { doneHikes = new Set(JSON.parse(localStorage.getItem('doomview-la-hikes') || '[]')); } catch (e) { /* storage blocked */ }
function startHike(h) {
  const p = h.path, cum = [0];
  for (let k = 1; k < p.length; k++) cum.push(cum[k - 1] + Math.hypot(p[k][0] - p[k - 1][0], p[k][1] - p[k - 1][1]));
  const marks = [];
  for (let s = 20; s < cum[cum.length - 1]; s += 30) marks.push(routeAt(p, cum, s));
  meltStart();
  WALKSEG = null;
  hike = {h, cum, total: cum[cum.length - 1], idx: 0, auto: false, s: 0, marks, done: false};
  P.x = p[0][0]; P.y = p[0][1];
  const q = routeAt(p, cum, 12);
  P.a = Math.atan2(q[1] - P.y, q[0] - P.x); P.pitch = 0;
  jumpTarget = null; eyeReady = false;
  stream(true);
  $('hikebar').hidden = false; $('hkname').textContent = h.name; $('hkauto').textContent = 'Auto';
  toast('HIKE', h.name + ': ' + h.km + ' km, ' + h.gain + ' m up. Follow the orange flags.', 5000);
}
function routeAt(p, cum, s) {
  let k = 1;
  while (k < p.length - 1 && cum[k] < s) k++;
  const f = cl((s - cum[k - 1]) / Math.max(1e-6, cum[k] - cum[k - 1]), 0, 1);
  return [p[k - 1][0] + (p[k][0] - p[k - 1][0]) * f, p[k - 1][1] + (p[k][1] - p[k - 1][1]) * f, p[k - 1][2] + (p[k][2] - p[k - 1][2]) * f];
}
function endHike() { hike = null; WALKSEG = null; $('hikebar').hidden = true; }
function stepHike(dt) {
  if (!hike) return;
  const p = hike.h.path;
  if (hike.auto) {
    hike.s = Math.min(hike.total, hike.s + (hike.h.walk ? 14 : 6) * dt);
    const q = routeAt(p, hike.cum, hike.s), ahead = routeAt(p, hike.cum, Math.min(hike.total, hike.s + 10));
    P.x = q[0]; P.y = q[1];
    const want = Math.atan2(ahead[1] - P.y, ahead[0] - P.x);
    let d = want - P.a;
    d = Math.atan2(Math.sin(d), Math.cos(d));
    P.a += d * Math.min(1, dt * 3);
  }
  // progress: nearest route vertex near the last one
  let best = hike.idx, bd = 1e18;
  for (let k = Math.max(0, hike.idx - 30); k < Math.min(p.length, hike.idx + 60); k++) {
    const d = (p[k][0] - P.x) ** 2 + (p[k][1] - P.y) ** 2;
    if (d < bd) { bd = d; best = k; }
  }
  hike.idx = best;
  if (!hike.auto) hike.s = hike.cum[best];
  const left = hike.total - hike.cum[best];
  $('hkprog').textContent = (hike.cum[best] / 1000).toFixed(1) + ' / ' + (hike.total / 1000).toFixed(1) + ' km';
  if (hike.h.walk) {
    walkHud(left);
    if (funTick % 10 === 0) walkSegs();
    // well off the route: find a new way from here (not more than every five seconds)
    if (!hike.auto && bd > 8100 && performance.now() - hike.t0 > 5000) { const d = hike.h.dest; hike.t0 = performance.now(); walkTo(d, {auto: false}); return; }
  }
  const nx = routeAt(p, hike.cum, Math.min(hike.total, hike.cum[best] + 25));
  const rel = Math.atan2(nx[1] - P.y, nx[0] - P.x) - P.a;
  $('arrow').firstChild.style.transform = 'rotate(' + (-rel * 180 / Math.PI).toFixed(0) + 'deg)';
  const end = p[p.length - 1];
  if (!hike.done && (Math.hypot(end[0] - P.x, end[1] - P.y) < 22 || left < 15)) {
    hike.done = true; hike.auto = false; $('hkauto').textContent = 'Auto';
    if (hike.h.walk) { const h = hike.h; endHike(); toast('YOU HAVE ARRIVED', h.dest.name + '. ' + h.km + ' km on foot.', 6000, 'done'); return; }
    doneHikes.add(hike.h.id);
    try { localStorage.setItem('doomview-la-hikes', JSON.stringify([...doneHikes])); } catch (e) { /* storage blocked */ }
    toast('YOU MADE IT', hike.h.name + ' · ' + hike.h.km + ' km · ' + hike.h.gain + ' m up · ' + hike.h.top + ' m high. Take a photo!', 7000, 'done');
  }
}
$('hkauto').onclick = () => { if (!hike) return; hike.auto = !hike.auto; if (hike.auto) hike.s = hike.cum[hike.idx]; $('hkauto').textContent = hike.auto ? 'Stop' : 'Auto'; };
$('hkend').onclick = endHike;
function renderHikes() {
  const ul = $('hikes');
  ul.textContent = '';
  if (!hikes) return;
  for (const h of hikes) {
    const li = document.createElement('li'), b = document.createElement('button');
    b.type = 'button';
    if (doneHikes.has(h.id)) b.className = 'done';
    const n = document.createElement('span'), s = document.createElement('span'), d = document.createElement('span');
    n.className = 'hn'; s.className = 'hs'; d.className = 'hb';
    n.textContent = h.name; s.textContent = h.km + ' km · ' + h.gain + ' m up'; d.textContent = h.area + '. ' + h.blurb;
    b.append(n, s, d);
    b.onclick = () => { $('sheet-go').hidden = true; startHike(h); };
    li.appendChild(b); ul.appendChild(li);
  }
}

/* ---------- extra sprites: agents, trail flags, the selfie avatar ---------- */
function extraSprites(dx, dy, rx, ry) {
  drawnPeds.length = 0;
  markSprites(dx, dy, rx, ry);
  for (const ag of agents.concat(tacoTrucks)) {
    const ox = ag.x - PX, oy = ag.y - PY, dep = ox * dx + oy * dy;
    if (dep < 0.8 || dep > 260) continue;
    const phi = Math.atan2(PY - ag.y, PX - ag.x) - ag.a;
    if (ag.car) {
      const S = carSprites(ag.type, ag.ci)[((Math.round(phi / (Math.PI / 4)) % 8) + 8) % 8];
      vis.push([dep, ox * rx + oy * ry, S, ag.z, S.wh, null]);
    } else {
      // eight rotations; four walking frames, about two strides a second, or the standing frame
      const S = PEOPLE[ag.pv][((Math.round(phi / (Math.PI / 4)) % 8) + 8) % 8][ag.v > 0.05 ? ((ag.walk * 1.8) | 0) & 3 : 4];
      vis.push([dep, ox * rx + oy * ry, S, ag.z, PEOPLE_H[ag.pv], ag]);
    }
  }
  if (GAME) {
    for (const a of GAME.ag) {
      const ox = a.x - PX, oy = a.y - PY, dep = ox * dx + oy * dy;
      if (dep < 0.8 || dep > 320) continue;
      const phi = Math.atan2(PY - a.y, PX - a.x) - a.a;
      vis.push([dep, ox * rx + oy * ry, a.spr[((Math.round(phi / (Math.PI / 4)) % 8) + 8) % 8][a.v > 0.05 ? ((a.walk * 1.8) | 0) & 3 : 4], a.z + (a.zo || 0), a.h || 1.86, null]);
    }
    const b = GAME.ball;
    if (b) { const ox = b.x - PX, oy = b.y - PY, dep = ox * dx + oy * dy; if (dep > 0.8 && dep < 260) vis.push([dep, ox * rx + oy * ry, b.img, b.z, 0.34, null]); }
  }
  if (hike) for (const m of hike.marks) {
    const ox = m[0] - PX, oy = m[1] - PY, dep = ox * dx + oy * dy;
    if (dep > 1 && dep < 260) vis.push([dep, ox * rx + oy * ry, FLAG, groundZ(m[0], m[1]), 1.6, null]);
  }
  if (selfie) {
    const ox = P.x - PX, oy = P.y - PY, dep = ox * dx + oy * dy;
    if (dep > 0.3) vis.push([dep, ox * rx + oy * ry, AVATAR, eyeZ - EYE, 1.82, null]);
  }
}

/* ---------- photos and selfies ---------- */
let photoMode = false, selfie = false, shotBlob = null, shotURL = null, downloads = null;
function openPhoto() {
  photoMode = true; selfie = false;
  view.classList.add('photo'); $('shoot').hidden = false; $('frame').hidden = false; $('bselfie').textContent = 'Selfie';
  if (mapOn) toggleMap();
  hint(false);
}
function closePhoto() { photoMode = false; selfie = false; view.classList.remove('photo'); $('shoot').hidden = true; $('frame').hidden = true; }
function photoCaption() {
  const c = W >> 1, T = hitTile[c];
  let title = '';
  if (!selfie && T && hitSeg[c] >= 0 && hitT[c] < 600) {
    const b = T.sb[hitSeg[c]], sg = T.bstyle_[b] >= 200 ? signAt(T, hitSeg[c], hitU[c]) : '';
    if (sg) title = sg; else if (T.bname[b] >= 0) title = T.names[T.bname[b]];
  }
  if (!title) title = $('st').textContent && $('st').textContent !== 'Off street' ? $('st').textContent : place(P.x, P.y);
  return [title, place(P.x, P.y, true) + ' · ' + new Date().toLocaleDateString(undefined, {year: 'numeric', month: 'short', day: 'numeric'})];
}
async function takePhoto() {
  snd('shutter');
  render();
  const sc = 4, cw = W * sc, chh = H * sc, band = Math.round(cw * 0.16), c = document.createElement('canvas');
  c.width = cw; c.height = chh + band;
  const g = c.getContext('2d');
  g.imageSmoothingEnabled = false;
  g.drawImage(cv, 0, 0, cw, chh);
  g.fillStyle = '#585653'; g.fillRect(0, chh, cw, band);
  g.fillStyle = '#85827d'; g.fillRect(0, chh, cw, Math.round(sc * 1.5));
  const [t1, t2] = photoCaption(), pad = Math.round(band * 0.16);
  g.fillStyle = '#e3261b'; g.font = Math.round(band * 0.27) + 'px Silkscreen, monospace';
  g.fillText(t1.length > 26 ? t1.slice(0, 25) + '…' : t1, pad, chh + band * 0.44, cw - pad * 2);
  g.fillStyle = '#f1eee8'; g.font = Math.round(band * 0.25) + 'px VT323, monospace';
  g.fillText(t2, pad, chh + band * 0.74, cw - pad * 2);
  g.fillStyle = '#c4c0b8'; g.font = Math.round(band * 0.13) + 'px Silkscreen, monospace';
  g.fillText('LA TWOPOINTFIVE · © OPENSTREETMAP', pad, chh + band * 0.93, cw - pad * 2);
  shotBlob = await new Promise((res) => c.toBlob(res, 'image/png'));
  if (shotURL) URL.revokeObjectURL(shotURL);
  shotURL = URL.createObjectURL(shotBlob);
  shotBlob.caption = t1;
  $('shot').src = shotURL;
  $('photomsg').textContent = downloads ? '' : 'Press and hold the photo to save it, or use the button.';
  $('sheet-photo').hidden = false;
}
function savePhoto() {
  if (!shotBlob) return;
  const name = 'la-' + slug(shotBlob.caption || 'photo').slice(0, 40) + '-' + new Date().toISOString().slice(0, 10) + '.png';
  if (downloads) {
    downloads.save({filename: name, data: shotBlob}).then(() => { $('photomsg').textContent = 'Saved.'; }, (e) => {
      const code = e && e.code;
      $('photomsg').textContent = code === 'declined' ? 'Not saved.' : code === 'rate_limited' ? 'Another save is still open. Try again in a moment.'
        : code === 'host_unavailable' ? 'This app cannot save files. Open the page in a browser to save the photo.' : 'Press and hold the photo to save it.';
    });
    return;
  }
  const a = document.createElement('a');
  a.href = shotURL; a.download = name;
  document.body.appendChild(a); a.click(); a.remove();
}
$('bphoto').onclick = openPhoto;
$('bshootx').onclick = closePhoto;
$('bselfie').onclick = () => { selfie = !selfie; $('bselfie').textContent = selfie ? 'Back' : 'Selfie'; };
$('shutter').onclick = () => { takePhoto().catch((e) => console.error(e)); };
$('psave').onclick = savePhoto;
$('pretake').onclick = () => { $('sheet-photo').hidden = true; };
$('pclose').onclick = () => { $('sheet-photo').hidden = true; closePhoto(); };
$('sheet-photo').addEventListener('click', (e) => { if (e.target.id === 'sheet-photo') $('sheet-photo').hidden = true; });

/* ================================================================== venues: sights to find, and what happens at them
   pipeline/venues.py lists the places (the 'venue' props). Walking up to one finds it. Some do something: a game
   plays out on the field, a band plays on a stage, and behind some doors there is a comedy set, a band, a film,
   a game of hoops, a telescope or an arcade cabinet. */
const ACT = {surf: 'Paddle out', heli: 'Board the helicopter', metro: 'Ride the Metro', comedy: 'See a show', rock: 'Hear the band', jazz: 'Hear the band', lounge: 'Hear the band', orch: 'Hear the orchestra', cinema: 'Watch a film',
  arcade: 'Play the cabinet', hoops: 'Watch the game', food: 'Order', telescope: 'Look through the telescope', wheel: 'Ride the wheel'};
const KINDLAB = {surf: 'Surf break', heli: 'Helicopter tour', metro: 'Metro station', football: 'Stadium', soccer: 'Stadium', baseball: 'Ballpark', stage: 'Amphitheatre', hoops: 'Arena', comedy: 'Comedy', rock: 'Music', jazz: 'Jazz', lounge: 'Lounge',
  orch: 'Concert hall', cinema: 'Cinema', arcade: 'Arcade', food: 'Eat', telescope: 'Observatory', wheel: 'Ride', sight: 'Sight'};
const KINDORD = ['football', 'soccer', 'baseball', 'hoops', 'stage', 'orch', 'rock', 'jazz', 'lounge', 'comedy', 'cinema', 'arcade', 'surf', 'heli', 'telescope', 'wheel', 'food', 'sight', 'metro'];
let seen = new Set(), eaten = new Set(), nearV = null, GAME = null, SHOW = null, RIDE = null;
try { seen = new Set(JSON.parse(localStorage.getItem('doomview-la-sights') || '[]')); eaten = new Set(JSON.parse(localStorage.getItem('doomview-la-eats') || '[]')); } catch (e) { /* storage blocked */ }
const keep = (k, set) => { try { localStorage.setItem(k, JSON.stringify([...set])); } catch (e) { /* storage blocked */ } };
const HOME = {crypto: [['LAKERS', 'CELTICS'], [[85, 37, 130], [0, 122, 51]]], pauley: [['UCLA', 'ARIZONA'], [[39, 116, 174], [171, 5, 32]]], galen: [['USC', 'STANFORD'], [[152, 30, 40], [90, 20, 20]]]};
function venuesReady() {
  for (const v of VENUES) if (!v.teams) { const h = HOME[v.id] || [['HOME', 'AWAY'], [[40, 80, 160], [200, 60, 50]]]; v.teams = h[0]; v.cols = h[1]; }
  VENUES.sort((a, b) => KINDORD.indexOf(a.kind) - KINDORD.indexOf(b.kind) || (a.name < b.name ? -1 : 1));
  renderSights();
}
function venueStand(v) {         // where Go puts you for a sight: its own standpoint, or outside its door, facing it
  if (v.stand) return v.stand;
  if (v.face) return [v.x - v.face[0] * 9, v.y - v.face[1] * 9, 90 - Math.atan2(v.face[1], v.face[0]) * 180 / Math.PI, 8];
  return null;
}
function renderSights() { renderCats(); if (GO.cat && GO.cat !== 'ride' && !$('sheet-go').hidden) showCat(GO.cat); }
/* ---------- Go: categories, then a list, then how to get there ---------- */
const GO = {cat: null, dest: null};
const GOCATS = [['hikes', 'Hikes'], ['landmarks', 'Landmarks'], ['attractions', 'Attractions'], ['eat', 'Food'], ['beaches', 'Beaches'], ['parks', 'Parks and peaks'],
  ['metro', 'Metro and stations'], ['museums', 'Museums and campuses'], ['hoods', 'Cities and neighborhoods'], ['secrets', 'Secrets']];
const PLACECATS = {landmarks: [4, 13, 15], beaches: [10, 2], parks: [8, 9], metro: [6, 7], museums: [12, 11, 17], hoods: [0, 1, 3]};
const ATTR = [['Sports', ['football', 'soccer', 'baseball', 'hoops']], ['Shows', ['stage', 'orch', 'rock', 'jazz', 'lounge', 'comedy', 'cinema']], ['Surfing', ['surf']],
  ['Helicopter tours', ['heli']], ['Rides and views', ['wheel', 'telescope']], ['Arcades', ['arcade']]];
const ATTRK = new Set(ATTR.flatMap((g) => g[1]));
function catPlaces(id) { const ks = PLACECATS[id]; return ks && placesIdx ? placesIdx.filter((p) => ks.includes(p[3])) : []; }
function catNote(id) {
  if (id === 'hikes') return hikes ? hikes.length + ' trails' : '';
  if (id === 'attractions') { const l = ATTR.filter((g) => VENUES.some((v) => g[1].includes(v.kind))).map((g) => g[0].toLowerCase()); return l.length ? l.join(', ') : ''; }
  if (id === 'eat') { const n = VENUES.filter((v) => v.kind === 'food').length; return n ? eaten.size + ' of ' + n + ' tried' : ''; }
  if (id === 'secrets') return found.size + ' of ' + SECRETS.length + ' found';
  if (id === 'landmarks') { const n = VENUES.filter((v) => v.kind === 'sight').length; return (n + catPlaces(id).length).toLocaleString() + ' places'; }
  const n = catPlaces(id).length;
  return n ? n.toLocaleString() + (id === 'metro' ? ' stops' : ' places') : '';
}
function renderCats() {
  const box = $('gocats');
  box.textContent = '';
  for (const [id, label] of GOCATS) {
    const b = document.createElement('button'), n = document.createElement('span'), s = document.createElement('span');
    b.type = 'button'; n.className = 'cn'; s.className = 'cs'; n.textContent = label; s.textContent = catNote(id);
    b.append(n, s); b.onclick = () => showCat(id); box.appendChild(b);
  }
}
function goBrowse(on) {                       // the categories show while the search box is empty
  $('gocats').hidden = !on || !!GO.cat || !!GO.dest;
  $('gocat').hidden = !on || !GO.cat || !!GO.dest;
  $('gohow').hidden = !GO.dest;
  $('results').hidden = on || !!GO.dest;
}
function goHome() { GO.cat = null; GO.dest = null; goBrowse(!$('q').value.trim()); }
function goItem(ul, name, sub, done, fn) {
  const li = document.createElement('li'), b = document.createElement('button'), n = document.createElement('span'), k = document.createElement('span');
  b.type = 'button'; n.className = 'pn'; k.className = 'pk'; if (done) b.className = 'done';
  n.textContent = name; k.textContent = sub; b.append(n, k); b.onclick = fn; li.appendChild(b); ul.appendChild(li);
}
function goHead(ul, text) { const li = document.createElement('li'); li.className = 'gh'; li.textContent = text; ul.appendChild(li); }
// a surf spot is reached from the land side, looking out to sea
function venueDest(v, sub) { return {name: v.name, sub, x: v.x, y: v.y, go: () => (v.sea !== undefined ? jumpTo([v.name, v.x, v.y], v.sea) : jumpTo([v.name, v.x, v.y, 4, '', 0, venueStand(v)]))}; }
function showCat(id) {
  GO.cat = id; GO.dest = null;
  const ul = $('gol'), note = $('gocatp'), label = GOCATS.find((c) => c[0] === id)[1];
  $('gocath').textContent = label;
  ul.textContent = ''; ul.hidden = id === 'hikes' || id === 'secrets'; $('hikes').hidden = id !== 'hikes'; note.hidden = true;
  const count = {};
  for (const v of VENUES) count[v.name] = (count[v.name] || 0) + 1;
  // several places share a name (fourteen Chuck E. Cheeses): those say where they are instead of what they are
  const vsub = (v) => count[v.name] > 1 ? place(v.x, v.y).split(' · ')[0] : KINDLAB[v.kind] || 'Sight';
  const venues = (list) => { for (const v of list) { const s = vsub(v); goItem(ul, v.name, s, seen.has(v.id), () => goChoice(venueDest(v, s))); } };
  if (id === 'hikes') renderHikes();
  else if (id === 'secrets') { note.hidden = false; note.textContent = (found.size ? 'Found ' + found.size + ' of ' + SECRETS.length + ' secret spots.' : SECRETS.length + ' secret spots are hidden around the county.') + ' They are not on any list. Walk, look around, and listen for the chime.'; }
  else if (id === 'attractions') {
    for (const [head, kinds] of ATTR) { const l = VENUES.filter((v) => kinds.includes(v.kind)); if (l.length) { goHead(ul, head); venues(l); } }
    const rest = VENUES.filter((v) => !ATTRK.has(v.kind) && v.kind !== 'food' && v.kind !== 'sight' && v.kind !== 'metro');
    if (rest.length) { goHead(ul, 'More'); venues(rest); }
  } else if (id === 'eat') venues(VENUES.filter((v) => v.kind === 'food'));
  else {
    if (id === 'landmarks') { const l = VENUES.filter((v) => v.kind === 'sight'); if (l.length) { goHead(ul, 'Sights to find'); venues(l); goHead(ul, 'On the map'); } }
    if (id === 'metro' && METRO) {
      for (const L of METRO.lines) {
        goHead(ul, L.name + ' · ' + L.ends[0] + ' to ' + L.ends[1]);
        for (const s of L.stations) { const sub = s.v.stops.map((q) => q.L.id).join(' ') + (s.v.stops.length > 1 ? ' Lines' : ' Line'); goItem(ul, s.name, sub, seen.has(s.v.id), () => goChoice(venueDest(s.v, 'Metro ' + sub))); }
      }
      goHead(ul, 'Other stations and airports');
    }
    const all = catPlaces(id).slice().sort((a, b) => (b[5] || 0) - (a[5] || 0)), top = all.slice(0, 150);
    if (id === 'hoods' || id === 'metro') top.sort((a, b) => (a[0] < b[0] ? -1 : 1));
    for (const p of top) { const s = KINDS[p[3]] + (p[4] ? ' · ' + p[4] : ''); goItem(ul, p[0], s, false, () => goChoice({name: p[0], sub: s, x: p[1], y: p[2], go: () => jumpTo(p)})); }
    if (all.length > top.length) { note.hidden = false; note.textContent = 'The ' + top.length + ' biggest of ' + all.length.toLocaleString() + '. Search by name for the rest.'; }
  }
  goBrowse(true);
  $('sheet-go').querySelector('.panel').scrollTop = 0;
}
// a place is picked: teleport, or walk there with arrows on the ground
function goChoice(d) {
  GO.dest = d;
  const m = Math.hypot(d.x - P.x, d.y - P.y);
  $('gohown').textContent = d.name;
  $('gohowp').textContent = (d.sub ? d.sub + '. ' : '') + (m < 950 ? Math.round(m / 10) * 10 + ' m' : (m / 1000).toFixed(m < 9950 ? 1 : 0) + ' km') + ' from here as the crow flies.';
  $('gowalk').hidden = typeof walkTo !== 'function';
  goBrowse(!$('q').value.trim());
  $('sheet-go').querySelector('.panel').scrollTop = 0;
}
$('goback').onclick = goHome;
$('gohowx').onclick = () => { GO.dest = null; goBrowse(!$('q').value.trim()); };
$('gotele').onclick = () => { const d = GO.dest; $('sheet-go').hidden = true; GO.dest = null; if (d) d.go(); };
$('gowalk').onclick = () => { const d = GO.dest; $('sheet-go').hidden = true; GO.dest = null; if (d && typeof walkTo === 'function') walkTo(d); };
function venueTick(dt) {
  if (!VENUES.length || SHOW || RIDE) return;
  let best = null, bd = 1e9;
  for (const v of VENUES) {
    let d = Math.hypot(P.x - v.x, P.y - v.y);
    if (v.kind === 'metro') {            // a station with a hall can be boarded from the hall too
      if (v.hall === undefined && props && props.length) v.hall = portalOf(v.name);
      if (v.hall) d = Math.min(d, Math.hypot(P.x - v.hall.x, P.y - v.hall.y));
    }
    if (d < v.r && d / v.r < bd) { bd = d / v.r; best = v; }
  }
  if (best !== nearV) {
    nearV = best;
    if (best && !seen.has(best.id) && !FX.fly) {
      seen.add(best.id); keep('doomview-la-sights', seen); renderSights();
      // a Metro station is ticked off in Go's list, but it is not one of the sights to collect
      if (best.kind === 'metro') toast(best.name.toUpperCase(), best.blurb, 5000);
      else toast('SIGHT ' + [...seen].filter((id) => id.slice(0, 6) !== 'metro-').length + ' / ' + VENUES.filter((v) => v.kind !== 'metro').length, best.name + '. ' + best.blurb, 6500, 'sight');
    }
    const a = best && ACT[best.kind];
    $('act').hidden = !a;
    if (a) $('act').textContent = a;
  }
  // a game on a field or a band on a stage starts when you come near, and stops once you are well away
  const gv = nearV && (nearV.kind === 'football' || nearV.kind === 'soccer' || nearV.kind === 'baseball' || nearV.kind === 'stage') ? nearV : null;
  if (GAME && GAME.v !== gv && (gv || Math.hypot(P.x - GAME.v.x, P.y - GAME.v.y) > GAME.v.r + 70)) gameEnd();
  if (!GAME && gv && (gv.field || gv.home || gv.stage) && !missingWithin(80)) gameStart(gv);
  if (GAME) gameStep(dt);
}
$('act').onclick = () => {
  if (SHOW) { showEnd(); return; }
  if (RIDE) { rideEnd(); return; }
  const v = nearV;
  if (!v) return;
  if (v.kind === 'food') { eat(v); return; }
  if (v.kind === 'wheel') { rideStart(v); return; }
  if (v.kind === 'heli') { heliStart(v); return; }
  if (v.kind === 'metro') { metroPick(v); return; }
  showStart(v);
};
const MENU = {canters: 'Pastrami on rye, a pickle, a black and white cookie.', langers: 'The number 19. Nobody orders anything else.', philippes: 'A French dip, double dipped. Hot mustard at your own risk.',
  tommys: 'A chili burger, standing up, at midnight.', roscoes: 'A Scoe\'s: a quarter chicken and two waffles.', innout: 'A Double-Double, animal style. A plane goes over at 150 feet.',
  titos: 'Two hard-shell tacos. Cash.', applepan: 'A hickory burger and a slice of banana cream pie.', musso: 'A martini, stirred, with the sidecar. Then flannel cakes.',
  formosa: 'Dumplings in a booth in a trolley car.', bigboy: 'A Big Boy combo, at the Beatles\' booth.', norms: 'The Bigger Better Breakfast. It is 3 am.', panns: 'Fried chicken wings and a waffle under the tilted roof.',
  johnies: 'Nothing. It has been closed since 2000. They only film here.', barneys: 'A bowl of chili at the bar.', thehat: 'A pastrami dip. It weighs about a pound.', randys: 'A glazed donut under the big one.',
  cliftons: 'A tray of jello in a redwood forest.'};
function eat(v) {
  const first = !eaten.has(v.id);
  eaten.add(v.id); keep('doomview-la-eats', eaten);
  const total = VENUES.filter((q) => q.kind === 'food').length;
  toast(first ? 'ORDER UP  ' + eaten.size + ' / ' + total : 'ORDER UP', MENU[v.id] || 'The usual.', 5500, 'coin');
}

/* ---------- drawing straight into the frame: sprites at any size, boxes, text in the sign font ---------- */
function blitS(S, cx, by, sc, flip, tint) {
  const w = Math.round(S.w * sc), h = Math.round(S.h * sc), x0 = Math.round(cx - w / 2), y0 = Math.round(by - h);
  for (let y = Math.max(0, y0); y < Math.min(H, y0 + h); y++) {
    const row = Math.min(S.h - 1, ((y - y0) / sc) | 0) * S.w;
    for (let x = Math.max(0, x0); x < Math.min(W, x0 + w); x++) {
      let sx = Math.min(S.w - 1, ((x - x0) / sc) | 0);
      if (flip) sx = S.w - 1 - sx;
      const c = S.d[row + sx];
      if (c) px[y * W + x] = tint !== undefined ? tint : c | 0xff000000;
    }
  }
}
function fillR(x0, y0, x1, y1, c) {
  x0 = Math.max(0, Math.round(x0)); y0 = Math.max(0, Math.round(y0)); x1 = Math.min(W, Math.round(x1)); y1 = Math.min(H, Math.round(y1));
  for (let y = y0; y < y1; y++) px.fill(c, y * W + x0, y * W + x1);
}
function drawTxt(x, y, str, c, sc) {
  sc = sc || 1;
  for (let i = 0; i < str.length; i++) {
    const m = FCOL[str[i]];
    if (!m) continue;
    for (let gx = 0; gx < 5; gx++) for (let gy = 0; gy < 7; gy++) if (m[gx] >> gy & 1) fillR(x + (i * 6 + gx) * sc, y + gy * sc, x + (i * 6 + gx + 1) * sc, y + (gy + 1) * sc, c);
  }
}
const txtW = (str, sc) => (str.length * 6 - 1) * (sc || 1);
const txtK = () => Math.max(1, Math.round(W / 300));      // lettering drawn on the picture keeps its size as the picture gets sharper
function disc(cx, cy, r, c) { for (let y = Math.max(0, Math.ceil(cy - r)); y <= Math.min(H - 1, cy + r); y++) { const dx = Math.sqrt(r * r - (y - cy) * (y - cy)); fillR(cx - dx, y, cx + dx + 1, y + 1, c); } }

/* ---------- teams ---------- */
const teamCache = new Map();
function teamCast(col, kind, k) {
  const key = col.join() + kind + k;
  if (!teamCache.has(key)) {
    const dark = col[0] + col[1] + col[2] < 200, alt = kind === 'soccer' ? (dark ? [236, 236, 230] : [30, 30, 34]) : kind === 'baseball' ? (k ? [150, 150, 154] : [240, 240, 236]) : [236, 232, 220];
    const c = kind === 'soccer' ? {top: col, sleeve: col, bot: alt, legs: 'shorts', shoe: [30, 30, 32], hair: 'short'}
      : kind === 'baseball' ? {top: alt, sleeve: col, bot: alt, shoe: [30, 30, 32], hat: 'cap', hatC: col.map((v) => v > 200 ? 40 : v), jersey: true}
        : kind === 'hoops' ? {top: col, arms: 'bare', bot: col, legs: 'shorts', shoe: [240, 240, 236], hair: 'short'}
          : {top: col, sleeve: col, arms: 'long', bot: alt, shoe: [30, 30, 32], hat: 'beanie', hatC: k ? [236, 232, 220] : [220, 180, 60], jersey: true};
    teamCache.set(key, mkCast(Object.assign(c, {skinC: SKINS[(k * 2 + 1) % SKINS.length], hairC: HAIRS[k]})));
  }
  return teamCache.get(key);
}
const BALL = (() => { const S = spr(4, 3); sRect(S, 0, 0, 3, 2, pk(124, 76, 44)); sSet(S, 0, 0, 0); sSet(S, 3, 0, 0); sSet(S, 0, 2, 0); sSet(S, 3, 2, 0); sSet(S, 1, 1, pk(236, 232, 220)); sSet(S, 2, 1, pk(236, 232, 220)); return S; })();
const BALLW = (() => { const S = spr(3, 3); sRect(S, 0, 0, 2, 2, pk(244, 244, 240)); sSet(S, 1, 1, pk(40, 40, 44)); return S; })();

/* ---------- games on the field ---------- */
function gameStart(v) {
  const G = GAME = {v, kind: v.kind, t: 0, ag: [], ball: null, score: [0, 0], msg: '', z: v.z, pt: 0};
  CROWD = 0.6; ENV.crowd = 0.7;
  if (v.kind === 'stage') { stageSetup(G); if (SND) SND.live(v.band || 'orch'); toast('ON STAGE', 'The orchestra is playing at the ' + v.name + '. Find a bench.', 5000); return; }
  if (v.kind === 'baseball') {
    const c = [Math.sin(v.cf * Math.PI / 180), Math.cos(v.cf * Math.PI / 180)];
    G.fx = v.home[0]; G.fy = v.home[1]; G.ux = c[0]; G.uy = c[1]; G.L = 240; G.W = 240;
  } else { const F = v.field; G.fx = F[0]; G.fy = F[1]; G.ux = Math.cos(F[2]); G.uy = Math.sin(F[2]); G.L = Math.min(F[3], v.kind === 'soccer' ? 105 : 109.7); G.W = Math.min(F[4], v.kind === 'soccer' ? 68 : 48.8); }
  G.z = groundZ(G.fx, G.fy);
  G.spr = [teamCast(v.cols[0], v.kind, 0), teamCast(v.cols[1], v.kind, 1)];
  const n = v.kind === 'baseball' ? 0 : 11;
  for (let team = 0; team < 2; team++) for (let k = 0; k < n; k++) {
    const p = fpt(G, (Math.random() - 0.5) * 30, (Math.random() - 0.5) * 20);
    G.ag.push({x: p[0], y: p[1], tx: p[0], ty: p[1], a: 0, v: 0, sp: 6, walk: Math.random(), team, k, spr: G.spr[team], z: G.z});
  }
  G.ball = {x: G.fx, y: G.fy, z: G.z + 0.3, img: v.kind === 'football' ? BALL : BALLW};
  if (v.kind === 'football') fbNew(G, 0, 1);
  else if (v.kind === 'soccer') scKick(G, 0);
  else bbSetup(G);
  toast(v.kind === 'baseball' ? 'PLAY BALL' : 'KICKOFF', v.teams[0] + ' against ' + v.teams[1] + ' at ' + v.name + '.', 5000);
  snd('whistle'); snd('cheer', 0.7);
}
function gameEnd() { GAME = null; CROWD = 0; ENV.crowd = 0; if (SND) SND.live(null); }
const fpt = (G, u, w) => [G.fx + u * G.ux - w * G.uy, G.fy + u * G.uy + w * G.ux];       // along and across the field -> the world
const fuv = (G, x, y) => [(x - G.fx) * G.ux + (y - G.fy) * G.uy, -(x - G.fx) * G.uy + (y - G.fy) * G.ux];
function gameMove(G, dt) {
  for (const a of G.ag) {
    const dx = a.tx - a.x, dy = a.ty - a.y, d = Math.hypot(dx, dy), st = a.sp * dt;
    if (d > 0.15) { const k = Math.min(1, st / d); a.x += dx * k; a.y += dy * k; a.a = Math.atan2(dy, dx); a.v = a.sp; a.walk += st * 1.4; }
    else { a.v = 0; if (G.ball && a.face !== false) a.a = Math.atan2(G.ball.y - a.y, G.ball.x - a.x); }
  }
}
function score(G, team, pts, word) {
  G.score[team] += pts;
  toast(word, G.v.teams[team] + ' ' + G.score[team] + ', ' + G.v.teams[1 - team] + ' ' + G.score[1 - team] + '.', 4200, 'toast');
  snd('cheer', team === 0 ? 1 : 0.6);
}
function gameStep(dt) {
  const G = GAME;
  G.t += dt; G.pt += dt;
  if (G.kind === 'football') fbStep(G, dt);
  else if (G.kind === 'soccer') scStep(G, dt);
  else if (G.kind === 'baseball') bbStep(G, dt);
  else stageStep(G, dt);
  gameMove(G, dt);
  if (G.kind !== 'stage') G.msg = G.v.teams[0] + ' ' + G.score[0] + ' · ' + G.v.teams[1] + ' ' + G.score[1] + (G.note ? ' · ' + G.note : '');
}

/* football: huddle, set, snap; a run or a pass; four downs for ten yards */
const FB_OFF = [[-0.7, -3.2], [-0.7, -1.6], [-0.7, 0], [-0.7, 1.6], [-0.7, 3.2], [-4.6, 0], [-7, 1.2], [-0.7, 5], [-0.9, -17], [-0.9, 17], [-1.6, 11]];
const FB_DEF = [[0.9, -2.4], [0.9, -0.8], [0.9, 0.8], [0.9, 2.4], [4, -5], [4.6, 0], [4, 5], [5.6, -17], [5.6, 17], [13, -7], [13, 7]];
function fbNew(G, off, dir) {       // a new possession from the team's own 25
  G.off = off; G.dir = dir; G.los = -dir * (G.L / 2 - 9.14 - 22.9); G.down = 1; G.togo = 9.14; G.phase = 'huddle'; G.pt = 0; G.car = null;
}
function fbStep(G, dt) {
  const d = G.dir, O = G.ag.filter((a) => a.team === G.off), D = G.ag.filter((a) => a.team !== G.off);
  const ORD = ['1st', '2nd', '3rd', '4th'];
  G.note = ORD[G.down - 1] + ' and ' + Math.max(1, Math.round(G.togo / 0.9144));
  if (G.phase === 'huddle') {
    O.forEach((a, k) => { const p = fpt(G, G.los - d * (7 + (k % 3)), ((k % 4) - 1.5) * 1.3); a.tx = p[0]; a.ty = p[1]; a.sp = 3; });
    D.forEach((a, k) => { const p = fpt(G, G.los + d * FB_DEF[k][0] * 1.4, FB_DEF[k][1]); a.tx = p[0]; a.ty = p[1]; a.sp = 3; });
    const bp = fpt(G, G.los, 0); G.ball.x = bp[0]; G.ball.y = bp[1]; G.ball.z = G.z + 0.15;
    if (G.pt > 2.4) { G.phase = 'set'; G.pt = 0; }
  } else if (G.phase === 'set') {
    O.forEach((a, k) => { const p = fpt(G, G.los + d * FB_OFF[k][0], FB_OFF[k][1]); a.tx = p[0]; a.ty = p[1]; a.sp = 4.5; });
    D.forEach((a, k) => { const p = fpt(G, G.los + d * FB_DEF[k][0], FB_DEF[k][1]); a.tx = p[0]; a.ty = p[1]; a.sp = 4.5; });
    if (G.pt > 1.9) {
      G.phase = 'play'; G.pt = 0; G.pass = Math.random() < 0.58; G.thrown = false; G.fly = null;
      G.car = G.pass ? O[5] : O[6]; G.throwT = 1.3 + Math.random() * 1.1; G.rcv = O[[7, 8, 9, 10][(Math.random() * 4) | 0]];
      O.forEach((a, k) => { a.route = [G.los + d * (k >= 7 ? 9 + Math.random() * 24 : 2.5), FB_OFF[k][1] + (k >= 7 ? (Math.random() - 0.5) * 12 : 0)]; });
      G.drift = (Math.random() - 0.5) * 16;
    }
  } else if (G.phase === 'play') {
    const car = G.car, cu = fuv(G, car.x, car.y);
    O.forEach((a, k) => {
      let u = a.route[0], w = a.route[1];
      if (a === car && (!G.pass || G.thrown)) { u = d * G.L; w = cu[1] * 0.7 + G.drift; a.sp = 7.4; }
      else if (k === 5 && G.pass) { u = G.los - d * 7.5; w = 0; a.sp = 4.5; }
      else a.sp = k >= 7 ? 7 : 3;
      const p = fpt(G, u, w); a.tx = p[0]; a.ty = p[1];
    });
    D.forEach((a, k) => {
      const tgt = G.fly ? G.rcv : k >= 7 && G.pass && !G.thrown ? O[Math.min(10, k)] : car;
      a.tx = tgt.x; a.ty = tgt.y; a.sp = k < 4 ? 5.6 : 6.7;
    });
    if (G.fly) {           // the ball in the air
      const F = G.fly; F.t += dt;
      const q = Math.min(1, F.t / F.T);
      G.ball.x = F.x0 + (G.rcv.x - F.x0) * q; G.ball.y = F.y0 + (G.rcv.y - F.y0) * q; G.ball.z = G.z + 1.6 + Math.sin(q * Math.PI) * F.T * 3.2;
      if (q >= 1) { G.fly = null; if (Math.random() < 0.64) { G.car = G.rcv; snd('cheer', 0.25); } else fbDead(G, 0, 'Incomplete'); }
    } else {
      G.ball.x = car.x; G.ball.y = car.y; G.ball.z = G.z + 1.1;
      if (G.pass && !G.thrown && G.pt > G.throwT) { G.thrown = true; G.fly = {x0: car.x, y0: car.y, t: 0, T: Math.max(0.5, Math.hypot(G.rcv.x - car.x, G.rcv.y - car.y) / 21)}; }
      const gain = (cu[0] - G.los) * d;
      if (cu[0] * d > G.L / 2 - 9.14) { score(G, G.off, 7, 'TOUCHDOWN'); snd('organ'); fbNew(G, 1 - G.off, -d); return; }
      for (const t of D) if (Math.hypot(t.x - car.x, t.y - car.y) < 1.1 && (!G.pass || G.thrown || G.pt > 0.6)) { fbDead(G, gain, gain < -1 ? 'Sack' : ''); break; }
      if (Math.abs(cu[1]) > G.W / 2 + 1) fbDead(G, gain, 'Out of bounds');
    }
    if (G.phase === 'play' && G.pt > 11) fbDead(G, 0, '');
  } else if (G.pt > 1.7) {     // dead ball: the chains
    const gain = G.gain;
    G.los = cl(G.los + d * gain, -G.L / 2 + 10, G.L / 2 - 10);
    G.togo -= gain;
    if (G.togo <= 0) { G.down = 1; G.togo = 9.14; }
    else if (++G.down > 4) {
      const toGoal = G.L / 2 - 9.14 - G.los * d;
      if (toGoal < 30 && Math.random() < 0.75) { score(G, G.off, 3, 'FIELD GOAL'); fbNew(G, 1 - G.off, -d); return; }
      G.off = 1 - G.off; G.dir = -d; G.down = 1; G.togo = 9.14;
      if (toGoal >= 30) G.los = cl(G.los + d * 36, -G.L / 2 + 16, G.L / 2 - 16);       // a punt
    }
    G.phase = 'huddle'; G.pt = 0;
  }
}
function fbDead(G, gain, why) { G.phase = 'dead'; G.pt = 0; G.gain = gain; G.fly = null; snd('whistle'); if (gain > 14) snd('cheer', 0.5); else if (why === 'Sack') snd('groan'); }

/* soccer: two shapes that slide with the ball; passes, a press, a shot */
const SC_POS = [[-0.46, 0], [-0.3, -0.3], [-0.32, -0.1], [-0.32, 0.1], [-0.3, 0.3], [-0.12, -0.32], [-0.14, -0.1], [-0.14, 0.1], [-0.12, 0.32], [0.08, -0.12], [0.08, 0.12]];
function scKick(G, team) { G.has = G.ag.filter((a) => a.team === team)[9]; G.next = 1.5; G.pt = 0; G.fly = null; const p = fpt(G, 0, 0); G.ball.x = p[0]; G.ball.y = p[1]; G.has.x = p[0]; G.has.y = p[1]; }
function scStep(G, dt) {
  const bu = fuv(G, G.ball.x, G.ball.y);
  for (const a of G.ag) {
    const dir = a.team === 0 ? 1 : -1, home = SC_POS[a.k];
    // each player's place: his spot in the shape, pulled toward the ball
    let u = dir * home[0] * G.L + bu[0] * (a.k === 0 ? 0.04 : 0.42), w = home[1] * G.W + bu[1] * (a.k === 0 ? 0.12 : 0.3);
    a.sp = 4.2;
    if (a === G.has) { u = bu[0] + dir * 5; w = bu[1] + Math.sin(G.t * 0.7 + a.k) * 3; a.sp = 5.2; }
    const p = fpt(G, cl(u, -G.L / 2, G.L / 2), cl(w, -G.W / 2, G.W / 2)); a.tx = p[0]; a.ty = p[1];
  }
  if (G.fly) {
    const F = G.fly; F.t += dt;
    const q = Math.min(1, F.t / F.T);
    G.ball.x = F.x0 + (F.x1 - F.x0) * q; G.ball.y = F.y0 + (F.y1 - F.y0) * q; G.ball.z = G.z + 0.2 + Math.sin(q * Math.PI) * F.h;
    if (q >= 1) {
      G.fly = null;
      if (F.shot) {
        if (Math.random() < 0.3) { score(G, F.team, 1, 'GOAL'); scKick(G, 1 - F.team); return; }
        snd('groan'); G.has = G.ag.filter((a) => a.team !== F.team)[0];
      } else G.has = F.to;
      G.next = 0.8 + Math.random() * 2;
    }
    return;
  }
  const h = G.has, dir = h.team === 0 ? 1 : -1;
  G.ball.x = h.x + Math.cos(h.a) * 0.6; G.ball.y = h.y + Math.sin(h.a) * 0.6; G.ball.z = G.z + 0.2;
  // the nearest opponent closes down whoever has the ball
  let pr = null, pd = 1e9;
  for (const a of G.ag) if (a.team !== h.team && a.k) { const dd = Math.hypot(a.x - h.x, a.y - h.y); if (dd < pd) { pd = dd; pr = a; } }
  if (pr) { pr.tx = h.x; pr.ty = h.y; pr.sp = 5.6; }
  if ((G.next -= dt) > 0 && pd > 1.2) return;
  const hu = fuv(G, h.x, h.y);
  if (pd <= 1.2 && Math.random() < 0.5) { G.has = pr; G.next = 1 + Math.random() * 1.5; return; }       // tackled
  if (hu[0] * dir > G.L / 2 - 24) {      // close enough: shoot
    const g = fpt(G, dir * G.L / 2, (Math.random() - 0.5) * 6);
    G.fly = {x0: G.ball.x, y0: G.ball.y, x1: g[0], y1: g[1], t: 0, T: 0.7, h: 1.2, shot: true, team: h.team};
    snd('cheer', 0.3);
    return;
  }
  // pass to a team-mate further up, or square
  const mates = G.ag.filter((a) => a.team === h.team && a !== h && a.k);
  mates.sort((a, b) => (fuv(G, b.x, b.y)[0] - fuv(G, a.x, a.y)[0]) * dir);
  const to = mates[Math.min(mates.length - 1, (Math.random() * 4) | 0)], dist = Math.hypot(to.x - h.x, to.y - h.y);
  if (Math.random() < 0.2) { const opp = G.ag.filter((a) => a.team !== h.team && a.k); opp.sort((a, b) => Math.hypot(a.x - to.x, a.y - to.y) - Math.hypot(b.x - to.x, b.y - to.y)); G.fly = {x0: G.ball.x, y0: G.ball.y, x1: opp[0].x, y1: opp[0].y, t: 0, T: dist / 15, h: dist > 25 ? 3 : 0.3, to: opp[0]}; }
  else G.fly = {x0: G.ball.x, y0: G.ball.y, x1: to.x, y1: to.y, t: 0, T: Math.max(0.3, dist / 15), h: dist > 25 ? 3 : 0.3, to};
}

/* baseball: the pitch, and now and then a hit */
function bbSetup(G) {
  const B = 27.43, pos = [[18.44, 0], [-1.2, 0], [30, 14], [38, 6], [38, -6], [30, -14], [78, 36], [92, 0], [78, -36]];      // from home: toward centre field, to the right
  pos.forEach(([u, w], k) => { const p = fpt(G, u, w); G.ag.push({x: p[0], y: p[1], tx: p[0], ty: p[1], hx: p[0], hy: p[1], a: 0, v: 0, sp: 6.2, walk: 0, team: 0, k, spr: G.spr[0], z: G.z}); });
  const b = fpt(G, 0, 0.9);
  G.bat = {x: b[0], y: b[1], tx: b[0], ty: b[1], a: 0, v: 0, sp: 7, walk: 0, team: 1, k: 0, spr: G.spr[1], z: G.z, face: false};
  G.ag.push(G.bat);
  G.bases = [fpt(G, B * 0.7071, -B * 0.7071), fpt(G, B * 1.4142, 0), fpt(G, B * 0.7071, B * 0.7071), fpt(G, 0, 0)];
  G.phase = 'wait'; G.pt = 0; G.outs = 0; G.inn = 1;
  G.ball.img = BALLW;
}
function bbStep(G, dt) {
  const pit = G.ag[0], home = fpt(G, 0, 0);
  G.note = 'inning ' + G.inn + ', ' + G.outs + ' out';
  if (G.phase === 'wait') {
    G.ball.x = pit.x; G.ball.y = pit.y; G.ball.z = G.z + 1.3;
    for (const a of G.ag) if (a !== G.bat) { a.tx = a.hx; a.ty = a.hy; a.sp = 4; }
    if (G.pt > 2.6) { G.phase = 'pitch'; G.pt = 0; }
  } else if (G.phase === 'pitch') {
    const q = Math.min(1, G.pt / 0.5);
    G.ball.x = pit.x + (home[0] - pit.x) * q; G.ball.y = pit.y + (home[1] - pit.y) * q; G.ball.z = G.z + 1.3 - 0.4 * q;
    if (q >= 1) {
      const r = Math.random();
      if (r < 0.62) { G.phase = 'wait'; G.pt = 0; if (r < 0.14) { G.outs++; snd('whistle'); } }       // a ball, a strike, now and then a strikeout
      else {
        const hr = r > 0.955, ang = (Math.random() - 0.5) * 1.3, far = hr ? 135 : 30 + Math.random() * 75, p = fpt(G, far * Math.cos(ang), far * Math.sin(ang));
        G.hit = {x0: home[0], y0: home[1], x1: p[0], y1: p[1], T: hr ? 4.2 : 1.2 + far / 45, hr, base: 0};
        G.phase = 'hit'; G.pt = 0; snd('cheer', hr ? 1 : 0.35);
        if (hr) { toast('HOME RUN', G.v.teams[1] + ' go deep. It is gone.', 4200); snd('organ'); }
      }
    }
  } else if (G.phase === 'hit') {
    const Hh = G.hit, q = Math.min(1, G.pt / Hh.T);
    G.ball.x = Hh.x0 + (Hh.x1 - Hh.x0) * q; G.ball.y = Hh.y0 + (Hh.y1 - Hh.y0) * q; G.ball.z = G.z + 1 + Math.sin(q * Math.PI) * (Hh.hr ? 34 : 9 + Hh.T * 4);
    // the nearest fielder goes after it; the batter runs the bases
    let nf = null, nd = 1e9;
    for (const a of G.ag) if (a !== G.bat && a.k > 1) { const dd = Math.hypot(a.hx - Hh.x1, a.hy - Hh.y1); if (dd < nd) { nd = dd; nf = a; } }
    if (nf && !Hh.hr) { nf.tx = Hh.x1; nf.ty = Hh.y1; nf.sp = 7; }
    const bs = G.bases[Math.min(3, Hh.base)];
    G.bat.tx = bs[0]; G.bat.ty = bs[1]; G.bat.sp = 7.4;
    if (Math.hypot(G.bat.x - bs[0], G.bat.y - bs[1]) < 0.6 && (Hh.hr ? Hh.base < 3 : Hh.base < 1 && q < 0.85)) Hh.base++;
    if (q >= 1 && (!Hh.hr || Hh.base >= 3 && Math.hypot(G.bat.x - home[0], G.bat.y - home[1]) < 1)) {
      if (Hh.hr) score(G, 1, 1, 'HE TOUCHES THEM ALL');
      else if (nd < 9 || Math.random() < 0.35) { G.outs++; snd('whistle'); } else if (Math.random() < 0.3) score(G, 1, 1, 'A RUN SCORES');
      const b = fpt(G, 0, 0.9); G.bat.x = G.bat.tx = b[0]; G.bat.y = G.bat.ty = b[1];
      G.phase = 'wait'; G.pt = 0;
    }
  }
  if (G.outs >= 3) { G.outs = 0; G.inn = G.inn % 9 + 1; }
}

/* a band on an outdoor stage: the players in an arc, a conductor with his back to the seats */
function stageSetup(G) {
  const [sx, sy, ox, oy] = G.v.stage, z = groundZ(sx, sy) + (G.v.sh || 1.4);
  const rx = -oy, ry = ox;
  for (let k = 0; k < 11; k++) {
    const row = k < 6 ? 0 : 1, n = row ? 5 : 6, q = (k - (row ? 6 : 0) + 0.5) / n - 0.5;
    G.ag.push({x: sx + rx * q * (row ? 16 : 20) - ox * (3 + row * 3.4 - Math.abs(q) * 2), y: sy + ry * q * (row ? 16 : 20) - oy * (3 + row * 3.4 - Math.abs(q) * 2), a: Math.atan2(oy, ox), v: 0, sp: 0, walk: 0, spr: PEOPLE[(k * 5 + 3) % PEOPLE.length], z, face: false, h: 1.7});
  }
  G.ag.push({x: sx + ox * 1.5, y: sy + oy * 1.5, a: Math.atan2(-oy, -ox), v: 0, sp: 0, walk: 0, spr: PEOPLE[4], z: z + 0.3, face: false, h: 1.8, lead: true});
  for (const a of G.ag) { a.tx = a.x; a.ty = a.y; }
  G.ball = null;
}
function stageStep(G, dt) {
  const c = SND && SND.clock();
  const beat = c ? c.beat % 1 : (G.t * 1.2) % 1;
  for (const a of G.ag) { a.v = a.lead ? 1 : 0; a.walk = a.lead ? G.t * 1.6 : 0; a.zo = beat < 0.25 ? 0.05 : 0; }
  G.msg = 'On stage at the ' + G.v.name;
}

/* ---------- behind the doors: a show, a film, a game, a cabinet ---------- */
const JOKES = [
  ['I moved to LA to be closer to my dreams.', 'Now they are all stuck on the 405 with me.'],
  ['My apartment has a pool.', 'It also has four roommates, and a guy who lives in the pool.'],
  ['In LA nobody asks what you do.', 'They ask what you are working on. Which is worse, because the answer is still nothing, only longer.'],
  ['Everyone here has a screenplay.', 'My dentist pitched me his during a root canal. I said "mmph". He heard "attached".'],
  ['I went hiking at Runyon Canyon.', 'It is not a hike. It is a catwalk with an incline.'],
  ['My therapist is in Santa Monica. I live in Silver Lake.', 'By the time I get there I have new problems.'],
  ['People say we have no seasons. We have two.', 'Fire, and awards.'],
  ['I paid eighteen dollars for a smoothie.', 'One dollar of fruit. Seventeen dollars of confidence.'],
  ['We had an earthquake last night. I slept through it.', 'My landlord felt it, though. The rent went up.'],
  ['I parked in Hollywood. Forty dollars.', 'For the first ten minutes I thought I had bought the space.'],
  ['My barista says he is in the industry.', 'The industry is coffee. He is doing great.'],
  ['I took the Metro.', 'Nobody believed me. I had to show a photo, like I had seen Bigfoot.'],
  ['It rained on Tuesday.', 'We closed the schools, the freeways and three marriages.'],
  ['They say LA has no history.', 'We have a museum of tar. You can smell it from Wilshire. That is heritage.'],
  ['My neighbour is a creative director.', 'Of what? "Of vibes." He has a company car.'],
  ['I love the beach. I have been twice.', 'It is forty minutes away. Or four hours. It depends whether anyone else is alive.']];
const BAND_A = ['VELVET', 'NEON', 'SUNSET', 'CANYON', 'ELECTRIC', 'GOLDEN', 'MIDNIGHT', 'PACIFIC', 'PLASTIC', 'LUNAR'];
const BAND_N = ['FREEWAYS', 'PALMS', 'COYOTES', 'MARINE LAYER', 'VALETS', 'DINGBATS', 'JACARANDAS', 'TAR PITS', 'CARPOOL', 'SMOG'];
const SKYFACT = [['THE MOON', 'The dark plains are old lava. People called them seas.'], ['SATURN', 'The rings are ice, some of it no bigger than a grain of sand.'], ['JUPITER', 'Four moons in a line, as Galileo saw them in 1610.']];
function showStart(v) {
  if (BINO.on) setBino(false);
  if (SHOW) return;
  const k = v.kind === 'lounge' ? 'jazz' : v.kind;
  SHOW = {v, kind: k, t: 0, i: (Math.random() * JOKES.length) | 0, jt: 0, part: 0, bob: 0, seed: (Math.random() * 1e6) | 0, score: [41 + (Math.random() * 30 | 0), 38 + (Math.random() * 30 | 0)], S: {}};
  $('act').hidden = false; $('act').textContent = 'Leave'; $('act').blur();
  sticksOff();
  if (SND && k !== 'surf') SND.live(k === 'comedy' || k === 'cinema' || k === 'telescope' || k === 'hoops' ? 'quiet' : k === 'arcade' ? 'quiet' : k);
  if (k === 'rock' || k === 'jazz') SHOW.band = 'THE ' + BAND_A[SHOW.seed % 10] + ' ' + BAND_N[(SHOW.seed >> 4) % 10];
  if (k === 'telescope') { SHOW.obj = SHOW.seed % 3; cap(SKYFACT[SHOW.obj][0], SKYFACT[SHOW.obj][1]); }
  view.classList.add('show');                      // a show fills the picture: no Soar button over it
  if (k === 'arcade') { view.classList.add('cab'); arcadeReset(SHOW); }
  if (k === 'surf') surfReset(SHOW);
  if (k === 'hoops') { ENV.crowd = 0.6; hoopsSetup(SHOW); }
  if (k === 'cinema') SHOW.film = SHOW.seed % 2;
  snd('click');
}
function showEnd() {
  SHOW = null; cap();
  view.classList.remove('show', 'cab');
  if (SND) SND.live(null);
  ENV.crowd = 0;
  nearV = null; $('act').hidden = true;
}
function cap(t1, t2) { const c = $('cap'); c.hidden = !t1; if (t1) { $('cap1').textContent = t1; $('cap2').textContent = t2 || ''; } }
function showStep(dt) {
  const S = SHOW;
  S.t += dt; S.jt += dt;
  if (S.bob > 0) S.bob = Math.max(0, S.bob - dt);
  if (S.kind === 'comedy') {
    const J = JOKES[S.i % JOKES.length];
    if (S.part === 0 && S.jt > 1.2) { cap(S.v.name.toUpperCase(), J[0]); S.part = 1; S.jt = 0; }
    else if (S.part === 1 && S.jt > 3.4) { cap(S.v.name.toUpperCase(), J[0] + ' ' + J[1]); S.part = 2; S.jt = 0; }
    else if (S.part === 2 && S.jt > 1.1 + J[1].length * 0.035) { const big = Math.random(); snd(big < 0.12 ? 'groan' : 'laugh', 0.6 + big * 0.5); if (big > 0.75) snd('applause', 0.5); S.bob = 1.6; S.part = 3; S.jt = 0; }
    else if (S.part === 3 && S.jt > 3) { S.i++; S.part = 0; S.jt = 0; cap(); }
  } else if (S.kind === 'rock' || S.kind === 'jazz' || S.kind === 'orch') {
    if (S.part === 0 && S.jt > 0.6) { cap(S.v.name.toUpperCase(), S.kind === 'orch' ? 'The orchestra, tonight only, every night.' : 'On stage now: ' + S.band + '.'); S.part = 1; }
    if (S.jt > 24) { snd('applause', 0.9); snd('cheer', 0.5); S.jt = 0; }
  } else if (S.kind === 'hoops') hoopsStep(S, dt);
  else if (S.kind === 'surf') surfStep(S, dt);
  else if (S.kind === 'arcade') arcadeStep(S, dt);
  else if (S.kind === 'cinema' && S.part === 0) { cap(S.v.name.toUpperCase(), S.film ? 'Tonight: NIGHT FALLS ON FIGUEROA.' : 'Tonight: SUNSET DRIVE.'); S.part = 1; }
}
function showDraw() {
  const S = SHOW, k = S.kind;
  if (k === 'comedy') drawComedy(S);
  else if (k === 'rock' || k === 'jazz') drawBand(S);
  else if (k === 'orch') drawOrch(S);
  else if (k === 'cinema') drawCinema(S);
  else if (k === 'hoops') drawHoops(S);
  else if (k === 'surf') drawSurf(S);
  else if (k === 'arcade') drawArcade(S);
  else drawScope(S);
}
function crowdRow(S, y0, rows, bounce, hands) {
  // rows of heads along the bottom of the frame; they bob when the room laughs or the band hits
  const r = Math.max(4, Math.round(W / 34));
  for (let row = 0; row < rows; row++) {
    const yy = y0 + row * r * 1.5, off = row & 1 ? r * 1.3 : 0, c = pk(14 + row * 5, 13 + row * 4, 18 + row * 5);
    for (let x = -r + off; x < W + r; x += r * 2.6) {
      const hh = hsh(Math.round(x), row + S.seed), up = bounce > 0 && hh < 0.7 ? Math.round(Math.abs(Math.sin(S.t * 9 + hh * 7)) * r * 0.5) : 0;
      disc(x, yy - up, r, c); fillR(x - r * 1.5, yy + r * 0.8 - up, x + r * 1.5, H, c);
      if (hands && hh < 0.4) { fillR(x - r * 1.4, yy - r * 2.2 - up * 2, x - r * 0.9, yy, c); fillR(x + r * 0.9, yy - r * 2.2 - up * 2, x + r * 1.4, yy, c); }
    }
  }
}
function drawComedy(S) {
  const gy = Math.round(H * (H > W ? 0.6 : 0.7)), cx = W >> 1, ph = Math.round(Math.min(H * 0.36, W * 0.62)), sc = ph / FIG_H;
  for (let y = 0; y < gy; y++) for (let x = 0; x < W; x++) {       // the brick wall, a spotlight on it
    const row = (y / 5) | 0, xx = x + (row & 1) * 6, mortar = y % 5 === 0 || xx % 12 === 0, q = hsh((xx / 12) | 0, row);
    const d = Math.hypot((x - cx) / (W * 0.36), (y - gy * 0.62) / (gy * 0.52)), k = d < 1 ? 1 : d < 1.12 ? 0.7 : 0.4;
    const b = mortar ? [70, 60, 56] : q < 0.3 ? [128, 58, 44] : q < 0.72 ? [144, 68, 50] : [112, 50, 40];
    px[y * W + x] = pk(b[0] * k, b[1] * k, b[2] * k);
  }
  for (let y = gy; y < H; y++) for (let x = 0; x < W; x++) { const k = 0.6 + 0.4 * (y - gy) / (H - gy); px[y * W + x] = (x + ((y - gy) >> 3) * 9) % 24 === 0 ? pk(50, 38, 28) : pk(104 * k, 78 * k, 52 * k); }
  fillR(0, gy, W, gy + 2, pk(40, 30, 22));
  const tk = txtK(), nm = signText(S.v.name).slice(0, Math.floor((W - 16) / (12 * tk))), tw = txtW(nm, 2 * tk);
  const ty = Math.round(H * 0.105);
  drawTxt(cx - tw / 2 + tk, ty + tk, nm, pk(110, 20, 30), 2 * tk); drawTxt(cx - tw / 2, ty, nm, pk(255, 80, 90), 2 * tk);
  fillR(cx + ph * 0.3, gy - ph * 0.66, cx + ph * 0.3 + 2, gy, pk(150, 150, 154)); fillR(cx + ph * 0.3 - 3, gy - ph * 0.7, cx + ph * 0.3 + 5, gy - ph * 0.63, pk(60, 60, 64));
  fillR(cx - ph * 0.46, gy - ph * 0.3, cx - ph * 0.3, gy - ph * 0.27, pk(120, 90, 60)); fillR(cx - ph * 0.44, gy - ph * 0.27, cx - ph * 0.42, gy, pk(90, 66, 44)); fillR(cx - ph * 0.34, gy - ph * 0.27, cx - ph * 0.32, gy, pk(90, 66, 44));
  const talk = S.part === 1 || S.part === 2;
  blitS(PEOPLE[(S.seed % 16)][talk && (S.t * 2 | 0) % 2 ? 1 : 0][talk && (S.t * 3 | 0) % 3 === 0 ? 0 : 4], cx, gy + 3, sc);
  crowdRow(S, H - Math.round(W / 34) * 2.2, 2, S.bob, false);
}
function beams(S, n, gy) {
  const c = SND && SND.clock(), beat = c ? c.beat : S.t * 2;
  for (let k = 0; k < n; k++) {
    const ax = W * (k + 0.5) / n, ang = Math.sin(S.t * 0.7 + k * 1.9) * 0.45, col = [[255, 60, 90], [70, 140, 255], [255, 210, 70], [90, 255, 170]][(k + (beat | 0)) & 3];
    for (let y = 0; y < gy; y++) {
      const xc = ax + Math.tan(ang) * y, hw = 2 + y * 0.16;
      for (let x = Math.max(0, Math.round(xc - hw)); x < Math.min(W, xc + hw); x++) { const p = y * W + x, o = px[p]; px[p] = pk(Math.min(255, (o & 255) + col[0] * 0.3), Math.min(255, (o >> 8 & 255) + col[1] * 0.3), Math.min(255, (o >> 16 & 255) + col[2] * 0.3)); }
    }
  }
}
function drawBand(S) {
  const gy = Math.round(H * (H > W ? 0.6 : 0.68)), cx = W >> 1, ph = Math.round(Math.min(H * 0.3, W * 0.5)), sc = ph / FIG_H, jazz = S.kind === 'jazz';
  const c = SND && SND.clock(), hit = c ? (c.beat % 1) < 0.3 : (S.t * 2 % 1) < 0.3, up = hit ? Math.round(sc) : 0;
  for (let y = 0; y < gy; y++) for (let x = 0; x < W; x++) { const f = 0.5 + 0.5 * Math.sin(x * 0.22 + Math.sin(y * 0.02) * 2), k = 0.35 + 0.4 * f * (1 - y / gy * 0.4); px[y * W + x] = jazz ? pk(26 * k + 6, 30 * k + 8, 70 * k + 14) : pk(96 * k + 8, 16 * k + 4, 26 * k + 6); }
  for (let y = gy; y < H; y++) px.fill(pk(34, 30, 34), y * W, y * W + W);
  beams(S, jazz ? 2 : 4, gy);
  const tk = txtK(), tw = txtW(S.band || '', tk), big = tw * 2 < W - 8 ? 2 : 1;
  drawTxt(cx - tw * big / 2, Math.round(H * 0.105), S.band || '', pk(255, 236, 160), big * tk);
  // the drums at the back, the amps, the players in front
  const dx = cx, dy = gy - ph * 0.12;
  blitS(PEOPLE[11][0][4], dx, gy - ph * 0.25 - up, sc * 0.85);
  disc(dx, dy, ph * 0.16, pk(196, 190, 176)); disc(dx, dy, ph * 0.12, pk(230, 226, 214)); disc(dx - ph * 0.3, dy - ph * 0.2, ph * 0.09, pk(206, 170, 80)); disc(dx + ph * 0.3, dy - ph * 0.2, ph * 0.09, pk(206, 170, 80));
  fillR(cx - ph * 0.98, gy - ph * 0.5, cx - ph * 0.7, gy, pk(22, 22, 24)); fillR(cx + ph * 0.7, gy - ph * 0.5, cx + ph * 0.98, gy, pk(22, 22, 24));
  const cast = jazz ? [4, 12, 8] : [9, 6, 3];
  blitS(PEOPLE[cast[0]][1][hit ? 0 : 4], cx - ph * 0.55, gy + 2 - up, sc);
  blitS(PEOPLE[cast[1]][0][4], cx, gy + 4 - up, sc * 1.06);
  blitS(PEOPLE[cast[2]][7][hit ? 2 : 4], cx + ph * 0.55, gy + 2 - up, sc);
  fillR(cx - 1, gy - ph * 0.62, cx + 1, gy, pk(150, 150, 154));
  crowdRow(S, H - Math.round(W / 34) * 3.6, 3, 1, !jazz);
}
function drawOrch(S) {
  const gy = Math.round(H * 0.62), cx = W >> 1, ph = Math.round(Math.min(H * 0.17, W * 0.3)), sc = ph / FIG_H;
  for (let y = 0; y < gy; y++) for (let x = 0; x < W; x++) { const k = 0.55 + 0.45 * (y / gy), s = (x % 14) < 1 ? 0.8 : 1; px[y * W + x] = pk(150 * k * s, 104 * k * s, 60 * k * s); }
  for (let y = gy; y < H; y++) for (let x = 0; x < W; x++) px[y * W + x] = ((x + (y - gy) * 2) % 18) < 1 ? pk(96, 66, 40) : pk(176, 128, 78);
  for (let row = 2; row >= 0; row--) {
    const yy = gy - ph * 0.5 + (2 - row) * ph * 0.55, n = 5 + row;
    for (let i = 0; i < n; i++) {
      const x = cx + (i - (n - 1) / 2) * (W * 0.86 / n);
      blitS(PEOPLE[(i * 3 + row * 5 + 2) % PEOPLE.length][0][4], x, yy + ph * 0.5, sc);
      fillR(x - ph * 0.14, yy + ph * 0.12, x + ph * 0.14, yy + ph * 0.3, pk(30, 30, 32)); fillR(x - 1, yy + ph * 0.3, x + 1, yy + ph * 0.5, pk(30, 30, 32));
    }
  }
  blitS(PEOPLE[4][4][(S.t * 3 | 0) % 2 ? 0 : 2], cx, H - ph * 0.3, sc * 1.9);
  crowdRow(S, H - Math.round(W / 34) * 1.2, 1, 0, false);
}
function drawCinema(S) {
  const x0 = Math.round(W * 0.07), x1 = Math.round(W * 0.93), y0 = Math.round(H * 0.1), y1 = Math.round(Math.min(H * 0.66, y0 + (x1 - x0) * 0.62)), sw = x1 - x0, sh = y1 - y0, t = S.t % 26;
  for (let y = 0; y < H; y++) for (let x = 0; x < W; x++) { const cur = x < x0 - 2 || x >= x1 + 2, f = 0.5 + 0.5 * Math.sin(x * 0.5); px[y * W + x] = cur && y < y1 + 8 ? pk(60 + 60 * f, 10 + 8 * f, 16 + 10 * f) : pk(12, 10, 14); }
  const hz = y0 + Math.round(sh * 0.56);
  if (t < 2.2 || t > 23.5) { fillR(x0, y0, x1, y1, pk(8, 8, 10)); const s = t < 2.2 ? (S.film ? 'NIGHT FALLS' : 'SUNSET DRIVE') : 'THE END'; const tk = txtK(); drawTxt((x0 + x1) / 2 - txtW(s, 2 * tk) / 2, (y0 + y1) / 2 - 7 * tk, s, pk(236, 228, 200), 2 * tk); }
  else if (!S.film) {       // a drive into the sunset
    for (let y = y0; y < y1; y++) for (let x = x0; x < x1; x++) {
      let c;
      if (y < hz) { const k = (y - y0) / (hz - y0); c = pk(70 + 180 * k, 40 + 110 * k, 110 - 30 * k); }
      else { const z = (hz - y0 + 6) / (y - hz + 1), hw = sw * 0.42 / (z * 0.55 + 0.25) * 0.3, dxr = Math.abs(x - (x0 + x1) / 2); c = dxr < hw ? (dxr < hw * 0.04 && ((z * 3 + S.t * 9) % 2) < 1 ? pk(236, 220, 150) : pk(52, 50, 58)) : pk(120 - 30 * ((z + S.t) % 1 < 0.5 ? 1 : 0), 96, 70); }
      px[y * W + x] = c;
    }
    disc((x0 + x1) / 2, hz, sh * 0.2, pk(255, 214, 120)); fillR(x0, hz, x1, hz + 1, pk(60, 40, 60));
    for (let i = 0; i < 6; i++) {
      const z = ((i * 2 - S.t * 3) % 12 + 12) % 12 + 0.8, sgn = i & 1 ? 1 : -1, sx = (x0 + x1) / 2 + sgn * sw * 0.5 / z, by = hz + sh * 0.5 / z, k = 1.6 / z * sh / 64;
      if (sx > x0 + 6 && sx < x1 - 6 && by < y1) blitS(SPR[0], sx, by, k, false, pk(26, 20, 34));
    }
  } else {                  // rain on a black and white downtown
    for (let y = y0; y < y1; y++) for (let x = x0; x < x1; x++) {
      const col = ((x - x0) / 9) | 0, top = y0 + sh * (0.2 + 0.5 * hsh(col, 3)), on = y > top, win = on && ((x - x0) % 9 > 2) && ((y - top) % 6 < 3) && hsh(col * 7 + ((y - top) / 6 | 0), 9) < 0.35;
      let g = on ? (win ? 200 : 40) : 96 - 40 * (y - y0) / sh;
      if (hsh(x + ((S.t * 60) | 0) * 3, y - ((S.t * 220) | 0)) < 0.03) g += 70;
      px[y * W + x] = pk(g, g, g + 4);
    }
    if ((S.t * 2 | 0) % 2) drawTxt(x0 + sw * 0.3, y0 + sh * 0.3, 'HOTEL', pk(240, 240, 240), 1);
  }
  if (hsh((S.t * 24) | 0, 5) < 0.2) { const yy = y0 + (hsh((S.t * 24) | 0, 7) * sh | 0); fillR(x0, yy, x1, yy + 1, pk(230, 230, 220)); }
  crowdRow(S, H - Math.round(W / 34) * 3.4, 3, 0, false);
}
function drawScope(S) {
  const cx = W >> 1, cy = Math.round(H * 0.42), R = Math.round(Math.min(W, H) * 0.44);
  for (let y = 0; y < H; y++) for (let x = 0; x < W; x++) {
    const d = Math.hypot(x - cx, y - cy);
    let c = pk(4, 4, 6);
    if (d < R) {
      c = hsh(x * 3 + S.seed, y * 7) < 0.004 ? pk(220, 220, 230) : pk(6, 8, 18);
      const jx = x - cx + Math.sin(S.t * 0.9) * 2, jy = y - cy + Math.cos(S.t * 0.7) * 2;
      if (S.obj === 0) { const r = R * 0.72, dd = Math.hypot(jx, jy); if (dd < r) { let g = 206 - 60 * (jx / r) + 20 * (jy / r); const cr = hsh((jx / 9) | 0, (jy / 9) | 0), sea = vnoise(jx / 26 + 9, jy / 26 + 4) > 0.56; if (sea) g -= 52; if (cr < 0.12 && Math.hypot(jx % 9 - 4, jy % 9 - 4) < 3) g -= 26; c = pk(cl(g, 20, 244), cl(g, 20, 244), cl(g - 8, 20, 240)); } }
      else if (S.obj === 1) { const dd = Math.hypot(jx, jy * 1.1), rr = Math.hypot(jx / 2.3, jy * 2.6); if (dd < R * 0.2) { const band = Math.sin(jy * 0.5) * 10; c = pk(214 + band, 190 + band, 130 + band); } else if (rr > R * 0.11 && rr < R * 0.2 && !(rr > R * 0.15 && rr < R * 0.16)) c = pk(196, 178, 132); }
      else { const dd = Math.hypot(jx, jy); if (dd < R * 0.34) { const b = Math.sin(jy * 0.42); c = b > 0.3 ? pk(226, 206, 170) : b > -0.4 ? pk(190, 140, 100) : pk(214, 180, 140); if (Math.hypot(jx - R * 0.1, (jy - R * 0.1) * 1.8) < R * 0.06) c = pk(200, 90, 70); } else for (const m of [-0.8, -0.56, 0.5, 0.7]) if (Math.abs(jx - R * m) < 1.5 && Math.abs(jy) < 1.5) c = pk(240, 236, 220); }
    } else if (d < R + 3) c = pk(40, 40, 46);
    px[y * W + x] = c;
  }
}
/* a game of basketball, seen from the seats */
function hoopsSetup(S) {
  S.pl = [];
  S.cast = [teamCast(S.v.cols[0], 'hoops', 0), teamCast(S.v.cols[1], 'hoops', 1)];
  for (let team = 0; team < 2; team++) for (let k = 0; k < 5; k++) S.pl.push({team, k, x: 14, y: 7.5, tx: 14, ty: 7.5, a: 0, v: 0, walk: 0});
  S.off = 0; S.has = 0; S.next = 1; S.shot = null; S.clock = 720; S.q = 1 + (S.seed % 4);
}
const HOOP_SPOTS = [[20, 7.5], [22.5, 2.2], [22.5, 12.8], [25.5, 5], [25.5, 10]];
function hoopsStep(S, dt) {
  S.clock = Math.max(0, S.clock - dt * 6);
  const dir = S.off === 0 ? 1 : -1;
  for (const p of S.pl) {
    const sp = HOOP_SPOTS[p.k], att = p.team === S.off;
    let tx = att ? sp[0] : sp[0] + 1.6, ty = sp[1] + (att ? Math.sin(S.t * 0.8 + p.k * 2) * 1.2 : 0);
    if (dir < 0) tx = 28 - tx;
    p.tx = tx; p.ty = ty;
    const dx = p.tx - p.x, dy = p.ty - p.y, d = Math.hypot(dx, dy), st = 7 * dt;
    if (d > 0.1) { const k = Math.min(1, st / d); p.x += dx * k; p.y += dy * k; p.v = 1; p.walk += st; p.a = dx > 0 ? 0 : 1; } else p.v = 0;
  }
  const hx = dir > 0 ? 26.4 : 1.6;
  if (S.shot) {
    S.shot.t += dt;
    if (S.shot.t >= S.shot.T) {
      if (S.shot.make) { S.score[S.off] += S.shot.three ? 3 : 2; snd('cheer', 0.45); S.bob = 1.2; } else snd('groan');
      S.shot = null; S.off = 1 - S.off; S.has = 0; S.next = 2.2;
    }
    return;
  }
  if ((S.next -= dt) > 0) return;
  const h = S.pl[S.off * 5 + S.has];
  if (Math.abs(h.x - h.tx) > 2.5) { S.next = 0.3; return; }
  if (Math.random() < 0.3) { const three = Math.abs(h.x - hx) > 6.6; S.shot = {x0: h.x, y0: h.y, x1: hx, y1: 7.5, t: 0, T: 0.9, make: Math.random() < (three ? 0.37 : 0.55), three}; }
  else { S.has = (S.has + 1 + ((Math.random() * 4) | 0)) % 5; S.next = 0.5 + Math.random() * 0.9; snd('blip', 180); }
}
function drawHoops(S) {
  const top = Math.round(H * 0.34), bot = Math.round(H * 0.8), cx = W >> 1;
  const X = (x, y) => cx + (x - 14) / 14 * W * (0.3 + 0.2 * y / 15), Y = (y) => top + (y / 15) * (bot - top);
  for (let y = 0; y < H; y++) for (let x = 0; x < W; x++) {
    let c;
    if (y < top) { const q = hsh((x / 3) | 0, (y / 3) | 0); c = q < 0.5 ? pk(30, 28, 36) : q < 0.75 ? pk(S.v.cols[0][0] * 0.5, S.v.cols[0][1] * 0.5, S.v.cols[0][2] * 0.5) : pk(60, 56, 60); }
    else if (y < bot) { const fy = (y - top) / (bot - top) * 15, hw = W * (0.3 + 0.2 * fy / 15) * 1.02, dx = Math.abs(x - cx); c = dx < hw ? ((x + y * 3) % 22 < 1 ? pk(176, 128, 76) : pk(206, 156, 96)) : pk(40, 38, 46); }
    else c = pk(16, 15, 20);
    px[y * W + x] = c;
  }
  const line = pk(244, 240, 228), ln = (xa, ya, xb, yb) => { const n = 40; for (let k = 0; k <= n; k++) { const x = xa + (xb - xa) * k / n, y = ya + (yb - ya) * k / n; fillR(X(x, y), Y(y), X(x, y) + 1.6, Y(y) + 1.2, line); } };
  ln(0, 0, 28, 0); ln(0, 15, 28, 15); ln(0, 0, 0, 15); ln(28, 0, 28, 15); ln(14, 0, 14, 15);
  for (const [bx, s] of [[0, 1], [28, -1]]) { ln(bx, 5.05, bx + s * 5.8, 5.05); ln(bx, 9.95, bx + s * 5.8, 9.95); ln(bx + s * 5.8, 5.05, bx + s * 5.8, 9.95); for (let a = -1.2; a < 1.2; a += 0.12) ln(bx + s * (1.6 + 6.75 * Math.cos(a)), 7.5 + 6.75 * Math.sin(a), bx + s * (1.6 + 6.75 * Math.cos(a + 0.12)), 7.5 + 6.75 * Math.sin(a + 0.12)); }
  const ph = (bot - top) * 0.34;
  for (const [bx] of [[1.2], [26.8]]) { const sx = X(bx, 7.5), sy = Y(7.5); fillR(sx - 1, sy - ph * 1.25, sx + 1, sy, pk(60, 60, 66)); fillR(sx - 5, sy - ph * 1.5, sx + 5, sy - ph * 1.15, pk(236, 236, 240)); fillR(sx - 3, sy - ph * 1.18, sx + 3, sy - ph * 1.14, pk(236, 110, 40)); }
  const order = S.pl.slice().sort((a, b) => a.y - b.y);
  for (const p of order) blitS(S.cast[p.team][p.v ? 2 : 0][p.v ? ((p.walk * 1.5) | 0) & 3 : 4], X(p.x, p.y), Y(p.y), ph / FIG_H * (0.85 + 0.3 * p.y / 15), p.v && p.a === 0);
  let bx, by, bz = ph * 0.55;
  if (S.shot) { const q = S.shot.t / S.shot.T; bx = S.shot.x0 + (S.shot.x1 - S.shot.x0) * q; by = S.shot.y0 + (S.shot.y1 - S.shot.y0) * q; bz = ph * (0.6 + 1.5 * Math.sin(q * Math.PI) + 0.55 * q); }
  else { const h = S.pl[S.off * 5 + S.has]; bx = h.x + 0.5; by = h.y; bz = ph * (0.3 + 0.25 * Math.abs(Math.sin(S.t * 9))); }
  disc(X(bx, by), Y(by) - bz, Math.max(2, ph * 0.07), pk(226, 120, 50));
  const sb = S.v.teams[0] + ' ' + S.score[0] + '  ' + S.v.teams[1] + ' ' + S.score[1], tk = txtK(), sc2 = (txtW(sb, 2 * tk) < W - 8 ? 2 : 1) * tk;
  const sy = Math.round(H * 0.1);
  fillR(cx - txtW(sb, sc2) / 2 - 4 * tk, sy - 2 * tk, cx + txtW(sb, sc2) / 2 + 4 * tk, sy + 7 * sc2 + 12 * tk, pk(10, 10, 12));
  drawTxt(cx - txtW(sb, sc2) / 2, sy, sb, pk(255, 200, 60), sc2);
  const ck = 'Q' + S.q + ' ' + ((S.clock / 60) | 0) + ':' + ('0' + ((S.clock % 60) | 0)).slice(-2);
  drawTxt(cx - txtW(ck, tk) / 2, sy + 7 * sc2 + 3 * tk, ck, pk(230, 60, 50), tk);
  crowdRow(S, H - Math.round(W / 34) * 2.2, 2, S.bob, false);
}
/* The cabinets. Three games, shared out among the arcades by their names:
   405: three lanes of the freeway; tap left or right (or A and D) to change lanes.
   CLAW: the claw slides by itself; tap to drop it on a prize. Five tries.
   HIGH RISE: a floor slides over the tower; tap to set it down. What overhangs is lost. */
let hi405 = 0;
const HI = {claw: 0, rise: 0};
try { hi405 = +localStorage.getItem('doomview-la-405') || 0; Object.assign(HI, JSON.parse(localStorage.getItem('doomview-la-arcade') || '{}')); } catch (e) { /* storage blocked */ }
const saveHi = () => { try { localStorage.setItem('doomview-la-arcade', JSON.stringify(HI)); } catch (e) { /* storage blocked */ } };
const CAB = {'405': '405', claw: 'CLAW', rise: 'HIGH RISE'};
function arcadeKind(v) {
  const n = (v.name || '').toLowerCase();
  if (v.id === 'eightytwo') return '405';
  if (/claw|kiddleton/.test(n)) return 'claw';
  let h = 7;
  for (let i = 0; i < v.id.length; i++) h = (h * 31 + v.id.charCodeAt(i)) | 0;
  return ['405', 'claw', 'rise'][Math.abs(h) % 3];
}
const clawPrizes = () => [0.14, 0.32, 0.5, 0.68, 0.86].map((x, i) => ({x, c: (Math.random() * 6) | 0, on: true, i}));
function arcadeReset(S) {
  const k = S.gk || (S.gk = arcadeKind(S.v));
  if (k === 'claw') { S.g = {k, x: 0.5, dir: 1, drop: 0, y: 0, tries: 5, got: 0, prizes: clawPrizes(), held: null, over: false, on: false, t: 0}; cap('CLAW', 'Tap to drop the claw on a prize. Five tries. Best: ' + HI.claw + '.'); }
  else if (k === 'rise') { S.g = {k, floors: [{x: 0.25, w: 0.5}], x: 0, w: 0.5, dir: 1, sp: 0.62, over: false, on: false, t: 0}; cap('HIGH RISE', 'Tap to set each floor on the one below. Best: ' + HI.rise + ' floors.'); }
  else { S.g = {k: '405', lane: 1, x: 1, cars: [], d: 0, sp: 70, next: 0.6, over: false, on: false, t: 0}; cap('405', 'Tap left or right to change lanes. Best: ' + hi405 + ' miles.'); }
}
function arcadeInput(dir) {
  const g = SHOW && SHOW.kind === 'arcade' && SHOW.g;
  if (!g) return;
  if (!g.on || g.over) { if (g.over && g.t < 0.8) return; arcadeReset(SHOW); SHOW.g.on = true; cap(); snd('coin'); return; }
  if (g.k === 'claw') { if (g.drop === 0) { g.drop = 1; snd('blip', 196); } return; }
  if (g.k === 'rise') {
    const f = g.floors[g.floors.length - 1], a = Math.max(g.x, f.x), b = Math.min(g.x + g.w, f.x + f.w);
    if (b - a < 0.02) {
      g.over = true; g.t = 0; snd('crash'); snd('over');
      const n = g.floors.length - 1;
      if (n > HI.rise) { HI.rise = n; saveHi(); }
      cap('GAME OVER', n + (n === 1 ? ' floor' : ' floors') + '. Best: ' + HI.rise + '. Tap to go again.');
      return;
    }
    const true_ = Math.abs(g.x - f.x) < 0.012;        // dead on: the floor keeps its whole width
    g.floors.push(true_ ? {x: f.x, w: f.w} : {x: a, w: b - a});
    g.w = true_ ? f.w : b - a; g.sp = Math.min(1.9, g.sp * 1.045); g.dir = -g.dir; g.x = g.dir > 0 ? 0 : 1 - g.w;
    snd('blip', 262 + (g.floors.length % 8) * 44); if (true_) snd('coin');
    return;
  }
  g.lane = cl(g.lane + dir, 0, 2); snd('blip', 330 + g.lane * 110);
}
function arcadeStep(S, dt) {
  const g = S.g;
  g.t += dt;
  if (!g.on || g.over) return;
  if (g.k === 'claw') {
    if (g.drop === 0) { g.x += g.dir * (0.5 + g.got * 0.07) * dt; if (g.x > 0.92) { g.x = 0.92; g.dir = -1; } else if (g.x < 0.08) { g.x = 0.08; g.dir = 1; } }
    else if (g.drop === 1) {
      g.y += dt * 1.5;
      if (g.y >= 1) {
        g.y = 1; g.drop = 2;
        const hit = g.prizes.find((q) => q.on && Math.abs(q.x - g.x) < 0.062);
        if (hit) { hit.on = false; g.held = hit; snd('coin'); } else snd('blip', 110);
      }
    } else {
      g.y -= dt * 1.1;
      if (g.y <= 0) {
        g.y = 0; g.drop = 0; g.tries--;
        if (g.held) { g.got++; g.held = null; snd('cheer', 0.3); }
        if (!g.prizes.some((q) => q.on)) { g.prizes = clawPrizes(); g.tries += 2; }      // a clean sweep: a fresh row and two more tries
        if (g.tries <= 0) {
          g.over = true; g.t = 0; snd('over');
          if (g.got > HI.claw) { HI.claw = g.got; saveHi(); }
          cap('GAME OVER', g.got + (g.got === 1 ? ' prize' : ' prizes') + '. Best: ' + HI.claw + '. Tap to go again.');
        }
      }
    }
    return;
  }
  if (g.k === 'rise') {
    g.x += g.dir * g.sp * dt;
    if (g.x > 1 - g.w) { g.x = 1 - g.w; g.dir = -1; } else if (g.x < 0) { g.x = 0; g.dir = 1; }
    return;
  }
  g.sp += dt * 5; g.d += g.sp * dt; g.x += (g.lane - g.x) * Math.min(1, dt * 14);
  if ((g.next -= dt) <= 0) {
    // another car at the top, never a wall across all three lanes
    const lane = (Math.random() * 3) | 0, top = new Set(g.cars.filter((c) => c.y < 44).map((c) => c.lane));
    top.add(lane);
    if (top.size < 3) g.cars.push({lane, y: -22, c: 1 + ((Math.random() * 4) | 0), v: 0.35 + Math.random() * 0.25});
    g.next = Math.max(0.28, 46 / g.sp) * (0.7 + Math.random() * 0.8);
  }
  for (const c of g.cars) c.y += g.sp * (1 - c.v) * dt;
  g.cars = g.cars.filter((c) => c.y < 190);
  for (const c of g.cars) if (c.lane === g.lane && c.y > 124 && c.y < 152 && Math.abs(g.x - g.lane) < 0.5) {
    g.over = true; g.t = 0; snd('crash'); snd('over');
    const miles = Math.round(g.d / 60);
    if (miles > hi405) { hi405 = miles; try { localStorage.setItem('doomview-la-405', String(hi405)); } catch (e) { /* storage blocked */ } }
    cap('GAME OVER', miles + ' miles. Best: ' + hi405 + '. Tap to go again.');
  }
}
const PLUSH = [[236, 96, 150], [90, 190, 230], [250, 206, 70], [120, 210, 130], [176, 120, 230], [240, 140, 70]];
function drawArcade(S) {
  const g = S.g, sc = Math.max(1, Math.min(W / 96, H * 0.6 / 160)), gw = Math.round(84 * sc), gh = Math.round(160 * sc), x0 = Math.round((W - gw) / 2), y0 = Math.round(H * 0.12 + 13 * sc);
  for (let y = 0; y < H; y++) px.fill(y < y0 - 13 * sc || y > y0 + gh + 3 * sc ? pk(30, 20, 50) : pk(18, 14, 26), y * W, y * W + W);
  const title = CAB[g.k], tsc = txtW(title, sc) < gw ? sc : Math.max(1, sc - 1);
  fillR(x0 - 4 * sc, y0 - 13 * sc, x0 + gw + 4 * sc, y0 - 2 * sc, pk(240, 200, 40)); drawTxt(x0 + gw / 2 - txtW(title, tsc) / 2, y0 - 11 * sc, title, pk(30, 20, 50), tsc);
  let s = '';
  if (g.k === 'claw') {
    // the glass box: a rail along the top, the claw on its cable, a row of plush prizes on the floor
    fillR(x0, y0, x0 + gw, y0 + gh, pk(22, 28, 66));
    for (let k = 0; k < 14; k++) { const sx = x0 + ((k * 37 + 11) % 80 + 2) * sc, sy = y0 + ((k * 53 + 29) % 120 + 14) * sc; fillR(sx, sy, sx + sc, sy + sc, pk(60, 70, 130)); }
    fillR(x0, y0 + 9 * sc, x0 + gw, y0 + 12 * sc, pk(150, 156, 170));
    fillR(x0, y0 + gh - 9 * sc, x0 + gw, y0 + gh, pk(120, 60, 90));
    const plush = (cx, cy, c) => { const col = pk(PLUSH[c][0], PLUSH[c][1], PLUSH[c][2]); disc(cx - 4 * sc, cy - 5 * sc, 2.4 * sc, col); disc(cx + 4 * sc, cy - 5 * sc, 2.4 * sc, col); disc(cx, cy, 6 * sc, col); fillR(cx - 3 * sc, cy - 1 * sc, cx - 1.5 * sc, cy + 0.5 * sc, pk(20, 20, 30)); fillR(cx + 1.5 * sc, cy - 1 * sc, cx + 3 * sc, cy + 0.5 * sc, pk(20, 20, 30)); };
    const floorY = y0 + gh - 15 * sc, cy = y0 + 16 * sc + g.y * (gh - 42 * sc), cx = x0 + g.x * gw;
    for (const q of g.prizes) if (q.on) plush(x0 + q.x * gw, floorY, q.c);
    fillR(cx - sc / 2, y0 + 12 * sc, cx + sc / 2 + 1, cy, pk(200, 204, 214));
    if (g.held) plush(cx, cy + 9 * sc, g.held.c);
    const open = g.held || g.drop === 2 ? 3 : 5.5, steel = pk(214, 218, 228);
    fillR(cx - 4 * sc, cy, cx + 4 * sc, cy + 2 * sc, steel);
    fillR(cx - open * sc - sc, cy + 2 * sc, cx - open * sc + sc, cy + 9 * sc, steel); fillR(cx + open * sc - sc, cy + 2 * sc, cx + open * sc + sc, cy + 9 * sc, steel);
    for (let k = 0; k < g.tries; k++) fillR(x0 + gw - (5 + k * 5) * sc, y0 + 3 * sc, x0 + gw - (2 + k * 5) * sc, y0 + 6 * sc, pk(255, 220, 90));
    s = g.got + ' WON';
  } else if (g.k === 'rise') {
    // dusk over the basin; the tower climbs from the bottom and the view follows it up
    const fh = 9 * sc, n = g.floors.length, lift = Math.max(0, n - 11) * fh, baseY = y0 + gh - 8 * sc + lift;
    for (let y = y0; y < y0 + gh; y++) { const k = (y - y0) / gh; px.fill(pk(40 + 180 * k * k, 36 + 90 * k, 90 + 40 * k), y * W + x0, y * W + x0 + gw); }
    if (lift < 8 * sc) fillR(x0, baseY, x0 + gw, y0 + gh, pk(40, 44, 52));
    const floor = (f, k, c) => {
      const ya = baseY - (k + 1) * fh, yb = ya + fh - sc;
      if (yb < y0 || ya > y0 + gh) return;
      const xa = x0 + f.x * gw, xb = x0 + (f.x + f.w) * gw, a = Math.max(y0, ya), b = Math.min(y0 + gh, yb);
      fillR(xa, a, xb, b, c);
      for (let wx = xa + 2 * sc; wx + 2 * sc < xb; wx += 5 * sc) fillR(wx, Math.max(a, ya + 2.5 * sc), wx + 2.5 * sc, Math.min(b, ya + 5.5 * sc), hsh(k * 7 + 3, Math.round((wx - xa) / sc)) < 0.55 ? pk(255, 226, 130) : pk(50, 60, 84));
    };
    for (let k = 0; k < n; k++) floor(g.floors[k], k, k % 2 ? pk(176, 182, 196) : pk(200, 204, 214));
    if (!g.over || (g.t * 8 | 0) % 2) floor({x: g.x, w: g.w}, n, pk(236, 120, 70));
    s = (n - 1) + ' FLOORS';
  } else {
    fillR(x0, y0, x0 + gw, y0 + gh, pk(58, 58, 64));
    const lw = gw / 3, off = (g.d * sc * 0.6) % (16 * sc);
    for (const lx of [1, 2]) for (let y = -16 * sc + off; y < gh; y += 16 * sc) fillR(x0 + lx * lw - sc / 2, y0 + Math.max(0, y), x0 + lx * lw + sc / 2 + 1, y0 + Math.min(gh, y + 8 * sc), pk(230, 226, 210));
    fillR(x0, y0, x0 + 2 * sc, y0 + gh, pk(236, 196, 50)); fillR(x0 + gw - 2 * sc, y0, x0 + gw, y0 + gh, pk(236, 196, 50));
    const car = (lane, y, c, me) => {
      const cx = x0 + (lane + 0.5) * lw, yy = y0 + y * sc, cols = [[214, 60, 50], [60, 120, 200], [236, 236, 230], [40, 44, 50], [230, 190, 60]][c];
      if (yy < y0 - 22 * sc || yy > y0 + gh) return;
      const a = Math.max(y0, yy), b = Math.min(y0 + gh, yy + 22 * sc);
      fillR(cx - 6 * sc, a, cx + 6 * sc, b, pk(cols[0], cols[1], cols[2]));
      fillR(cx - 5 * sc, Math.max(a, yy + (me ? 5 : 12) * sc), cx + 5 * sc, Math.min(b, yy + (me ? 10 : 17) * sc), pk(40, 60, 80));
      if (me) { fillR(cx - 6 * sc, Math.max(a, yy + 20 * sc), cx - 3 * sc, b, pk(255, 40, 30)); fillR(cx + 3 * sc, Math.max(a, yy + 20 * sc), cx + 6 * sc, b, pk(255, 40, 30)); }
    };
    for (const c of g.cars) car(c.lane, c.y, c.c, false);
    if (!g.over || (g.t * 8 | 0) % 2) car(g.x, 130, 0, true);
    s = Math.round(g.d / 60) + ' MI';
  }
  drawTxt(x0 + 4 * sc, y0 + 3 * sc, s, pk(255, 255, 255), sc);
  if (!g.on) drawTxt(x0 + gw / 2 - txtW('TAP TO START', sc) / 2, y0 + gh * 0.4, 'TAP TO START', pk(255, 236, 120), sc);
}

/* a turn on the Ferris wheel: the wheel prop's own circle, once round */
function rideStart(v) {
  const w = props.find((p) => p.t === 'wheel');
  if (!w) return;
  RIDE = {w, t: 0, x: P.x, y: P.y, a: P.a};
  $('act').textContent = 'Get off';
  toast('PACIFIC WHEEL', 'Once around. Look about you.', 4000);
}
function rideStep(dt) {
  if (RIDE.step) { RIDE.step(RIDE, dt); return; }
  const R = RIDE, w = R.w;
  R.t += dt;
  const th = -Math.PI / 2 + R.t / 38 * 2 * Math.PI, ex = (w.x1 - w.x0) / w.span, ey = (w.y1 - w.y0) / w.span;
  P.x = (w.x0 + w.x1) / 2 + ex * Math.cos(th) * 11.8; P.y = (w.y0 + w.y1) / 2 + ey * Math.cos(th) * 11.8;
  eyeZ = w.z + 13.4 + Math.sin(th) * 11.8 + 0.4;
  if (R.t > 38) rideEnd();
}
function rideEnd() { const R = RIDE; RIDE = null; cap(); if (R.end) R.end(R); else { P.x = R.x; P.y = R.y; } eyeReady = false; nearV = null; $('act').hidden = true; }

/* ---------- the showing (see ATTRACT at the top) ----------
   attract({lat, lon, hd, pitch, up, time, hour, sky, w, zoom, range, still, id}): stand there (up: metres above
   the ground, or 0 for on foot), at that hour (a named time, or `hour` as a number) and under that sky, drawn w
   columns wide, through a longer lens if `zoom` is over 1. Once the map around is in, the clock is let run, so
   the light moves on, and the view turns slowly from side to side (about half a degree a second at its
   quickest, less through a long lens). People, cars, water and the wheel do the rest. `still` holds the view
   and the clock: that is how the front page's pictures are taken, so that each is exactly what the game then shows. */
let ATT = null, attScale = 1;
function attract(s) {
  ATT = {id: s.id || '', a0: headingToA(s.hd || 0), pitch: s.pitch || 0, up: s.up || 0, zoom: Math.max(1, +s.zoom || 1), still: !!s.still, ready: false, air: false, t0: 0, t1: 0};
  if (SHOW) showEnd();
  if (GAME) gameEnd();
  RIDE = null;
  setSoar(false, true);
  if (BINO.on) setBino(false);
  TH = TH0 / ATT.zoom; FOV = 2 * Math.atan(TH);
  // w is the width asked for; a showing that found the machine too slow for it earlier starts lower (never a still)
  ATT.wmin = Math.min(s.w || 0, (s.w || 0) > 900 ? 640 : 360);
  forcedW = ATT.still ? s.w || 0 : Math.max(ATT.wmin, Math.round((s.w || 0) * attScale / 8) * 8); resize();
  F = (W / 2) / TH;
  setRange(RANGES[s.range] ? s.range : 'far', true);
  setSky(s.sky || 'clear'); setTime(s.time || 'golden');
  if (+s.hour) { TOD.h = +s.hour; tickTime(0); applyTime(); skyAll = true; }
  const [x, y] = llToLocal(s.lat, s.lon);
  P.x = x; P.y = y; P.a = ATT.a0; P.pitch = 0; eyeReady = false;
  jumpTarget = ATT.up ? null : {x, y, settled: false, t: performance.now()};
  hint(false);
  stream(true);
}
function attractTick() {
  const A = ATT, now = performance.now();
  if (!A) return;
  if (!A.ready) {
    // A held picture waits for the whole map out to the edge of what it shows. A running showing waits for the
    // near part only and lets the rest come in as it turns: a dense quarter's far tiles take seconds to build,
    // and a view frozen that long is worse than far buildings arriving.
    const near = A.still ? (A.up ? 900 : 600) : (A.up ? 650 : 450), wide = A.still ? 1100 : 800;
    if (!eyeReady || missingWithin(near) || (jumpTarget && !jumpTarget.settled)) return;
    if (A.up && !A.air) { setSoar(true, true); SOAR.z = groundZ(P.x, P.y) + A.up; A.air = true; A.t1 = now; return; }
    if (A.up && (now - A.t1 < (A.still ? 1500 : 800) || missingWithin(wide))) return;       // the wider map that height asks for
    // shadows: a held picture waits for all of them; a running one gives them a second and lets the rest be cast as it turns
    if (window.__dv && !window.__dv.shadowsDone() && (A.still || now - (A.t2 || (A.t2 = now)) < 1000)) return;
    if (!A.still) TOD.mode = 'auto';
    A.ready = true; A.t0 = now;
  }
  // too slow at this size for a second and a half: draw three quarters as wide from here on
  if (!A.still && forcedW > A.wmin) {
    if (stats.frameMs > 55) { if (!A.slow) A.slow = now; else if (now - A.slow > 1500) { attScale *= 0.75; forcedW = Math.max(A.wmin, Math.round(forcedW * 0.75 / 8) * 8); resize(); F = (W / 2) / TH; A.slow = 0; } }
    else A.slow = 0;
  }
  P.a = A.a0 + (A.still ? 0 : Math.sin((now - A.t0) / 1000 * 2 * Math.PI / 120) * 0.2 / A.zoom);
  P.pitch = A.pitch * W / 240;
}

/* ---------- per-frame fun ---------- */
let funTick = 0;
function stepFun(dt) {
  stepAgents(dt);
  stepHike(dt);
  if (FX.quake > 0) FX.quake = Math.max(0, FX.quake - dt);
  if (++funTick % 20 === 0) { checkSecrets(); arrowsNear(); soarHud(); rangeTick(); extrasTick(); }
  if (funTick % 6 === 0) starsTick();
  venueTick(dt);
  talkTick(dt);
  attractTick();
}

/* test and debugging hooks */
window.__dv = {
  P, stats, world, UTM, rec, agents, FX, tryCode, startHike, loadHikes, takePhoto, savePhoto, tapAt, get hike() { return hike; },
  setSelfie(on) { selfie = on; }, openPhoto, closePhoto, get found() { return [...found]; }, drawnPeds, people: PEOPLE, avatar: AVATAR, talk: {pick: talkPick, TALK, QUIPS, HOWTO, LINES, BARKS, TIPS, TASTES, RUMOUR, tick: talkTick, hide: bubbleHide, state: () => ({bark: TALK.bark, show: !!SHOW, ride: !!RIDE, game: !!GAME, soar: SOAR.on, map: mapOn, fly: FX.fly, eye: eyeReady})},
  SOAR, setSoar, get arrows() { return ARROWS; }, arrowAt,
  rawRange(d, trees) { forcedRange = d; MAXD = d; PREFETCH_R = d + 450; KEEP_R = d + 900; MAX_TILES = Math.max(72, Math.ceil(Math.PI * (KEEP_R + 350) * (KEEP_R + 350) / 250000) + 10); if (trees) TREE_R = trees; stream(true); return [MAXD, PREFETCH_R, KEEP_R, MAX_TILES, TREE_R]; },
  get tiles() { return world.count; }, get range() { return [RANGE, MAXD, PREFETCH_R, KEEP_R, MAX_TILES, TREE_R]; }, setRange,
  get W() { return W; }, get H() { return H; }, get focal() { return F; }, get smooth() { return SMOOTH; }, set smooth(v) { SMOOTH = !!v; }, BINO, setBino, r11: {walkTo, get hike() { return hike; }, get walkseg() { return WALKSEG; }, get stars() { return STARDATA; }, starHit, MARKS, heliStart, metroStart, metroPick, surfInput, roofAt, tallestNear, get ride() { return RIDE; }, get show() { return SHOW; }, get metro() { return METRO; }, showStart, rideEnd}, AIRCLK, activePlanes, get air() { return AIR; }, venueList: () => VENUES, get eyeZ() { return eyeZ; }, get pix() { return PIX; }, setPix,
  setW(w) { forcedW = w; resize(); },
  attract, get attractReady() { return !!(ATT && ATT.ready); }, get attractId() { return ATT ? ATT.id : ''; },
  go(x, y, a) { P.x = x; P.y = y; if (a != null) P.a = a; P.pitch = 0; eyeReady = false; jumpTarget = null; stream(true); },
  goLL(lat, lon, heading, settle) { const [x, y] = llToLocal(lat, lon); P.x = x; P.y = y; P.a = headingToA(heading || 0); P.pitch = 0; eyeReady = false; jumpTarget = settle ? {x, y, settled: false, t: performance.now()} : null; stream(true); },
  onDeck() { const t = deckTop(P.x, P.y, 1e9, true); if (t !== null) { eyeZ = t + EYE; } return t; },
  blockers(x, y, r) {       // which parts' walls stop a walker at (x, y): the test behind blocked()
    const out = [], footZ = eyeZ - EYE, cx = Math.floor(x / CELL), cy = Math.floor(y / CELL);
    for (let j = cy - 1; j <= cy + 1; j++) for (let i = cx - 1; i <= cx + 1; i++) {
      const tx = Math.floor(i / CELLS), ty = Math.floor(j / CELLS), T = tileAt(tx, ty);
      if (!T || T.void || !T.ns) continue;
      const c = (j - ty * CELLS) * CELLS + (i - tx * CELLS);
      for (let q = T.gs[c]; q < T.gs[c + 1]; q++) {
        const s = T.gi[q], b = T.sb[s];
        if ((T.bkind[b] & 15) === 11 || T.bmin[b] > 2.2 || T.bbase[b] + T.bh[b] < footZ + 0.4 || T.bbase[b] > footZ + 2.5) continue;
        if (T.bsty[b] === 23 && T.bbase[b] + T.bh[b] <= footZ + SEATSTEP) continue;
        if (segDist(x, y, T.ax[s], T.ay[s], T.bx[s], T.by[s]) < r) out.push({kind: T.bkind[b] & 15, sty: T.bsty[b], h: +T.bh[b].toFixed(1), minh: +T.bmin[b].toFixed(1), base: +T.bbase[b].toFixed(1), footZ: +footZ.toFixed(1)});
      }
    }
    return out;
  },
  get stand() { return standT ? {b: standB, z: standZ, fx: standT.bfx[standB], fy: standT.bfy[standB], sty: standT.bsty[standB], minh: standT.bmin[standB], h: standT.bh[standB], base: standT.bbase[standB]} : null; },
  ll() { return UTM.inv(P.x + world.manifest.origin[0], P.y + world.manifest.origin[1]); },
  missingWithin, freeSpot, blocked, groundZ, hud, render, hideHint() { hint(false); },
  col(x) { const T = hitTile[x], i = hitSeg[x]; if (!T || i < 0) return null; const b = T.sb[i], P = T.bfa[b];
    return {t: hitT[x], u: hitU[x], b, sty: T.bstyle_[b], h: T.bh[b], base: T.bbase[b], kind: T.bkind[b] & 15, len: T.len[i], ridge: T.sridge[i],
      front: T.sfront[i], look: P ? {lk: P.lk, form: P.form, pitch: P.pitch, eave: P.eave, run: P.run, st: P.st} : null}; },
  near(x, y, r) {
    const out = [];
    for (let ty = Math.floor((y - r) / TILE); ty <= Math.floor((y + r) / TILE); ty++) for (let tx = Math.floor((x - r) / TILE); tx <= Math.floor((x + r) / TILE); tx++) {
      const T = tileAt(tx, ty);
      if (!T || T.void) continue;
      for (let b = 0; b < T.nb; b++) {
        let mx = 0, my = 0, n = 0;
        for (let k = T.bs0[b]; k < T.bs1[b]; k++) { mx += T.ax[k]; my += T.ay[k]; n++; }
        if (!n) continue;
        mx /= n; my /= n;
        if (Math.hypot(mx - x, my - y) > r) continue;
        out.push({tile: T.key, b, kind: T.bkind[b] & 15, dup: !!(T.bkind[b] & 16), lsty: T.bsty[b], sty: T.bstyle_[b], h: +T.bh[b].toFixed(1), minh: +T.bmin[b].toFixed(1), base: +T.bbase[b].toFixed(1), x: Math.round(mx), y: Math.round(my), segs: T.bs1[b] - T.bs0[b], name: T.bname[b] >= 0 ? T.names[T.bname[b]] : ''});
      }
    }
    return out;
  },
  llOf(x, y) { return UTM.inv(x + world.manifest.origin[0], y + world.manifest.origin[1]); },
  auto(on, headingDeg, v) { auto.on = on; auto.a = headingToA(headingDeg || 0); auto.v = v || 12; },
  text() { return {st: $('st').textContent, st2: $('st2').textContent, hd: $('hd').textContent, hd2: $('hd2').textContent, ah: $('ah').textContent, ah2: $('ah2').textContent, tag: $('tag').textContent}; },
  loadPlaces, search: (q) => search(q), jumpTo, MAP, mapZoom, loadAddresses, findAddress, goAddress, loadMapRoads, toggleMap,
  get mapOn() { return mapOn; },
  TOD, setTime, setSky, sunAt, clockText, SHD, shadowTick, ENV, SND, get melt() { return !!melt; },
  VENUES, get game() { return GAME; }, get show() { return SHOW; }, get nearV() { return nearV; }, showStart, showEnd, venueStand, arcadeInput, arcadeKind, get seen() { return [...seen]; },
  light() { return {sun: TOD.sun.map((v) => +v.toFixed(1)), NL, WAMB, WDIR, AMBG, SHK, SUNUP, NIGHTK, night: FX.night, shadow: TOD.shadow, HZ: HZ.map(Math.round), SUNC: SUNC.map((v) => +v.toFixed(2))}; },
  shadowsDone() { const ptx = Math.floor(P.x / TILE), pty = Math.floor(P.y / TILE); let n = 0; for (let ty = pty - 2; ty <= pty + 2; ty++) for (let tx = ptx - 2; tx <= ptx + 2; tx++) { const T = tileAt(tx, ty); if (T && !T.void && T.shEra !== TOD.shadow) n++; } return n === 0 && !SHD.job; }
};

const boot = (data) => start(data || {}).catch((e) => { $('tag').textContent = e.message || String(e); console.error(e); });
if (window.claude && window.claude.hot && window.claude.hot.ready) window.claude.hot.ready(boot);
else boot(window.claude && window.claude.hot && window.claude.hot.data);
})();
