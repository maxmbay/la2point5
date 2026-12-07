/* worker.js: fetches packs, decodes tiles, builds wall segments, cell grids and
   ground rasters. Runs as a Web Worker; when workers are refused the page loads
   this file as a plain script and runs the same code on the main thread. */
(function () {
'use strict';

const TILE = 500, CELLS = 100, CELL = 5, GRES = 0.5, GN = 1000;
const STEPS = [10, 20, 50], UNITS = [0.1, 0.25, 0.5];

/* ground paint codes; colours live here and are handed to the renderer at start */
const G = {yard: 0, asphalt: 1, sidewalk: 2, yellow: 3, white: 4, grass: 5, pitch: 6, golf: 7, wood: 8,
  scrub: 9, bare: 10, sand: 11, water: 12, pool: 13, cemetery: 14, farm: 15, parking: 16, apron: 17,
  plaza: 18, dirt: 19, ballast: 20, rail: 21, track: 22, motorway: 23, crossing: 24, path: 25, cycle: 26,
  stair: 27, curb: 28, concrete: 29, court: 30, tartan: 31};      // 31 is the last: the raster's upper bits are flags
const PALETTE = [
  [118, 122, 86], [66, 66, 70], [176, 170, 158], [222, 182, 52], [220, 218, 208], [104, 128, 66],
  [88, 140, 64], [96, 150, 70], [62, 90, 50], [112, 112, 74], [160, 144, 116], [218, 202, 160],
  [56, 98, 126], [74, 174, 206], [108, 134, 74], [150, 144, 92], [86, 86, 90], [154, 152, 144],
  [184, 168, 146], [152, 128, 96], [116, 104, 92], [64, 56, 52], [160, 138, 104], [74, 74, 78],
  [228, 226, 218], [166, 146, 112], [92, 96, 92], [150, 146, 136], [196, 192, 182], [152, 148, 138],
  [52, 106, 156], [178, 86, 62]];
// area kinds (pipeline/classify.py AK) -> the code a plain fill uses; 17 and up are sports, painted by paintSport
const AK2G = [0, G.water, G.pool, G.sand, G.grass, G.pitch, G.golf, G.wood, G.scrub, G.bare,
  G.cemetery, G.farm, G.parking, G.apron, G.plaza, G.dirt, G.ballast,
  G.pitch, G.concrete, G.pitch, G.pitch, G.pitch, G.tartan, G.dirt, G.concrete,
  G.tartan];       // 25: a terracotta tile floor (pipeline/union.py)
const AK_TENNIS = 17, AK_BASKET = 18, AK_BASEBALL = 19, AK_SOCCER = 20, AK_FOOTBALL = 21, AK_TRACK = 22, AK_HORSE = 23;

function DVWorker(post) {
  let base = '', manifest = null, tileToPack = null, NTX = 0, NTY = 0;
  const packs = new Map();          // pack index -> Promise<{u8, index: Map}>
  const packLRU = [];
  let packBytes = 0;
  const PACK_BUDGET = 48 << 20;
  let fetchedBytes = 0, pendingBytes = 0;

  const td = typeof TextDecoder === 'function' ? new TextDecoder() : null;

  /* ------------------------------------------------------------ inflate */
  async function gunzip(u8) {
    if (u8[0] !== 0x1f || u8[1] !== 0x8b) return u8;     // already inflated by the host
    if (typeof DecompressionStream === 'function') {
      const s = new Blob([u8]).stream().pipeThrough(new DecompressionStream('gzip'));
      return new Uint8Array(await new Response(s).arrayBuffer());
    }
    if (!self.fflate) {
      try { importScripts('https://cdn.jsdelivr.net/npm/fflate@0.8.2/umd/index.js'); } catch (e) { /* main thread */ }
    }
    if (self.fflate) return self.fflate.gunzipSync(u8);
    throw new Error('This browser cannot unpack the map data (no DecompressionStream).');
  }

  // binary files ship as base64 text (the artifact host serves text, not opaque binary)
  function unb64(u8) {
    if (typeof Uint8Array.fromBase64 === 'function') return Uint8Array.fromBase64(td ? td.decode(u8) : String.fromCharCode.apply(null, u8));
    const bin = atob(td ? td.decode(u8) : String.fromCharCode.apply(null, u8)), out = new Uint8Array(bin.length);
    for (let i = 0; i < bin.length; i++) out[i] = bin.charCodeAt(i);
    return out;
  }
  // newer builds ship binary inside a WebAssembly custom section named "dv": a .wasm the host serves
  // byte for byte as application/wasm, with no base64 overhead. Nothing is compiled; the bytes are read.
  function unwasm(u8) {
    if (u8[0] !== 0 || u8[1] !== 0x61 || u8[2] !== 0x73 || u8[3] !== 0x6d || u8[8] !== 0) throw new Error('not a data module');
    let p = 9;
    const uleb = () => { let r = 0, s = 0, b; do { b = u8[p++]; r += (b & 127) * Math.pow(2, s); s += 7; } while (b & 128); return r; };
    const size = uleb(), start = p, nl = uleb();
    p += nl;
    return u8.subarray(p, start + size);
  }
  async function fetchBytes(url, label) {
    // while a republish swaps .txt files for .wasm ones (same names otherwise), either may be up
    let raw, used = url;
    try { raw = await fetchRaw(url, label); } catch (e) {
      const alt = /\.txt$/.test(url) ? url.replace(/\.txt$/, '.wasm') : /\.wasm$/.test(url) ? url.replace(/\.wasm$/, '.txt') : null;
      if (!alt) throw e;
      raw = await fetchRaw(alt, label); used = alt;
    }
    return /\.wasm$/.test(used) ? unwasm(raw) : /\.txt$/.test(used) ? unb64(raw) : raw;
  }
  // the first time a file is asked for in a visit it is checked against the host (a conditional request),
  // so a republished pack never hides behind a copy the browser kept; after that the kept copy will do
  const asked = new Set();
  async function fetchRaw(url, label) {
    const r = await fetch(base + url, asked.has(url) ? undefined : {cache: 'no-cache'});
    asked.add(url);
    if (!r.ok) throw new Error('Could not load ' + url + ' (' + r.status + ')');
    const total = +r.headers.get('content-length') || 0;
    if (!r.body || !r.body.getReader) {
      const b = new Uint8Array(await r.arrayBuffer());
      fetchedBytes += b.length;
      return b;
    }
    const rd = r.body.getReader(), parts = [];
    let got = 0;
    pendingBytes += total;
    try {
      for (;;) {
        const {done, value} = await rd.read();
        if (done) break;
        parts.push(value); got += value.length; fetchedBytes += value.length;
        post({t: 'progress', got: fetchedBytes, pending: pendingBytes, label});
      }
    } finally { pendingBytes -= total; }
    post({t: 'progress', got: fetchedBytes, pending: pendingBytes, label});
    const out = new Uint8Array(got);
    let o = 0;
    for (const p of parts) { out.set(p, o); o += p.length; }
    return out;
  }

  function loadPack(pi) {
    let p = packs.get(pi);
    if (p) { touchPack(pi); return p; }
    const [x0, y0, s] = manifest.packs[pi];
    const file = (manifest.packFile || 'd/p/{x0}_{y0}_{size}.bin').replace('{x0}', x0).replace('{y0}', y0).replace('{size}', s);
    p = fetchBytes(file, 'map').then(u8 => {
      const dv = new DataView(u8.buffer, u8.byteOffset, u8.byteLength);
      if (dv.getUint32(0, true) !== 0x31505644) throw new Error('bad pack ' + pi);
      const n = dv.getUint32(4, true), index = new Map();
      for (let k = 0; k < n; k++) {
        const o = 8 + 12 * k;
        index.set(dv.getUint16(o, true) * 65536 + dv.getUint16(o + 2, true), [dv.getUint32(o + 4, true), dv.getUint32(o + 8, true)]);
      }
      packBytes += u8.length;
      return {u8, index, bytes: u8.length};
    });
    p.catch(() => packs.delete(pi));
    packs.set(pi, p);
    touchPack(pi);
    return p;
  }
  function touchPack(pi) {
    const i = packLRU.indexOf(pi);
    if (i >= 0) packLRU.splice(i, 1);
    packLRU.push(pi);
  }
  async function trimPacks() {
    while (packBytes > PACK_BUDGET && packLRU.length > 2) {
      const pi = packLRU.shift(), p = packs.get(pi);
      packs.delete(pi);
      try { packBytes -= (await p).bytes; } catch (e) { /* failed fetch */ }
    }
  }

  /* ------------------------------------------------------------ varints */
  function reader(u8) {
    let p = 0;
    return {
      get p() { return p; }, set p(v) { p = v; },
      u8() { return u8[p++]; },
      vu() {
        let r = 0, s = 0, b;
        do { b = u8[p++]; r += (b & 127) * Math.pow(2, s); s += 7; } while (b & 128);
        return r;
      },
      vs() { const r = this.vu(); return r % 2 ? -(r + 1) / 2 : r / 2; },
      vuN(n, out) { for (let i = 0; i < n; i++) out[i] = this.vu(); return out; },
      bytes(n) { const v = u8.subarray(p, p + n); p += n; return v; }
    };
  }

  /* ------------------------------------------------------------ decode */
  function decodeTile(u8) {
    const R = reader(u8);
    if (u8[0] !== 68 || u8[1] !== 86 || u8[2] !== 84 || u8[3] < 49 || u8[3] > 53) throw new Error('bad tile');
    const ver = u8[3] - 48;
    R.p = 4;
    const tx = u8[4] | u8[5] << 8, ty = u8[6] | u8[7] << 8;
    R.p = 8;
    const flags = R.u8(), code = R.u8();
    const nNames = R.vu(), nB = R.vu(), nR = R.vu(), nT = R.vu(), nA = R.vu(), nS = ver >= 3 ? R.vu() : 0, nP = ver >= 5 ? R.vu() : 0;
    const names = [];
    for (let i = 0; i < nNames; i++) { const L = R.vu(); names.push(td ? td.decode(R.bytes(L)) : String.fromCharCode.apply(null, R.bytes(L))); }
    const x0 = tx * TILE, y0 = ty * TILE;
    // terrain: MED residuals
    const step = STEPS[code & 15], unit = UNITS[code >> 4], n = TILE / step + 1;
    const zi = new Int32Array(n * n);
    for (let j = 0; j < n; j++) for (let i = 0; i < n; i++) {
      let pr;
      if (!i && !j) pr = 0;
      else if (!j) pr = zi[i - 1];
      else if (!i) pr = zi[(j - 1) * n];
      else {
        const a = zi[j * n + i - 1], b = zi[(j - 1) * n + i], c = zi[(j - 1) * n + i - 1];
        const mx = a > b ? a : b, mn = a < b ? a : b;
        pr = c >= mx ? mn : c <= mn ? mx : a + b - c;
      }
      zi[j * n + i] = pr + R.vs();
    }
    const z = new Float32Array(n * n);
    for (let k = 0; k < n * n; k++) z[k] = zi[k] * unit;
    let water = null;
    if (flags & 1) {
      // The water mask is always stored at the finest spacing (10 m), whatever spacing the heights have: every
      // k-th bit is this tile's. Reading it at the heights' own spacing was right only where the two agree; on a
      // quiet stretch of coast (coarse heights and water) it left the rest of the tile misread and the tile void.
      const n0 = TILE / STEPS[0] + 1, k = step / STEPS[0], bits = R.bytes((n0 * n0 + 7) >> 3);
      water = new Uint8Array(n * n);
      for (let j = 0; j < n; j++) for (let i = 0; i < n; i++) { const q = j * k * n0 + i * k; water[j * n + i] = bits[q >> 3] >> (q & 7) & 1; }
    }
    const Z = {n, step, z, water};
    // buildings
    const B = {n: nB};
    if (nB) {
      B.ringCount = R.vuN(nB, new Uint16Array(nB));
      let nr = 0; for (let i = 0; i < nB; i++) nr += B.ringCount[i];
      B.ringSize = R.vuN(nr, new Uint32Array(nr));
      B.kind = R.bytes(nB).slice();
      B.h = R.vuN(nB, new Float32Array(nB)); for (let i = 0; i < nB; i++) B.h[i] /= 10;
      B.minh = R.vuN(nB, new Float32Array(nB)); for (let i = 0; i < nB; i++) B.minh[i] /= 10;
      B.base = new Float32Array(nB);
      let acc = 0; for (let i = 0; i < nB; i++) { acc += R.vs(); B.base[i] = acc / 10; }
      B.name = new Int32Array(nB); for (let i = 0; i < nB; i++) B.name[i] = R.vu() - 1;
      B.style = new Uint8Array(nB); B.col = new Int32Array(nB); B.rcol = new Int32Array(nB);
      if (ver >= 2) {
        for (let i = 0; i < nB; i++) B.style[i] = R.vu();
        for (let i = 0; i < nB; i++) B.col[i] = R.vu();
        for (let i = 0; i < nB; i++) B.rcol[i] = R.vu();
      }
      // v3: year built - 1800, look (style by age and use), roof form | storeys << 3, wall and roof palette indices
      if (ver >= 3) {
        B.year = R.bytes(nB).slice(); B.look = R.bytes(nB).slice(); B.form = R.bytes(nB).slice();
        B.wall = R.bytes(nB).slice(); B.roof = R.bytes(nB).slice();
      } else { B.year = new Uint8Array(nB); B.look = new Uint8Array(nB); B.form = new Uint8Array(nB); B.wall = new Uint8Array(nB); B.roof = new Uint8Array(nB); }
      let nv = 0; for (let i = 0; i < nr; i++) nv += B.ringSize[i];
      B.xy = readXY(R, nv, x0, y0);
    }
    const RD = {n: nR};
    if (nR) {
      RD.npts = R.vuN(nR, new Uint32Array(nR));
      RD.kind = R.bytes(nR).slice();
      RD.flags = R.bytes(nR).slice();
      RD.w = R.vuN(nR, new Float32Array(nR)); for (let i = 0; i < nR; i++) RD.w[i] /= 10;
      RD.name = new Int32Array(nR); for (let i = 0; i < nR; i++) RD.name[i] = R.vu() - 1;
      let nv = 0; for (let i = 0; i < nR; i++) nv += RD.npts[i];
      RD.xy = readXY(R, nv, x0, y0);
    }
    const T = {n: nT};
    // v4: a tree's byte holds its kind (low 2 bits) and crown diameter in half metres; positions in half metres
    if (nT) { T.type = R.bytes(nT).slice(); T.xy = readXY(R, nT, x0, y0, ver >= 4 ? 2 : 10); }
    const A = {n: nA};
    if (nA) {
      A.ringCount = R.vuN(nA, new Uint16Array(nA));
      let nr = 0; for (let i = 0; i < nA; i++) nr += A.ringCount[i];
      A.ringSize = R.vuN(nr, new Uint32Array(nr));
      A.kind = R.bytes(nA).slice();
      let nv = 0; for (let i = 0; i < nr; i++) nv += A.ringSize[i];
      A.xy = readXY(R, nv, x0, y0);
    }
    // v3 shop signs: building, centre arc length along its exterior ring, width, name, category
    const S = {n: nS};
    if (nS) {
      S.b = new Int32Array(nS); let acc = 0; for (let i = 0; i < nS; i++) { acc += R.vu(); S.b[i] = acc; }
      S.u = R.vuN(nS, new Float32Array(nS)); for (let i = 0; i < nS; i++) S.u[i] /= 10;
      S.w = R.vuN(nS, new Float32Array(nS)); for (let i = 0; i < nS; i++) S.w[i] /= 10;
      S.name = new Int32Array(nS); for (let i = 0; i < nS; i++) S.name[i] = R.vu() - 1;
      S.cat = R.bytes(nS).slice();
    }
    // v5 street props: kind, a parameter, position in half metres
    const PP = {n: nP};
    if (nP) { PP.kind = R.bytes(nP).slice(); PP.par = R.bytes(nP).slice(); PP.xy = readXY(R, nP, x0, y0, 2); }
    return {tx, ty, names, Z, B, R: RD, T, A, S, PP, raw: u8.length};
  }
  function readXY(R, nv, x0, y0, div) {
    const xy = new Float64Array(nv * 2), q = div || 10;
    let x = 0, y = 0;
    for (let k = 0; k < nv; k++) { x += R.vs(); y += R.vs(); xy[2 * k] = x0 + x / q; xy[2 * k + 1] = y0 + y / q; }
    return xy;
  }

  /* ------------------------------------------------------------ build */
  function terrainAt(Z, x0, y0, x, y) {
    const n = Z.n, s = Z.step;
    let gx = (x - x0) / s, gy = (y - y0) / s;
    gx = gx < 0 ? 0 : gx > n - 1.001 ? n - 1.001 : gx;
    gy = gy < 0 ? 0 : gy > n - 1.001 ? n - 1.001 : gy;
    const ix = gx | 0, iy = gy | 0, fx = gx - ix, fy = gy - iy, i = iy * n + ix, z = Z.z;
    return (z[i] * (1 - fx) + z[i + 1] * fx) * (1 - fy) + (z[i + n] * (1 - fx) + z[i + n + 1] * fx) * fy;
  }

  function buildTile(D) {
    const {tx, ty} = D, x0 = tx * TILE, y0 = ty * TILE, B = D.B;
    // ---- wall segments
    let ns = 0;
    if (B.n) { let r = 0; for (let i = 0; i < B.n; i++) for (let k = 0; k < B.ringCount[i]; k++) ns += B.ringSize[r++]; }
    const ax = new Float32Array(ns), ay = new Float32Array(ns), bx = new Float32Array(ns), by = new Float32Array(ns);
    const len = new Float32Array(ns), u0 = new Float32Array(ns), sb = new Int32Array(ns), nx = new Float32Array(ns), ny = new Float32Array(ns);
    const area = new Float32Array(B.n || 0), cxb = new Float32Array(B.n || 0), cyb = new Float32Array(B.n || 0);
    const bs0 = new Int32Array(B.n || 0), bs1 = new Int32Array(B.n || 0), sin = new Uint8Array(ns);
    // an id shared by a building's copies in neighbouring tiles (the mean of its outline's vertices, in decimetres),
    // so a ray that enters a footprint in one tile and leaves it in the next closes it
    const bgid = new Float64Array(B.n || 0);
    let s = 0;
    if (B.n) {
      let r = 0, v = 0;
      const xy = B.xy;
      for (let i = 0; i < B.n; i++) {
        bs0[i] = s;
        for (let k = 0; k < B.ringCount[i]; k++) {
          const m = B.ringSize[r++], v0 = v;
          let u = 0, ar = 0;
          for (let q = 0; q < m; q++) {
            const a = v0 + q, b = v0 + (q + 1) % m;
            const pax = xy[2 * a], pay = xy[2 * a + 1], pbx = xy[2 * b], pby = xy[2 * b + 1];
            ar += pax * pby - pbx * pay;
            const L = Math.hypot(pbx - pax, pby - pay);
            if (L < 0.05) continue;
            ax[s] = pax; ay[s] = pay; bx[s] = pbx; by[s] = pby; len[s] = L; u0[s] = u; sb[s] = i;
            nx[s] = (pby - pay) / L; ny[s] = -(pbx - pax) / L; sin[s] = k > 0 ? 1 : 0;
            u += L; s++;
          }
          if (k === 0) {
            area[i] = ar / 2; cxb[i] = xy[2 * v0]; cyb[i] = xy[2 * v0 + 1];
            let gx = 0, gy = 0;
            for (let q = 0; q < m; q++) { gx += xy[2 * (v0 + q)]; gy += xy[2 * (v0 + q) + 1]; }
            bgid[i] = (Math.round(gx / m * 10) * 4194304 + Math.round(gy / m * 10)) * 8 + (Math.round(B.h[i]) % 8);
          }
          v += m;
        }
        bs1[i] = s;
      }
    }
    ns = s;
    // ---- 5 m cell grid (CSR), only cells inside this tile
    const rad = CELL * 0.7072 + 0.01, cnt = new Int32Array(CELLS * CELLS + 1);
    const visit = (fn) => {
      for (let i = 0; i < ns; i++) {
        const lx = Math.min(ax[i], bx[i]) - x0, hx = Math.max(ax[i], bx[i]) - x0;
        const ly = Math.min(ay[i], by[i]) - y0, hy = Math.max(ay[i], by[i]) - y0;
        const cx0 = Math.max(0, Math.floor(lx / CELL) - 1), cx1 = Math.min(CELLS - 1, Math.floor(hx / CELL) + 1);
        const cy0 = Math.max(0, Math.floor(ly / CELL) - 1), cy1 = Math.min(CELLS - 1, Math.floor(hy / CELL) + 1);
        if (cx0 > cx1 || cy0 > cy1) continue;
        const ex = bx[i] - ax[i], ey = by[i] - ay[i], l2 = ex * ex + ey * ey;
        for (let cy = cy0; cy <= cy1; cy++) for (let cx = cx0; cx <= cx1; cx++) {
          const px = x0 + (cx + 0.5) * CELL - ax[i], py = y0 + (cy + 0.5) * CELL - ay[i];
          let t = l2 ? (px * ex + py * ey) / l2 : 0;
          t = t < 0 ? 0 : t > 1 ? 1 : t;
          const dx = px - t * ex, dy = py - t * ey;
          if (dx * dx + dy * dy <= rad * rad) fn(cy * CELLS + cx, i);
        }
      }
    };
    visit((c) => { cnt[c + 1]++; });
    for (let k = 1; k < cnt.length; k++) cnt[k] += cnt[k - 1];
    const gi = new Int32Array(cnt[CELLS * CELLS]), fill = cnt.slice(0, CELLS * CELLS);
    visit((c, i) => { gi[fill[c]++] = i; });

    // ---- roads: flat polyline arrays + 50 m lookup grid for the HUD
    const RD = D.R, nr = RD.n || 0;
    const roff = new Uint32Array(nr + 1);
    for (let i = 0; i < nr; i++) roff[i + 1] = roff[i] + RD.npts[i];
    const rxy = nr ? new Float32Array(RD.xy) : new Float32Array(0);
    const RC = 10, rcnt = new Int32Array(RC * RC + 1), rlist = [];
    for (let i = 0; i < nr; i++) {
      const lim = RD.w[i] / 2 + 8;
      for (let k = roff[i]; k < roff[i + 1] - 1; k++) {
        const lx = Math.min(rxy[2 * k], rxy[2 * k + 2]) - x0 - lim, hx = Math.max(rxy[2 * k], rxy[2 * k + 2]) - x0 + lim;
        const ly = Math.min(rxy[2 * k + 1], rxy[2 * k + 3]) - y0 - lim, hy = Math.max(rxy[2 * k + 1], rxy[2 * k + 3]) - y0 + lim;
        for (let cy = Math.max(0, Math.floor(ly / 50)); cy <= Math.min(RC - 1, Math.floor(hy / 50)); cy++)
          for (let cx = Math.max(0, Math.floor(lx / 50)); cx <= Math.min(RC - 1, Math.floor(hx / 50)); cx++) { rlist.push(cy * RC + cx, k, i); rcnt[cy * RC + cx + 1]++; }
      }
    }
    for (let k = 1; k < rcnt.length; k++) rcnt[k] += rcnt[k - 1];
    const rseg = new Int32Array(rlist.length / 3 * 2), rfill = rcnt.slice(0, RC * RC);
    for (let k = 0; k < rlist.length; k += 3) { const o = rfill[rlist[k]]++; rseg[2 * o] = rlist[k + 1]; rseg[2 * o + 1] = rlist[k + 2]; }

    // nearest street point to (px, py) within sqrt(lim2) m, from the 50 m road grid: distance, point in NSX/NSY
    const nearestStreet = (px, py, lim2) => {
      let best = lim2;
      const cx0 = Math.floor((px - x0) / 50), cy0 = Math.floor((py - y0) / 50);
      for (let cy = Math.max(0, cy0 - 1); cy <= Math.min(RC - 1, cy0 + 1); cy++) for (let cx = Math.max(0, cx0 - 1); cx <= Math.min(RC - 1, cx0 + 1); cx++) {
        const c = cy * RC + cx;
        for (let o = rcnt[c]; o < rcnt[c + 1]; o++) {
          const k = rseg[2 * o], ri = rseg[2 * o + 1], kd = RD.kind[ri];
          if (kd < 2 || kd > 8 || RD.flags[ri] & 6) continue;
          const pax = rxy[2 * k], pay = rxy[2 * k + 1], ex = rxy[2 * k + 2] - pax, ey = rxy[2 * k + 3] - pay, l2 = ex * ex + ey * ey;
          let t = l2 ? ((px - pax) * ex + (py - pay) * ey) / l2 : 0;
          t = t < 0 ? 0 : t > 1 ? 1 : t;
          const qx = pax + t * ex, qy = pay + t * ey, d2 = (qx - px) * (qx - px) + (qy - py) * (qy - py);
          if (d2 < best) { best = d2; NSX = qx; NSY = qy; }
        }
      }
      return best < lim2 ? Math.sqrt(best) : -1;
    };
    let NSX = 0, NSY = 0;
    // ---- facades: which ones face a street, which run along the roof's ridge, and the signs on them
    // sfront: 0 side or back, 1 faces a street (or a parking aisle), 2 the main front (doors, garages, storefronts)
    // sridge: 1 if the face runs along the ridge (the longest wall's direction), 0 for the ends of the roof
    const sfront = new Uint8Array(ns), sridge = new Uint8Array(ns), bwid = new Float32Array(B.n || 0);
    for (let i = 0; i < (B.n || 0); i++) {
      let e1 = bs0[i];
      while (e1 < bs1[i] && !sin[e1]) e1++;
      if (e1 === bs0[i]) continue;
      let mx = 0, my = 0, lb = bs0[i], ll = 0;
      for (let k = bs0[i]; k < e1; k++) { mx += ax[k]; my += ay[k]; if (len[k] > ll) { ll = len[k]; lb = k; } }
      mx /= e1 - bs0[i]; my /= e1 - bs0[i];
      const rxd = (bx[lb] - ax[lb]) / ll, ryd = (by[lb] - ay[lb]) / ll;
      let wmin = 1e9, wmax = -1e9;
      for (let k = bs0[i]; k < e1; k++) {
        sridge[k] = Math.abs(((bx[k] - ax[k]) * rxd + (by[k] - ay[k]) * ryd) / len[k]) > 0.7 ? 1 : 0;
        const w = -(ax[k] - mx) * ryd + (ay[k] - my) * rxd;
        if (w < wmin) wmin = w; if (w > wmax) wmax = w;
      }
      bwid[i] = wmax - wmin;
      // each face looks 2.5 m out from its middle for a street (not a freeway, link or bridge); a face
      // with one within 22 m in front of it faces the street, and the longest, closest such face is the front
      let fb = -1, fv = -1e9;
      for (let k = bs0[i]; k < e1; k++) {
        if (len[k] < 1.2) continue;
        const pmx = (ax[k] + bx[k]) / 2 + 2.5 * nx[k], pmy = (ay[k] + by[k]) / 2 + 2.5 * ny[k];
        const d = nearestStreet(pmx, pmy, 484);
        if (d < 0) continue;
        const vx = NSX - pmx, vy = NSY - pmy, vl = Math.hypot(vx, vy) || 1;
        if ((nx[k] * vx + ny[k] * vy) / vl < 0.35 && d > 4) continue;
        sfront[k] = 1;
        const v = Math.min(len[k], 14) * (1 - d / 30);
        if (v > fv) { fv = v; fb = k; }
      }
      if (fb < 0) {
        // no face looks onto a street: the one facing the nearest street (or the longest wall) is the front
        const d = nearestStreet(mx, my, 4900);
        let dx = nx[lb], dy = ny[lb];
        if (d >= 0) { dx = NSX - mx; dy = NSY - my; }
        const dl = Math.hypot(dx, dy) || 1;
        for (let k = bs0[i]; k < e1; k++) { const v = (nx[k] * dx + ny[k] * dy) / dl * Math.min(len[k], 10); if (v > fv) { fv = v; fb = k; } }
      }
      if (fb >= 0) sfront[fb] = 2;
    }
    const SG = D.S || {n: 0}, nsg = SG.n || 0;
    const ssign = new Int32Array(ns).fill(-1), snext = new Int32Array(nsg).fill(-1);
    for (let k = nsg - 1; k >= 0; k--) {
      const b = SG.b[k], u = SG.u[k];
      if (b >= (B.n || 0)) continue;
      for (let q = bs0[b]; q < bs1[b] && !sin[q]; q++) {
        if (u >= u0[q] - 0.01 && u <= u0[q] + len[q] + 0.01) { snext[k] = ssign[q]; ssign[q] = k; if (!sfront[q]) sfront[q] = 1; break; }
      }
    }

    // ---- trees with their ground elevation
    const T = D.T, nt = T.n || 0, trees = new Float32Array(nt * 4);
    for (let i = 0; i < nt; i++) {
      const x = T.xy[2 * i], y = T.xy[2 * i + 1];
      trees[4 * i] = x; trees[4 * i + 1] = y; trees[4 * i + 2] = terrainAt(D.Z, x0, y0, x, y); trees[4 * i + 3] = T.type[i];
    }
    // ---- ground raster
    // ground between buildings: hardscape where buildings cover much of the tile, lawns and yards elsewhere
    let cover = 0;
    for (let i = 0; i < (B.n || 0); i++) if (!(B.kind[i] & 16) && area[i] > 0) cover += area[i];
    const ground = paintGround(D, x0, y0, B.n > 0 ? (cover > 0.3 * TILE * TILE ? G.concrete : G.yard) : G.scrub);
    const lamps = streetFurniture(D, x0, y0, ground);
    // street props with their ground elevation: x, y, z, kind, parameter
    const PPd = D.PP || {n: 0}, sprops = new Float32Array((PPd.n || 0) * 5);
    for (let i = 0; i < (PPd.n || 0); i++) {
      const x = PPd.xy[2 * i], y = PPd.xy[2 * i + 1];
      sprops[5 * i] = x; sprops[5 * i + 1] = y; sprops[5 * i + 2] = terrainAt(D.Z, x0, y0, x, y); sprops[5 * i + 3] = PPd.kind[i]; sprops[5 * i + 4] = PPd.par[i];
    }
    let zmin = Infinity, zmax = -Infinity;
    for (const v of D.Z.z) { if (v < zmin) zmin = v; if (v > zmax) zmax = v; }
    const bl = B.n || 0;
    const tile = {
      tx, ty, x0, y0, names: D.names, raw: D.raw || 0,
      zn: D.Z.n, zstep: D.Z.step, z: D.Z.z, water: D.Z.water, zmin, zmax,
      nb: bl, bh: B.h || new Float32Array(0), bmin: B.minh || new Float32Array(0), bbase: B.base || new Float32Array(0),
      bkind: B.kind || new Uint8Array(0), bname: B.name || new Int32Array(0), barea: area, bcx: cxb, bcy: cyb,
      bsty: B.style || new Uint8Array(0), bcol: B.col || new Int32Array(0), brcol: B.rcol || new Int32Array(0), bs0, bs1, sin,
      bgid, byear: B.year || new Uint8Array(0), blook: B.look || new Uint8Array(0), bform: B.form || new Uint8Array(0),
      bwall: B.wall || new Uint8Array(0), broofi: B.roof || new Uint8Array(0), bwid, sfront, sridge, ssign, snext,
      nsg, sgu: SG.u || new Float32Array(0), sgw: SG.w || new Float32Array(0), sgname: SG.name || new Int32Array(0), sgcat: SG.cat || new Uint8Array(0),
      ns, ax, ay, bx, by, len, u0, sb, nx, ny, gs: cnt, gi,
      nr, roff, rxy, rkind: RD.kind || new Uint8Array(0), rw: RD.w || new Float32Array(0), rflags: RD.flags || new Uint8Array(0),
      rname: RD.name || new Int32Array(0), rgs: rcnt, rseg, nt, trees, ground, lamps, sprops
    };
    const tr = [tile.z.buffer, ax.buffer, ay.buffer, bx.buffer, by.buffer, len.buffer, u0.buffer, sb.buffer, nx.buffer, ny.buffer,
      cnt.buffer, gi.buffer, roff.buffer, rxy.buffer, rcnt.buffer, rseg.buffer, trees.buffer, ground.buffer, lamps.buffer, sprops.buffer, area.buffer, cxb.buffer, cyb.buffer,
      bs0.buffer, bs1.buffer, sin.buffer, bgid.buffer, bwid.buffer, sfront.buffer, sridge.buffer, ssign.buffer, snext.buffer];
    for (const a of [tile.water, tile.bh, tile.bmin, tile.bbase, tile.bkind, tile.bname, tile.rkind, tile.rw, tile.rflags, tile.rname, tile.bsty, tile.bcol, tile.brcol,
      tile.byear, tile.blook, tile.bform, tile.bwall, tile.broofi, tile.sgu, tile.sgw, tile.sgname, tile.sgcat])
      if (a && a.buffer && a.byteLength && tr.indexOf(a.buffer) < 0) tr.push(a.buffer);
    return {tile, transfer: tr};
  }

  /* ------------------------------------------------------------ street furniture
     Lamps along the kerbs, and signals where two bigger streets cross. Nothing maps these across the county, so
     they are placed by rule. Returns [x, y, ground z, kind] per item: kind 0 a cobra-head lamp (main streets),
     1 a twin-globe lamp (collectors), 2 a post-top lamp (residential streets), 3 a signal. Each lamp's pool of
     light is flagged in the ground raster (bit 5), for the night. */
  function hash2(a, b) { let h = Math.imul(a | 0, 374761393) + Math.imul(b | 0, 668265263) | 0; h = Math.imul(h ^ h >>> 13, 1274126177); return ((h ^ h >>> 16) >>> 0) / 4294967296; }
  function streetFurniture(D, x0, y0, g) {
    const R = D.R, out = [];
    const off = new Uint32Array((R.n || 0) + 1);
    for (let i = 0; i < (R.n || 0); i++) off[i + 1] = off[i] + R.npts[i];
    const xy = R.xy, inside = (x, y) => x >= x0 && y >= y0 && x < x0 + TILE && y < y0 + TILE;
    const codeAt = (x, y) => g[Math.min(GN - 1, Math.max(0, ((y - y0) / GRES) | 0)) * GN + Math.min(GN - 1, Math.max(0, ((x - x0) / GRES) | 0))] & 31;
    const pool = (cx, cy, rad) => {
      const gx = (cx - x0) / GRES, gy = (cy - y0) / GRES, r = rad / GRES;
      for (let y = Math.max(0, Math.ceil(gy - r)); y <= Math.min(GN - 1, Math.floor(gy + r)); y++) {
        const dx = Math.sqrt(r * r - (y - gy) * (y - gy));
        for (let x = Math.max(0, Math.ceil(gx - dx)); x <= Math.min(GN - 1, Math.floor(gx + dx)); x++) g[y * GN + x] |= 32;
      }
    };
    let nl = 0;
    for (let i = 0; i < (R.n || 0) && nl < 280; i++) {
      const k = R.kind[i];
      if (k < 2 || k > 6 || (R.flags[i] & 6)) continue;       // streets only: no freeways, links or bridges
      const sp = k <= 4 ? 42 : k === 5 ? 54 : 68, lat = R.w[i] / 2 + 1.3, type = k <= 4 ? 0 : k === 5 ? 1 : 2, a0 = off[i];
      let s = (0.15 + 0.7 * hash2(Math.round(xy[2 * a0] * 3), Math.round(xy[2 * a0 + 1] * 3))) * sp;
      let side = hash2(Math.round(xy[2 * a0]), Math.round(xy[2 * a0 + 1]) + 7) < 0.5 ? 1 : -1;
      for (let q = off[i]; q < off[i + 1] - 1; q++) {
        const ax = xy[2 * q], ay = xy[2 * q + 1], bx = xy[2 * q + 2], by = xy[2 * q + 3], L = Math.hypot(bx - ax, by - ay);
        if (L < 0.01) continue;
        const ux = (bx - ax) / L, uy = (by - ay) / L;
        while (s < L) {
          const px = ax + ux * s, py = ay + uy * s, lx = px + uy * lat * side, ly = py - ux * lat * side;
          if (inside(lx, ly)) {
            const c = codeAt(lx, ly);
            if (c !== G.asphalt && c !== G.motorway && c !== G.crossing && c !== G.water) {
              out.push(lx, ly, terrainAt(D.Z, x0, y0, lx, ly), type);
              pool(px + uy * (lat - 3.4) * side, py - ux * (lat - 3.4) * side, type === 0 ? 7.5 : 5.5);
              nl++;
            }
          }
          s += sp;
          if (k <= 4) side = -side;       // main streets are lit from both kerbs, staggered
        }
        s -= L;
      }
    }
    // signals: a vertex shared by two streets that cross, one of them secondary or bigger
    const nodes = new Map();
    for (let i = 0; i < (R.n || 0); i++) {
      const k = R.kind[i];
      if (k < 2 || k > 5 || (R.flags[i] & 6)) continue;
      for (let q = off[i]; q < off[i + 1]; q++) {
        const key = Math.round(xy[2 * q] * 2) * 2097152 + Math.round(xy[2 * q + 1] * 2);
        let e = nodes.get(key);
        if (!e) nodes.set(key, e = []);
        const q0 = Math.max(off[i], q - 1), q1 = Math.min(off[i + 1] - 1, q + 1);
        e.push(i, xy[2 * q1] - xy[2 * q0], xy[2 * q1 + 1] - xy[2 * q0 + 1], q);
      }
    }
    const sig = [];
    for (const e of nodes.values()) {
      if (e.length < 8 || sig.length >= 80) continue;
      let best = null;
      for (let a = 0; a < e.length && !best; a += 4) for (let b = a + 4; b < e.length; b += 4) {
        if (e[a] === e[b]) continue;
        const la = Math.hypot(e[a + 1], e[a + 2]), lb = Math.hypot(e[b + 1], e[b + 2]);
        if (la < 0.5 || lb < 0.5) continue;
        if (Math.abs(e[a + 1] * e[b + 2] - e[a + 2] * e[b + 1]) / (la * lb) > 0.55 && Math.min(R.kind[e[a]], R.kind[e[b]]) <= 4) { best = [a, b, la, lb]; break; }
      }
      if (!best) continue;
      const [a, b, la, lb] = best, q = e[a + 3], vx = xy[2 * q], vy = xy[2 * q + 1];
      const d1x = e[a + 1] / la, d1y = e[a + 2] / la, d2x = e[b + 1] / lb, d2y = e[b + 2] / lb, w1 = R.w[e[a]] / 2 + 1.5, w2 = R.w[e[b]] / 2 + 1.5;
      for (const sg of [1, -1]) {
        const sx = vx + sg * (d1x * w2 + d2x * w1), sy = vy + sg * (d1y * w2 + d2y * w1);
        if (!inside(sx, sy)) continue;
        let near = false;
        for (let k = 0; k < sig.length; k += 2) if (Math.abs(sig[k] - sx) + Math.abs(sig[k + 1] - sy) < 9) { near = true; break; }
        if (near) continue;
        sig.push(sx, sy);
        out.push(sx, sy, terrainAt(D.Z, x0, y0, sx, sy), 3);
      }
    }
    // goalposts, goals and hoops from the pitches painted on this tile (kinds 4, 5, 6)
    for (let k = 0; k < furn.length; k += 4) if (inside(furn[k], furn[k + 1])) out.push(furn[k], furn[k + 1], terrainAt(D.Z, x0, y0, furn[k], furn[k + 1]), furn[k + 2]);
    return Float32Array.from(out);
  }

  /* ------------------------------------------------------------ ground painting */
  function paintGround(D, x0, y0, fillCode) {
    const g = new Uint8Array(GN * GN);
    furn = [];
    g.fill(fillCode);
    const Z = D.Z;
    if (Z.water) {
      const n = Z.n, cs = Z.step / GRES;
      for (let j = 0; j < n - 1; j++) for (let i = 0; i < n - 1; i++) {
        const w00 = Z.water[j * n + i], w10 = Z.water[j * n + i + 1], w01 = Z.water[(j + 1) * n + i], w11 = Z.water[(j + 1) * n + i + 1];
        const sum = w00 + w10 + w01 + w11;
        if (!sum) continue;
        const px0 = Math.round(i * cs), px1 = Math.min(GN, Math.round((i + 1) * cs)), py0 = Math.round(j * cs), py1 = Math.min(GN, Math.round((j + 1) * cs));
        for (let py = py0; py < py1; py++) {
          const fy = (py + 0.5 - j * cs) / cs;
          for (let px = px0; px < px1; px++) {
            if (sum < 4) {
              const fx = (px + 0.5 - i * cs) / cs;
              if ((w00 * (1 - fx) + w10 * fx) * (1 - fy) + (w01 * (1 - fx) + w11 * fx) * fy < 0.5) continue;
            }
            g[py * GN + px] = G.water;
          }
        }
      }
    }
    // areas, already in paint order
    const A = D.A;
    if (A.n) {
      let r = 0, v = 0;
      for (let i = 0; i < A.n; i++) {
        const rings = [];
        for (let k = 0; k < A.ringCount[i]; k++) { const m = A.ringSize[r++]; rings.push([v, m]); v += m; }
        if (A.kind[i] >= AK_TENNIS && A.kind[i] <= AK_HORSE) paintSport(g, A.xy, rings, x0, y0, A.kind[i], D);
        else fillPoly(g, A.xy, rings, x0, y0, AK2G[A.kind[i]] || G.grass);
      }
    }
    const R = D.R;
    if (!R.n) return g;
    const pts = (i) => {
      let o = 0; for (let k = 0; k < i; k++) o += R.npts[k];
      return o;
    };
    const off = new Uint32Array(R.n + 1);
    for (let i = 0; i < R.n; i++) off[i + 1] = off[i] + R.npts[i];
    const xy = R.xy;
    const stroke = (i, rad, val, pat, shift) => {
      let t = 0;
      for (let k = off[i]; k < off[i + 1] - 1; k++) {
        let pax = (xy[2 * k] - x0) / GRES, pay = (xy[2 * k + 1] - y0) / GRES, pbx = (xy[2 * k + 2] - x0) / GRES, pby = (xy[2 * k + 3] - y0) / GRES;
        const L = Math.hypot(pbx - pax, pby - pay);
        if (shift && L > 0) { const ox = (pby - pay) / L * shift, oy = -(pbx - pax) / L * shift; pax += ox; pay += oy; pbx += ox; pby += oy; }
        capsule(g, pax, pay, pbx, pby, rad, val, pat, t);
        t += L;
      }
    };
    const kind = R.kind, fl = R.flags, w = R.w;
    const isVeh = (k) => k >= 1 && k <= 9;
    // sidewalks under urban streets
    for (let i = 0; i < R.n; i++) {
      const k = kind[i];
      if (k >= 3 && k <= 8 && k !== 7 && !(fl[i] & 2) && !(fl[i] & 8)) stroke(i, (w[i] / 2 + 3.2) / GRES, G.sidewalk);
    }
    // rail beds
    for (let i = 0; i < R.n; i++) {
      const k = kind[i];
      if (k >= 30 && k <= 33 && !(fl[i] & 2)) stroke(i, (w[i] / 2 + 0.5) / GRES, G.ballast);
    }
    // paths and pedestrian ways
    for (let i = 0; i < R.n; i++) {
      const k = kind[i];
      if (k < 20 || k > 26 || k === 25 || (fl[i] & 2)) continue;
      const val = k === 20 ? G.plaza : k === 22 ? G.path : k === 23 ? G.cycle : k === 24 ? G.stair : G.sidewalk;
      stroke(i, Math.max(0.7, w[i] / 2 / GRES), val, k === 24 ? (tt) => ((tt * GRES) % 0.6 < 0.3 ? G.stair : G.sidewalk) : null);
    }
    // vehicle roads, minor first; bridges are left off the ground
    for (let k = 9; k >= 1; k--) {
      for (let i = 0; i < R.n; i++) {
        if (kind[i] !== k || (fl[i] & 2)) continue;
        const val = k === 9 ? G.track : k <= 2 ? G.motorway : G.asphalt;
        stroke(i, w[i] / 2 / GRES, val);
      }
    }
    // airport pavement
    for (let i = 0; i < R.n; i++) if (kind[i] === 40 || kind[i] === 41) stroke(i, w[i] / 2 / GRES, G.apron);
    // rails on top of the ballast
    for (let i = 0; i < R.n; i++) {
      const k = kind[i];
      if (k < 30 || k > 33 || (fl[i] & 2)) continue;
      stroke(i, 0.12 / GRES + 0.25, G.rail, null, 0.72 / GRES);
      stroke(i, 0.12 / GRES + 0.25, G.rail, null, -0.72 / GRES);
    }
    // markings
    for (let i = 0; i < R.n; i++) {
      const k = kind[i];
      if (!isVeh(k) || (fl[i] & 2) || k >= 6) continue;
      const W = w[i];
      if (!(fl[i] & 1)) {
        if (W >= 8 && k <= 4) stroke(i, 0.85, G.yellow);
        else if (W >= 7) stroke(i, 0.75, G.yellow, (tt) => ((tt * GRES) % 12 < 3 ? G.yellow : 255));
      } else if (W >= 6.5) {
        const nl = Math.max(2, Math.round(W / 3.6));
        for (let q = 1; q < nl; q++) {
          const o = (-W / 2 + q * W / nl) / GRES;
          stroke(i, 0.7, G.white, (tt) => ((tt * GRES) % 12 < 3 ? G.white : 255), o);
        }
      }
    }
    for (let i = 0; i < R.n; i++) if (kind[i] === 40) stroke(i, 0.9, G.white, (tt) => ((tt * GRES) % 60 < 36 ? G.white : 255));
    // crosswalks: bars across the walking line
    for (let i = 0; i < R.n; i++) {
      if (kind[i] !== 25 || (fl[i] & 2)) continue;
      stroke(i, Math.max(1.5, w[i] / 2 / GRES), G.crossing, (tt) => ((tt * GRES) % 2 < 1 ? G.crossing : G.asphalt));
    }
    return g;
  }

  /* ------------------------------------------------------------ sports
     OSM says what is played on a pitch; the lines are laid out from the outline's own shape: the smallest
     rectangle around it gives the long axis, the centre and the size. Lengths are metres along (u) and
     across (v) the pitch. */
  function pitchBox(xy, s, m) {
    // convex hull (monotone chain), then the smallest rectangle on one of its edges
    const pts = [];
    for (let k = s; k < s + m; k++) pts.push([xy[2 * k], xy[2 * k + 1]]);
    pts.sort((a, b) => a[0] - b[0] || a[1] - b[1]);
    const cross = (o, a, b) => (a[0] - o[0]) * (b[1] - o[1]) - (a[1] - o[1]) * (b[0] - o[0]), H = [];
    for (const p of pts) { while (H.length >= 2 && cross(H[H.length - 2], H[H.length - 1], p) <= 0) H.pop(); H.push(p); }
    const lo = H.length + 1;
    for (let k = pts.length - 2; k >= 0; k--) { const p = pts[k]; while (H.length >= lo && cross(H[H.length - 2], H[H.length - 1], p) <= 0) H.pop(); H.push(p); }
    H.pop();
    if (H.length < 3) return null;
    let best = null;
    for (let k = 0; k < H.length; k++) {
      const a = H[k], b = H[(k + 1) % H.length], L = Math.hypot(b[0] - a[0], b[1] - a[1]);
      if (L < 0.01) continue;
      const ux = (b[0] - a[0]) / L, uy = (b[1] - a[1]) / L;
      let u0 = 1e9, u1 = -1e9, v0 = 1e9, v1 = -1e9;
      for (const p of H) { const u = (p[0] - a[0]) * ux + (p[1] - a[1]) * uy, w = -(p[0] - a[0]) * uy + (p[1] - a[1]) * ux; if (u < u0) u0 = u; if (u > u1) u1 = u; if (w < v0) v0 = w; if (w > v1) v1 = w; }
      const ar = (u1 - u0) * (v1 - v0);
      if (!best || ar < best.ar) best = {ar, ux, uy, cx: a[0] + ux * (u0 + u1) / 2 - uy * (v0 + v1) / 2, cy: a[1] + uy * (u0 + u1) / 2 + ux * (v0 + v1) / 2, L: u1 - u0, W: v1 - v0};
    }
    if (!best) return null;
    if (best.W > best.L) { const t = best.L; best.L = best.W; best.W = t; const ux = best.ux; best.ux = -best.uy; best.uy = ux; }
    best.hull = H;
    return best;
  }
  function paintSport(g, xy, rings, x0, y0, kind, D) {
    const [s, m] = rings[0];
    if (kind === AK_TRACK || kind === AK_HORSE) {
      // an oval: a band along the outline, with its edge lines; a short straight is just filled
      let per = 0;
      for (let k = 0; k < m; k++) { const a = s + k, b = s + (k + 1) % m; per += Math.hypot(xy[2 * b] - xy[2 * a], xy[2 * b + 1] - xy[2 * a + 1]); }
      if (per < 200) { fillPoly(g, xy, rings, x0, y0, kind === AK_HORSE ? G.dirt : G.tartan); return; }
      const half = kind === AK_HORSE ? 11 : 4.9, col = kind === AK_HORSE ? G.dirt : G.tartan;
      const ring = (rad, val, shift) => {
        for (let k = 0; k < m; k++) {
          const a = s + k, b = s + (k + 1) % m;
          let ax = (xy[2 * a] - x0) / GRES, ay = (xy[2 * a + 1] - y0) / GRES, bx = (xy[2 * b] - x0) / GRES, by = (xy[2 * b + 1] - y0) / GRES;
          const L = Math.hypot(bx - ax, by - ay);
          if (shift && L > 0) { const ox = (by - ay) / L * shift, oy = -(bx - ax) / L * shift; ax += ox; ay += oy; bx += ox; by += oy; }
          capsule(g, ax, ay, bx, by, rad, val, null, 0);
        }
      };
      ring(half / GRES, col, 0);
      ring(0.6, G.white, half / GRES); ring(0.6, G.white, -half / GRES);
      if (kind === AK_TRACK) { ring(0.45, G.white, half / GRES / 3); ring(0.45, G.white, -half / GRES / 3); }
      return;
    }
    const B = pitchBox(xy, s, m);
    const base = AK2G[kind];
    if (!B || B.L < 8) { fillPoly(g, xy, rings, x0, y0, base); return; }
    const {ux, uy, cx, cy, L, W} = B;
    // mown stripes on the grass pitches, bands across the long axis
    const band = kind === AK_FOOTBALL ? 9.144 : kind === AK_SOCCER ? 5.5 : 0;
    fillPoly(g, xy, rings, x0, y0, base, band ? (px, py) => {
      const u = ((px + 0.5) * GRES + x0 - cx) * ux + ((py + 0.5) * GRES + y0 - cy) * uy;
      return (Math.floor((u + 500) / band) & 1) ? G.golf : G.pitch;
    } : null);
    // u, v (metres from the centre, along and across) -> raster cells
    const X = (u, v) => (cx + u * ux - v * uy - x0) / GRES, Y = (u, v) => (cy + u * uy + v * ux - y0) / GRES;
    const ln = (u0, v0, u1, v1, val, rad) => capsule(g, X(u0, v0), Y(u0, v0), X(u1, v1), Y(u1, v1), rad || 0.55, val === undefined ? G.white : val, null, 0);
    const rect = (u0, v0, u1, v1, val, rad) => { ln(u0, v0, u1, v0, val, rad); ln(u1, v0, u1, v1, val, rad); ln(u1, v1, u0, v1, val, rad); ln(u0, v1, u0, v0, val, rad); };
    const box = (u0, v0, u1, v1, val) => {       // a filled rectangle
      const q = new Float64Array([cx + u0 * ux - v0 * uy, cy + u0 * uy + v0 * ux, cx + u1 * ux - v0 * uy, cy + u1 * uy + v0 * ux, cx + u1 * ux - v1 * uy, cy + u1 * uy + v1 * ux, cx + u0 * ux - v1 * uy, cy + u0 * uy + v1 * ux]);
      fillPoly(g, q, [[0, 4]], x0, y0, val);
    };
    const arc = (uc, vc, r, a0, a1, val) => { const n = Math.max(6, Math.round(Math.abs(a1 - a0) * r / 1.2)); for (let k = 0; k < n; k++) { const p = a0 + (a1 - a0) * k / n, q = a0 + (a1 - a0) * (k + 1) / n; ln(uc + r * Math.cos(p), vc + r * Math.sin(p), uc + r * Math.cos(q), vc + r * Math.sin(q), val); } };
    const disc = (uc, vc, r, val, over) => {
      const gx = X(uc, vc), gy = Y(uc, vc), rr = r / GRES;
      for (let y = Math.max(0, Math.ceil(gy - rr)); y <= Math.min(GN - 1, Math.floor(gy + rr)); y++) {
        const dx = Math.sqrt(rr * rr - (y - gy) * (y - gy));
        for (let x = Math.max(0, Math.ceil(gx - dx)); x <= Math.min(GN - 1, Math.floor(gx + dx)); x++) { const c = g[y * GN + x]; if (over === undefined || c === G.pitch || c === G.golf || c === over) g[y * GN + x] = val; }
      }
    };
    if (kind === AK_SOCCER) {
      const k = Math.min(1, L / 100, W / 62), hl = Math.min(L / 2 - 1.2, 52.5), hw = Math.min(W / 2 - 1.2, 34);
      rect(-hl, -hw, hl, hw);
      ln(0, -hw, 0, hw);
      if (L > 45) arc(0, 0, 9.15 * k, 0, 2 * Math.PI);
      for (const sg of [-1, 1]) {
        rect(sg * hl, -20.15 * k, sg * (hl - 16.5 * k), 20.15 * k);
        rect(sg * hl, -9.16 * k, sg * (hl - 5.5 * k), 9.16 * k);
        if (L > 60) furn.push(cx + sg * hl * ux, cy + sg * hl * uy, 5, Math.atan2(uy, ux));       // a goal
      }
    } else if (kind === AK_FOOTBALL) {
      const hl = Math.min(L / 2 - 1, 54.86), hw = Math.min(W / 2 - 1, 24.4), gl = hl - 9.144;
      box(-hl, -hw, -gl, hw, G.wood); box(gl, -hw, hl, hw, G.wood);          // end zones
      rect(-hl, -hw, hl, hw, G.white, 0.7);
      for (let u = -gl; u <= gl + 0.01; u += 4.572) ln(u, -hw, u, hw, G.white, Math.abs(u) < 0.1 || Math.abs(Math.abs(u) - gl) < 0.1 ? 0.7 : 0.45);
      for (const sg of [-1, 1]) furn.push(cx + sg * hl * ux, cy + sg * hl * uy, 4, Math.atan2(uy, ux));          // goalposts
    } else if (kind === AK_TENNIS) {
      // one court, a row of courts side by side, or rows of them
      const courts = [];
      if (L / W > 1.5 && W < 26) courts.push([0, 0, 0]);
      else {
        const acrossV = W >= 30 || L < 30, len = acrossV ? W : L, wide = acrossV ? L : W;
        const rows = Math.max(1, Math.round(len / 36.6)), n = Math.max(1, Math.round(wide / 18.3));
        for (let rw = 0; rw < rows; rw++) for (let q = 0; q < n; q++) {
          const a = (q + 0.5) * wide / n - wide / 2, b = (rw + 0.5) * len / rows - len / 2;
          courts.push(acrossV ? [a, b, 1] : [b, a, 0]);
        }
      }
      for (const [uc, vc, turn] of courts.slice(0, 40)) {
        // the court's own axes: along its length (p) and across (q)
        const P = (p, q) => turn ? [uc + q, vc + p] : [uc + p, vc + q];
        const seg = (p0, q0, p1, q1, val) => { const a = P(p0, q0), b = P(p1, q1); ln(a[0], a[1], b[0], b[1], val, 0.5); };
        const a = P(-11.885, -5.485), b = P(11.885, 5.485);
        box(Math.min(a[0], b[0]), Math.min(a[1], b[1]), Math.max(a[0], b[0]), Math.max(a[1], b[1]), G.court);
        seg(-11.885, -5.485, 11.885, -5.485); seg(-11.885, 5.485, 11.885, 5.485); seg(-11.885, -5.485, -11.885, 5.485); seg(11.885, -5.485, 11.885, 5.485);
        seg(-11.885, -4.115, 11.885, -4.115); seg(-11.885, 4.115, 11.885, 4.115);
        seg(-6.4, -4.115, -6.4, 4.115); seg(6.4, -4.115, 6.4, 4.115); seg(-6.4, 0, 6.4, 0);
        seg(0, -5.9, 0, 5.9, G.rail);
      }
    } else if (kind === AK_BASKET) {
      const full = L >= 24 && L <= 36 && W >= 11 && W <= 22, half = !full && L >= 11 && L <= 20 && W >= 9 && W <= 18;
      if (full || half) {
        const hl = full ? Math.min(L / 2 - 0.4, 14.3) : L / 2 - 0.4, hw = Math.min(W / 2 - 0.4, 7.6);
        rect(-hl, -hw, hl, hw);
        if (full) { ln(0, -hw, 0, hw); arc(0, 0, 1.8, 0, 2 * Math.PI); }
        for (const sg of full ? [-1, 1] : [1]) {
          box(sg * hl, -2.45, sg * (hl - 5.8), 2.45, G.court);
          rect(sg * hl, -2.45, sg * (hl - 5.8), 2.45);
          arc(sg * (hl - 5.8), 0, 1.8, sg > 0 ? Math.PI / 2 : -Math.PI / 2, sg > 0 ? 1.5 * Math.PI : Math.PI / 2);
          if (hw > 6.9) arc(sg * (hl - 1.575), 0, 6.75, sg > 0 ? Math.PI * 0.62 : -Math.PI * 0.38, sg > 0 ? Math.PI * 1.38 : Math.PI * 0.38);
          furn.push(cx + sg * (hl - 1.2) * ux, cy + sg * (hl - 1.2) * uy, 6, 0);       // a hoop
        }
      }
    } else if (kind === AK_BASEBALL) {
      // home plate is the sharp corner of the fan, where the two long foul lines meet
      const H = B.hull, n = H.length;
      let home = null, hv = 0;
      for (let k = 0; k < n; k++) {
        const p = H[k], a = H[(k + n - 1) % n], b = H[(k + 1) % n];
        const ax = a[0] - p[0], ay = a[1] - p[1], bx = b[0] - p[0], by = b[1] - p[1], la = Math.hypot(ax, ay), lb = Math.hypot(bx, by);
        if (la < 18 || lb < 18) continue;
        const cs = (ax * bx + ay * by) / (la * lb);
        if (cs < -0.45 || cs > 0.5) continue;                     // between 60 and 117 degrees
        const val = Math.min(la, lb);
        if (val > hv) { hv = val; home = {x: p[0], y: p[1], ax: ax / la, ay: ay / la, bx: bx / lb, by: by / lb, la, lb}; }
      }
      if (home) {
        const dx = home.ax + home.bx, dy = home.ay + home.by, dl = Math.hypot(dx, dy) || 1, k = Math.max(0.55, Math.min(1.05, hv / 100));
        // work in the fan's own frame: p along the line to centre field, q across
        const fx = dx / dl, fy = dy / dl;
        const FX = (p, q) => (home.x + p * fx - q * fy - x0) / GRES, FY = (p, q) => (home.y + p * fy + q * fx - y0) / GRES;
        const fdisc = (p, q, r, val) => {
          const gx = FX(p, q), gy = FY(p, q), rr = r / GRES;
          for (let y = Math.max(0, Math.ceil(gy - rr)); y <= Math.min(GN - 1, Math.floor(gy + rr)); y++) {
            const ddx = Math.sqrt(rr * rr - (y - gy) * (y - gy));
            for (let x = Math.max(0, Math.ceil(gx - ddx)); x <= Math.min(GN - 1, Math.floor(gx + ddx)); x++) { const c = g[y * GN + x]; if (c === G.pitch || c === G.dirt) g[y * GN + x] = val; }
          }
        };
        fdisc(18.4 * k, 0, 29 * k, G.dirt);                      // the infield skin
        // the grass inside the diamond: a square on its corner, a little inside the base paths
        const d0 = 3.2 * k, d1 = 38.8 * k - 3.2 * k, mid = (d0 + d1) / 2, hd = (d1 - d0) / 2;
        const q = new Float64Array([home.x + d0 * fx, home.y + d0 * fy, home.x + mid * fx - hd * fy, home.y + mid * fy + hd * fx,
          home.x + d1 * fx, home.y + d1 * fy, home.x + mid * fx + hd * fy, home.y + mid * fy - hd * fx]);
        fillPoly(g, q, [[0, 4]], x0, y0, G.pitch);
        fdisc(18.4 * k, 0, 2.7 * k, G.dirt); fdisc(0, 0, 3.9 * k, G.dirt);
        for (const [vx, vy, len] of [[home.ax, home.ay, home.la], [home.bx, home.by, home.lb]])
          capsule(g, (home.x - x0) / GRES, (home.y - y0) / GRES, (home.x + vx * len - x0) / GRES, (home.y + vy * len - y0) / GRES, 0.5, G.white, null, 0);
      }
    }
  }
  let furn = [];           // posts, goals and hoops found while painting pitches: x, y, kind, facing

  /* thick line with round caps; pat(t) maps distance along the line (px) to a code or 255 for skip */
  function capsule(g, ax, ay, bx, by, rad, val, pat, t0) {
    const ex = bx - ax, ey = by - ay, L2 = ex * ex + ey * ey, L = Math.sqrt(L2);
    const ylo = Math.max(0, Math.floor(Math.min(ay, by) - rad)), yhi = Math.min(GN - 1, Math.ceil(Math.max(ay, by) + rad));
    if (ylo > yhi) return;
    const nxp = L ? -ey / L * rad : 0, nyp = L ? ex / L * rad : 0;
    const qx = [ax + nxp, bx + nxp, bx - nxp, ax - nxp], qy = [ay + nyp, by + nyp, by - nyp, ay - nyp];
    const r2 = rad * rad;
    for (let y = ylo; y <= yhi; y++) {
      const yc = y + 0.5;
      let xl = Infinity, xr = -Infinity, d = yc - ay;
      if (d * d <= r2) { const s = Math.sqrt(r2 - d * d); if (ax - s < xl) xl = ax - s; if (ax + s > xr) xr = ax + s; }
      d = yc - by;
      if (d * d <= r2) { const s = Math.sqrt(r2 - d * d); if (bx - s < xl) xl = bx - s; if (bx + s > xr) xr = bx + s; }
      if (L > 1e-6) {
        for (let e = 0; e < 4; e++) {
          const y1 = qy[e], y2 = qy[(e + 1) & 3];
          if ((y1 - yc) * (y2 - yc) > 0 || y1 === y2) continue;
          const x = qx[e] + (yc - y1) * (qx[(e + 1) & 3] - qx[e]) / (y2 - y1);
          if (x < xl) xl = x; if (x > xr) xr = x;
        }
      }
      if (xl > xr) continue;
      const xa = Math.max(0, Math.ceil(xl - 0.5)), xb = Math.min(GN - 1, Math.floor(xr - 0.5));
      if (xa > xb) continue;
      const row = y * GN;
      if (!pat) { g.fill(val, row + xa, row + xb + 1); continue; }
      for (let x = xa; x <= xb; x++) {
        const tt = L ? ((x + 0.5 - ax) * ex + (yc - ay) * ey) / L + t0 : t0;
        const v = pat(tt);
        if (v !== 255) g[row + x] = v;
      }
    }
  }

  /* even-odd scanline fill; rings are [startVertex, count] into xy (absolute local metres) */
  function fillPoly(g, xy, rings, x0, y0, val, pat) {
    let ylo = Infinity, yhi = -Infinity;
    for (const [s, m] of rings) for (let k = s; k < s + m; k++) { const y = (xy[2 * k + 1] - y0) / GRES; if (y < ylo) ylo = y; if (y > yhi) yhi = y; }
    ylo = Math.max(0, Math.floor(ylo)); yhi = Math.min(GN - 1, Math.ceil(yhi));
    const xs = [];
    for (let y = ylo; y <= yhi; y++) {
      const yc = y + 0.5;
      xs.length = 0;
      for (const [s, m] of rings) {
        for (let k = 0; k < m; k++) {
          const a = s + k, b = s + (k + 1) % m;
          const y1 = (xy[2 * a + 1] - y0) / GRES, y2 = (xy[2 * b + 1] - y0) / GRES;
          if ((y1 <= yc) === (y2 <= yc)) continue;
          const x1 = (xy[2 * a] - x0) / GRES, x2 = (xy[2 * b] - x0) / GRES;
          xs.push(x1 + (yc - y1) * (x2 - x1) / (y2 - y1));
        }
      }
      xs.sort((p, q) => p - q);
      for (let k = 0; k + 1 < xs.length; k += 2) {
        const xa = Math.max(0, Math.ceil(xs[k] - 0.5)), xb = Math.min(GN - 1, Math.floor(xs[k + 1] - 0.5));
        if (xa > xb) continue;
        if (pat) for (let x = xa; x <= xb; x++) g[y * GN + x] = pat(x, y); else g.fill(val, y * GN + xa, y * GN + xb + 1);
      }
    }
  }

  /* ------------------------------------------------------------ far terrain + skyline */
  function decodeMED(R, nx, ny, out) {
    for (let j = 0; j < ny; j++) for (let i = 0; i < nx; i++) {
      let pr;
      if (!i && !j) pr = 0;
      else if (!j) pr = out[i - 1];
      else if (!i) pr = out[(j - 1) * nx];
      else {
        const a = out[j * nx + i - 1], b = out[(j - 1) * nx + i], c = out[(j - 1) * nx + i - 1];
        const mx = a > b ? a : b, mn = a < b ? a : b;
        pr = c >= mx ? mn : c <= mn ? mx : a + b - c;
      }
      out[j * nx + i] = pr + R.vs();
    }
  }
  async function loadFar() {
    const u8 = await gunzip(await fetchBytes(manifest.far.file, 'horizon'));
    const dv = new DataView(u8.buffer, u8.byteOffset, u8.byteLength);
    const nx = dv.getUint16(4, true), ny = dv.getUint16(6, true);
    const fx0 = dv.getFloat32(8, true), fy0 = dv.getFloat32(12, true), step = dv.getFloat32(16, true);
    const R = reader(u8); R.p = 20;
    const z = new Int16Array(nx * ny);
    decodeMED(R, nx, ny, z);
    const nb = (nx * ny + 7) >> 3, bits = R.bytes(nb);
    const cover = R.bytes(nx * ny).slice();
    for (let k = 0; k < nx * ny; k++) if (bits[k >> 3] >> (k & 7) & 1) cover[k] = 0;
    post({t: 'far', nx, ny, x0: fx0, y0: fy0, step, z, cover}, [z.buffer, cover.buffer]);
  }
  async function loadSkyline() {
    const u8 = await gunzip(await fetchBytes(manifest.skyline.file, 'skyline'));
    const R = reader(u8); R.p = 4;
    const n = new DataView(u8.buffer, u8.byteOffset).getUint32(4, true); R.p = 8;
    const rs = R.vuN(n, new Uint32Array(n)), h = R.vuN(n, new Float32Array(n)), mh = R.vuN(n, new Float32Array(n));
    const bs = new Float32Array(n);
    let acc = 0; for (let i = 0; i < n; i++) { acc += R.vs(); bs[i] = acc / 10; h[i] /= 10; mh[i] /= 10; }
    const sst = new Uint8Array(n), scol = new Int32Array(n);
    if (manifest.format >= 2) { for (let i = 0; i < n; i++) sst[i] = R.vu(); for (let i = 0; i < n; i++) scol[i] = R.vu(); }
    let nv = 0; for (let i = 0; i < n; i++) nv += rs[i];
    const xy = new Float64Array(nv * 2);
    let x = 0, y = 0;
    for (let k = 0; k < nv; k++) { x += R.vs(); y += R.vs(); xy[2 * k] = x / 10; xy[2 * k + 1] = y / 10; }
    // segments + 250 m grid
    const ax = new Float32Array(nv), ay = new Float32Array(nv), bx = new Float32Array(nv), by = new Float32Array(nv), nxs = new Float32Array(nv), nys = new Float32Array(nv), sb = new Int32Array(nv);
    let s = 0, v = 0;
    for (let i = 0; i < n; i++) {
      const m = rs[i];
      let ar = 0;
      for (let q = 0; q < m; q++) { const a = v + q, b = v + (q + 1) % m; ar += xy[2 * a] * xy[2 * b + 1] - xy[2 * b] * xy[2 * a + 1]; }
      for (let q = 0; q < m; q++) {
        let a = v + q, b = v + (q + 1) % m;
        if (ar < 0) { const t = a; a = b; b = t; }
        const L = Math.hypot(xy[2 * b] - xy[2 * a], xy[2 * b + 1] - xy[2 * a + 1]);
        if (L < 0.2) continue;
        ax[s] = xy[2 * a]; ay[s] = xy[2 * a + 1]; bx[s] = xy[2 * b]; by[s] = xy[2 * b + 1];
        nxs[s] = (by[s] - ay[s]) / L; nys[s] = -(bx[s] - ax[s]) / L; sb[s] = i; s++;
      }
      v += m;
    }
    const SC = 250, gw = Math.ceil(NTX * TILE / SC), gh = Math.ceil(NTY * TILE / SC), cnt = new Int32Array(gw * gh + 1), lst = [];
    for (let i = 0; i < s; i++) {
      const c0 = Math.max(0, Math.floor(Math.min(ax[i], bx[i]) / SC)), c1 = Math.min(gw - 1, Math.floor(Math.max(ax[i], bx[i]) / SC));
      const r0 = Math.max(0, Math.floor(Math.min(ay[i], by[i]) / SC)), r1 = Math.min(gh - 1, Math.floor(Math.max(ay[i], by[i]) / SC));
      for (let r = r0; r <= r1; r++) for (let c = c0; c <= c1; c++) { lst.push(r * gw + c, i); cnt[r * gw + c + 1]++; }
    }
    for (let k = 1; k < cnt.length; k++) cnt[k] += cnt[k - 1];
    const gi = new Int32Array(lst.length / 2), fl = cnt.slice(0, gw * gh);
    for (let k = 0; k < lst.length; k += 2) gi[fl[lst[k]]++] = lst[k + 1];
    const sky = {n, h, mh, base: bs, sty: sst, col: scol, ns: s, ax, ay, bx, by, nx: nxs, ny: nys, sb, gw, gh, cell: SC, gs: cnt, gi};
    post({t: 'sky', sky}, [h.buffer, mh.buffer, bs.buffer, sst.buffer, scol.buffer, ax.buffer, ay.buffer, bx.buffer, by.buffer, nxs.buffer, nys.buffer, sb.buffer, cnt.buffer, gi.buffer]);
  }

  /* Far buildings (pipeline/farblds.py): boxes past the full map, gridded like the skyline. Each cell lists its
     boxes by how far they are drawn (reach = 400 / r, at most 16 km), longest first, so the renderer stops reading a
     cell at the first box that does not reach it. Asked for by the page once the first view is up. */
  async function loadFarb() {
    if (!manifest.farb) { post({t: 'farb', fb: null, msg: 'not in this build'}); return; }
    const u8 = await gunzip(await fetchBytes(manifest.farb.file, 'far buildings'));
    if (u8[0] !== 68 || u8[1] !== 86 || u8[2] !== 66) throw new Error('not a far-buildings file');
    const n = new DataView(u8.buffer, u8.byteOffset).getUint32(4, true);
    const R = reader(u8); R.p = 8;
    let cx = new Float32Array(n), cy = new Float32Array(n), hu = new Float32Array(n), hv = new Float32Array(n), cs = new Float32Array(n), sn = new Float32Array(n);
    let h = new Float32Array(n), base = new Float32Array(n), reach = new Float32Array(n), wall = new Int32Array(n), roof = new Int32Array(n);
    let x = 0, y = 0;
    for (let i = 0; i < n; i++) { x += R.vs(); y += R.vs(); cx[i] = x; cy[i] = y; }
    for (let i = 0; i < n; i++) hu[i] = R.vu() / 2;
    for (let i = 0; i < n; i++) hv[i] = R.vu() / 2;
    const ang = R.bytes(n);
    for (let i = 0; i < n; i++) { const a = ang[i] / 256 * Math.PI; cs[i] = Math.cos(a); sn[i] = Math.sin(a); }
    for (let i = 0; i < n; i++) h[i] = R.vu() / 10;
    let acc = 0; for (let i = 0; i < n; i++) { acc += R.vs(); base[i] = acc / 10; }
    let rb = R.bytes(n).slice();
    for (let i = 0; i < n; i++) reach[i] = Math.min(16000, 400 * 1280 / (rb[i] + 0.5));
    let yr = R.bytes(n).slice();
    const c8 = (v) => ((v >> 8 & 15) * 17) << 16 | ((v >> 4 & 15) * 17) << 8 | (v & 15) * 17;
    for (let i = 0; i < n; i++) wall[i] = c8(R.vu());
    for (let i = 0; i < n; i++) roof[i] = c8(R.vu());
    const SC = 250, gw = Math.ceil(NTX * TILE / SC), gh = Math.ceil(NTY * TILE / SC), gs = new Int32Array(gw * gh + 1);
    const byRank = () => {      // box numbers by r, smallest first (longest reach)
      const bc = new Int32Array(257), o = new Int32Array(n);
      for (let i = 0; i < n; i++) bc[rb[i] + 1]++;
      for (let k = 1; k < 257; k++) bc[k] += bc[k - 1];
      for (let i = 0; i < n; i++) o[bc[rb[i]]++] = i;
      return o;
    };
    // number the boxes cell by cell (the cell of each one's centre), by r within a cell: a ray then reads a cell's
    // boxes from one stretch of memory instead of all over the county
    {
      const o = byRank(), pc = new Int32Array(n), cc = new Int32Array(gw * gh + 1), ord = new Int32Array(n);
      for (let i = 0; i < n; i++) pc[i] = Math.min(gh - 1, Math.max(0, Math.floor(cy[i] / SC))) * gw + Math.min(gw - 1, Math.max(0, Math.floor(cx[i] / SC)));
      for (let i = 0; i < n; i++) cc[pc[i] + 1]++;
      for (let k = 1; k < cc.length; k++) cc[k] += cc[k - 1];
      for (let k = 0; k < n; k++) { const i = o[k]; ord[cc[pc[i]]++] = i; }
      const perm = (A) => { const B = new A.constructor(n); for (let k = 0; k < n; k++) B[k] = A[ord[k]]; return B; };
      cx = perm(cx); cy = perm(cy); hu = perm(hu); hv = perm(hv); cs = perm(cs); sn = perm(sn); h = perm(h); base = perm(base);
      reach = perm(reach); wall = perm(wall); roof = perm(roof); rb = perm(rb); yr = perm(yr);
    }
    // then into the 250 m cells each box's bounds touch, by r, so each cell's list runs from the longest reach down
    const order = byRank();
    const span = (i, f) => {
      const ex = Math.abs(hu[i] * cs[i]) + Math.abs(hv[i] * sn[i]), ey = Math.abs(hu[i] * sn[i]) + Math.abs(hv[i] * cs[i]);
      const c0 = Math.max(0, Math.floor((cx[i] - ex) / SC)), c1 = Math.min(gw - 1, Math.floor((cx[i] + ex) / SC));
      const r0 = Math.max(0, Math.floor((cy[i] - ey) / SC)), r1 = Math.min(gh - 1, Math.floor((cy[i] + ey) / SC));
      for (let r = r0; r <= r1; r++) for (let c = c0; c <= c1; c++) f(r * gw + c);
    };
    for (let k = 0; k < n; k++) span(order[k], (cell) => { gs[cell + 1]++; });
    for (let k = 1; k < gs.length; k++) gs[k] += gs[k - 1];
    const gi = new Int32Array(gs[gw * gh]), fill = gs.slice(0, gw * gh);
    // each cell's highest roof, so a ray can pass a cell whose boxes all sit below what is still open on screen
    const top = new Float32Array(gw * gh).fill(-1e9), rad = new Float32Array(n);
    for (let k = 0; k < n; k++) { const i = order[k], z = base[i] + h[i]; span(i, (cell) => { gi[fill[cell]++] = i; if (z > top[cell]) top[cell] = z; }); }
    for (let i = 0; i < n; i++) rad[i] = Math.hypot(hu[i], hv[i]);
    const fb = {n, cx, cy, hu, hv, cs, sn, h, base, reach, yr, wall, roof, gw, gh, cell: SC, gs, gi, top, rad};
    post({t: 'farb', fb}, [cx.buffer, cy.buffer, hu.buffer, hv.buffer, cs.buffer, sn.buffer, h.buffer, base.buffer, reach.buffer, yr.buffer, wall.buffer, roof.buffer, gs.buffer, gi.buffer, top.buffer, rad.buffer]);
  }

  /* ------------------------------------------------------------ requests */
  const inflight = new Set();
  async function need(keys) {
    const byPack = new Map();
    for (const key of keys) {
      if (inflight.has(key)) continue;
      const tx = Math.floor(key / 65536), ty = key % 65536;
      const pi = tx >= 0 && ty >= 0 && tx < NTX && ty < NTY ? tileToPack[ty * NTX + tx] : -1;
      if (pi < 0) { post({t: 'void', key}); continue; }
      inflight.add(key);
      if (!byPack.has(pi)) byPack.set(pi, []);
      byPack.get(pi).push(key);
    }
    await Promise.all([...byPack].map(async ([pi, ks]) => {
      let pk;
      try { pk = await loadPack(pi); } catch (e) {
        for (const k of ks) { inflight.delete(k); post({t: 'fail', key: k, msg: String(e.message || e)}); }
        return;
      }
      for (const key of ks) {
        try {
          const ent = pk.index.get(key);
          if (!ent) { post({t: 'void', key}); continue; }
          const raw = await gunzip(pk.u8.subarray(ent[0], ent[0] + ent[1]));
          const D = decodeTile(raw);
          D.raw = ent[1];
          const {tile, transfer} = buildTile(D);
          tile.key = key;
          post({t: 'tile', tile}, transfer);
        } catch (e) {
          post({t: 'fail', key, msg: String(e && e.stack || e)});
        } finally { inflight.delete(key); }
      }
    }));
    trimPacks();
  }

  /* Overpass developer loader: features already projected to local metres, grouped per tile */
  function buildFromFeatures(m) {
    for (const f of m.tiles) {
      try {
        const {tile, transfer} = buildTile(f);
        tile.key = f.tx * 65536 + f.ty;
        tile.dev = true;
        post({t: 'tile', tile}, transfer);
      } catch (e) { post({t: 'fail', key: f.tx * 65536 + f.ty, msg: String(e && e.stack || e)}); }
    }
    post({t: 'devdone', n: m.tiles.length});
  }

  return function onmessage(m) {
    if (m.t === 'init') {
      base = m.base || '';
      manifest = m.manifest;
      NTX = manifest.grid[0]; NTY = manifest.grid[1];
      tileToPack = new Int16Array(NTX * NTY).fill(-1);
      manifest.packs.forEach(([x0, y0, s], pi) => {
        for (let y = y0; y < Math.min(NTY, y0 + s); y++) for (let x = x0; x < Math.min(NTX, x0 + s); x++) tileToPack[y * NTX + x] = pi;
      });
      post({t: 'ready', palette: PALETTE, codes: G});
      loadFar().catch(e => post({t: 'error', msg: 'Horizon terrain: ' + (e.message || e)}));
      loadSkyline().catch(e => post({t: 'error', msg: 'Skyline: ' + (e.message || e)}));
    } else if (m.t === 'need') {
      need(m.keys).catch(e => post({t: 'error', msg: String(e && e.stack || e)}));
    } else if (m.t === 'farb') {
      loadFarb().catch(e => post({t: 'farb', fb: null, msg: String(e && e.message || e)}));
    } else if (m.t === 'build') {
      buildFromFeatures(m);
    }
  };
}

if (typeof WorkerGlobalScope !== 'undefined' && self instanceof WorkerGlobalScope) {
  const h = DVWorker((msg, tr) => self.postMessage(msg, tr || []));
  self.onmessage = (e) => h(e.data);
} else {
  self.DVWorker = DVWorker;
}
})();
