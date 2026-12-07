/* DVRoute: walking directions over the county's streets and paths.

   A plain script with no imports; it defines one global, DVRoute. The page loads it the first time
   the player asks for directions.

     await DVRoute.load('d/route.wasm')          fetch and unpack the street graph (once; later calls return the same
                                                 promise). Also takes the bytes themselves, a Uint8Array or ArrayBuffer
     const r = DVRoute.find(x0, y0, x1, y1)      a route between two points in local metres, or null
       r.pts     [[x, y], ...]   the line to walk, along the streets, from the point on the network nearest
                                 (x0, y0) to the one nearest (x1, y1)
       r.length  metres along r.pts
       r.steps   [{name, d0, d1, turn}]: runs of one street name. d0..d1 are metres along the route; turn is
                 what you do at d0: 'start' for the first step, then 'left', 'right', 'slight left',
                 'slight right' or 'straight' (the street's name changes but you carry on). name is '' for
                 a path with no name. The last entry is {name, d0: length, d1: length, turn: 'arrive'}.
       r.gap     [metres from (x0, y0) to r.pts[0], metres from (x1, y1) to the last point]
     DVRoute.find(x0, y0, x1, y1, {maxSnap: 500})   null when an end is further than that from any street
     DVRoute.nearest(x, y)                       {x, y, d, name}: the nearest point on the network
     DVRoute.ready, DVRoute.info                 loaded yet; {nodes, edges, names, km, bytes, ms}

   Both ends snap to the nearest point on an edge, not to a node. The search is A* with the straight
   line to the destination as its estimate, over typed arrays that are allocated once and reused: a
   call allocates nothing the size of the graph, only the route it returns. It is exact: the route is
   the cheapest there is. One-way streets are walked both ways. Each edge costs its length times its
   class's factor (footways and sidewalks 1.00, residential 1.03, up to 1.45 for a trunk road), so a
   route prefers a sidewalk to the roadway and a side street to a highway, a little. The mainland,
   Catalina and San Clemente Island are separate pieces of the network: find() returns null between them.
   Street names are OpenStreetMap's, in full ("West Sunset Boulevard").

   The file (built by pipeline/routing.py, which says how the graph is made). It ships as every other
   binary file of the page does: gzipped, inside a WebAssembly module's custom section "dv". load()
   takes it wrapped or bare, gzipped or already inflated by the browser. Unwrapped and inflated,
   little-endian, varint = unsigned LEB128, svarint = zigzag varint:

     "DVG1"
     u32  nNodes   u32 nEdges   u32 nNames   u32 nShape     nShape = shape points in all edges together
     u16  unit_cm                                            coordinate unit in centimetres (100 = 1 m)
     u8   nClasses   u8 mtf                                  mtf = size of the recent-names list (64)
     i32  x0   i32 y0   u8 order                             the node grid: 256-unit tiles from (x0, y0) in units,
                                                             2^order tiles on a side
     u8   cost[nClasses]                                     cost factor x 100 per class
     names    nNames x {u8 shared, varint rest, rest bytes}  sorted by their UTF-8 bytes and front-coded: a name
                                                             is the first `shared` bytes of the name before it,
                                                             then `rest` bytes of its own. Name id 0 is "no name";
                                                             the table holds ids 1..nNames
     nodes, sorted by (tile, x, y), the tiles taken along a Hilbert curve; with tx, ty the tile's column
     and row and h = hilbert(tx, ty):
       varint key[nNodes]        h * 256 + (x - x0) mod 256, minus the previous node's key
       u8     yl[nNodes]         (y - y0) mod 256
                                 so x = x0 + 256 * tx + (key mod 256), y = y0 + 256 * ty + yl, in units
       u8     piece[nNodes]      which connected piece of the network the node is on: 0 the mainland, then
                                 the islands by size. No edge joins two pieces
     edges, sorted by (a, b) with a <= b (a and b are node indices):
       varint  own[nNodes]       how many edges have this node as their a (so a is never stored)
       varint  db[nEdges]        b - a for a node's first edge, then b minus the b of the edge before
       u8      cls[nEdges]       cost class, minus a guess, modulo nClasses. The guess for a named edge is the
                                 class the previous edge of that name had (0 the first time); for an unnamed
                                 edge it is the class of the previous unnamed edge (0 the first time)
       varint  name[nEdges]      0 = unnamed. Else a move-to-front code over the last `mtf` names used:
                                 1..mtf = that place in the list (1 = the name used most recently);
                                 mtf + id = name id, not in the list. Either way the name moves to the front,
                                 and the list drops its last entry when it is full
       varint  nPts[nEdges]      shape points between a and b (0 for a straight edge)
       svarint xy[2 * nShape]    dx, dy per shape point, measured from a guess: with p the point before (node a
                                 for the first), B node b and `left` the points still to come in this edge
                                 including this one, the guess is p + floor((B - p) / (left + 1)) per axis.
                                 The edge ends at node b, which is not repeated

   An edge's length is the length of its shape. In memory the shapes stay packed (an edge's is unpacked
   when a snap or a route needs it); everything else is flat typed arrays, about 50 MB for the county,
   plus 10 MB for the search the first time a route is asked for. */
var DVRoute = (function () {
  'use strict';
  const TILE = 256;
  const HOP = 1000;            // metres an end may be moved to reach the network the other end is on
  const SMALL_UNNAMED = 30;    // an unnamed run shorter than this (a crossing, a corner) joins a neighbour's step
  const SMALL_NAMED = 12;      // and so does a named run shorter than this
  const BETWEEN_NAMED = 40;    // so does a run shorter than this with the same street before and after it,
  const BETWEEN_UNNAMED = 120; // or an unnamed one shorter than this (a stretch of that street's sidewalk nobody named)
  const LOOK = 15;             // metres before and after a corner that decide which way it turns

  let ready = false, pending = null, info = null;
  // the graph
  let nN = 0, nE = 0, unit = 1, fmin = 1, factor = null;
  let NX = null, NY = null, PIECE = null;      // per node: coordinates in units; which connected piece of the network
  let EA = null, EB = null;                    // per edge: its end nodes, a <= b; edges are sorted by a
  let ADJOFF = null, ADJ = null;               // per node: its edges, as edge * 2 + (1 if the node is the edge's b)
  let COST = null, ECLS = null, ENAME = null;  // per edge: metres x class factor, class, name id
  let SOFF = null, SH = null;                  // per edge: where its packed shape starts in SH
  // finding edges near a point: nodes lie in the file tile by tile, and an edge is looked for through its a
  // node's tile. The few edges that stray further than one tile from that tile are kept in a list of their own.
  let gx0 = 0, gy0 = 0, side = 1, TH = null, TSTART = null, FAR = null, FARBOX = null;
  let nameOff = null, nameBuf = null, nameStr = null, td = null;
  // scratch: one edge's shape; the search
  let PX = new Float64Array(256), PY = new Float64Array(256);
  let GSC = null, PAR = null, MARK = null, tick = 0;
  let HN = new Int32Array(1 << 14), HF = new Float32Array(1 << 14), hn = 0;

  const pause = () => new Promise((r) => setTimeout(r, 0));

  /* ---------------------------------------------------------------- loading */
  async function bytesOf(src) {
    let u8;
    if (typeof src === 'string') {
      const r = await fetch(src, {cache: 'no-cache'});
      if (!r.ok) throw new Error(src + ': ' + r.status);
      u8 = new Uint8Array(await r.arrayBuffer());
    } else u8 = src instanceof Uint8Array ? src : new Uint8Array(src);
    // the page's binary files ride in a WebAssembly module's custom section "dv" (pipeline/pack.py)
    if (u8.length > 12 && u8[0] === 0 && u8[1] === 0x61 && u8[2] === 0x73 && u8[3] === 0x6d && u8[8] === 0) {
      let p = 9;
      const uleb = () => { let v = 0, s = 0, b; do { b = u8[p++]; v += (b & 127) * Math.pow(2, s); s += 7; } while (b & 128); return v; };
      const size = uleb(), start = p, nl = uleb();
      u8 = u8.subarray(p + nl, start + size);
    }
    // gzip, unless the browser has inflated it already
    if (u8[0] === 0x1f && u8[1] === 0x8b) {
      if (typeof DecompressionStream !== 'function') throw new Error('This browser cannot unpack the street graph (no DecompressionStream).');
      u8 = new Uint8Array(await new Response(new Blob([u8]).stream().pipeThrough(new DecompressionStream('gzip'))).arrayBuffer());
    }
    return u8;
  }

  function load(src) {
    if (pending) return pending;
    const t0 = Date.now();
    pending = bytesOf(src).then((u8) => unpack(u8, t0)).then(() => { ready = true; return api; },
      (e) => { pending = null; throw e; });
    return pending;
  }

  // The unpacking is cut into plain functions over one reader R = {u8, p}, so that each loop is ordinary
  // synchronous code, and unpack() can let the page draw a frame between them.
  function readNames(R, nNames) {
    // front-coded in the file; unpacked into one buffer of whole names, made into strings when a route uses them
    const u8 = R.u8, off = new Uint32Array(nNames + 2), q0 = R.p;
    let p = q0, total = 0, b, v, s;
    for (let i = 1; i <= nNames; i++) {
      const shared = u8[p++];
      b = u8[p++]; v = b & 127; s = 7;
      while (b & 128) { b = u8[p++]; v |= (b & 127) << s; s += 7; }
      p += v;
      off[i] = total; total += shared + v;
    }
    off[nNames + 1] = total;
    const buf = new Uint8Array(total);
    p = q0;
    for (let i = 1; i <= nNames; i++) {
      const shared = u8[p++], o = off[i], prev = off[i - 1];
      b = u8[p++]; v = b & 127; s = 7;
      while (b & 128) { b = u8[p++]; v |= (b & 127) << s; s += 7; }
      for (let j = 0; j < shared; j++) buf[o + j] = buf[prev + j];
      for (let j = 0; j < v; j++) buf[o + shared + j] = u8[p + j];
      p += v;
    }
    R.p = p;
    return {off, buf};
  }

  function readNodes(R, n, x0, y0, order) {
    const u8 = R.u8, nx = new Int32Array(n), ny = new Int32Array(n), th = [], tstart = [];
    let p = R.p, key = 0, tile = -1, bx = 0, by = 0, b, v, s;
    for (let i = 0; i < n; i++) {
      b = u8[p++]; v = b & 127; s = 7;
      while (b & 128) { b = u8[p++]; v |= (b & 127) << s; s += 7; }
      key += v;
      const t = Math.floor(key / TILE);
      if (t !== tile) {                                   // the tile's place along the Hilbert curve -> column, row
        tile = t;
        let hx = 0, hy = 0, d = t;
        for (let w = 1; w < (1 << order); w <<= 1) {
          const rx = 1 & (d >> 1), ry = 1 & (d ^ rx);
          if (ry === 0) {
            if (rx === 1) { hx = w - 1 - hx; hy = w - 1 - hy; }
            const sw = hx; hx = hy; hy = sw;
          }
          hx += w * rx; hy += w * ry; d >>= 2;
        }
        bx = x0 + hx * TILE; by = y0 + hy * TILE;
        th.push(t); tstart.push(i);
      }
      nx[i] = bx + key % TILE; ny[i] = by;
    }
    for (let i = 0; i < n; i++) ny[i] += u8[p++];
    tstart.push(n);
    const piece = u8.slice(p, p + n);
    R.p = p + n;
    return {nx, ny, piece, th: Uint32Array.from(th), tstart: Uint32Array.from(tstart)};
  }

  function readEnds(R, n, ne) {
    const u8 = R.u8, ea = new Uint32Array(ne), eb = new Uint32Array(ne), adjOff = new Uint32Array(n + 1);
    let p = R.p, e = 0, b, v, s;
    for (let i = 0; i < n; i++) {
      b = u8[p++]; v = b & 127; s = 7;
      while (b & 128) { b = u8[p++]; v |= (b & 127) << s; s += 7; }
      for (let j = 0; j < v && e < ne; j++) ea[e++] = i;
    }
    if (e !== ne) throw new Error('street graph: edge count does not match');
    let lastA = -1, bb = 0;
    for (e = 0; e < ne; e++) {
      b = u8[p++]; v = b & 127; s = 7;
      while (b & 128) { b = u8[p++]; v |= (b & 127) << s; s += 7; }
      const a = ea[e];
      bb = a === lastA ? bb + v : a + v;
      lastA = a;
      if (bb >= n) throw new Error('street graph: an edge ends past the last node');
      eb[e] = bb;
      adjOff[a + 1]++; adjOff[bb + 1]++;
    }
    for (let i = 0; i < n; i++) adjOff[i + 1] += adjOff[i];
    const adj = new Uint32Array(2 * ne), cur = adjOff.slice(0, n);
    for (e = 0; e < ne; e++) { adj[cur[ea[e]]++] = e * 2; adj[cur[eb[e]]++] = e * 2 + 1; }
    R.p = p;
    return {ea, eb, adjOff, adj};
  }

  function readNamesAndClasses(R, ne, nNames, mtf, nCls) {
    // classes come first in the file, but each is coded against the last class seen under the same name
    const u8 = R.u8, pc = R.p, ename = nNames < 65535 ? new Uint16Array(ne) : new Uint32Array(ne);
    const recent = new Int32Array(Math.max(1, mtf));
    let p = pc + ne, nr = 0, b, v, s;
    for (let e = 0; e < ne; e++) {
      b = u8[p++]; v = b & 127; s = 7;
      while (b & 128) { b = u8[p++]; v |= (b & 127) << s; s += 7; }
      if (v === 0) continue;
      let id, j;
      if (v <= mtf) { id = recent[v - 1]; j = v - 1; } else { id = v - mtf; if (nr < mtf) nr++; j = nr - 1; }
      for (; j > 0; j--) recent[j] = recent[j - 1];
      recent[0] = id;
      ename[e] = id;
    }
    const ecls = new Uint8Array(ne), lastc = new Uint8Array(nNames + 1);
    for (let e = 0; e < ne; e++) {
      const nm = ename[e];
      let c = u8[pc + e] + lastc[nm];
      if (c >= nCls) c -= nCls;
      ecls[e] = lastc[nm] = c;
    }
    R.p = p;
    return {ename, ecls};
  }

  // edges e0..e1: where each one's shape starts, its cost, and whether it strays from its a node's tile.
  // M carries the cursors (pk in the nPts column of u8, ps in the shapes) from one call to the next.
  function measure(M, e0, e1) {
    const u8 = M.u8, sh = M.sh, nx = M.nx, ny = M.ny, ea = M.ea, eb = M.eb, soff = M.soff, cost = M.cost, ecls = M.ecls;
    const fac = M.fac, un = M.unit, x0 = M.x0, y0 = M.y0, far = M.far, box = M.box;
    let pk = M.pk, ps = M.ps, units = M.units, b, v, s;
    for (let e = e0; e < e1; e++) {
      b = u8[pk++]; let k = b & 127; s = 7;
      while (b & 128) { b = u8[pk++]; k |= (b & 127) << s; s += 7; }
      soff[e] = ps;
      const sx = nx[ea[e]], sy = ny[ea[e]], ex = nx[eb[e]], ey = ny[eb[e]];
      let x = sx, y = sy, len = 0;
      let lx = x < ex ? x : ex, hx = x < ex ? ex : x, ly = y < ey ? y : ey, hy = y < ey ? ey : y;
      for (; k > 0; k--) {
        b = sh[ps++]; v = b & 127; s = 7;
        while (b & 128) { b = sh[ps++]; v |= (b & 127) << s; s += 7; }
        const qx = x + Math.floor((ex - x) / (k + 1)) + ((v >>> 1) ^ -(v & 1));
        b = sh[ps++]; v = b & 127; s = 7;
        while (b & 128) { b = sh[ps++]; v |= (b & 127) << s; s += 7; }
        const qy = y + Math.floor((ey - y) / (k + 1)) + ((v >>> 1) ^ -(v & 1));
        len += Math.sqrt((qx - x) * (qx - x) + (qy - y) * (qy - y));
        x = qx; y = qy;
        if (x < lx) lx = x; else if (x > hx) hx = x;
        if (y < ly) ly = y; else if (y > hy) hy = y;
      }
      len += Math.sqrt((ex - x) * (ex - x) + (ey - y) * (ey - y));
      units += len;
      cost[e] = len * un * fac[ecls[e]];
      const tx = x0 + Math.floor((sx - x0) / TILE) * TILE, ty = y0 + Math.floor((sy - y0) / TILE) * TILE;
      if (lx < tx - TILE || hx >= tx + 2 * TILE || ly < ty - TILE || hy >= ty + 2 * TILE) { far.push(e); box.push(lx, ly, hx, hy); }
    }
    M.pk = pk; M.ps = ps; M.units = units;
  }

  async function unpack(u8, t0) {
    if (u8[0] !== 68 || u8[1] !== 86 || u8[2] !== 71 || u8[3] !== 49) throw new Error('not a street graph (DVG1)');
    const dv = new DataView(u8.buffer, u8.byteOffset, u8.byteLength);
    const n = dv.getUint32(4, true), ne = dv.getUint32(8, true), nNames = dv.getUint32(12, true);
    const un = dv.getUint16(20, true) / 100, nCls = u8[22], mtf = u8[23];
    const x0 = dv.getInt32(24, true), y0 = dv.getInt32(28, true), order = u8[32];
    const R = {u8, p: 33};
    const fac = new Float64Array(nCls);
    let fm = Infinity;
    for (let i = 0; i < nCls; i++) { fac[i] = u8[R.p++] / 100; if (fac[i] < fm) fm = fac[i]; }
    const names = readNames(R, nNames);
    const nodes = readNodes(R, n, x0, y0, order);
    await pause();
    const ends = readEnds(R, n, ne);
    await pause();
    const attr = readNamesAndClasses(R, ne, nNames, mtf, nCls);
    await pause();
    // shapes stay packed; one pass over them for each edge's length
    const pk = R.p;
    for (let k = 0; k < ne;) if (u8[R.p++] < 128) k++;       // skip the nPts column to find where the shapes start
    const M = {u8, sh: u8.slice(R.p), nx: nodes.nx, ny: nodes.ny, ea: ends.ea, eb: ends.eb, ecls: attr.ecls, fac, unit: un, x0, y0,
      soff: new Uint32Array(ne + 1), cost: new Float32Array(ne), far: [], box: [], pk, ps: 0, units: 0};
    for (let e = 0; e < ne; e += 400000) { measure(M, e, Math.min(ne, e + 400000)); await pause(); }
    M.soff[ne] = M.ps;
    if (M.ps !== M.sh.length) throw new Error('street graph: the shapes do not end where the file does');

    nN = n; nE = ne; unit = un; fmin = fm; factor = fac;
    NX = nodes.nx; NY = nodes.ny; PIECE = nodes.piece; EA = ends.ea; EB = ends.eb; ADJOFF = ends.adjOff; ADJ = ends.adj;
    COST = M.cost; ECLS = attr.ecls; ENAME = attr.ename; SOFF = M.soff; SH = M.sh;
    gx0 = x0; gy0 = y0; side = 1 << order; TH = nodes.th; TSTART = nodes.tstart;
    FAR = Uint32Array.from(M.far); FARBOX = Int32Array.from(M.box);
    nameOff = names.off; nameBuf = names.buf; nameStr = new Map(); td = new TextDecoder();
    GSC = PAR = MARK = null; tick = 0;
    info = {nodes: n, edges: ne, names: nNames, km: Math.round(M.units * un / 100) / 10, bytes: u8.length, ms: Date.now() - t0};
  }

  function nameOf(id) {
    if (!id) return '';
    let s = nameStr.get(id);
    if (s === undefined) { s = td.decode(nameBuf.subarray(nameOff[id], nameOff[id + 1])); nameStr.set(id, s); }
    return s;
  }

  /* ---------------------------------------------------------------- shapes and snapping */
  // unpack edge e's line into PX, PY (units), from its a to its b; returns the number of points
  function shapeOf(e) {
    let p = SOFF[e], k = 0, b, v, s;
    const end = SOFF[e + 1];
    for (let q = p; q < end; q++) if (SH[q] < 128) k++;
    k >>= 1;
    if (k + 2 > PX.length) { PX = new Float64Array(2 * (k + 2)); PY = new Float64Array(2 * (k + 2)); }
    let x = NX[EA[e]], y = NY[EA[e]], n = 1;
    const ex = NX[EB[e]], ey = NY[EB[e]];
    PX[0] = x; PY[0] = y;
    for (; k > 0; k--) {
      b = SH[p++]; v = b & 127; s = 7;
      while (b & 128) { b = SH[p++]; v |= (b & 127) << s; s += 7; }
      x += Math.floor((ex - x) / (k + 1)) + ((v >>> 1) ^ -(v & 1));
      b = SH[p++]; v = b & 127; s = 7;
      while (b & 128) { b = SH[p++]; v |= (b & 127) << s; s += 7; }
      y += Math.floor((ey - y) / (k + 1)) + ((v >>> 1) ^ -(v & 1));
      PX[n] = x; PY[n++] = y;
    }
    PX[n] = ex; PY[n++] = ey;
    return n;
  }

  // the tile at column tx, row ty: its index in TH / TSTART, or -1 when no node lies in it
  function tileAt(tx, ty) {
    let x = tx, y = ty, d = 0;
    for (let s = side >> 1; s > 0; s >>= 1) {
      const rx = x & s ? 1 : 0, ry = y & s ? 1 : 0;
      d += s * s * ((3 * rx) ^ ry);
      if (!ry) {
        if (rx) { x = side - 1 - x; y = side - 1 - y; }
        const w = x; x = y; y = w;
      }
    }
    let lo = 0, hi = TH.length - 1;
    while (lo <= hi) {
      const m = (lo + hi) >> 1, v = TH[m];
      if (v === d) return m;
      if (v < d) lo = m + 1; else hi = m - 1;
    }
    return -1;
  }
  // the first edge whose a is node n or later (edges are sorted by a)
  function firstEdgeOf(n) {
    let lo = 0, hi = nE;
    while (lo < hi) { const m = (lo + hi) >> 1; if (EA[m] < n) lo = m + 1; else hi = m; }
    return lo;
  }

  // the nearest point on any edge (of piece `piece` when piece >= 0) to (x, y) in units, within maxD units.
  // Returns {e, i, t, x, y, d, along, len, piece} (segment i of the edge, t along it; along and len in units) or null.
  const hit = {d2: 0, e: -1, i: 0, t: 0};
  function tryEdge(e, x, y) {
    const n = shapeOf(e);
    for (let i = 0; i < n - 1; i++) {
      const ax = PX[i], ay = PY[i], dx = PX[i + 1] - ax, dy = PY[i + 1] - ay, l2 = dx * dx + dy * dy;
      let t = l2 > 0 ? ((x - ax) * dx + (y - ay) * dy) / l2 : 0;
      t = t < 0 ? 0 : t > 1 ? 1 : t;
      const qx = ax + t * dx - x, qy = ay + t * dy - y, d2 = qx * qx + qy * qy;
      if (d2 < hit.d2) { hit.d2 = d2; hit.e = e; hit.i = i; hit.t = t; }
    }
  }
  function tryFar(x, y, piece) {
    for (let k = 0; k < FAR.length; k++) {
      const dx = x < FARBOX[4 * k] ? FARBOX[4 * k] - x : x > FARBOX[4 * k + 2] ? x - FARBOX[4 * k + 2] : 0;
      const dy = y < FARBOX[4 * k + 1] ? FARBOX[4 * k + 1] - y : y > FARBOX[4 * k + 3] ? y - FARBOX[4 * k + 3] : 0;
      if (dx * dx + dy * dy >= hit.d2) continue;
      const e = FAR[k];
      if (piece < 0 || PIECE[EA[e]] === piece) tryEdge(e, x, y);
    }
  }
  function snap(x, y, piece, maxD) {
    const span = side * TILE;
    const fx = Math.max(gx0, Math.min(gx0 + span - 1e-6, x)), fy = Math.max(gy0, Math.min(gy0 + span - 1e-6, y));
    const cx = Math.floor((fx - gx0) / TILE), cy = Math.floor((fy - gy0) / TILE);
    const margin = Math.min(fx - (gx0 + cx * TILE), gx0 + (cx + 1) * TILE - fx, fy - (gy0 + cy * TILE), gy0 + (cy + 1) * TILE - fy);
    hit.d2 = maxD * maxD; hit.e = -1;
    let farDone = false;
    const rmax = Math.max(cx, side - 1 - cx, cy, side - 1 - cy);
    for (let r = 0; r <= rmax; r++) {
      // once the tiles out to ring r - 1 have been searched, every edge that keeps within a tile of its own
      // tile and reaches ring r - 2 or nearer has been tried: the rest are at least this far off
      if (r >= 2) {
        if (!farDone) { tryFar(x, y, piece); farDone = true; }
        const reach = (r - 2) * TILE + margin;
        if (reach * reach >= hit.d2) break;
      }
      const ya = cy - r, yb = cy + r, xa = cx - r, xb = cx + r;
      for (let ty = Math.max(0, ya); ty <= Math.min(side - 1, yb); ty++) {
        const stepX = ty === ya || ty === yb || r === 0 ? 1 : 2 * r;
        for (let tx = xa; tx <= xb; tx += stepX) {
          if (tx < 0 || tx >= side) continue;
          const t = tileAt(tx, ty);
          if (t < 0) continue;
          for (let e = firstEdgeOf(TSTART[t]), e1 = firstEdgeOf(TSTART[t + 1]); e < e1; e++) {
            if (piece < 0 || PIECE[EA[e]] === piece) tryEdge(e, x, y);
          }
        }
      }
    }
    if (!farDone) tryFar(x, y, piece);
    if (hit.e < 0) return null;
    const be = hit.e, bi = hit.i, bt = hit.t, n = shapeOf(be);
    let along = 0, len = 0;
    for (let i = 0; i < n - 1; i++) {
      const l = Math.sqrt((PX[i + 1] - PX[i]) * (PX[i + 1] - PX[i]) + (PY[i + 1] - PY[i]) * (PY[i + 1] - PY[i]));
      if (i < bi) along += l; else if (i === bi) along += l * bt;
      len += l;
    }
    return {e: be, i: bi, t: bt, x: PX[bi] + bt * (PX[bi + 1] - PX[bi]), y: PY[bi] + bt * (PY[bi + 1] - PY[bi]),
      d: Math.sqrt(hit.d2), along, len, piece: PIECE[EA[be]]};
  }

  function nearest(x, y) {
    if (!ready) return null;
    const s = snap(x / unit, y / unit, -1, Infinity);
    return s && {x: s.x * unit, y: s.y * unit, d: s.d * unit, name: nameOf(ENAME[s.e])};
  }

  /* ---------------------------------------------------------------- the search */
  function push(n, f) {
    if (hn === HN.length) {
      const a = new Int32Array(hn * 2), b = new Float32Array(hn * 2);
      a.set(HN); b.set(HF); HN = a; HF = b;
    }
    let i = hn++;
    while (i > 0) {
      const p = (i - 1) >> 1;
      if (HF[p] <= f) break;
      HF[i] = HF[p]; HN[i] = HN[p]; i = p;
    }
    HF[i] = f; HN[i] = n;
  }
  function popInto(i, f, n) {            // sift the last entry (f, n) down from slot i
    for (;;) {
      let c = 2 * i + 1;
      if (c >= hn) break;
      if (c + 1 < hn && HF[c + 1] < HF[c]) c++;
      if (HF[c] >= f) break;
      HF[i] = HF[c]; HN[i] = HN[c]; i = c;
    }
    HF[i] = f; HN[i] = n;
  }

  // A* from snap s to snap t. Returns the total cost and fills `via` (how the route leaves s's edge and
  // enters t's), or returns Infinity. PAR[node] is the adjacency entry the node was reached by.
  const via = {from: 0, to: 0};          // from: -1 leave by a, -2 leave by b; to: 0 enter at a, 1 enter at b, -3 same edge, no node
  function search(s, t) {
    if (!GSC) { GSC = new Float32Array(nN); PAR = new Int32Array(nN); MARK = new Uint32Array(nN); }
    if (tick > 0x7ffffff0) { MARK.fill(0); tick = 0; }
    tick += 2;
    const open = tick, closed = tick + 1;
    const tx = t.x, ty = t.y, hk = unit * fmin;
    const fs = unit * factor[ECLS[s.e]], ft = unit * factor[ECLS[t.e]];
    const ta = EA[t.e], tb = EB[t.e], ca = t.along * ft, cb = (t.len - t.along) * ft;
    let best = Infinity;
    via.to = -1;
    if (s.e === t.e) { best = Math.abs(s.along - t.along) * fs; via.to = -3; }
    hn = 0;
    const seed = (n, g, how) => {
      if (MARK[n] === open && GSC[n] <= g) return;
      MARK[n] = open; GSC[n] = g; PAR[n] = how;
      const dx = NX[n] - tx, dy = NY[n] - ty;
      push(n, g + hk * Math.sqrt(dx * dx + dy * dy));
    };
    seed(EA[s.e], s.along * fs, -1);
    seed(EB[s.e], (s.len - s.along) * fs, -2);
    while (hn) {
      const n = HN[0], f = HF[0];
      hn--;
      if (hn) popInto(0, HF[hn], HN[hn]);
      if (f >= best) break;
      if (MARK[n] === closed) continue;
      MARK[n] = closed;
      const g = GSC[n];
      if (n === ta && g + ca < best) { best = g + ca; via.to = 0; }
      if (n === tb && g + cb < best) { best = g + cb; via.to = 1; }
      for (let k = ADJOFF[n], end = ADJOFF[n + 1]; k < end; k++) {
        const he = ADJ[k], e = he >>> 1, to = he & 1 ? EA[e] : EB[e], m = MARK[to];
        if (m === closed) continue;
        const ng = g + COST[e];
        if (m === open && ng >= GSC[to]) continue;
        MARK[to] = open; GSC[to] = ng; PAR[to] = he;
        const dx = NX[to] - tx, dy = NY[to] - ty;
        push(to, ng + hk * Math.sqrt(dx * dx + dy * dy));
      }
    }
    return best;
  }

  /* ---------------------------------------------------------------- the route */
  function find(x0, y0, x1, y1, opt) {
    if (!ready) return null;
    const maxD = opt && opt.maxSnap > 0 ? opt.maxSnap / unit : Infinity;
    const ux0 = x0 / unit, uy0 = y0 / unit, ux1 = x1 / unit, uy1 = y1 / unit;
    let s = snap(ux0, uy0, -1, maxD), t = snap(ux1, uy1, -1, maxD);
    if (!s || !t) return null;
    if (s.piece !== t.piece) {
      // the ends are on pieces of the network that do not meet (the mainland and an island): move whichever
      // end moves least onto the other's piece, if that is a short hop; otherwise there is no way on foot
      const hop = HOP / unit;
      const t2 = snap(ux1, uy1, s.piece, Math.min(maxD, t.d + hop)), s2 = snap(ux0, uy0, t.piece, Math.min(maxD, s.d + hop));
      const mt = t2 ? t2.d - t.d : Infinity, ms = s2 ? s2.d - s.d : Infinity;
      if (mt === Infinity && ms === Infinity) return null;
      if (mt <= ms) t = t2; else s = s2;
    }
    if (search(s, t) === Infinity) return null;

    // the edges walked, last first
    const half = [];
    if (via.to !== -3) {
      let n = via.to === 0 ? EA[t.e] : EB[t.e];
      while (PAR[n] >= 0) { const he = PAR[n]; half.push(he); n = he & 1 ? EB[he >>> 1] : EA[he >>> 1]; }
      via.from = PAR[n];
    }
    const xs = [], ys = [], nm = [];              // points (units); nm[i] names the segment that ends at point i
    const add = (x, y, name) => {
      const k = xs.length;
      if (k && xs[k - 1] === x && ys[k - 1] === y) return;
      xs.push(x); ys.push(y); nm.push(name);
    };
    const run = (e, i0, i1, step) => {            // points i0..i1 of edge e's shape (unpacked in PX, PY), up or down
      const name = ENAME[e];
      for (let i = i0; step > 0 ? i <= i1 : i >= i1; i += step) add(PX[i], PY[i], name);
    };
    add(s.x, s.y, 0);
    if (via.to === -3) {
      shapeOf(s.e);
      if (s.i < t.i || (s.i === t.i && s.t <= t.t)) run(s.e, s.i + 1, t.i, 1); else run(s.e, s.i, t.i + 1, -1);
      add(t.x, t.y, ENAME[t.e]);
    } else {
      let n = shapeOf(s.e);
      if (via.from === -1) run(s.e, s.i, 0, -1); else run(s.e, s.i + 1, n - 1, 1);
      for (let k = half.length - 1; k >= 0; k--) {
        const he = half[k];
        n = shapeOf(he >>> 1);
        if (he & 1) run(he >>> 1, n - 2, 0, -1); else run(he >>> 1, 1, n - 1, 1);
      }
      n = shapeOf(t.e);
      if (via.to === 0) run(t.e, 0, t.i, 1); else run(t.e, n - 1, t.i + 1, -1);
      add(t.x, t.y, ENAME[t.e]);
    }
    if (xs.length === 1) { xs.push(t.x); ys.push(t.y); nm.push(ENAME[t.e]); }       // both ends at one spot

    const np = xs.length, dist = new Float64Array(np), pts = new Array(np);
    for (let i = 0; i < np; i++) {
      if (i) dist[i] = dist[i - 1] + unit * Math.sqrt((xs[i] - xs[i - 1]) * (xs[i] - xs[i - 1]) + (ys[i] - ys[i - 1]) * (ys[i] - ys[i - 1]));
      pts[i] = [Math.round(xs[i] * unit * 100) / 100, Math.round(ys[i] * unit * 100) / 100];
    }
    const length = dist[np - 1];
    return {pts, length: Math.round(length * 10) / 10, steps: stepsOf(xs, ys, nm, dist),
      gap: [Math.round(s.d * unit * 10) / 10, Math.round(t.d * unit * 10) / 10]};
  }

  // runs of one street name, with the turn into each
  function stepsOf(xs, ys, nm, dist) {
    const np = xs.length, L = dist[np - 1];
    const runs = [];                               // {n: name id, i0, i1}: points i0..i1
    for (let i = 1; i < np; i++) {
      const last = runs[runs.length - 1];
      if (last && last.n === nm[i]) last.i1 = i; else runs.push({n: nm[i], i0: i - 1, i1: i});
    }
    // the point d metres along the route, into o
    const at = (d, o) => {
      d = d < 0 ? 0 : d > L ? L : d;
      let lo = 0, hi = np - 1;
      while (hi - lo > 1) { const m = (lo + hi) >> 1; if (dist[m] <= d) lo = m; else hi = m; }
      const span = dist[hi] - dist[lo], f = span > 0 ? (d - dist[lo]) / span : 0;
      o[0] = xs[lo] + f * (xs[hi] - xs[lo]); o[1] = ys[lo] + f * (ys[hi] - ys[lo]);
    };
    const p = [0, 0], q = [0, 0];
    // degrees turned at point i, left positive, judged LOOK metres either side (or over the given spans)
    const turnAt = (i, back, ahead) => {
      at(dist[i] - (back || LOOK), p); at(dist[i] + (ahead || LOOK), q);
      const ax = xs[i] - p[0], ay = ys[i] - p[1], bx = q[0] - xs[i], by = q[1] - ys[i];
      return Math.atan2(ax * by - ay * bx, ax * bx + ay * by) * 180 / Math.PI;
    };
    // a short run with no name (a crossing, a corner cut), a sliver of a named street, or a few metres of a side
    // street's sidewalk on the way along another street is not a step of its own: it joins the neighbour it
    // runs in line with
    for (let k = 0; k < runs.length && runs.length > 1;) {
      const r = runs[k], len = dist[r.i1] - dist[r.i0];
      const prev = runs[k - 1], next = runs[k + 1];
      if (len >= (r.n ? SMALL_NAMED : SMALL_UNNAMED) && !(prev && next && prev.n === next.n && len < (r.n ? BETWEEN_NAMED : BETWEEN_UNNAMED))) { k++; continue; }
      let fwd;                                     // join the next run (true) or the one before
      if (!prev) fwd = true;
      else if (!next) fwd = false;
      else if (prev.n === next.n) fwd = false;
      else fwd = Math.abs(turnAt(r.i1, Math.max(len, 1), LOOK)) < Math.abs(turnAt(r.i0, LOOK, Math.max(len, 1)));
      if (fwd) next.i0 = r.i0; else prev.i1 = r.i1;
      runs.splice(k, 1);
      const a = runs[k - 1], b = runs[k];
      if (a && b && a.n === b.n) { a.i1 = b.i1; runs.splice(k, 1); }
      k = Math.max(0, k - 1);
    }
    const steps = [];
    for (let k = 0; k < runs.length; k++) {
      const r = runs[k];
      let turn = 'start';
      if (k) {
        const a = turnAt(r.i0), hand = a > 0 ? 'left' : 'right', m = Math.abs(a);
        turn = m < 22 ? 'straight' : m < 55 ? 'slight ' + hand : hand;
      }
      steps.push({name: nameOf(r.n), d0: Math.round(dist[r.i0] * 10) / 10, d1: Math.round(dist[r.i1] * 10) / 10, turn});
    }
    const end = Math.round(L * 10) / 10;
    steps.push({name: nameOf(runs[runs.length - 1].n), d0: end, d1: end, turn: 'arrive'});
    return steps;
  }

  /* ---------------------------------------------------------------- one corner at a time (round 17: drifting) */
  // where (x, y) metres meets the network, within maxD metres: {e, x, y, d, a, b, name} (a, b: the edge's end nodes)
  function onEdge(x, y, maxD) {
    if (!ready) return null;
    const s = snap(x / unit, y / unit, -1, maxD > 0 ? maxD / unit : Infinity);
    return s && {e: s.e, x: s.x * unit, y: s.y * unit, d: s.d * unit, a: EA[s.e], b: EB[s.e], name: nameOf(ENAME[s.e])};
  }
  // edge e's line in metres from its end node n: [x0, y0, x1, y1, ...]
  function edgeLine(e, n) {
    const k = shapeOf(e), out = new Array(2 * k), rev = n !== EA[e];
    for (let i = 0; i < k; i++) { const j = rev ? k - 1 - i : i; out[2 * i] = PX[j] * unit; out[2 * i + 1] = PY[j] * unit; }
    return out;
  }
  // the edges that meet at node n: [{e, to, name}]
  function edgesAt(n) {
    const out = [];
    for (let k = ADJOFF[n]; k < ADJOFF[n + 1]; k++) {
      const he = ADJ[k], e = he >>> 1;
      out.push({e, to: he & 1 ? EA[e] : EB[e], name: nameOf(ENAME[e])});
    }
    return out;
  }
  const nodeXY = (n) => [NX[n] * unit, NY[n] * unit];

  const api = {
    load, find, nearest, onEdge, edgeLine, edgesAt, nodeXY,
    get ready() { return ready; },
    get info() { return info; },
  };
  return api;
})();
if (typeof module === 'object' && module && module.exports) module.exports = DVRoute;
