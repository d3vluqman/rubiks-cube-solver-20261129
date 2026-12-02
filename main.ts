// Rubik's cube solver: Kociemba's two-phase search over six views of the cube (three axes, cube and inverse), each
// view also tried behind short pre-move sequences ("sandwich"), phase 1 pruned by an exact flip x slice x twist
// table reduced by the 8 symmetries that keep the UD axis, phase 2 solved by IDA* to the shortest total.
// Work is counted in search nodes, never by the clock, so two runs write the same bytes.
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from "node:fs";
import { join } from "node:path";

const I = process.env.MAKEFUN_INPUT_DIR ?? "/input";
const O = process.env.MAKEFUN_OUTPUT_DIR ?? "/output";
const EXP = +(process.env.EXP ?? 8); // phase-1 table exact to this depth
const BMAX = +(process.env.BMAX ?? 4);
const QMAX = 10; // longest phase 2
const TOTAL = +(process.env.TOTAL ?? 120e6); // search nodes for the whole set
const LOG = process.env.LOG ? (...a) => console.error(...a) : () => {};

// ---- cubie model: [cp0..7, co0..7, ep0..11, eo0..11]
const mul = (a, b) => {
  const r = new Array(40);
  for (let i = 0; i < 8; i++)
    ((r[i] = a[b[i]]), (r[8 + i] = (a[8 + b[i]] + b[8 + i]) % 3));
  for (let j = 0; j < 12; j++)
    ((r[16 + j] = a[16 + b[16 + j]]),
      (r[28 + j] = (a[28 + b[16 + j]] + b[28 + j]) % 2));
  return r;
};
const mk = (cp, co, ep, eo) => [...cp, ...co, ...ep, ...eo];
const Z8 = [0, 0, 0, 0, 0, 0, 0, 0];
const Z12 = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0];
const ID = mk(
  [0, 1, 2, 3, 4, 5, 6, 7],
  Z8,
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11],
  Z12,
);
const BASIC = [
  mk([3, 0, 1, 2, 4, 5, 6, 7], Z8, [3, 0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11], Z12),
  mk(
    [4, 1, 2, 0, 7, 5, 6, 3],
    [2, 0, 0, 1, 1, 0, 0, 2],
    [8, 1, 2, 3, 11, 5, 6, 7, 4, 9, 10, 0],
    Z12,
  ),
  mk(
    [1, 5, 2, 3, 0, 4, 6, 7],
    [1, 2, 0, 0, 2, 1, 0, 0],
    [0, 9, 2, 3, 4, 8, 6, 7, 1, 5, 10, 11],
    [0, 1, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0],
  ),
  mk([0, 1, 2, 3, 5, 6, 7, 4], Z8, [0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 10, 11], Z12),
  mk(
    [0, 2, 6, 3, 4, 1, 5, 7],
    [0, 1, 2, 0, 0, 2, 1, 0],
    [0, 1, 10, 3, 4, 5, 9, 7, 8, 2, 6, 11],
    Z12,
  ),
  mk(
    [0, 1, 3, 7, 4, 5, 2, 6],
    [0, 0, 1, 2, 0, 0, 2, 1],
    [0, 1, 2, 11, 4, 5, 6, 10, 8, 9, 3, 7],
    [0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 1],
  ),
];
const MV = [];
for (let f = 0; f < 6; f++)
  for (let p = 0, c = ID; p < 3; p++) MV.push((c = mul(c, BASIC[f])));
const eq = (a, b) => a.every((v, i) => v === b[i]);
const inv = (a) => {
  for (let x = a; ; x = mul(x, a)) if (eq(mul(x, a), ID)) return x;
};
const URF3 = mk(
  [0, 4, 5, 1, 3, 7, 6, 2],
  [1, 2, 1, 2, 2, 1, 2, 1],
  [1, 8, 5, 9, 3, 11, 7, 10, 0, 4, 6, 2],
  [1, 0, 1, 0, 1, 0, 1, 0, 1, 1, 1, 1],
);
const AXC = [ID, URF3, mul(URF3, URF3)];
const AXI = AXC.map(inv);
// AXB[a][m]: the move of the original cube that move m of axis view a stands for
const AXB = AXC.map((u, a) =>
  MV.map((m) => MV.findIndex((n) => eq(n, mul(mul(u, m), AXI[a])))),
);
const INVM = (m) => m - (m % 3) + 2 - (m % 3);
const G1 = (m) => m < 3 || (m >= 9 && m < 12) || m % 3 === 1;
const ALL = [...Array(18).keys()];
const G1M = ALL.filter(G1);

// ---- coordinates
const C = (n, k) => (k > n ? 0 : k === 0 ? 1 : (C(n - 1, k - 1) * n) / k);
const prank = (a) => {
  let r = 0;
  for (let i = 0; i < a.length; i++) {
    let s = 0;
    for (let j = i + 1; j < a.length; j++) if (a[j] < a[i]) s++;
    r = r * (a.length - i) + s;
  }
  return r;
};
const punrank = (r, n) => {
  const d = [];
  for (let i = n - 1; i >= 0; i--)
    ((d[i] = r % (n - i)), (r = Math.floor(r / (n - i))));
  const pool = [...Array(n).keys()];
  return d.map((x) => pool.splice(x, 1)[0]);
};
const twist = (c) => {
  let t = 0;
  for (let i = 6; i >= 0; i--) t = t * 3 + c[8 + i];
  return t;
};
const flip = (c) => {
  let t = 0;
  for (let i = 10; i >= 0; i--) t = t * 2 + c[28 + i];
  return t;
};
// slice coordinate: the positions of the 4 UD-slice edges (495) x their order (24)
const sliceS = (c) => {
  let r = 0;
  const p = [];
  for (let j = 0, k = 1; j < 12; j++)
    if (c[16 + j] >= 8) ((r += C(j, k++)), p.push(c[16 + j] - 8));
  return r * 24 + prank(p);
};
const cpr = (c) => prank(c.slice(0, 8));
const epr = (c) => prank(c.slice(16, 24));
const fromTwist = (t) => {
  const c = ID.slice();
  let s = 0;
  for (let i = 0; i < 7; i++)
    ((c[8 + i] = t % 3), (s += t % 3), (t = (t / 3) | 0));
  c[15] = (3 - (s % 3)) % 3;
  return c;
};
const fromFlip = (f, c = ID.slice()) => {
  let s = 0;
  for (let i = 0; i < 11; i++) ((c[28 + i] = f & 1), (s += f & 1), (f >>= 1));
  c[39] = s & 1;
  return c;
};
const fromSS = (x) => {
  const c = ID.slice();
  let r = (x / 24) | 0;
  const p = punrank(x % 24, 4);
  const ep = [];
  for (let j = 11, k = 4; j >= 0; j--)
    if (k && r >= C(j, k)) ((r -= C(j, k)), k--, (ep[j] = 1));
  for (let j = 0, a = 0, b = 0; j < 12; j++)
    c[16 + j] = ep[j] ? 8 + p[a++] : b++;
  return c;
};
const fromCP = (x) => {
  const c = ID.slice();
  punrank(x, 8).forEach((v, i) => (c[i] = v));
  return c;
};
const fromEP = (x) => {
  const c = ID.slice();
  punrank(x, 8).forEach((v, i) => (c[16 + i] = v));
  return c;
};
const table = (n, from, rank, moves) => {
  const T = new Uint16Array(n * 18);
  for (let x = 0; x < n; x++) {
    const c = from(x);
    for (const m of moves) T[x * 18 + m] = rank(mul(c, MV[m]));
  }
  return T;
};
const TM = table(2187, fromTwist, twist, ALL);
const FM = table(2048, fromFlip, flip, ALL);
const SSM = table(11880, fromSS, sliceS, ALL);
const CPM = table(40320, fromCP, cpr, ALL);
const EPM = table(40320, fromEP, epr, G1M);
// corner-permutation distance to solved, over all 18 moves: an admissible lower bound on the
// moves still needed to solve the whole cube, used to prune the deep phase-1 search.
const CPD = new Uint8Array(40320).fill(255);
CPD[0] = 0;
for (let d = 0, n = 1; n; d++) {
  n = 0;
  for (let i = 0; i < 40320; i++)
    if (CPD[i] === d)
      for (let m = 0; m < 18; m++) {
        const j = CPM[i * 18 + m];
        if (CPD[j] === 255) ((CPD[j] = d + 1), n++);
      }
}
const SL = new Uint16Array(11880);
for (let x = 0; x < 11880; x++) SL[x] = (x / 24) | 0;
const SS0 = sliceS(ID);
const SL0 = SL[SS0];
const SP0 = SS0 % 24;
const SPM = new Uint8Array(24 * 18);
for (let s = 0; s < 24; s++)
  for (const m of G1M) SPM[s * 18 + m] = SSM[(SL0 * 24 + s) * 18 + m] % 24;

// ---- small pruning tables, by BFS over a product of two coordinates
const prune = (na, nb, A, B, b0, moves) => {
  const P = new Uint8Array(na * nb).fill(255);
  P[b0] = 0;
  for (let d = 0, n = 1; n; d++) {
    n = 0;
    for (let i = 0; i < P.length; i++)
      if (P[i] === d) {
        const a = (i / nb) | 0,
          b = i - a * nb;
        for (const m of moves) {
          const j = A[a * 18 + m] * nb + B(b, m);
          if (P[j] === 255) ((P[j] = d + 1), n++);
        }
      }
  }
  return P;
};
const sliceMove = (b, m) => SL[SSM[b * 24 * 18 + m]];
const TS = prune(2187, 495, TM, sliceMove, SL0, ALL);
const FS = prune(2048, 495, FM, sliceMove, SL0, ALL);
const CSP = prune(40320, 24, CPM, (b, m) => SPM[b * 18 + m], SP0, G1M);
const ESP = prune(40320, 24, EPM, (b, m) => SPM[b * 18 + m], SP0, G1M);
LOG("small tables");

// ---- the phase-1 table: flip x slice classes under the 8 UD symmetries, times twist, 4 bits an entry
const SU4 = mk(
  [3, 0, 1, 2, 7, 4, 5, 6],
  Z8,
  [3, 0, 1, 2, 7, 4, 5, 6, 11, 8, 9, 10],
  [0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1],
);
const SF2 = mk(
  [5, 4, 7, 6, 1, 0, 3, 2],
  Z8,
  [6, 5, 4, 7, 2, 1, 0, 3, 9, 8, 11, 10],
  Z12,
);
const SYM = [];
for (let a = 0, x = ID; a < 2; a++, x = mul(x, SF2))
  for (let b = 0, y = x; b < 4; b++, y = mul(y, SU4)) SYM.push(y);
const SINV = SYM.map(inv);
const SYMINV = SYM.map((s) => SYM.findIndex((t) => eq(mul(s, t), ID)));
const conj = (x, s) => mul(mul(SINV[s], x), SYM[s]);
const TC = new Uint16Array(2187 * 8);
for (let t = 0; t < 2187; t++)
  for (let u = 0; u < 8; u++) TC[t * 8 + u] = twist(conj(fromTwist(t), u));
const CS = new Int32Array(2048 * 495).fill(-1); // flip*495+slice -> class*8+sym
const REP = [];
const STAB = [];
for (let r = 0; r < 2048 * 495; r++) {
  if (CS[r] >= 0) continue;
  const c = REP.length;
  const x = fromFlip((r / 495) | 0, fromSS((r % 495) * 24));
  REP.push(r);
  let st = 0;
  for (let s = 0; s < 8; s++) {
    const y = conj(x, s);
    const q = flip(y) * 495 + SL[sliceS(y)];
    if (q === r) st |= 1 << s;
    if (CS[q] < 0) CS[q] = c * 8 + SYMINV[s];
  }
  STAB.push(st);
}
const NC = REP.length;
const P = new Uint8Array((NC * 2187 + 1) >> 1); // stores depth+1, 0 while unknown
const getP = (i) => (P[i >> 1] >> ((i & 1) << 2)) & 15;
const setP = (i, v) => (P[i >> 1] |= v << ((i & 1) << 2));
{
  const Q = new Int32Array(+(process.env.QS ?? 1 << 22));
  let qh = 0,
    qt = 0;
  const c0 = CS[SL0] >> 3;
  setP(c0 * 2187, 1);
  Q[qt++] = c0 * 2187;
  while (qh < qt) {
    const i = Q[qh++],
      d = getP(i);
    const c = (i / 2187) | 0,
      t = i - c * 2187,
      r = REP[c],
      f = (r / 495) | 0,
      s = (r % 495) * 24;
    for (let m = 0; m < 18; m++) {
      const cs = CS[FM[f * 18 + m] * 495 + SL[SSM[s * 18 + m]]];
      const c2 = cs >> 3,
        t2 = TC[TM[t * 18 + m] * 8 + (cs & 7)],
        b = c2 * 2187;
      if (getP(b + t2)) continue;
      const st = STAB[c2];
      for (let u = 0; u < 8; u++)
        if ((st >> u) & 1) {
          const j = b + TC[t2 * 8 + u];
          if (!getP(j)) {
            setP(j, d + 1);
            if (d + 1 <= EXP) Q[qt++] = j;
          }
        }
    }
  }
}
// phase-1 distance (exact to EXP, else EXP + 1)
const h1 = (t, f, s) => {
  const cs = CS[f * 495 + s];
  const v = getP((cs >> 3) * 2187 + TC[t * 8 + (cs & 7)]);
  return v ? v - 1 : EXP + 1;
};
LOG("phase-1 table", NC);

// ---- pre-move sequences: canonical, the move next to phase 2 outside G1
const BL = [[[]]];
for (let b = 1; b <= BMAX; b++) {
  BL.push([]);
  for (const s of BL[b - 1])
    for (const m of ALL) {
      if (s.length === 0 && G1(m)) continue;
      const fc = (m / 3) | 0,
        pf = s.length ? (s[s.length - 1] / 3) | 0 : -9;
      if (fc === pf || fc === pf - 3) continue;
      BL[b].push([...s, m]);
    }
}
const BC = BL.map((l) => l.map((s) => s.reduce((c, m) => mul(c, MV[m]), ID)));

// ---- search
let nodes = 0,
  limit = 0,
  best = 99,
  bestSol = null;
let axis = 0,
  inverse = false,
  vcube = ID,
  d1 = 0,
  Bm = [];
const path = new Int32Array(40);
const path2 = new Int32Array(40);
function p2(g, r, pf, cp, ep, sp) {
  nodes++;
  if (r === 0) return cp === 0 && ep === 0 && sp === SP0;
  for (const m of G1M) {
    const fc = (m / 3) | 0;
    if (fc === pf || fc === pf - 3) continue;
    const c2 = CPM[cp * 18 + m],
      e2 = EPM[ep * 18 + m],
      s2 = SPM[sp * 18 + m];
    if (CSP[c2 * 24 + s2] >= r || ESP[e2 * 24 + s2] >= r) continue;
    path2[g] = m;
    if (p2(g + 1, r - 1, fc, c2, e2, s2)) return true;
  }
  return false;
}
function finish(lastFace) {
  let c = vcube;
  for (let i = 0; i < d1; i++) c = mul(c, MV[path[i]]);
  const cp = cpr(c),
    ep = epr(c),
    sp = sliceS(c) % 24;
  const lim = Math.min(QMAX, best - 1 - d1 - Bm.length);
  for (let q = Math.max(CSP[cp * 24 + sp], ESP[ep * 24 + sp]); q <= lim; q++)
    if (p2(0, q, lastFace, cp, ep, sp)) {
      let sol = [...path.slice(0, d1), ...path2.slice(0, q), ...Bm].map(
        (m) => AXB[axis][m],
      );
      if (inverse) sol = sol.reverse().map(INVM);
      best = sol.length;
      bestSol = sol;
      LOG(
        "  found",
        best,
        "axis",
        axis,
        "inv",
        inverse,
        "d1",
        d1,
        "b",
        Bm.length,
        "q",
        q,
        "nodes",
        nodes,
      );
      return;
    }
}
const FACE = Int32Array.from(ALL, (m) => (m / 3) | 0);
const NG1 = ALL.filter((m) => !G1(m));
function p1(g, pf, t, f, s, cp) {
  if (++nodes > limit) return;
  if (Bm.length + g + CPD[cp] >= best) return;
  const r = d1 - g - 1;
  if (r === 0) {
    for (const m of NG1) {
      const fc = FACE[m];
      if (fc === pf || fc === pf - 3) continue;
      if (TM[t * 18 + m] !== 0 || FM[f * 18 + m] !== 0) continue;
      const s2 = SSM[s * 18 + m];
      if (SL[s2] !== SL0) continue;
      if (CSP[CPM[cp * 18 + m] * 24 + (s2 % 24)] < best - d1 - Bm.length)
        ((path[g] = m), finish(fc));
    }
    return;
  }
  for (let m = 0; m < 18; m++) {
    const fc = FACE[m];
    if (fc === pf || fc === pf - 3) {
      m += 2;
      continue;
    }
    const s2 = SSM[s * 18 + m],
      sl = SL[s2],
      t2 = TM[t * 18 + m];
    if (TS[t2 * 495 + sl] > r) continue;
    const f2 = FM[f * 18 + m];
    if (FS[f2 * 495 + sl] > r) continue;
    const cs = CS[f2 * 495 + sl];
    const v = getP((cs >> 3) * 2187 + TC[t2 * 8 + (cs & 7)]);
    if (v === 0 ? r <= EXP : v > r + 1) continue;
    const cp2 = CPM[cp * 18 + m];
    if (Bm.length + g + 1 + CPD[cp2] >= best) continue;
    path[g] = m;
    p1(g + 1, fc, t2, f2, s2, cp2);
  }
}

// ---- facelets (Kociemba's order) to cubies
const FACES = "URFDLB";
const parse = (s) => {
  const fl = (x) => 9 * FACES.indexOf(x[0]) + +x[1] - 1;
  const CF = [
    "U9R1F3",
    "U7F1L3",
    "U1L1B3",
    "U3B1R3",
    "D3F9R7",
    "D1L9F7",
    "D7B9L7",
    "D9R9B7",
  ].map((w) => [0, 2, 4].map((i) => fl(w.slice(i))));
  const EF = [
    "U6R2",
    "U8F2",
    "U4L2",
    "U2B2",
    "D6R8",
    "D2F8",
    "D4L8",
    "D8B8",
    "F6R4",
    "F4L6",
    "B6L4",
    "B4R6",
  ].map((w) => [0, 2].map((i) => fl(w.slice(i))));
  const CC = ["URF", "UFL", "ULB", "UBR", "DFR", "DLF", "DBL", "DRB"];
  const EC = [
    "UR",
    "UF",
    "UL",
    "UB",
    "DR",
    "DF",
    "DL",
    "DB",
    "FR",
    "FL",
    "BL",
    "BR",
  ];
  const c = ID.slice();
  for (let i = 0; i < 8; i++) {
    let o = 0;
    while (s[CF[i][o]] !== "U" && s[CF[i][o]] !== "D") o++;
    c[i] = CC.indexOf(
      s[CF[i][o]] + s[CF[i][(o + 1) % 3]] + s[CF[i][(o + 2) % 3]],
    );
    c[8 + i] = o;
  }
  for (let i = 0; i < 12; i++) {
    const a = s[EF[i][0]] + s[EF[i][1]];
    const j = EC.indexOf(a);
    c[16 + i] = j >= 0 ? j : EC.indexOf(a[1] + a[0]);
    c[28 + i] = j >= 0 ? 0 : 1;
  }
  return c;
};

const ids = readdirSync(I).sort();
let spent = 0;
for (let k = 0; k < ids.length; k++) {
  const id = ids[k];
  const X = parse(readFileSync(join(I, id, "cube.txt"), "utf8").trim());
  const Xi = inv(X);
  const V = [0, 1, 2, 3, 4, 5].map((v) =>
    mul(mul(AXI[v % 3], v < 3 ? X : Xi), AXC[v % 3]),
  );
  // phase-1 coordinates and bound of every (view, pre-moves) start
  const ST = V.map((v) =>
    BC.map((l) => {
      const a = new Int32Array(l.length * 5);
      l.forEach((bc, i) => {
        const x = mul(bc, v);
        const t = twist(x),
          f = flip(x),
          s = sliceS(x);
        a.set(
          [
            t,
            f,
            s,
            cpr(x),
            Math.max(TS[t * 495 + SL[s]], FS[f * 495 + SL[s]], h1(t, f, SL[s])),
          ],
          i * 5,
        );
      });
      return a;
    }),
  );
  best = 99;
  bestSol = null;
  nodes = 0;
  // an equal share of the node budget per cube, rolling forward whatever an earlier cube left unused.
  limit = (TOTAL - spent) / (ids.length - k);
  const lb = Math.max(...ST.map((a) => a[0][4]));
  for (let more = 0; !bestSol && !eq(X, ID); more++) {
    if (more) limit += 1e6; // nothing found yet: search on
    for (let D = lb; D < best && nodes < limit; D++)
      for (let b = 0; b <= BMAX && b < D; b++)
        for (let v = 0; v < 6; v++) {
          axis = v % 3;
          inverse = v >= 3;
          d1 = D - b;
          const a = ST[v][b];
          for (let i = 0; i < BL[b].length && nodes < limit; i++) {
            if (a[i * 5 + 4] > d1) continue;
            vcube = mul(BC[b][i], V[v]);
            Bm = BL[b][i];
            p1(0, -9, a[i * 5], a[i * 5 + 1], a[i * 5 + 2], a[i * 5 + 3]);
          }
        }
  }
  spent += nodes;
  const txt = (bestSol ?? [])
    .map((m) => FACES[(m / 3) | 0] + ["", "2", "'"][m % 3])
    .join(" ");
  LOG(id, "len", bestSol?.length, "nodes", nodes, "lb", lb, txt);
  mkdirSync(join(O, id), { recursive: true });
  writeFileSync(join(O, id, "solution.txt"), txt + "\n");
}
