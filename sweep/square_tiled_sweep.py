"""Sweep square_tiled Prym origamis for plus-block matches.

Bounds, both orientations, exactly the home_search.py family:
  length 2 and 4, exponents in {±1,±2,±3,±4}
  length 6, exponents in {±1,±2}
  H-first and V-first, alternating, left-to-right product as in home_search.py.
No trace cutoff.
"""
import json, glob, os, sys, math, time, heapq
from collections import Counter

# origami.py and ohom.py live next to the catalogs in prym-direction-check/square_tiled.
_DATA = sys.argv[1] if len(sys.argv) > 1 else os.environ.get("PRYM_SQUARE_TILED", "")
if not _DATA:
    raise SystemExit("usage: square_tiled_sweep.py /path/to/prym-direction-check/square_tiled")
sys.path.insert(0, _DATA)
from origami import stratum, cycles, fixed_points
from ohom import Origami
import sympy as sp
from sympy.matrices.normalforms import smith_normal_decomp

KS_SHORT = [-4, -3, -2, -1, 1, 2, 3, 4]
KS_LONG = [-2, -1, 1, 2]

# Exact PR #1 pair, not the 4-decimal rounding.
RHO_REF = 26 + 15 * math.sqrt(3)
BETA_REF = 17 + 12 * math.sqrt(2)
ALPHA_REF = 8 + 3 * math.sqrt(7)
TARGET_A = (
    math.log(BETA_REF) / math.log(RHO_REF),
    math.log(ALPHA_REF) / math.log(RHO_REF),
)
TARGET_B = (2 / 3, 1 / 3)


def zkernel(A):
    A = sp.Matrix(A)
    a, s, t = smith_normal_decomp(A, domain=sp.ZZ)
    cols = [t[:, j] for j in range(A.cols) if all(int(x) == 0 for x in a[:, j])]
    if not cols:
        return []
    M = sp.Matrix.hstack(*cols)
    return [[int(M[i, j]) for i in range(M.rows)] for j in range(M.cols)]  # list of columns


def cols_to_rows(cols):
    if not cols:
        return []
    n = len(cols[0])
    return [[cols[j][i] for j in range(len(cols))] for i in range(n)]


def mat_of_sp(M):
    return [[int(M[i, j]) for j in range(M.cols)] for i in range(M.rows)]


def mm(A, B):
    n = len(A)
    m = len(B[0])
    p = len(B)
    C = [[0] * m for _ in range(n)]
    for i in range(n):
        Ai = A[i]
        Ci = C[i]
        for k in range(p):
            aik = Ai[k]
            if aik == 0:
                continue
            Bk = B[k]
            for j in range(m):
                Cij = Bk[j]
                if Cij:
                    Ci[j] += aik * Cij
    return C


def mm2(A, B):
    return (
        A[0] * B[0] + A[1] * B[2],
        A[0] * B[1] + A[1] * B[3],
        A[2] * B[0] + A[3] * B[2],
        A[2] * B[1] + A[3] * B[3],
    )


def eye(n):
    return [[1 if i == j else 0 for j in range(n)] for i in range(n)]


def pow_mat(A, k):
    R = eye(len(A))
    for _ in range(k):
        R = mm(R, A)
    return R


def trace8(A):
    return sum(A[i][i] for i in range(len(A)))


def det2_tuple(D):
    return D[0] * D[3] - D[1] * D[2]


def tr2_tuple(D):
    return D[0] + D[3]


def mat_key(A):
    return tuple(tuple(row) for row in A)


def charpoly4(A):
    """det(tI-A), lowest degree first. Faddeev–LeVerrier."""
    n = 4

    def mm4(X, Y):
        Z = [[0] * n for _ in range(n)]
        for i in range(n):
            Xi = X[i]
            Zi = Z[i]
            for k in range(n):
                x = Xi[k]
                if not x:
                    continue
                Yk = Y[k]
                for j in range(n):
                    y = Yk[j]
                    if y:
                        Zi[j] += x * y
        return Z

    M = [row[:] for row in A]
    highest = [1]
    for k in range(1, n + 1):
        tr = M[0][0] + M[1][1] + M[2][2] + M[3][3]
        if tr % k != 0:
            raise ValueError(f"non integral leverrier {tr} / {k}")
        ck = -tr // k
        highest.append(ck)
        if k < n:
            for i in range(n):
                M[i][i] += ck
            M = mm4(A, M)
    return list(reversed(highest))


def factor_reciprocal(c):
    """Factor a palindromic det(tI-A) of degree 4 with constant term ±1.
    Returns list of (kind, trace_or_root_info).
    kind 'hyp' means t^2 - tr t + 1 with |tr|>=0 the matrix-trace of that factor
    (char poly t^2 - tr t + 1).
    """
    if len(c) != 5 or c[4] != 1:
        return None
    # palindromic c[0],c[1],c[2],c[1],c[0] or anti?
    if c[0] == 1 and c[3] == c[1]:
        # (t^2 - r t + 1)(t^2 - s t + 1) = t^4 - (r+s) t^3 + (2+rs) t^2 - (r+s) t + 1
        # lowest first: [1, -(r+s), 2+rs, -(r+s), 1]
        # so c[1] = -(r+s), c[2] = 2+rs
        sm = -c[1]  # r+s
        prod = c[2] - 2  # rs
        disc = sm * sm - 4 * prod
        if disc < 0:
            return [("irreducible", c)]
        root = int(math.isqrt(disc))
        if root * root != disc or (sm + root) % 2 != 0:
            return [("irreducible", c)]
        r = (sm + root) // 2
        s = sm - r
        return [("quad", r), ("quad", s)]
    if c[0] == -1:
        return [("det-1", c)]
    return [("other", c)]


def abs_traces(factors):
    out = []
    for kind, val in factors:
        if kind == "quad":
            out.append(abs(int(val)))
    return out


def log_lambda(T):
    T = abs(int(T))
    if T <= 2:
        return 0.0
    Tf = float(T)
    if Tf > 1e8:
        return math.log(Tf)
    return math.log((Tf + math.sqrt(Tf * Tf - 4.0)) / 2.0)


def exponents_from_factors(factors, log_rho):
    exps = []
    for kind, val in factors:
        if kind != "quad":
            continue
        tr = abs(int(val))
        if tr <= 2:
            exps.append(0.0)
        else:
            exps.append(log_lambda(tr) / log_rho)
    exps.sort(reverse=True)
    while len(exps) < 2:
        exps.append(0.0)
    return (exps[0], exps[1])


def dist(p, q):
    return math.hypot(p[0] - q[0], p[1] - q[1])


def power_traces(base, limit=12):
    """Traces T_k = u^k + u^{-k} for u+u^{-1}=base, k=1..limit."""
    seq = []
    a, b = 2, base  # T0, T1
    for _ in range(limit):
        seq.append(b)
        a, b = b, base * b - a
    return seq


TR_A_34 = set(power_traces(34))
TR_A_16 = set(power_traces(16))
TR_B = set(power_traces(4))  # powers of 2+√3
TR_B_14 = set(power_traces(14))  # powers of (2+√3)^2


def classify_match(traces):
    """traces: list of absolute matrix-traces of the quadratic factors."""
    ts = sorted(abs(t) for t in traces)
    info = []
    if ts == [16, 34]:
        info.append("exact-abs-a")
    if len(ts) == 2 and ts[0] in TR_A_16 and ts[1] in TR_A_34:
        k16 = power_traces(16).index(ts[0]) + 1
        k34 = power_traces(34).index(ts[1]) + 1
        info.append(f"power-a:{k16},{k34}")
    elif len(ts) == 2 and ts[0] in TR_A_34 and ts[1] in TR_A_16:
        info.append("power-a-swapped")
    if len(ts) == 2 and all(t in TR_B for t in ts):
        i0 = power_traces(4).index(ts[0]) + 1
        i1 = power_traces(4).index(ts[1]) + 1
        info.append(f"power-b:{i0},{i1}")
        if ts == [4, 14]:
            info.append("exact-abs-b")
    return info


def poly_sign_kind(factors):
    """Return 'plus-signs', 'minus-signs', 'mixed', or 'other' for two quads.
    char poly t^2 - tr t + 1. Target (a) written (t^2+34t+1)(t^2+16t+1)
    means both matrix traces are negative: tr = -34 and tr = -16.
    t -> -t sends tr to -tr.
    """
    quads = [val for kind, val in factors if kind == "quad"]
    if len(quads) != 2:
        return "other"
    signs = [1 if q > 0 else (-1 if q < 0 else 0) for q in quads]
    if signs == [-1, -1]:
        return "both-negative-trace"
    if signs == [1, 1]:
        return "both-positive-trace"
    return "mixed-sign"


def build_origami(raw):
    O = Origami(raw["r"], raw["u"], raw["sigma"])
    if O.g2 != 8:
        return None
    Prym = mat_of_sp(O.P)
    Th = mat_of_sp(O.Th)
    Tv = mat_of_sp(O.Tv)
    Thi = mat_of_sp(O.Thi)
    Tvi = mat_of_sp(O.Tvi)
    # integer ± bases as row-matrices (8 x 4)
    Bp_cols = zkernel(O.P - sp.eye(8))
    Bm_cols = zkernel(O.P + sp.eye(8))
    if len(Bp_cols) != 4 or len(Bm_cols) != 4:
        return None
    Bp = cols_to_rows(Bp_cols)  # 8 x 4
    Bm = cols_to_rows(Bm_cols)

    def gram_inv(B):
        # G = B^T B
        BT = list(zip(*B))  # 4 x 8
        G = mm([list(r) for r in BT], B)
        det = int(sp.Matrix(G).det())
        adj = sp.Matrix(G).adjugate()
        Adj = [[int(adj[i, j]) for j in range(4)] for i in range(4)]
        return det, Adj, [list(r) for r in BT]

    detp, Adjp, BpT = gram_inv(Bp)
    detm, Adjm, BmT = gram_inv(Bm)
    return {
        "sh": int(O.sh),
        "sv": int(O.sv),
        "Th": Th,
        "Tv": Tv,
        "Thi": Thi,
        "Tvi": Tvi,
        "Prym": Prym,
        "Bp": Bp,
        "Bm": Bm,
        "BpT": BpT,
        "BmT": BmT,
        "detp": detp,
        "detm": detm,
        "Adjp": Adjp,
        "Adjm": Adjm,
    }


def block_action(M, BT, Adj, detG):
    # (Adj/det) * (BT * M * B) but B is not stored; BT is B^T, and B = (BT)^T
    B = [list(r) for r in zip(*BT)]
    MB = mm(M, B)  # 8 x 4
    GMB = mm(BT, MB)  # 4 x 4
    Num = mm(Adj, GMB)
    out = [[0] * 4 for _ in range(4)]
    for i in range(4):
        for j in range(4):
            if Num[i][j] % detG != 0:
                raise ValueError("non integral block")
            out[i][j] = Num[i][j] // detG
    return out


def divides_quad(factors, tr):
    return any(kind == "quad" and val == tr for kind, val in factors)


def top_multiplicity(factors, tr_abs):
    return sum(1 for kind, val in factors if kind == "quad" and abs(val) == tr_abs)


def sweep_one(data, orient):
    """Return stats for one orientation family."""
    Hpow = {}
    Vpow = {}
    Dh = {}
    Dv = {}
    sh, sv = data["sh"], data["sv"]
    for k in range(1, 5):
        Hpow[k] = pow_mat(data["Th"], k)
        Hpow[-k] = pow_mat(data["Thi"], k)
        Vpow[k] = pow_mat(data["Tv"], k)
        Vpow[-k] = pow_mat(data["Tvi"], k)
        # derivative: H_k = [[1, k*sh],[0,1]], V_k = [[1,0],[-k*sv,1]]
        Dh[k] = (1, k * sh, 0, 1)
        Dh[-k] = (1, -k * sh, 0, 1)
        Dv[k] = (1, 0, -k * sv, 1)
        Dv[-k] = (1, 0, k * sv, 1)

    seen = {}
    n_words = 0
    n_nonpa = 0

    def consider(M, D):
        nonlocal n_words, n_nonpa
        n_words += 1
        tr = tr2_tuple(D)
        det = det2_tuple(D)
        if det != 1 or abs(tr) <= 2:
            n_nonpa += 1
            return
        key = mat_key(M)
        if key in seen:
            seen[key][0] += 1
            return
        seen[key] = [1, D, tr]

    def walk(length, ks):
        dirs = [("H" if i % 2 == 0 else "V") if orient == "H" else ("V" if i % 2 == 0 else "H") for i in range(length)]

        def rec(pos, M, D):
            if pos == length:
                consider(M, D)
                return
            d = dirs[pos]
            pows = Hpow if d == "H" else Vpow
            derv = Dh if d == "H" else Dv
            for k in ks:
                rec(pos + 1, mm(M, pows[k]), mm2(D, derv[k]))

        rec(0, eye(8), (1, 0, 0, 1))

    walk(2, KS_SHORT)
    walk(4, KS_SHORT)
    walk(6, KS_LONG)
    return n_words, n_nonpa, seen


def num_abs_traces(c):
    """Absolute values of t+1/t for a reciprocal quartic [1, A, B, A, 1]."""
    if not (len(c) == 5 and c[0] == 1 and c[4] == 1 and c[1] == c[3]):
        return None
    A = c[1]
    B = c[2]
    disc = A * A - 4 * (B - 2)
    if disc < 0:
        return None
    sd = math.sqrt(float(disc))
    return [abs((-A + sd) / 2.0), abs((-A - sd) / 2.0)]


def analyze_seen(data, seen):
    """Classify distinct matrices. Returns n_pa, n_deg, n_irred_plus, rows."""
    rows = []
    n_deg = 0
    n_pa = 0
    n_irred = 0
    for key, (mult, D, tr) in seen.items():
        M = [list(r) for r in key]
        try:
            Mp = block_action(M, data["BpT"], data["Adjp"], data["detp"])
            Mm = block_action(M, data["BmT"], data["Adjm"], data["detm"])
            cp = charpoly4(Mp)
            cm = charpoly4(Mm)
        except Exception:
            n_deg += 1
            continue
        fm = factor_reciprocal(cm)
        if fm is None or any(k != "quad" for k, _ in fm) or not divides_quad(fm, tr):
            n_deg += 1
            continue
        fp = factor_reciprocal(cp)
        split = fp is not None and all(k == "quad" for k, _ in fp)
        if split:
            plus_abs = [abs(v) for _, v in fp]
            top_is_int = True
        else:
            plus_abs = num_abs_traces(cp)
            top_is_int = False
            if plus_abs is None:
                n_deg += 1
                continue
        minus_abs = [abs(v) for _, v in fm]
        top = max(plus_abs + minus_abs)
        # Float traces from an irreducible quartic must not exceed the dilatation.
        if top > abs(tr) + 1e-6:
            n_deg += 1
            continue
        if abs(top - abs(tr)) > 1e-6:
            n_deg += 1
            continue
        simple = top_multiplicity(fm, abs(tr)) == 1 and all(abs(a - abs(tr)) > 1e-6 for a in plus_abs)
        if not split:
            n_irred += 1
        n_pa += 1
        log_rho = log_lambda(tr)
        if split:
            exps = exponents_from_factors(fp, log_rho)
            traces = [v for _, v in fp]
            match = classify_match([abs(t) for t in traces])
            sign = poly_sign_kind(fp)
        else:
            exps_raw = []
            for a in plus_abs:
                if a <= 2:
                    exps_raw.append(0.0)
                else:
                    exps_raw.append(math.log((a + math.sqrt(a * a - 4.0)) / 2.0) / log_rho)
            exps_raw.sort(reverse=True)
            while len(exps_raw) < 2:
                exps_raw.append(0.0)
            exps = (exps_raw[0], exps_raw[1])
            traces = plus_abs
            match = []
            sign = "irreducible"
        rows.append({
            "tr": int(tr),
            "D": D,
            "mult": mult,
            "plus": cp,
            "minus": cm,
            "plus_traces": traces,
            "exps": exps,
            "da": dist(exps, TARGET_A),
            "db": dist(exps, TARGET_B),
            "sign": sign,
            "simple_top": simple,
            "match": match,
            "split": split,
        })
    return n_pa, n_deg, n_irred, rows


def main():
    files = sorted(glob.glob(os.path.join(_DATA, "cat_*.json")))
    catalog = []
    for f in files:
        data = json.load(open(f))
        for i, raw in enumerate(data):
            catalog.append((os.path.basename(f), i, raw))
    print(f"origamis {len(catalog)} files {len(files)}", flush=True)
    strata = Counter()
    for _, _, raw in catalog:
        strata[tuple(stratum(raw["r"], raw["u"]))] += 1
    print("strata", dict(strata), flush=True)

    # validate charpoly on a known matrix
    A = [[-35, 36, 0, 0], [-1, 1, 0, 0], [0, 0, -17, -3], [0, 0, 6, 1]]
    print("charpoly check", charpoly4(A), factor_reciprocal(charpoly4(A)), flush=True)

    summary = {
        "bounds": "home_search.py lengths 2,4 (k=±1..±4) and 6 (k=±1,±2); H-first and V-first; no trace cutoff",
        "target_a_exact": TARGET_A,
        "n_origamis": len(catalog),
        "strata": {str(k): v for k, v in strata.items()},
        "words": 0,
        "non_pa_words": 0,
        "hyperbolic_words": 0,
        "distinct_hyperbolic_matrices": 0,
        "pseudo_anosov": 0,
        "pseudo_anosov_irreducible_plus": 0,
        "degenerate": 0,
        "match_a": [],
        "match_b": [],
    }
    # max-heaps of (-dist, rec), size 15, so the worst kept is heap[0]
    closest_a = []
    closest_b = []

    def keep_close(heap, dist, rec, limit=15):
        payload = (
            dist,
            rec["file"],
            rec["entry"],
            rec["global_index"],
            rec["stratum"],
            rec["trace"],
            tuple(rec["derivative"]),
            tuple(rec["plus"]),
            tuple(rec["minus"]),
            rec["exponents"],
            tuple(rec["match"]),
            rec["sign"],
            rec["simple_top"],
            rec["word_multiplicity"],
            rec["N"],
            rec["sh"],
            rec["sv"],
        )
        if len(heap) < limit:
            heapq.heappush(heap, (-dist, payload))
        elif dist < -heap[0][0]:
            heapq.heapreplace(heap, (-dist, payload))

    t0 = time.time()
    for gi, (fn, ei, raw) in enumerate(catalog):
        st = stratum(raw["r"], raw["u"])
        data = build_origami(raw)
        if data is None:
            print(f"skip build {fn}#{ei}", flush=True)
            summary["degenerate"] += 1
            continue
        tw = time.time()
        seen_all = {}
        for orient in ("H", "V"):
            n_words, n_nonpa, seen = sweep_one(data, orient)
            summary["words"] += n_words
            summary["non_pa_words"] += n_nonpa
            for key, val in seen.items():
                if key in seen_all:
                    seen_all[key][0] += val[0]
                else:
                    seen_all[key] = val
        n_pa, n_deg, n_irred, rows = analyze_seen(data, seen_all)
        summary["pseudo_anosov"] += n_pa
        summary["pseudo_anosov_irreducible_plus"] += n_irred
        summary["degenerate"] += n_deg
        summary["distinct_hyperbolic_matrices"] += len(seen_all)
        summary["hyperbolic_words"] += sum(v[0] for v in seen_all.values())
        for row in rows:
            rec = {
                "file": fn,
                "entry": ei,
                "global_index": gi,
                "stratum": st,
                "N": len(raw["r"]),
                "sh": data["sh"],
                "sv": data["sv"],
                "trace": row["tr"],
                "derivative": list(row["D"]),
                "word_multiplicity": row["mult"],
                "plus": row["plus"],
                "minus": row["minus"],
                "plus_traces": row["plus_traces"],
                "exponents": row["exps"],
                "dist_a": row["da"],
                "dist_b": row["db"],
                "sign": row["sign"],
                "simple_top": row["simple_top"],
                "match": row["match"],
            }
            tags = row["match"]
            if any(m == "exact-abs-a" or m.startswith("power-a") for m in tags):
                summary["match_a"].append(rec)
            if any(m == "exact-abs-b" or m.startswith("power-b") for m in tags):
                summary["match_b"].append(rec)
            keep_close(closest_a, row["da"], rec)
            keep_close(closest_b, row["db"], rec)
        print(
            f"[{gi:3d}] {fn}#{ei} N={len(raw['r'])} stratum {st} sh {data['sh']} sv {data['sv']} "
            f"hypM {len(seen_all)} pA {n_pa} irred {n_irred} deg {n_deg} {time.time()-tw:.1f}s",
            flush=True,
        )

    def dump_close(heap):
        items = sorted((-d, p) for d, p in heap)
        out = []
        for dist, p in items:
            out.append({
                "dist": dist,
                "file": p[1],
                "entry": p[2],
                "global_index": p[3],
                "stratum": list(p[4]),
                "trace": p[5],
                "derivative": list(p[6]),
                "plus": list(p[7]),
                "minus": list(p[8]),
                "exponents": p[9],
                "match": list(p[10]),
                "sign": p[11],
                "simple_top": p[12],
                "word_multiplicity": p[13],
                "N": p[14],
                "sh": p[15],
                "sv": p[16],
            })
        return out

    summary["closest_a"] = dump_close(closest_a)
    summary["closest_b"] = dump_close(closest_b)
    summary["seconds"] = time.time() - t0

    out = {
        "bounds": summary["bounds"],
        "target_a_exact_exponents": summary["target_a_exact"],
        "n_origamis": summary["n_origamis"],
        "strata": summary["strata"],
        "words": summary["words"],
        "non_pa_words": summary["non_pa_words"],
        "hyperbolic_words": summary["hyperbolic_words"],
        "distinct_hyperbolic_matrices": summary["distinct_hyperbolic_matrices"],
        "pseudo_anosov": summary["pseudo_anosov"],
        "pseudo_anosov_irreducible_plus": summary["pseudo_anosov_irreducible_plus"],
        "degenerate": summary["degenerate"],
        "n_match_a": len(summary["match_a"]),
        "n_match_b": len(summary["match_b"]),
        "match_a": summary["match_a"],
        "match_b": summary["match_b"],
        "closest_a": summary["closest_a"],
        "closest_b": summary["closest_b"],
        "seconds": summary["seconds"],
    }
    # matches may be huge; store separately and a compact unique-poly summary
    path = os.path.join(os.path.dirname(__file__), "sweep_out.json")
    with open(path, "w") as f:
        json.dump(out, f)
    print("WROTE", path, "match_a", len(summary["match_a"]), "match_b", len(summary["match_b"]), "sec", summary["seconds"], flush=True)


if __name__ == "__main__":
    main()
