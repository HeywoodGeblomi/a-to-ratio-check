#!/usr/bin/env python3
"""Independent check of the affine homology action certified in ExactPlusRatio.lean.

The origami is square_tiled/cat_10_11.json entry 5 (0-based) of
HeywoodGeblomi/prym-direction-check at 02f25dfa. Squares are glued by the right
permutation r and the up permutation u. H_1 is the cycle lattice of the dual
graph of squares, modulo the contractible loops around vertices, with the
algebraic intersection form. An affine automorphism with derivative g in SL(2,Z)
is a lift of the linear map g on the torus; its action on H_1 is the pushforward
of dual cycles along those lifts. Cylinder multitwists are not used.

Running this file rebuilds that action and checks it against the stored matrices.
"""
import sympy as sp

def kernel_basis(A):
    """Z-basis of {x in Z^n : A x = 0}, columns of an n x nullity matrix as a list of column matrices.
    A is an integer matrix m x n. Basis is saturated (unimodular column ops)."""
    A = sp.Matrix(A)
    m, n = A.shape
    B = sp.Matrix(A)
    U = sp.eye(n)
    col = 0
    for i in range(m):
        while True:
            nz = [j for j in range(col, n) if B[i, j] != 0]
            if not nz:
                break
            j0 = min(nz, key=lambda j: abs(int(B[i, j])))
            if j0 != col:
                B.col_swap(j0, col)
                U.col_swap(j0, col)
            if int(B[i, col]) < 0:
                B[:, col] = -B[:, col]
                U[:, col] = -U[:, col]
            piv = int(B[i, col])
            progressed = False
            for j in range(col + 1, n):
                aij = int(B[i, j])
                if aij == 0:
                    continue
                q = aij // piv  # floor div
                if q != 0:
                    B[:, j] = B[:, j] - q * B[:, col]
                    U[:, j] = U[:, j] - q * U[:, col]
                if int(B[i, j]) != 0:
                    progressed = True
            if not progressed and all(int(B[i, j]) == 0 for j in range(col + 1, n)):
                col += 1
                break
            # if pivot no longer smallest, loop swaps it
    basis = [U[:, j] for j in range(col, n)]
    for b in basis:
        if A * b != sp.zeros(m, 1):
            raise RuntimeError("kernel vector is not in the kernel")
    return basis

def smith_with_transforms(A):
    """Return S, P, Q with P*A*Q = S and P, Q in GL(Z)."""
    A = sp.Matrix(A)
    m, n = A.shape
    P = sp.eye(m)
    Q = sp.eye(n)
    B = sp.Matrix(A)
    t = 0
    while t < min(m, n):
        guard = 0
        while True:
            guard += 1
            if guard > 10000:
                raise RuntimeError("smith did not terminate")
            nz = [(i, j) for i in range(t, m) for j in range(t, n) if int(B[i, j]) != 0]
            if not nz:
                return B, P, Q
            i0, j0 = min(nz, key=lambda ij: abs(int(B[ij[0], ij[1]])))
            if i0 != t:
                B.row_swap(t, i0)
                P.row_swap(t, i0)
            if j0 != t:
                B.col_swap(t, j0)
                Q.col_swap(t, j0)
            if int(B[t, t]) < 0:
                B[:, t] = -B[:, t]
                Q[:, t] = -Q[:, t]
            piv = int(B[t, t])
            for j in range(t + 1, n):
                a = int(B[t, j])
                if a == 0:
                    continue
                q = a // piv
                if q:
                    B[:, j] = B[:, j] - q * B[:, t]
                    Q[:, j] = Q[:, j] - q * Q[:, t]
            for i in range(t + 1, m):
                a = int(B[i, t])
                if a == 0:
                    continue
                q = a // piv
                if q:
                    B[i, :] = B[i, :] - q * B[t, :]
                    P[i, :] = P[i, :] - q * P[t, :]
            row_clear = all(int(B[t, j]) == 0 for j in range(t + 1, n))
            col_clear = all(int(B[i, t]) == 0 for i in range(t + 1, m))
            if not (row_clear and col_clear):
                continue
            bad = None
            for i in range(t + 1, m):
                for j in range(t + 1, n):
                    if int(B[i, j]) % piv != 0:
                        bad = j
                        break
                if bad is not None:
                    break
            if bad is not None:
                B[:, t] = B[:, t] + B[:, bad]
                Q[:, t] = Q[:, t] + Q[:, bad]
                continue
            t += 1
            break
    return B, P, Q

import json
import math
from collections import deque
from fractions import Fraction

import sympy as sp

# ---------------------------------------------------------------------------
# Permutations and transport
# ---------------------------------------------------------------------------

def inv(p):
    q = [0] * len(p)
    for i, x in enumerate(p):
        q[x] = i
    return q


class Corner(Exception):
    pass


def mod1(x: Fraction) -> Fraction:
    return x - math.floor(x)


def transport(r, u, ri, ui, sq, x, y, dx, dy, record=None):
    """Straight walk on the square-tiled surface.

    record, if a list of length 2n, accumulates dual-edge crossings:
    R_0..R_{n-1}, U_0..U_{n-1}. Crossing rightward through the right side
    of square s contributes +1 to R_s; leftward through that same side
    contributes -1, and likewise for U.
    """
    n = len(r)
    x, y, dx, dy = Fraction(x), Fraction(y), Fraction(dx), Fraction(dy)
    steps = 0
    while dx != 0 or dy != 0:
        steps += 1
        if steps > 100000:
            raise RuntimeError("transport exceeded step limit")
        tx = ty = None
        if dx > 0:
            tx = (Fraction(1) - x) / dx
        elif dx < 0:
            tx = (Fraction(0) - x) / dx
        if dy > 0:
            ty = (Fraction(1) - y) / dy
        elif dy < 0:
            ty = (Fraction(0) - y) / dy
        hits = []
        if tx is not None:
            hits.append((tx, "v"))
        if ty is not None:
            hits.append((ty, "h"))
        hits.sort(key=lambda z: z[0])
        if len(hits) == 2 and hits[0][0] == hits[1][0]:
            if hits[0][0] <= 1:
                raise Corner()
            x += dx
            y += dy
            break
        t, kind = hits[0]
        if t > 1:
            x += dx
            y += dy
            break
        x = x + t * dx
        y = y + t * dy
        rem = Fraction(1) - t
        ndx = dx * rem
        ndy = dy * rem
        if kind == "v":
            if dx > 0:
                if record is not None:
                    record[sq] += 1
                sq = r[sq]
                x = Fraction(0)
            else:
                if record is not None:
                    record[ri[sq]] -= 1
                sq = ri[sq]
                x = Fraction(1)
        else:
            if dy > 0:
                if record is not None:
                    record[n + sq] += 1
                sq = u[sq]
                y = Fraction(0)
            else:
                if record is not None:
                    record[n + ui[sq]] -= 1
                sq = ui[sq]
                y = Fraction(1)
        dx, dy = ndx, ndy
    if x == 1:
        sq, x = r[sq], Fraction(0)
    if y == 1:
        sq, y = u[sq], Fraction(0)
    if x == 1:
        sq, x = r[sq], Fraction(0)
    return sq, x, y


def mat_det(g):
    return int(g[0][0]) * int(g[1][1]) - int(g[0][1]) * int(g[1][0])


def mat_mul(A, B):
    return [
        [A[0][0] * B[0][0] + A[0][1] * B[1][0], A[0][0] * B[0][1] + A[0][1] * B[1][1]],
        [A[1][0] * B[0][0] + A[1][1] * B[1][0], A[1][0] * B[0][1] + A[1][1] * B[1][1]],
    ]


def mat_inv(g):
    d = mat_det(g)
    if d not in (1, -1):
        raise ValueError(d)
    a, b = int(g[0][0]), int(g[0][1])
    c, e = int(g[1][0]), int(g[1][1])
    return [[d * e, -d * b], [-d * c, d * a]]


# ---------------------------------------------------------------------------
# Surface: vertices, dual cycles, intersection, quotient to H_1
# ---------------------------------------------------------------------------

SW, SE, NE, NW = 0, 1, 2, 3


class Surface:
    def __init__(self, r, u):
        self.r = list(r)
        self.u = list(u)
        self.n = len(r)
        self.ri = inv(self.r)
        self.ui = inv(self.u)
        self._vertices()
        self._cycles_and_intersection()

    # -- vertices (corners identified by edge gluings) ----------------------
    def _vertices(self):
        n = self.n
        parent = list(range(4 * n))

        def find(x):
            while parent[x] != x:
                parent[x] = parent[parent[x]]
                x = parent[x]
            return x

        def union(a, b):
            parent[find(a)] = find(b)

        for s in range(n):
            # right edge of s = left edge of r[s]
            union(4 * s + SE, 4 * self.r[s] + SW)
            union(4 * s + NE, 4 * self.r[s] + NW)
            # top edge of s = bottom edge of u[s]
            union(4 * s + NW, 4 * self.u[s] + SW)
            union(4 * s + NE, 4 * self.u[s] + SE)
        classes = {}
        for k in range(4 * n):
            classes.setdefault(find(k), []).append(k)
        self.corners_of_vertex = list(classes.values())
        self.V = len(self.corners_of_vertex)
        # stratum: a vertex with 4(k+1) corners is a zero of order k; 4 corners is regular
        orders = []
        for c in self.corners_of_vertex:
            m = len(c)
            if m % 4 != 0:
                raise RuntimeError(f"corner count {m} not divisible by 4")
            if m > 4:
                orders.append(m // 4 - 1)
        self.stratum = tuple(sorted(orders, reverse=True))
        chi = self.V - 2 * n + n
        # chi = 2 - 2g
        if (2 - chi) % 2:
            raise RuntimeError("euler")
        self.genus = (2 - chi) // 2
        self.b1 = 2 * self.genus

    def _next_ccw(self, s, corner):
        if corner == SW:
            return self.ri[s], SE
        if corner == SE:
            return self.ui[s], NE
        if corner == NE:
            return self.r[s], NW
        if corner == NW:
            return self.u[s], SW
        raise RuntimeError(corner)

    def _vertex_loop_coeffs(self, corners):
        """Dual-cycle of the CCW link of a vertex. Steps record edge crossings."""
        n = self.n
        coeff = [0] * (2 * n)
        s0, c0 = divmod(corners[0], 4)
        s, c = s0, c0
        seen = set()
        while (s, c) not in seen:
            seen.add((s, c))
            if c == SW:
                coeff[self.ri[s]] -= 1  # leftward across v, i.e. -R_{ri[s]}
            elif c == SE:
                coeff[n + self.ui[s]] -= 1
            elif c == NE:
                coeff[s] += 1
            elif c == NW:
                coeff[n + s] += 1
            s, c = self._next_ccw(s, c)
        if (s, c) != (s0, c0):
            raise RuntimeError("vertex link did not close")
        return coeff

    # -- dual graph, fundamental cycles, intersection -----------------------
    def _adj(self):
        n = self.n
        adj = [[] for _ in range(n)]
        for i in range(n):
            adj[i].append((self.r[i], ("R", i), +1))
            if self.r[i] != i:
                adj[self.r[i]].append((i, ("R", i), -1))
            adj[i].append((self.u[i], ("U", i), +1))
            if self.u[i] != i:
                adj[self.u[i]].append((i, ("U", i), -1))
        return adj

    def _cycles_and_intersection(self):
        n = self.n
        adj = self._adj()
        parent = [None] * n
        seen = [False] * n
        seen[0] = True
        tree = set()
        dq = deque([0])
        while dq:
            s = dq.popleft()
            for nb, eid, ori in adj[s]:
                if not seen[nb]:
                    seen[nb] = True
                    parent[nb] = (s, eid, ori)
                    tree.add(eid)
                    dq.append(nb)
        if not all(seen):
            raise RuntimeError("origami is not connected")

        def ancestors(node):
            chain = [node]
            while parent[node] is not None:
                prev, _, _ = parent[node]
                node = prev
                chain.append(node)
            return chain

        def upward_steps(node, stop):
            steps = []
            while node != stop:
                prev, eid, ori_down = parent[node]
                steps.append((node, eid, -ori_down))
                node = prev
            return steps

        def edge_source_ok(frm, eid, ori):
            kind, i = eid
            if kind == "R":
                return frm == (i if ori == 1 else self.r[i])
            return frm == (i if ori == 1 else self.u[i])

        cycles = []  # list of (coeff list, walk steps)
        edge_list = [("R", i) for i in range(n)] + [("U", i) for i in range(n)]
        for eid in edge_list:
            if eid in tree:
                continue
            kind, i = eid
            s = i
            nb = self.r[i] if kind == "R" else self.u[i]
            orient = +1
            if nb == s and kind in ("R", "U"):
                # loop chord
                steps = [(s, eid, orient)]
            else:
                anc_s = set(ancestors(s))
                lca = next(x for x in ancestors(nb) if x in anc_s)
                steps = [(s, eid, orient)]
                steps += upward_steps(nb, lca)
                up_s = []
                node = s
                while node != lca:
                    prev, eid_p, ori_down = parent[node]
                    up_s.append((node, prev, eid_p, -ori_down))
                    node = prev
                for node, prev, eid_p, ori_up in reversed(up_s):
                    steps.append((prev, eid_p, -ori_up))
            for frm, eid_s, ori in steps:
                if not edge_source_ok(frm, eid_s, ori):
                    raise RuntimeError(f"bad step {(frm, eid_s, ori)}")
            coeff = [0] * (2 * n)
            for _, eid_s, ori in steps:
                kind_s, i_s = eid_s
                coeff[i_s if kind_s == "R" else n + i_s] += ori
            cycles.append((coeff, steps))

        if len(cycles) != n + 1:
            raise RuntimeError(f"expected {n+1} fundamental cycles, got {len(cycles)}")

        # divergence check
        D = self._divergence_matrix()
        for coeff, _ in cycles:
            if D * sp.Matrix(coeff) != sp.zeros(n, 1):
                raise RuntimeError("fundamental cycle is not closed")

        self.fund_coeffs = [c for c, _ in cycles]
        self.fund_steps = [st for _, st in cycles]
        self.F = sp.Matrix.hstack(*[sp.Matrix(c) for c in self.fund_coeffs])  # 2n x (n+1)

        # integer cycle lattice from the kernel, compare index
        ker = kernel_basis(D)
        if len(ker) != n + 1:
            raise RuntimeError(f"cycle rank {len(ker)} != {n+1}")
        # fund cycles must be a Z-basis of the kernel: express each kernel vector in F
        for v in ker:
            _express(self.F, v)

        self.OmegaF = self._intersection_matrix()
        self._quotient()

    def _divergence_matrix(self):
        n = self.n
        D = sp.zeros(n, 2 * n)
        for i in range(n):
            D[i, i] += 1
            D[self.r[i], i] -= 1
            D[i, n + i] += 1
            D[self.u[i], n + i] -= 1
        return D

    def _walk_chords(self, steps):
        """List of (square, entry_side, exit_side) for a closed dual walk."""
        if not steps:
            return []
        dirs = []
        for frm, eid, ori in steps:
            kind, _ = eid
            if kind == "R":
                dirs.append("R" if ori == 1 else "L")
            else:
                dirs.append("U" if ori == 1 else "D")
        entry_from_prev = {"R": "W", "L": "E", "U": "S", "D": "N"}
        exit_of = {"R": "E", "L": "W", "U": "N", "D": "S"}
        chords = []
        m = len(steps)
        for i, (frm, _, _) in enumerate(steps):
            prev = dirs[(i - 1) % m]
            chords.append((frm, entry_from_prev[prev], exit_of[dirs[i]]))
        return chords

    def _intersection_matrix(self):
        m = len(self.fund_steps)
        chords = [self._walk_chords(st) for st in self.fund_steps]
        by_sq = []
        for ch in chords:
            buckets = {}
            for sq, en, ex in ch:
                buckets.setdefault(sq, []).append((en, ex))
            by_sq.append(buckets)
        idx = {"E": 0, "N": 1, "W": 2, "S": 3}

        def on_open_arc(a0, a1, x):
            if a0 < a1:
                return a0 < x < a1
            return x > a0 or x < a1

        def cross(enA, exA, enB, exB):
            a0, a1 = idx[enA], idx[exA]
            b0, b1 = idx[enB], idx[exB]
            if a0 == a1 or b0 == b1:
                return 0
            b0_in = on_open_arc(a0, a1, b0)
            b1_in = on_open_arc(a0, a1, b1)
            if b0_in == b1_in:
                return 0
            return 1 if b0_in else -1

        Om = sp.zeros(m)
        for i in range(m):
            for j in range(m):
                s = 0
                squares = set(by_sq[i]) | set(by_sq[j])
                for sq in squares:
                    for A in by_sq[i].get(sq, []):
                        for B in by_sq[j].get(sq, []):
                            s += cross(A[0], A[1], B[0], B[1])
                Om[i, j] = s
        return Om

    def _quotient(self):
        """Quotient the dual cycle lattice by vertex loops to get H_1."""
        m = self.F.cols  # n+1
        rels = []
        for corners in self.corners_of_vertex:
            coeff = self._vertex_loop_coeffs(corners)
            vec = sp.Matrix(coeff)
            if self._divergence_matrix() * vec != sp.zeros(self.n, 1):
                raise RuntimeError("vertex loop does not close")
            # holonomy of a contractible loop is 0
            hx, hy = hol_of(vec)
            if (hx, hy) != (0, 0):
                raise RuntimeError(f"vertex loop holonomy {(hx, hy)}")
            rels.append(_express(self.F, vec))
        # drop zero relations
        rels = [r for r in rels if any(int(x) != 0 for x in r)]
        if not rels:
            P = sp.eye(m)
            rank = 0
            factors = []
            Pinv = P
        else:
            R = sp.Matrix.hstack(*rels)
            S, P, Q = smith_with_transforms(R)
            if P.det() not in (1, -1) or Q.det() not in (1, -1):
                raise RuntimeError("smith transform not unimodular")
            factors = []
            for i in range(min(S.rows, S.cols)):
                d = int(S[i, i])
                if d != 0:
                    factors.append(d)
            rank = len(factors)
            if any(d != 1 for d in factors):
                raise RuntimeError(f"vertex loops not a saturated primitive lattice, factors {factors}")
            Pinv = P.inv()
            if Pinv * P != sp.eye(m):
                raise RuntimeError("Pinv")
        b = m - rank
        if b != self.b1:
            raise RuntimeError(f"H_1 rank {b} != 2g={self.b1} (vertex relation rank {rank}, V={self.V})")
        self.h1_rank = b
        # quotient coordinates q(v) = (P v)[rank:]
        self.q = P[rank:, :]
        self.lift = sp.Matrix.hstack(*[Pinv[:, rank + j] for j in range(b)])
        if self.q * self.lift != sp.eye(b):
            raise RuntimeError("q*lift != I")
        # vertex loops are null-homologous, so they pair to 0
        for r in rels:
            if self.OmegaF * r != sp.zeros(m, 1):
                raise RuntimeError("vertex loop has nonzero intersection with a cycle")
        self.Omega = sp.Matrix(self.lift.T * self.OmegaF * self.lift)
        if self.Omega.T != -self.Omega:
            raise RuntimeError("intersection form is not skew")
        det = int(self.Omega.det())
        if det not in (1, -1):
            raise RuntimeError(f"intersection form not unimodular, det={det}")
        self.intersection_det = det
        # holonomy of the H_1 basis (columns)
        hol_cols = []
        for j in range(b):
            cyc = self.F * self.lift[:, j]
            hol_cols.append(hol_of(cyc))
        self.Hol = sp.Matrix(2, b, lambda i, j: hol_cols[j][i])

    # -- affine lifts --------------------------------------------------------
    def find_lifts(self, g, basepoints=None):
        """All square maps sigma of affine automorphisms with derivative g.

        sigma[s] is the square containing the image of a fixed basepoint of square s.
        Returns list of (sigma list, local image coords, basepoint).
        """
        if mat_det(g) != 1:
            raise ValueError("derivative not in SL(2,Z)")
        if basepoints is None:
            basepoints = default_basepoints()
        found = []
        seen = set()
        for bp in basepoints:
            ix = mod1(g[0][0] * bp[0] + g[0][1] * bp[1])
            iy = mod1(g[1][0] * bp[0] + g[1][1] * bp[1])
            if ix == 0 or iy == 0:
                continue
            try:
                lifts = self._lifts_at(g, ix, iy)
            except Corner:
                continue
            for sigma in lifts:
                key = tuple(sigma)
                if key not in seen:
                    seen.add(key)
                    found.append((sigma, (ix, iy), bp))
            if found:
                # one good basepoint determines every lift; further basepoints
                # only repeat them (sigma is intrinsic)
                break
        return found

    def _lifts_at(self, g, ix, iy):
        n = self.n
        a, b = int(g[0][0]), int(g[0][1])
        c, d = int(g[1][0]), int(g[1][1])

        def apply_g(dx, dy):
            return a * dx + b * dy, c * dx + d * dy

        def neigh(s):
            return (
                (self.r[s], (1, 0)),
                (self.ri[s], (-1, 0)),
                (self.u[s], (0, 1)),
                (self.ui[s], (0, -1)),
            )

        # corner-hitting depends only on local coords, so probe once
        for hol in ((1, 0), (-1, 0), (0, 1), (0, -1)):
            gh = apply_g(*hol)
            transport(self.r, self.u, self.ri, self.ui, 0, ix, iy, gh[0], gh[1])

        lifts = []
        for t0 in range(n):
            sigma = {0: t0}
            dq = deque([0])
            ok = True
            while dq and ok:
                s = dq.popleft()
                for nb, hol in neigh(s):
                    gh = apply_g(*hol)
                    sq2, x2, y2 = transport(
                        self.r, self.u, self.ri, self.ui, sigma[s], ix, iy, gh[0], gh[1]
                    )
                    if (x2, y2) != (ix, iy):
                        ok = False
                        break
                    if nb in sigma:
                        if sigma[nb] != sq2:
                            ok = False
                            break
                    else:
                        sigma[nb] = sq2
                        dq.append(nb)
            if ok and len(sigma) == n:
                lifts.append([sigma[i] for i in range(n)])
        return lifts

    def chain_map(self, g, sigma, ixiy):
        """2n x 2n matrix sending each dual edge to the crossing chain of its image."""
        n = self.n
        ix, iy = ixiy
        a, b = int(g[0][0]), int(g[0][1])
        c, d = int(g[1][0]), int(g[1][1])
        T = sp.zeros(2 * n)
        for i in range(n):
            for col, vec in ((i, (a, c)), (n + i, (b, d))):
                start_sq = sigma[i if col < n else i]
                # col i is image of R_i, which starts in square i
                # col n+i is image of U_i, which starts in square i
                rec = [0] * (2 * n)
                end_sq, x2, y2 = transport(
                    self.r, self.u, self.ri, self.ui, sigma[i], ix, iy, vec[0], vec[1], record=rec
                )
                expect = sigma[self.r[i] if col < n else self.u[i]]
                if (end_sq, x2, y2) != (expect, ix, iy):
                    raise RuntimeError(
                        f"chain map endpoint mismatch: got {(end_sq, x2, y2)} expected {(expect, ix, iy)}"
                    )
                for k in range(2 * n):
                    T[k, col] = rec[k]
        return T

    def homology_matrix(self, T):
        """Induced map on H_1 in the basis self.lift, acting on column vectors."""
        # A_f on fundamental coordinates: T * F = F * A
        m = self.F.cols
        cols = []
        for j in range(m):
            w = T * self.F[:, j]
            cols.append(_express(self.F, w))
        A = sp.Matrix.hstack(*cols)
        M = sp.Matrix(self.q * A * self.lift)
        if any(sp.fraction(sp.together(M[i, j]))[1] != 1 for i in range(M.rows) for j in range(M.cols)):
            raise RuntimeError("homology matrix not integral")
        M = sp.Matrix(M.shape[0], M.shape[1], lambda i, j: int(M[i, j]))
        # holonomy intertwining is checked by the caller
        if M.T * self.Omega * M != self.Omega:
            raise RuntimeError("map does not preserve the intersection form")
        if int(M.det()) != 1:
            raise RuntimeError(f"det {M.det()} != 1")
        return M

    def prym_chain_map(self, sigma):
        """Chain map of (s,x,y) -> (sigma[s], 1-x, 1-y), derivative -I.

        Requires sigma ∘ r = r^{-1} ∘ sigma and sigma ∘ u = u^{-1} ∘ sigma.
        """
        n = self.n
        sig = list(sigma)
        if [sig[sig[i]] for i in range(n)] != list(range(n)):
            raise RuntimeError("sigma is not an involution")
        for i in range(n):
            if sig[self.r[i]] != self.ri[sig[i]] or sig[self.u[i]] != self.ui[sig[i]]:
                raise RuntimeError("sigma does not invert the monodromy")
        T = sp.zeros(2 * n)
        for i in range(n):
            # R_i -> -R_{sigma[r[i]]}
            T[sig[self.r[i]], i] -= 1
            # U_i -> -U_{sigma[u[i]]}
            T[n + sig[self.u[i]], n + i] -= 1
        return T


def hol_of(vec):
    n = vec.rows // 2
    hx = sum(int(vec[i]) for i in range(n))
    hy = sum(int(vec[n + i]) for i in range(n))
    return hx, hy


def _express(F, w):
    """Integer coordinates of w in the column lattice of F. F has independent columns."""
    w = sp.Matrix(w)
    Aug = sp.Matrix.hstack(F, -w)
    ker = kernel_basis(Aug)
    for v in ker:
        last = int(v[-1])
        if last == 1:
            return sp.Matrix(v[:-1])
        if last == -1:
            return sp.Matrix(-v[:-1])
    raise RuntimeError("vector is not in the cycle lattice")


def default_basepoints():
    pts = [(Fraction(1, 2), Fraction(1, 2))]
    for a in range(1, 8):
        for b in range(1, 8):
            if math.gcd(a, b) == 1 and a != b:
                pts.append((Fraction(a, 11), Fraction(b, 13)))
    return pts


def charpoly_low_to_high(M):
    """det(tI - M), lowest degree first, matching the Lean encoding."""
    t = sp.symbols("t")
    p = (t * sp.eye(M.rows) - M).det()
    p = sp.expand(p)
    deg = sp.degree(p, t)
    return [int(p.coeff(t, k)) for k in range(deg + 1)]


def factor_reciprocal_quartic(coeffs):
    """Factor t^4 + a t^3 + b t^2 + a t + 1 if it splits into reciprocal quadratics."""
    # coeffs low to high: [1, a, b, a, 1]
    if len(coeffs) != 5 or coeffs[0] != 1 or coeffs[4] != 1 or coeffs[1] != coeffs[3]:
        return None
    a, b = coeffs[1], coeffs[2]
    # (t^2 + p t + 1)(t^2 + q t + 1) = t^4 + (p+q)t^3 + (2+pq)t^2 + (p+q)t + 1
    # p+q = a, pq = b-2
    disc = a * a - 4 * (b - 2)
    if disc < 0:
        return None
    root = int(math.isqrt(disc))
    if root * root != disc or (a + root) % 2:
        return None
    p = (a + root) // 2
    q = (a - root) // 2
    return (p, q)


def restrict_to_eigenspace(M, P, sign):
    A = P - sign * sp.eye(P.rows)
    basis = kernel_basis(A)
    if not basis:
        return sp.zeros(0), []
    B = sp.Matrix.hstack(*basis)
    cols = []
    for j in range(B.cols):
        cols.append(_express(B, M * B[:, j]))
    return sp.Matrix.hstack(*cols), basis


def poly_str(coeffs):
    # low to high
    terms = []
    for k, c in enumerate(coeffs):
        if c == 0:
            continue
        if k == 0:
            terms.append(str(c))
        elif k == 1:
            terms.append(f"{c}*t")
        else:
            terms.append(f"{c}*t^{k}")
    body = " + ".join(terms) if terms else "0"
    return "[" + ", ".join(str(c) for c in coeffs) + "]  " + body


def matrix_list(M):
    return [[int(M[i, j]) for j in range(M.cols)] for i in range(M.rows)]


# ---------------------------------------------------------------------------
# Stored certificate (ExactPlusRatio.lean), for comparison only
# ---------------------------------------------------------------------------

STORED = {
    "C0": [
        [1, 0, 0, 0, 1, 1, 0, 6],
        [0, 1, 0, 0, 1, 1, 6, 0],
        [0, 0, 1, 0, 0, 1, 0, 0],
        [0, 0, 0, 1, 1, 0, 0, 0],
        [0, 0, 0, 0, 1, 0, 0, 0],
        [0, 0, 0, 0, 0, 1, 0, 0],
        [0, 0, 0, 0, 0, 0, 1, 0],
        [0, 0, 0, 0, 0, 0, 0, 1],
    ],
    "C1": [
        [1, 0, 0, 0, 0, 0, 0, 0],
        [-1, 0, -4, 0, 0, 1, 0, 0],
        [0, 0, 1, 0, 0, 0, 0, 0],
        [0, 0, 0, 1, 0, 0, 0, 0],
        [-1, -1, 0, -4, 1, 1, 0, 0],
        [-1, -1, -4, 0, 0, 2, 0, 0],
        [0, -1, 0, 0, 0, 1, 1, 0],
        [-1, 0, 0, 0, 0, 0, 0, 1],
    ],
    "C2": [
        [5, 4, 4, 4, 2, -2, 4, 4],
        [-2, -1, -4, 0, 0, 0, -2, -2],
        [1, 1, 3, 0, 0, 0, 1, 1],
        [1, 1, 0, 3, 1, -1, 1, 1],
        [-6, -6, -4, -8, -3, 4, -6, -6],
        [-6, -6, -8, -4, -2, 3, -6, -6],
        [-2, -2, -2, -2, -1, 1, -1, -2],
        [-2, -2, -2, -2, -1, 1, -2, -1],
    ],
    "M": [
        [61, 66, 64, 64, 35, -31, 68, 74],
        [83, 78, 84, 76, 41, -30, 92, 86],
        [16, 16, 19, 12, 6, -4, 17, 17],
        [16, 16, 12, 19, 12, -10, 17, 17],
        [17, 17, 12, 20, 13, -11, 18, 18],
        [17, 17, 20, 12, 6, -4, 18, 18],
        [6, 5, 6, 6, 3, -2, 7, 6],
        [5, 6, 6, 6, 3, -3, 6, 7],
    ],
    "Prym": [
        [0, -1, 0, 0, 0, 1, 0, 0],
        [-1, 0, 0, 0, -1, 0, 0, 0],
        [0, 0, 0, -1, 0, 0, 0, 0],
        [0, 0, -1, 0, 0, 0, 0, 0],
        [0, 0, 0, 0, 0, -1, 0, 0],
        [0, 0, 0, 0, -1, 0, 0, 0],
        [0, 0, 0, 0, 0, 0, 0, -1],
        [0, 0, 0, 0, 0, 0, -1, 0],
    ],
}

# cat_10_11.json index 5 at prym-direction-check 02f25dfa.
ENTRY = {
    "r": [0, 7, 5, 2, 4, 3, 6, 8, 1, 9],
    "u": [9, 6, 7, 1, 3, 5, 4, 0, 8, 2],
    "sigma": [4, 2, 1, 7, 0, 8, 9, 3, 5, 6],
}

# Columns of Q are the geometric basis, written in the stored coordinates:
# stored_M * Q = Q * geometric_M, and likewise for Prym, C0, C1, C2.
Q_BASIS = [
    [0, 1, 1, 1, 0, 0, 0, 0],
    [1, 1, 0, 1, 1, 0, 0, 1],
    [0, 1, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 1, 0, 0, 0, 0],
    [0, 0, 0, 0, 1, 1, 0, 0],
    [0, 0, 0, 0, 1, 0, 0, 1],
    [0, 0, 0, 0, 0, 0, 1, 0],
    [0, 0, 0, 0, 1, 0, -1, 0],
]

# Algebraic intersection form in the stored basis. This is `Intersect` in
# ExactPlusRatio.lean.
INTER = [
    [0, 0, 0, 0, 0, 0, 0, 1],
    [0, 0, 0, 0, 0, 0, 1, 0],
    [0, 0, 0, 0, 0, 1, -1, -1],
    [0, 0, 0, 0, 1, 0, -1, -1],
    [0, 0, 0, -1, 0, 0, 0, 0],
    [0, 0, -1, 0, 0, 0, -1, 0],
    [0, -1, 1, 1, 0, 1, 0, 0],
    [-1, 0, 1, 1, 0, 0, 0, 0],
]


def eigenspace_report(M, P, label):
    out = {"label": label}
    if P * P != sp.eye(P.rows):
        out["error"] = "Prym is not an involution"
        return out
    if P * M != M * P:
        out["commutes"] = False
    else:
        out["commutes"] = True
    blocks = {}
    for sign, name in ((+1, "plus"), (-1, "minus")):
        B, basis = restrict_to_eigenspace(M, P, sign)
        blocks[name] = {
            "dim": B.rows,
            "matrix": matrix_list(B) if B.rows else [],
            "charpoly": charpoly_low_to_high(B) if B.rows else [],
            "det": int(B.det()) if B.rows else None,
        }
        fac = factor_reciprocal_quartic(blocks[name]["charpoly"]) if B.rows == 4 else None
        blocks[name]["quadratic_traces_low_to_high_const_term_coeff"] = fac
    out["blocks"] = blocks
    out["charpoly"] = charpoly_low_to_high(M)
    out["det"] = int(M.det())
    out["trace"] = int(M.trace())
    return out


def hol_check(surf, M, g):
    G = sp.Matrix(g)
    return surf.Hol * M == G * surf.Hol


def analyze_derivative(surf, g, name):
    lifts = surf.find_lifts(g)
    maps = []
    for sigma, ixiy, bp in lifts:
        T = surf.chain_map(g, sigma, ixiy)
        M = surf.homology_matrix(T)
        if not hol_check(surf, M, g):
            raise RuntimeError(f"{name}: holonomy intertwining failed")
        maps.append({"sigma": sigma, "basepoint": [str(bp[0]), str(bp[1])], "M": M})
    return maps


def prym_from_sigma(surf, sigma):
    T_geo = surf.prym_chain_map(sigma)
    # also via derivative -I, and require the file sigma to be one of the lifts
    lifts = surf.find_lifts([[-1, 0], [0, -1]])
    sigmas = [s for s, _, _ in lifts]
    if list(sigma) not in sigmas:
        raise RuntimeError("catalog sigma is not an affine lift of derivative -I")
    # chain map of this sigma must match the -I chain map of the same square map
    match = None
    for s, ixiy, bp in lifts:
        if s == list(sigma):
            match = surf.chain_map([[-1, 0], [0, -1]], s, ixiy)
            break
    if match is None or match != T_geo:
        raise RuntimeError("geometric Prym chain map disagrees with the -I lift")
    M = surf.homology_matrix(T_geo)
    if not hol_check(surf, M, [[-1, 0], [0, -1]]):
        raise RuntimeError("Prym holonomy")
    if M * M != sp.eye(M.rows):
        raise RuntimeError("Prym homology map is not an involution")
    return M


def torus_self_test():
    S = Surface([0], [0])
    assert S.genus == 1 and S.b1 == 2 and S.V == 1
    # basis holonomy should be GL(2,Z) up to order
    Hol = S.Hol
    if abs(int(Hol.det())) != 1:
        raise RuntimeError(f"torus holonomy det {Hol.det()}")
    Imaps = analyze_derivative(S, [[1, 0], [0, 1]], "I")
    if len(Imaps) != 1 or Imaps[0]["M"] != sp.eye(2):
        raise RuntimeError(f"torus identity failed {Imaps}")
    for g in ([[1, 3], [0, 1]], [[1, 0], [-4, 1]], [[0, -1], [1, 0]], [[1, 1], [0, 1]]):
        maps = analyze_derivative(S, g, str(g))
        if len(maps) != 1:
            raise RuntimeError(f"torus expected one map for {g}, got {len(maps)}")
        # On the torus H_1 = Z^2 with holonomy an isomorphism, M is conjugate to g
        # via Hol: Hol * M = g * Hol, and Hol in GL(2,Z), so M = Hol^{-1} g Hol
        Hol = S.Hol
        M = maps[0]["M"]
        expect = sp.Matrix(Hol).inv() * sp.Matrix(g) * Hol
        if sp.Matrix(M) != expect:
            raise RuntimeError(f"torus M mismatch for {g}: {M} vs {expect}")
    # intersection sign: the two basis curves are the R and U loops, <R,U> should be +1
    # Omega might be conjugated. det is ±1 already checked.
    print("torus self-test passed", "Omega", matrix_list(S.Omega), "Hol", matrix_list(S.Hol))


def load_entry(path, index):
    data = json.load(open(path))
    return data, data[index]


def scan_which_entries(path, derivatives):
    data = json.load(open(path))
    hits = []
    for i, e in enumerate(data):
        try:
            S = Surface(e["r"], e["u"])
        except Exception as ex:
            hits.append((i, f"surface fail {ex}"))
            continue
        ok = []
        for name, g in derivatives.items():
            lifts = S.find_lifts(g)
            ok.append((name, len(lifts)))
        hits.append((i, S.stratum, S.genus, ok))
    return hits


def require_unique(maps, name):
    if len(maps) != 1:
        raise RuntimeError(f"{name}: expected one affine map, found {len(maps)}")
    return maps[0]["M"]


def main():
    import sys

    if "--scan" in sys.argv:
        path = sys.argv[sys.argv.index("--scan") + 1]
        derivatives = {
            "C0": [[1, 3], [0, 1]],
            "C1": [[1, 0], [-4, 1]],
            "C2": [[11, 5], [-20, -9]],
            "D": [[159, 88], [56, 31]],
        }
        for row in scan_which_entries(path, derivatives):
            print(row)
        return

    torus_self_test()
    entry = ENTRY
    D = [[159, 88], [56, 31]]
    derivatives = {
        "C0": [[1, 3], [0, 1]],
        "C1": [[1, 0], [-4, 1]],
        "C2": [[11, 5], [-20, -9]],
        "D": D,
        "I": [[1, 0], [0, 1]],
        "-I": [[-1, 0], [0, -1]],
        "-D": [[-159, -88], [-56, -31]],
    }
    S = Surface(entry["r"], entry["u"])
    if (S.genus, S.stratum, S.V, S.b1, S.intersection_det) != (4, (6,), 4, 8, 1):
        raise RuntimeError(
            f"unexpected topology genus {S.genus} stratum {S.stratum} "
            f"V {S.V} b1 {S.b1} det {S.intersection_det}"
        )
    print(
        f"origami entry 5: genus {S.genus}, stratum H{S.stratum}, "
        f"{S.V} vertices, intersection det {S.intersection_det}"
    )

    computed = {}
    for name in ("I", "-I", "C0", "C1", "C2", "D", "-D"):
        maps = analyze_derivative(S, derivatives[name], name)
        computed[name] = require_unique(maps, name)
        print(f"{name}: one affine map, det {int(computed[name].det())}, trace {int(computed[name].trace())}")

    if computed["I"] != sp.eye(8):
        raise RuntimeError("derivative I is not the identity on homology")
    P = prym_from_sigma(S, entry["sigma"])
    if P != computed["-I"]:
        raise RuntimeError("catalog sigma is not the unique derivative -I map")
    if S.Hol * P != -S.Hol:
        raise RuntimeError("Prym does not act by -1 on holonomy")
    fixed_points = 2 - int(P.trace())
    if fixed_points != 2:
        raise RuntimeError(f"Lefschetz number {fixed_points}, expected 2 fixed points")
    print(f"Prym involution: unique lift of -I, trace {int(P.trace())}, Lefschetz fixed points {fixed_points}")

    word = sp.Matrix(8, 8, lambda i, j: int((computed["C0"] * computed["C1"] * computed["C2"].inv())[i, j]))
    if word != computed["D"]:
        raise RuntimeError("C0 C1 C2^{-1} is not the unique map of derivative D")
    if S.Hol * word != sp.Matrix(D) * S.Hol:
        raise RuntimeError("word holonomy")
    rep = eigenspace_report(word, P, "D")
    if not rep["commutes"]:
        raise RuntimeError("D does not commute with the Prym involution")
    plus = rep["blocks"]["plus"]["charpoly"]
    minus = rep["blocks"]["minus"]["charpoly"]
    # low to high: (1 - 14 t + t^2)(1 + 4 t + t^2) and (1 - 190 t + t^2)(1 + t^2)
    if plus != [1, -10, -54, -10, 1] or minus != [1, -190, 2, -190, 1]:
        raise RuntimeError(f"unexpected blocks plus {plus} minus {minus}")
    print("plus ", poly_str(plus))
    print("minus", poly_str(minus))

    neg = eigenspace_report(computed["-D"], P, "-D")
    if neg["blocks"]["plus"]["charpoly"] != plus:
        raise RuntimeError(" -D plus block differs")
    print("opposite derivative -D plus block agrees; minus", poly_str(neg["blocks"]["minus"]["charpoly"]))

    Q = sp.Matrix(Q_BASIS)
    if int(Q.det()) != 1:
        raise RuntimeError(f"det Q = {Q.det()}")
    pairs = {
        "M": (sp.Matrix(STORED["M"]), word),
        "Prym": (sp.Matrix(STORED["Prym"]), P),
        "C0": (sp.Matrix(STORED["C0"]), computed["C0"]),
        "C1": (sp.Matrix(STORED["C1"]), computed["C1"]),
        "C2": (sp.Matrix(STORED["C2"]), computed["C2"]),
    }
    for name, (stored, geom) in pairs.items():
        if stored * Q != Q * geom:
            raise RuntimeError(f"{name} is not conjugate to the geometric map via Q")
    Omega_stored = sp.Matrix(8, 8, lambda i, j: int((Q.inv().T * S.Omega * Q.inv())[i, j]))
    if matrix_list(Omega_stored) != INTER:
        raise RuntimeError("transported intersection form is not the recorded Inter")
    if Omega_stored.T != -Omega_stored or int(Omega_stored.det()) != 1:
        raise RuntimeError("Inter is not a unimodular symplectic form")
    for name, (stored, _) in pairs.items():
        if stored.T * Omega_stored * stored != Omega_stored:
            raise RuntimeError(f"stored {name} does not preserve Inter")
    print("stored M, Prym, C0, C1, C2 equal the geometric maps via Q in GL(8,Z)")
    print("CONFIRMED")


if __name__ == "__main__":
    main()
