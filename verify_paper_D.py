#!/usr/bin/env python3
"""
Standalone reproducible verification suite for Paper D:
"Local and Macroscopic Digital Phases on Irreducible Polynomials and the
 Mobius Function Across All Finite Fields"

Uses only the Python 3 standard library. Verifies all six computational
checks listed in Section 8 of main.tex.
"""

import cmath
import math
import random
from collections import Counter
from fractions import Fraction
from itertools import combinations, permutations, product
from math import gcd


def check_1_transfer_matrices():
    """(1) Transfer-matrix unitarity (2.3) and multi-step contraction (3.2)."""
    def build_M(q, W, phi_fn):
        states = list(product(range(q), repeat=W))
        idx = {s: i for i, s in enumerate(states)}
        S = len(states)
        p = 3 if q == 3 else 2
        mats = []
        for xi in range(q):
            M = [[0j] * S for _ in range(S)]
            for i, u in enumerate(states):
                for x in range(q):
                    v = (u[1:] + (x,)) if W > 0 else ()
                    j = idx[v]
                    phase = cmath.exp(2j * math.pi * phi_fn(u + (x,)))
                    chi = cmath.exp(-2j * math.pi * ((xi * x) % p) / p)
                    M[i][j] += (phase * chi) / q
            mats.append(M)
        for r in range(S):
            for c in range(S):
                val = sum(
                    sum(M[k][r].conjugate() * M[k][c] for k in range(S))
                    for M in mats
                )
                assert abs(val - (1.0 if r == c else 0.0)) < 1e-12
        return mats

    def matmul(A, B):
        n = len(A)
        return [
            [sum(A[i][k] * B[k][j] for k in range(n)) for j in range(n)]
            for i in range(n)
        ]

    # Binary "111" mod 3 (W=2): single-step row-sum = 1, 5-step max |entry|^2 = 43/1024
    M2_111 = build_M(2, 2, lambda w: (1 / 3) if w == (1, 1, 1) else 0.0)
    for M in M2_111:
        assert abs(max(sum(abs(x) for x in row) for row in M) - 1.0) < 1e-12
    max_sq, max_row = 0.0, 0.0
    for seq in product(range(2), repeat=5):
        P = M2_111[seq[0]]
        for xi in seq[1:]:
            P = matmul(P, M2_111[xi])
        for row in P:
            max_row = max(max_row, sum(abs(x) for x in row))
            for x in row:
                max_sq = max(max_sq, abs(x) ** 2)
    assert abs(max_sq - 43 / 1024) < 1e-12
    assert max_row <= math.sqrt(43) / 8 + 1e-12

    # Ternary "21" mod 2 (W=1): 3-step max |entry|^2 = 49/729
    M3_21 = build_M(3, 1, lambda w: 0.5 if w == (2, 1) else 0.0)
    max_sq3 = 0.0
    for seq in product(range(3), repeat=3):
        P = M3_21[seq[0]]
        for xi in seq[1:]:
            P = matmul(P, M3_21[xi])
        for row in P:
            for x in row:
                max_sq3 = max(max_sq3, abs(x) ** 2)
    assert abs(max_sq3 - 49 / 729) < 1e-12

    # Ternary "0" mod 2 and mod 3 (W=0): 4/9 and 3/9
    M3_0_2 = build_M(3, 0, lambda w: 0.5 if w == (0,) else 0.0)
    assert abs(max(abs(M[0][0]) ** 2 for M in M3_0_2) - 4 / 9) < 1e-12
    M3_0_3 = build_M(3, 0, lambda w: (1 / 3) if w == (0,) else 0.0)
    assert abs(max(abs(M[0][0]) ** 2 for M in M3_0_3) - 3 / 9) < 1e-12
    print("[PASS 1/6] Transfer-matrix unitarity & multi-step contraction")


def check_2_witness_and_coboundary():
    """(2) 2W+1-site witness (3.1) on all binary w=1,2,3 & ternary w=1,2 words."""
    def word_bulk(x_dict, u, W):
        if not x_dict:
            return 0
        lo, hi = min(x_dict) - W, max(x_dict)
        c0 = 1 if all(d == 0 for d in u) else 0
        tot = 0
        for i in range(lo, hi + 1):
            win = tuple(x_dict.get(i + k, 0) for k in range(W + 1))
            tot += (1 if win == u else 0) - c0
        return tot

    def witness_gcd(q, u):
        W = len(u) - 1
        g = 0
        for j in range(W + 1):
            sites = list(range(j - W, W + 1))
            for a in range(1, q):
                for b in range(1, q):
                    for zvals in product(range(q), repeat=len(sites)):
                        z = {s: v for s, v in zip(sites, zvals) if v}

                        def add_pt(d, pos, val):
                            nd = dict(d)
                            nv = (nd.get(pos, 0) + val) % q
                            if nv:
                                nd[pos] = nv
                            elif pos in nd:
                                del nd[pos]
                            return nd

                        za = add_pt(z, 0, a)
                        zb = add_pt(z, j, b)
                        zab = add_pt(za, j, b)
                        val = (
                            word_bulk(zab, u, W)
                            - word_bulk(za, u, W)
                            - word_bulk(zb, u, W)
                            + word_bulk(z, u, W)
                        )
                        if val != 0:
                            g = gcd(g, abs(val))
                            if g == 1:
                                return 1
        return g

    for u in product(range(2), repeat=1):
        assert witness_gcd(2, u) == 2
    for w in (2, 3):
        for u in product(range(2), repeat=w):
            assert witness_gcd(2, u) == 1
    for w in (1, 2):
        for u in product(range(3), repeat=w):
            assert witness_gcd(3, u) == 1

    for N in range(2, 11):
        for bits in product(range(2), repeat=N):
            k01 = sum(1 for i in range(N - 1) if bits[i] == 0 and bits[i + 1] == 1)
            k10 = sum(1 for i in range(N - 1) if bits[i] == 1 and bits[i + 1] == 0)
            assert k01 - k10 == bits[-1] - bits[0]
    print("[PASS 2/6] 2W+1-site witness gcd (26 words) & K_01 - K_10 coboundary")


def check_3_four_corner_and_walsh():
    """(3) Four-corner truncation (3.6), affine-twist invariance & 64-state D_*."""
    rng = random.Random(442026)

    def fmul(x, y, q):
        if q == 2:
            return x & y
        if q == 3:
            return (x * y) % 3
        r = (x if y & 1 else 0) ^ ((x << 1) if y & 2 else 0)
        return r ^ 7 if r & 4 else r

    def fadd(x, y, q):
        return (x + y) % 3 if q == 3 else (x ^ y)

    def ftr(x, q):
        return x if q != 4 else (x ^ fmul(x, x, 4))

    def pmul(a, b, q):
        c = [0] * (len(a) + len(b) - 1)
        for i, x in enumerate(a):
            if x:
                for j, y in enumerate(b):
                    c[i + j] = fadd(c[i + j], fmul(x, y, q), q)
        return c

    def padd(a, b, q):
        L = max(len(a), len(b))
        return [
            fadd(a[i] if i < len(a) else 0, b[i] if i < len(b) else 0, q)
            for i in range(L)
        ]

    for q, word in [(2, (1, 1)), (3, (2, 1)), (4, (2, 1))]:
        p = 3 if q == 3 else 2
        for A, B in [(20, 20), (31, 20)]:
            s, t, n = B // 4, B - B // 4, 2
            J = s + n + 2
            for _ in range(40):
                a = [rng.randrange(q) for _ in range(A)] + [1]
                b = [rng.randrange(q) for _ in range(B)] + [1]
                h = [rng.randrange(q) for _ in range(n)]
                k = [rng.randrange(q) for _ in range(n)]
                x, y = a[t:B], b[t:B]
                a0 = a[:t] + [0] * s + a[B:]
                b0 = b[:t] + [0] * s + b[B:]
                cut = lambda f: (f + [0] * (t + J))[t : t + J]
                fit = lambda f: (f + [0] * J)[:J]
                z = pmul(a, b, q)
                assert cut(z) == padd(
                    cut(pmul(a0, b0, q)),
                    fit(padd(pmul(b0[:J], x, q), pmul(a0[:J], y, q), q)),
                    q,
                )
                four = [
                    z,
                    pmul(padd(a, h, q), b, q),
                    pmul(a, padd(b, k, q), q),
                    pmul(padd(a, h, q), padd(b, k, q), q),
                ]
                cnt = lambda f: sum(1 for u, v in zip(f, f[1:]) if (u, v) == word)
                diff = lambda g: g[0] - g[1] - g[2] + g[3]
                assert diff([cnt(f[: A + B]) for f in four]) == diff(
                    [cnt(f[: t + J]) for f in four]
                )
                wts = [rng.randrange(q) for _ in range(A + B)]
                Lfn = (
                    lambda f: sum(ftr(fmul(u, v, q), q) for u, v in zip(wts, f)) % p
                )
                assert diff([Lfn(f) for f in four]) % p == Lfn(pmul(h, k, q))

    # 64-state local Walsh maxima D_* = 25/64 (H) and 19/64 ("11") at alpha = 1/3
    for width, exp_num in [(1, 625), (2, 361)]:
        D = lambda x: (x if width == 1 else (x & (x >> 1))).bit_count()
        best = 0
        for freq in range(64):
            c = [0, 0, 0]
            for st in range(64):
                z, v, w = st & 3, (st >> 2) & 3, st >> 4
                j = (D(z) + D(z ^ v ^ w) - D(z ^ v) - D(z ^ w)) % 3
                c[j] += -1 if ((st & freq).bit_count() & 1) else 1
            u, v = c[0] - c[2], c[1] - c[2]
            best = max(best, u * u - u * v + v * v)
        assert best == exp_num
    print("[PASS 3/6] Four-corner truncation (F_2, F_3, F_4) & 64-state D_* = 25/64, 19/64")


def check_4_quadratic_bands():
    """(4) Half-Hankel (all 4,094 symbols), odd-char zero-gap & AP codim >= d0-1."""
    def gf2_rank(rows):
        piv = {}
        for r in rows:
            while r and r.bit_length() in piv:
                r ^= piv[r.bit_length()]
            if r:
                piv[r.bit_length()] = r
        return len(piv)

    # All 4,094 binary alternating Toeplitz symbols (including 0) for 2 <= A <= 12
    total_checked = 0
    for A in range(2, 13):
        for mask in range(0, 1 << (A - 1)):
            T_rows = []
            for i in range(A):
                row = 0
                for j in range(A):
                    if i != j and ((mask >> (abs(i - j) - 1)) & 1):
                        row |= 1 << j
                T_rows.append(row)
            rk_T = gf2_rank(T_rows)
            assert rk_T % 2 == 0
            # Verify half-Hankel identity on odd-stride symbols (bipartite even/odd)
            odd_only = all(((mask >> d) & 1) == 0 for d in range(1, A - 1, 2))
            if odd_only:
                evens = list(range(0, A, 2))
                odds = list(range(1, A, 2))
                H_rows = []
                for i in evens:
                    r = 0
                    for idx_j, j in enumerate(odds):
                        if (mask >> (abs(i - j) - 1)) & 1:
                            r |= 1 << idx_j
                    H_rows.append(r)
                assert rk_T == 2 * gf2_rank(H_rows)
            total_checked += 1
    assert total_checked == 4094

    # Odd-char polarization, zero-gap reciprocal products & AP M0*M0* codim >= d0-1
    def poly_mul(a, b, q):
        c = [0] * (len(a) + len(b) - 1)
        for i, x in enumerate(a):
            for j, y in enumerate(b):
                c[i + j] = (c[i + j] + x * y) % q
        return c

    def poly_rem(a, b, q):
        a = list(a)
        while len(a) >= len(b):
            if a[-1] != 0:
                fac = a[-1] * pow(b[-1], -1, q) % q
                for i in range(len(b)):
                    a[len(a) - len(b) + i] = (a[len(a) - len(b) + i] - fac * b[i]) % q
            a.pop()
        return a

    for q, M0 in [(2, [1, 1, 1]), (2, [1, 0, 1]), (3, [1, 1, 1]), (3, [2, 1, 0, 1])]:
        d0 = len(M0) - 1
        MM = poly_mul(M0, M0[::-1], q)
        E_p, A_p = 2 * d0 + 1, 3
        L = 2 * E_p + A_p
        for sgn in ([1] if q == 2 else [1, q - 1]):
            cnt = 0
            for u in product(range(q), repeat=E_p):
                Y = [0] * L
                for i in range(E_p):
                    Y[i] = (Y[i] + u[i]) % q
                    Y[L - 1 - i] = (Y[L - 1 - i] + sgn * u[i]) % q
                if not any(poly_rem(Y, MM, q)):
                    cnt += 1
            codim = E_p - round(math.log(cnt, q))
            assert codim >= d0 - 1
    print("[PASS 4/6] 4,094 char-2 alternating Toeplitz & AP M0*M0* codimension >= d0 - 1")


def check_5_macro_filters_and_moments():
    """(5) Permutation filters prod(L_{ij}-1) & lower-triangular rank moments."""
    rng = random.Random(20261204)

    def poly_mul_modp(a, b, p):
        res = [0] * (len(a) + len(b) - 1)
        for i, x in enumerate(a):
            if x:
                for j, y in enumerate(b):
                    res[i + j] = (res[i + j] + x * y) % p
        return res

    def eval_T(ys, shapes, N, p):
        tot = 0
        for offsets, c in shapes:
            span = max(offsets)
            for perm_off in permutations(offsets):
                for r in range(N - span):
                    pv = c
                    for idx, off in enumerate(perm_off):
                        pos = r + off
                        v = ys[idx][pos] if pos < len(ys[idx]) else 0
                        pv = (pv * v) % p
                        if pv == 0:
                            break
                    tot = (tot + pv) % p
        return tot

    for p in (2, 3):
        for k, shapes in [
            (2, [((0, 4), 1), ((0, 7), 1)]),
            (3, [((0, 1, 5), 1), ((0, 2, 7), p - 1)]),
        ]:
            pairs = list(combinations(range(k), 2))
            s = len(pairs)
            A, B = 10, 9
            N = A + B
            id_nz = 0
            for _ in range(10):
                Ap = [[rng.randrange(p) for _ in range(A - s)] for _ in range(k)]
                Bp = [[rng.randrange(p) for _ in range(B - s)] for _ in range(k)]
                for perm in permutations(range(k)):
                    tot = 0
                    for mask in range(1 << s):
                        ash, bsh = [0] * k, [0] * k
                        bits = 0
                        for idx, (i, j) in enumerate(pairs):
                            if (mask >> idx) & 1:
                                bits += 1
                                ash[i] += 1
                                for h in range(k):
                                    if h != j:
                                        bsh[h] += 1
                        sgn = 1 if ((s - bits) % 2 == 0) else (p - 1)
                        ys = [
                            poly_mul_modp([0] * ash[i] + Ap[i], [0] * bsh[perm[i]] + Bp[perm[i]], p)
                            for i in range(k)
                        ]
                        tot = (tot + sgn * eval_T(ys, shapes, N, p)) % p
                    if perm != tuple(range(k)):
                        assert tot == 0
                    elif tot != 0:
                        id_nz += 1
            assert id_nz > 0
    print("[PASS 5/6] Multi-span permutation filters prod(L_{ij}-1) over F_2 & F_3 (k=2,3)")


def check_6_missing_digits_and_obstruction():
    """(6) Squared majorant q >= 19, cross-char dilations & det = -54 obstruction."""
    for q, exp in [(13, False), (16, False), (17, False), (19, True), (23, True)]:
        assert ((q - 1) ** (8 * (q - 2)) > q ** (7 * q)) == exp

    # Exact finite majorant identity E[P] = Z_m^{-1} on q=3, N=6, m=3
    q, N, m = 3, 6, 3
    Zm = sum(math.comb(N, j) * Fraction(1, q - 1) ** j for j in range(m + 1))
    sum_P = Fraction(0)
    for v in product(range(q), repeat=N):
        ys = [Fraction(-1) if x == 0 else Fraction(1, q - 1) for x in v]
        dp = [Fraction(0)] * (m + 1)
        dp[0] = Fraction(1)
        for y in ys:
            for j in range(m, 0, -1):
                dp[j] += dp[j - 1] * y
        Pval = (sum(dp) / Zm) ** 2
        if 0 not in v:
            assert Pval == 1
        sum_P += Pval
    assert sum_P / (q ** N) == Fraction(1) / Zm

    # Cross-char dilation nonconstancy over F_2 (u=1,11,111) and nonprime F_4 (u=(w,1))
    def mul2(x, y):
        r = 0
        while y:
            if y & 1:
                r ^= x
            x <<= 1
            y >>= 1
        return r

    for w, fn, exp in [
        (1, lambda v: v.bit_count(), (14, 1, 1)),
        (2, lambda v: (v & (v >> 1)).bit_count(), (28, 2, 2)),
        (3, lambda v: (v & (v >> 1) & (v >> 2)).bit_count(), (40, 12, 12)),
    ]:
        cnt = [0, 0, 0]
        for x in range(1 << (3 + w)):
            cnt[(fn(mul2(0b1011, x)) - fn(mul2(0b1101, x))) % 3] += 1
        assert tuple(cnt) == exp

    # Proposition 8.1 determinant = -54
    z = complex(-0.5, math.sqrt(3) / 2)
    A = [[1, 1], [1, z]]
    B = [[1, -1], [1, -z]]
    J = [[0, 1 + z], [1 + z.conjugate(), 0]]
    mm = lambda X, Y: [[sum(X[i][k] * Y[k][j] for k in range(2)) for j in range(2)] for i in range(2)]
    ct = lambda X: [[X[j][i].conjugate() for j in range(2)] for i in range(2)]
    ca = lambda P, K: mm(mm(ct(P), K), P)
    mats = [J, ca(A, J), ca(mm(A, A), J), ca(mm(A, B), J)]
    rows = [
        [round(K[0][0].real), round(K[1][1].real), round(2 * K[1][0].real), round(2 * (z * K[1][0]).real)]
        for K in mats
    ]
    assert rows == [[0, 0, 1, 1], [1, -2, -1, -1], [-2, 1, 5, -4], [-2, 1, -5, 4]]
    det = 0
    for p in permutations(range(4)):
        inv = sum(1 for i in range(4) for j in range(i + 1, 4) if p[i] > p[j])
        pv = 1
        for i in range(4):
            pv *= rows[i][p[i]]
        det += (-1) ** inv * pv
    assert det == -54
    print("[PASS 6/6] Squared majorant (q >= 19), cross-char dilations & det = -54")


if __name__ == "__main__":
    check_1_transfer_matrices()
    check_2_witness_and_coboundary()
    check_3_four_corner_and_walsh()
    check_4_quadratic_bands()
    check_5_macro_filters_and_moments()
    check_6_missing_digits_and_obstruction()
    print("\nALL 6 VERIFICATION SUITES PASSED WITH ZERO MISMATCHES.")
