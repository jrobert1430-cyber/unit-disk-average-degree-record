#!/usr/bin/env python3
"""
Zero-dependency exact-rational verifier for the Unit-Disk Graph Average Degree
World-Record Upper Bounds (arXiv:2106.12322, Esperet-Julliot-de Mesmay):

  Published record (Theorem 1.8 of arXiv:2106.12322):  avgdeg(G) <= 142/25 * omega(G) = 5.68 * omega(G)
  Our certified bounds:
    - N =  1 (beta =  2, 1-term elementary):           avgdeg(G) <= 1351/250  * omega(G) - 4.6682
    - N =  3 (beta =  4, degree-3 Laguerre):           avgdeg(G) <= 5307/1000 * omega(G) - 4.5767
    - N =  5 (beta =  6, degree-5 Laguerre):           avgdeg(G) <= 5289/1000 * omega(G) - 4.5571
    - N = 13 (beta = 12, degree-13 Laguerre):          avgdeg(G) <=  132/25   * omega(G) - 4.5462  (= 5.28 * omega(G) - 4.5462)

ALL algebraic, SOS, Sturm, and interval checks use ONLY Python's exact `fractions.Fraction`
and exact integer arithmetic (zero floating-point trust in any inequality proof).
"""

import json
import math
from fractions import Fraction
from pathlib import Path


# Rigorous rational enclosures for pi:
# 3.1415926535 < pi < 3.1415926536
PI_LO = Fraction(31415926535, 10**10)
PI_HI = Fraction(31415926536, 10**10)
SCALE = 10**25


def laguerre_to_monomial(c_frac):
    N = len(c_frac) - 1
    P = [Fraction(0)] * (N + 1)
    Q = [Fraction(0)] * (N + 1)
    for n in range(N + 1):
        for k in range(n + 1):
            coeff = Fraction((-1) ** k * math.comb(n, k), math.factorial(k))
            P[k] += c_frac[n] * coeff
            Q[k] += ((-1) ** n) * c_frac[n] * coeff
    return P, Q


def poly_shift(P, a):
    N = len(P) - 1
    R = [Fraction(0)] * (N + 1)
    for k in range(N + 1):
        for j in range(k + 1):
            R[j] += P[k] * math.comb(k, j) * (a ** (k - j))
    return R


def poly_eval(P, x):
    acc = Fraction(0)
    for c in reversed(P):
        acc = acc * x + c
    return acc


def poly_divmod(A, B):
    A = list(A)
    while len(A) > 1 and A[-1] == 0:
        A.pop()
    while len(B) > 1 and B[-1] == 0:
        B.pop()
    if len(A) < len(B):
        return [Fraction(0)], A
    q = [Fraction(0)] * (len(A) - len(B) + 1)
    for i in range(len(A) - len(B), -1, -1):
        c = A[i + len(B) - 1] / B[-1]
        q[i] = c
        for j in range(len(B)):
            A[i + j] -= c * B[j]
    while len(A) > 1 and A[-1] == 0:
        A.pop()
    return q, A


def sturm_positive_roots(P):
    """Exact count of distinct real roots of P in (0, +inf) via Sturm's theorem."""
    P = list(P)
    while len(P) > 1 and P[-1] == 0:
        P.pop()
    dP = [P[i] * i for i in range(1, len(P))]
    seq = [P, dP]
    while len(seq[-1]) > 1:
        _, rem = poly_divmod(seq[-2], seq[-1])
        if all(c == 0 for c in rem):
            raise AssertionError("Polynomial is not square-free!")
        seq.append([-c for c in rem])

    def sign_changes(vals):
        nz = [1 if v > 0 else -1 for v in vals if v != 0]
        return sum(1 for i in range(len(nz) - 1) if nz[i] * nz[i + 1] < 0)

    v0 = [poly_eval(p, Fraction(0)) for p in seq]
    vinf = [p[-1] for p in seq]
    return sign_changes(v0) - sign_changes(vinf)


def arcsin_upper(x, terms=12):
    assert Fraction(0) <= x <= Fraction(1, 2)
    s = Fraction(0)
    xp = x
    x2 = x * x
    for k in range(terms):
        ak = Fraction(math.factorial(2 * k), (4 ** k) * (math.factorial(k) ** 2) * (2 * k + 1)) * xp
        s += ak
        xp *= x2
    a_tail = Fraction(math.factorial(2 * terms), (4 ** terms) * (math.factorial(terms) ** 2) * (2 * terms + 1)) * xp
    return s + a_tail / (1 - x2)


def A_reul0_lower(r_hi):
    return Fraction(1, 3) - arcsin_upper(r_hi / 2, terms=10) / PI_LO


def exp_neg_enclosure(y):
    assert y >= 0
    if y == 0:
        return Fraction(1), Fraction(1)
    M = max(25, int(y * 3) + 15)
    s = Fraction(0)
    term = Fraction(1)
    for k in range(M):
        s += term
        term = term * y / (k + 1)
    rem_hi = term / (1 - y / (M + 1))
    return Fraction(1) / (s + rem_hi), Fraction(1) / s


def poly_interval_enclosure(P, u_lo, u_hi):
    m = (u_lo + u_hi) / 2
    rad = (u_hi - u_lo) / 2
    R = poly_shift(P, m)
    val = R[0]
    err = Fraction(0)
    rp = rad
    for k in range(1, len(R)):
        err += abs(R[k]) * rp
        rp *= rad
    return val - err, val + err


def verify_interval_01(C, beta_int, P, n_sub, max_depth=10):
    stack = [(Fraction(i, n_sub), Fraction(i + 1, n_sub), 0) for i in range(n_sub)]
    checked = 0
    min_slack = None
    while stack:
        r_lo, r_hi, depth = stack.pop()
        k_lo = A_reul0_lower(r_hi)
        u_lo = 2 * beta_int * r_lo * r_lo
        u_hi = 2 * beta_int * r_hi * r_hi
        p_lo, p_hi = poly_interval_enclosure(P, u_lo, u_hi)
        e_lo, _ = exp_neg_enclosure(beta_int * r_hi * r_hi)
        _, e_hi = exp_neg_enclosure(beta_int * r_lo * r_lo)
        h_hi = max(p_lo * e_lo, p_lo * e_hi, p_hi * e_lo, p_hi * e_hi)
        slack = C * k_lo - h_hi - 1
        if slack > 0:
            checked += 1
            if min_slack is None or slack < min_slack:
                min_slack = slack
        elif depth < max_depth:
            mid = (r_lo + r_hi) / 2
            stack.append((mid, r_hi, depth + 1))
            stack.append((r_lo, mid, depth + 1))
        else:
            return False, float(slack), (float(r_lo), float(r_hi)), checked
    return True, float(min_slack), None, checked


def ipoly_mul(A, B):
    C = [0] * (len(A) + len(B) - 1)
    for i, a in enumerate(A):
        for j, b in enumerate(B):
            C[i + j] += a * b
    return C


def ipoly_add(A, B):
    n = max(len(A), len(B))
    return [(A[i] if i < len(A) else 0) + (B[i] if i < len(B) else 0) for i in range(n)]


def main():
    here = Path(__file__).resolve().parent
    certs = json.loads((here / "certs.json").read_text())
    sos_certs = json.loads((here / "sos_intervals_cert.json").read_text())
    targets = {
        1: (Fraction(1351, 250), 128),
        3: (Fraction(5307, 1000), 192),
        5: (Fraction(5289, 1000), 256),
        13: (Fraction(132, 25), 512),  # 5.28 exact!
    }

    print("=== [PASS 1-3] EXACT RATIONAL STURM + SOS + INTERVAL ARITHMETIC VERIFICATION ===")
    for entry in certs:
        N = entry["N"]
        if N not in targets:
            continue
        C, n_sub = targets[N]
        beta = entry["beta"]
        c_frac = [Fraction(num, den) for num, den in zip(entry["c_num"], entry["c_den"])]
        P, Q = laguerre_to_monomial(c_frac)
        negP_shift = [-x for x in poly_shift(P, Fraction(2 * beta))]

        # 1. Exact Sturm check for Q(v) > 0 for all v >= 0
        assert Q[0] > 0 and Q[-1] > 0, f"N={N}: Q boundary sign failed"
        assert sturm_positive_roots(Q) == 0, f"N={N}: Q has positive roots!"

        # 2. Exact all-positive coefficient check + Sturm check for -P(2*beta + t) > 0 for all t >= 0
        assert all(x > 0 for x in negP_shift), f"N={N}: -P(2*beta+t) not all-positive!"
        assert sturm_positive_roots(negP_shift) == 0, f"N={N}: -P(2*beta+t) has positive roots!"

        # 3. Exact Integer SOS check for Q(v) from sos_intervals_cert.json
        sc = sos_certs[str(N)]
        dQ = int(sc["dQ"])
        assert dQ > 0
        R_i = [int(x) for x in sc["R_int"]]
        U_i = [int(x) for x in sc["U_int"]]
        V_i = [int(x) for x in sc["V_int"]]
        rem_i = [int(x) for x in sc["rem_int"]]
        assert all(x >= 0 for x in R_i)
        assert all(x >= 0 for x in rem_i) and rem_i[0] > 0
        Q_i = [int(x * dQ) for x in Q]
        assert all(Fraction(qi, dQ) == qx for qi, qx in zip(Q_i, Q))
        uv_i = ipoly_add(ipoly_mul(U_i, U_i), ipoly_mul(V_i, V_i))
        recon_i = ipoly_add(ipoly_mul(R_i, uv_i), rem_i)
        assert recon_i[: N + 1] == Q_i and all(x == 0 for x in recon_i[N + 1 :]), f"N={N}: SOS mismatch!"

        # Contiguous dyadic cover check
        ivs = sc["intervals"]
        assert ivs[0][0] == 0 and ivs[-1][1] == ivs[-1][2]
        for i in range(len(ivs)):
            a, b, d = ivs[i]
            assert 0 <= a < b <= d and d > 0
            if i + 1 < len(ivs):
                assert b * ivs[i + 1][2] == ivs[i + 1][0] * d

        # 4. Exact rational interval arithmetic on [0, 1]
        ok, min_slack, bad, n_checked = verify_interval_01(C, beta, P, n_sub)
        assert ok, f"N={N}: interval check failed at {bad} with slack={min_slack}"

        add_const = C - P[0]
        print(
            f"  [PASS] N={N:2d}, beta={beta:2d}: C = {C} ({float(C):.4f}) | "
            f"SOS exact, negP all>0, Q_roots=0, [0,1] min_slack=+{min_slack:.6f} ({len(ivs)}/{n_checked} ivs) | "
            f"avgdeg <= {C}*omega - {float(add_const):.4f}"
        )

    print("\n=== [PASS 4] CONCRETE UNIT-DISK GRAPH SANITY CHECK ===")
    entry13 = [e for e in certs if e["N"] == 13][0]
    c13 = [Fraction(num, den) for num, den in zip(entry13["c_num"], entry13["c_den"])]
    P13, _ = laguerre_to_monomial(c13)
    P13_fl = [float(x) for x in P13]
    beta13 = entry13["beta"]
    C13 = 132.0 / 25.0

    def h13(r):
        u = 2.0 * beta13 * r * r
        val = 0.0
        for coef in reversed(P13_fl):
            val = val * u + coef
        return val * math.exp(-0.5 * u)

    def K_true(r):
        if r == 0.0:
            return 1.0
        if r > 1.0 + 1e-12:
            return 0.0
        return math.acos(min(1.0, r / 2.0)) / math.pi - 1.0 / 6.0

    graphs = [
        ("Hex+Center", [(0.0, 0.0)] + [(math.cos(k * math.pi / 3), math.sin(k * math.pi / 3)) for k in range(6)]),
        ("TriLattice", [(0.5 * (i + 0.5 * j), 0.5 * math.sqrt(3) / 2 * j) for i in range(-3, 4) for j in range(-3, 4) if (0.5 * (i + 0.5 * j)) ** 2 + (0.5 * math.sqrt(3) / 2 * j) ** 2 <= 2.3]),
        ("Coinc+Ring", [(0.0, 0.0)] * 5 + [(0.999 * math.cos(k * 2 * math.pi / 7), 0.999 * math.sin(k * 2 * math.pi / 7)) for k in range(7)]),
    ]
    for name, pts in graphs:
        n = len(pts)
        adj = [set() for _ in range(n)]
        deg_sum = 0
        for i in range(n):
            for j in range(i + 1, n):
                if math.hypot(pts[i][0] - pts[j][0], pts[i][1] - pts[j][1]) <= 1.0 + 1e-12:
                    adj[i].add(j)
                    adj[j].add(i)
                    deg_sum += 2
        omega = 0
        def bk(R, Pset, X):
            nonlocal omega
            if not Pset and not X:
                omega = max(omega, len(R))
                return
            if len(R) + len(Pset) <= omega:
                return
            u = next(iter(Pset | X))
            for v in list(Pset - adj[u]):
                bk(R | {v}, Pset & adj[v], X & adj[v])
                Pset.remove(v)
                X.add(v)
        bk(set(), set(range(n)), set())
        sK = sum(K_true(math.hypot(p[0] - q[0], p[1] - q[1])) for p in pts for q in pts)
        sh = sum(h13(math.hypot(p[0] - q[0], p[1] - q[1])) for p in pts for q in pts)
        assert sK <= n * omega + 1e-9
        assert sh >= -1e-9
        assert deg_sum + n * (C13 - P13_fl[0]) <= C13 * sK - sh + 1e-9
        print(f"  [PASS] {name:12s}: n={n:2d}, w={omega:2d}, sum_K/(n*w)={sK/(n*omega):.4f}<=1, sum_h={sh:+.4f}>=0")

    print("\nALL EXACT-RATIONAL, SOS & CONCRETE VERIFIER CHECKS PASSED!")


if __name__ == "__main__":
    main()
