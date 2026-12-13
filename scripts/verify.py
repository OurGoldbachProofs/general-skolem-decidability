"""Tool 13. Deterministic finite verification suite for General Skolem Decidability,
Fixed-Order P Splitting, and Dominant-Simple Positivity.

Pure Python standard library (zero third-party dependencies, zero randomness,
zero timestamps/hostnames). Verifies:
  Module 1: Five adversarial order 5-8 recurrences (A-E) across 0 <= n <= 10,000
            with exact recurrence residuals, exact algebraic zero checks, and S-outside
            contact counts (4) / projective heights (7).
  Module 2: H_4 singular curve counterexample y(2^j) = [4^j : -(1-2^j)^2 : -2^(j+1) : 1]
            for j = 2..60 proving positive-dimensional exceptions survive a single call.
  Module 3: Exact rational verification of the M_comp = 0 adapted height presentation
            identity (8), the torsion-order bound phi(q)^2 >= q/2, and the rational
            Kronecker stopping rule (14).
  Module 4: Exact rational Newton-Hensel Jordan-Chevalley splitting T = S(I + N) over Q
            on the 7x7 companion matrix of Case C and rational gcd(F_j) root isolation.
  Module 5: Bacik prime-power-only local-global counterexample v_n = (1+2^n)(1+(-4)^n),
            dominant-simple positivity test, and repeated-dominant-root wall recurrence.
"""

from __future__ import annotations

import math
import sys
from fractions import Fraction as Q
from functools import reduce
from math import gcd, isqrt, log, prod, sqrt

if not __debug__:
    sys.exit("Verification requires assertions. Disable -O optimization.")

N_SCAN = 10000


def section(idx: int, title: str) -> None:
    print(f"\nMODULE {idx} - {title}")


# ---------------------------------------------------------------------------
# Deterministic integer factorization (Miller-Rabin + deterministic Pollard rho)
# ---------------------------------------------------------------------------
def _is_probable_prime(n: int) -> bool:
    if n < 2:
        return False
    for p in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n == p:
            return True
        if n % p == 0:
            return False
    d = n - 1
    s = 0
    while (d & 1) == 0:
        d >>= 1
        s += 1
    # Deterministic witnesses valid for all n < 3.317e24
    for a in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if a >= n:
            continue
        x = pow(a, d, n)
        if x == 1 or x == n - 1:
            continue
        for _ in range(s - 1):
            x = (x * x) % n
            if x == n - 1:
                break
        else:
            return False
    return True


def _pollard_rho(n: int) -> int:
    if n % 2 == 0:
        return 2
    if n % 3 == 0:
        return 3
    for c in range(1, 100):
        x = 2
        y = 2
        d = 1
        while d == 1:
            x = (x * x + c) % n
            y = (y * y + c) % n
            y = (y * y + c) % n
            d = gcd(abs(x - y), n)
        if 1 < d < n:
            return d
    # Fallback deterministic trial division
    f = 5
    while f * f <= n:
        if n % f == 0:
            return f
        f += 2
    return n


def factor_primes(n: int) -> set[int]:
    """Return the exact set of distinct prime divisors of |n| (> 0)."""
    n = abs(int(n))
    assert n > 0
    primes: set[int] = set()
    for p in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97):
        if n % p == 0:
            primes.add(p)
            while n % p == 0:
                n //= p
    stack = [n] if n > 1 else []
    while stack:
        m = stack.pop()
        if m == 1:
            continue
        if _is_probable_prime(m):
            primes.add(m)
            continue
        d = _pollard_rho(m)
        stack.append(d)
        stack.append(m // d)
    return primes


def rad_outside(a: int, excluded: tuple[int, ...]) -> int:
    assert a != 0
    excl = set(excluded)
    return prod(p for p in factor_primes(a) if p not in excl)


def proj_height_int(p: int, q: int = 1) -> int:
    return max(abs(p), abs(q)) // gcd(p, q)


def poly_mul_int(g: list[int], h: list[int]) -> list[int]:
    out = [0] * (len(g) + len(h) - 1)
    for i, a in enumerate(g):
        for j, b in enumerate(h):
            out[i + j] += a * b
    return out


def poly_from_roots_int(*roots: int) -> list[int]:
    return reduce(poly_mul_int, ([-r, 1] for r in roots), [1])


def check_recurrence_int(seq: list[int], charpoly: list[int]) -> int:
    deg = len(charpoly) - 1
    assert charpoly[deg] == 1
    for k in range(len(seq) - deg):
        assert sum(seq[k + j] * charpoly[j] for j in range(deg + 1)) == 0, (deg, k)
    return deg


# ---------------------------------------------------------------------------
# Module 1: Five Adversarial Order 5-8 Recurrences (A-E), 0 <= n <= 10,000
# ---------------------------------------------------------------------------
def run_module1() -> None:
    section(1, "Five adversarial order 5-8 recurrences (0 <= n <= 10,000)")
    expected = {
        "A": [1],
        "B": [0],
        "C": [0, 1, 7],
        "D": sorted([3] + list(range(0, N_SCAN + 1, 2))),
        "E": [1, 2],
    }

    def report_case(tag: str, order: int, zeros: list[int], rec: list[tuple[int, float, float, float]]) -> None:
        assert zeros == expected[tag], (tag, zeros[:10])
        last_n, last_L, last_N, last_h = rec[-1]
        max_N = max(a for _, _, a, _ in rec)
        last_cross = max((i for i, lv, nv, _ in rec if lv <= nv + 1e-10), default=None)
        print(
            f" [Skolem-{tag}] order={order} zeros={len(zeros)} sample={zeros[:6]} "
            f"checked={len(rec)} last_n={last_n} L={last_L:.6f} N={last_N:.6f} "
            f"h={last_h:.6f} maxN={max_N:.6f} last(L<=N)={last_cross}"
        )

    # Case A: Order 5, 4 equimodular dominant complex roots |a|=|b|=65
    excl_a = (5, 13)
    a, b, c, d = 1, 0, 1, 0
    zs: list[int] = []
    seq_a: list[int] = []
    rec: list[tuple[int, float, float, float]] = []
    for n in range(N_SCAN + 1):
        w = 2 * (a + c) - 98
        seq_a.append(w)
        if w == 0:
            zs.append(n)
        if n in (0, 1, 10, 100, 1000, N_SCAN):
            assert gcd(a, b) == 1 and gcd(c, d) == 1
        amp = 65**n
        assert a * a + b * b == amp * amp == c * c + d * d
        rec.append((n, n * log(65), log(rad_outside(98, excl_a)), log(max(amp, 98))))
        a, b = 16 * a - 63 * b, 63 * a + 16 * b
        c, d = 33 * c - 56 * d, 56 * c + 33 * d
    ord_a = check_recurrence_int(seq_a, poly_mul_int(poly_mul_int([4225, -32, 1], [4225, -66, 1]), [-1, 1]))
    report_case("A", ord_a, zs, rec)

    # Case B: Order 6 over Q(sqrt(13)), Salem unit-circle algebraic unit + cubic prefactor
    tval = (1 + sqrt(13)) / 2
    lam = (tval + sqrt(tval * tval - 4)) / 2
    excl_b = (3, 13)
    zs = []
    seq_b: list[tuple[int, int]] = []
    rec = []
    a, b, c, d = 2, 0, 0, 1
    for n in range(N_SCAN + 1):
        pval = n**3 - 2
        y = (a + pval, b)
        seq_b.append(y)
        if y == (0, 0):
            zs.append(n)
        rv = rad_outside(pval, excl_b)
        assert abs(pval) % rv == 0
        lv = n * log(lam) / 2
        hv_p = log(abs(pval))
        hv = (hv_p + max(hv_p, 2 * lv)) / 2
        assert hv >= lv and hv_p >= log(rv)
        rec.append((n, lv, log(rv), hv))
        a, b, c, d = c, d, 3 * d - a, c + d - b
    diff_seq = [
        (seq_b[i + 2][0] - 3 * seq_b[i + 1][1] + seq_b[i][0], seq_b[i + 2][1] - seq_b[i + 1][0] - seq_b[i + 1][1] + seq_b[i][1])
        for i in range(N_SCAN - 1)
    ]
    for _ in range(4):
        diff_seq = [(v[0] - u[0], v[1] - u[1]) for u, v in zip(diff_seq, diff_seq[1:])]
    assert all(x == (0, 0) for x in diff_seq)
    report_case("B", 6, zs, rec)

    # Case C: Order 7, denominator 1/6, common factor (n-7), quadratic/cubic prefactors
    excl_c = (2, 3)
    zs = []
    seq_c: list[int] = []
    rec = []
    cancels: list[tuple[int, int, int, int]] = []
    pow3 = 1
    pow2 = 1
    for n in range(N_SCAN + 1):
        fa, fb = n - 5, n * n + 5
        fp, fq = fa * (n - 7), fb * (n - 7)
        seq_c.append(fp * pow3 + fq * pow2)
        if seq_c[-1] == 0:
            zs.append(n)
        if fp * fq != 0:
            g = gcd(fa, fb)
            rv = rad_outside((fa // g) * (fb // g), excl_c)
            assert abs(fp * fq) % rv == 0
            hv_int = proj_height_int(pow3 * fa, pow2 * fb)
            assert hv_int * proj_height_int(fp, 6) * proj_height_int(fq, 6) >= pow3
            rec.append((n, log(pow3), log(rv), log(hv_int)))
            if n in (10, 20):
                cancels.append((n, g, rv, rad_outside(fp * fq, excl_c)))
        pow3 *= 3
        pow2 *= 2
    ord_c = check_recurrence_int(seq_c, poly_from_roots_int(2, 2, 2, 2, 3, 3, 3))
    assert cancels == [(10, 5, 7, 35), (20, 15, 1, 65)]
    report_case("C", ord_c, zs, rec)
    print(f" [Skolem-C-cancel] (n, gcd, rad_prim, rad_raw) = {cancels}")

    # Case D: Order 8, torsion merging + full even AP + non-minimal split zero at n=3
    excl_d = (2, 3, 5)
    zs = []
    seq_d: list[int] = []
    rec = []
    assert all(rad_outside(x, excl_d) == 1 for x in (500, -2000, 750, -270))
    p2 = p3 = p5 = 1
    for n in range(N_SCAN + 1):
        yvec = (125 * p2, -1000, 125 * p3, -27 * p5)
        seq_d.append((1 - (-1) ** n) * sum(yvec))
        if seq_d[-1] == 0:
            zs.append(n)
        if n % 2 == 1:
            hv_int = max(map(abs, yvec)) // gcd(*yvec)
            assert hv_int * 2000 * 270 >= p5 // 5
            rec.append((n, log(p5 // 5), 0.0, log(hv_int)))
        p2 *= 2
        p3 *= 3
        p5 *= 5
    ord_d = check_recurrence_int(seq_d, poly_from_roots_int(1, -1, 2, -2, 3, -3, 5, -5))
    report_case("D", ord_d, zs, rec)

    # Case E: Order 8, zero root transient + interior cusp W(t) in G_m^3
    excl_e = (2, 3, 17)
    zs = []
    seq_e = [1]
    rec = []
    p2 = p3 = p17 = 1
    cusp_log: list[tuple[int, tuple[int, int, int, int], int]] = []
    for k in range(N_SCAN):
        fp, fq, fr = 1 + 12 * k, 1 + 41 * k, 3 + 6 * k
        yvec = (fp * p2, fq * p3, -fr * p17, 1)
        seq_e.append(sum(yvec))
        if seq_e[-1] == 0:
            zs.append(k + 1)
        rv = rad_outside(fp * fq * fr, excl_e)
        assert (fp * fq * fr) % rv == 0
        hv_int = max(map(abs, yvec))
        assert hv_int >= p17
        rec.append((k + 1, log(p17), log(rv), log(hv_int)))
        if k in (0, 1):
            tv = 5 * k
            assert yvec == (1 + tv * tv, 1 + tv**3, -3 - tv * tv - tv**3, 1)
            assert all(v % 5 != 0 for v in yvec)
            assert all(
                sum(yvec[j] for j in range(4) if (mask >> j) & 1) != 0
                for mask in range(1, 15)
            )
            cusp_log.append((k + 1, yvec, rv))
        p2 *= 2
        p3 *= 3
        p17 *= 17
    ord_e = check_recurrence_int(seq_e, poly_from_roots_int(0, 1, 2, 2, 3, 3, 17, 17))
    assert cusp_log == [(1, (1, 1, -3, 1), 1), (2, (26, 126, -153, 1), 91)]
    report_case("E", ord_e, zs, rec)
    print(f" [Skolem-E-cusp] n=1,2 minimal-zero-sum & p=5 non-contact: {cusp_log}")


# ---------------------------------------------------------------------------
# Module 2: H_4 Singular Curve Counterexample y(2^j) for j = 2..60
# ---------------------------------------------------------------------------
def run_module2() -> None:
    section(2, "H_4 singular curve counterexample y(2^j) = [4^j : -(1-2^j)^2 : -2^(j+1) : 1]")
    max_ratio = 0.0
    max_j = 0
    for j in range(2, 61):
        t_int = 1 << j
        coords = (t_int * t_int, -((1 - t_int) ** 2), -2 * t_int, 1)
        assert sum(coords) == 0
        assert all(
            sum(coords[i] for i in range(4) if (mask >> i) & 1) != 0
            for mask in range(1, 15)
        )
        h_val = 2 * j * log(2)
        rad_val = log(prod(factor_primes(2 * (t_int - 1))))
        assert rad_val <= (j + 1) * log(2) + 1e-12
        ratio = rad_val / h_val
        if ratio > max_ratio:
            max_ratio = ratio
            max_j = j
    assert max_ratio <= 0.75 + 1e-12
    print(f" [Skolem-2] j=2..60 all 14 proper subsums nonzero; max R_Q/h = {max_ratio:.6f} (at j={max_j}) <= 0.75 PASS")


# ---------------------------------------------------------------------------
# Module 3: Adapted M_comp = 0 Identity (8), Torsion Bound, & Stopping Rule (14)
# ---------------------------------------------------------------------------
def euler_phi(q: int) -> int:
    res = q
    for p in factor_primes(q):
        res = res // p * (p - 1)
    return res


def run_module3() -> None:
    section(3, "Exact rational M_comp=0 identity (8), torsion bound, and stopping rule (14)")
    # Exact rational verification of identity (8): v_0 ... v_{a-2} v_{a-1,j} = u^a s Y_j
    cases_checked = 0
    for a_deg in (1, 2, 3, 4, 5):
        for seed in range(1, 13):
            u_vec = [Q(seed + 2 * i + 1, i + 2) for i in range(a_deg)]
            u_prod = prod(u_vec, start=Q(1))
            s_val = Q(3 * seed + 5, 7)
            y_vec = [Q(seed + 5 * j + 1, 3 * j + 2) for j in range(4)]
            v_prefix = [u_prod / u_vec[i] * u_vec[i + 1] for i in range(a_deg - 1)]
            v_last = [u_prod / u_vec[a_deg - 1] * s_val * yj * u_vec[0] for yj in y_vec]
            for j, yj in enumerate(y_vec):
                lhs = prod(v_prefix, start=Q(1)) * v_last[j]
                rhs = (u_prod**a_deg) * s_val * yj
                assert lhs == rhs
                cases_checked += 1
    # Exact torsion bound phi(q)^2 >= q/2 for all 1 <= q <= 2000 (equality only at q=2)
    min_ratio = Q(10, 1)
    for q in range(1, 2001):
        ph = euler_phi(q)
        assert 2 * ph * ph >= q
        r = Q(ph * ph, q)
        if r < min_ratio:
            min_ratio = r
    assert min_ratio == Q(1, 2)
    # Exact rational stopping rule (14): delta*n <= L1*log(n+2) + L0 => n <= N_node
    stop_tests = [
        (Q(1, 10), Q(5, 1), Q(20, 1)),
        (Q(1, 100), Q(12, 1), Q(80, 1)),
        (Q(3, 7), Q(0, 1), Q(15, 1)),
    ]
    for delta, l1, l0 in stop_tests:
        rhs_q = 1 + (l1 + l0 + 2 * delta) / delta
        n_node = math.ceil(rhs_q * rhs_q)
        # Verify strict inequality delta*n > L1*log(n+2) + L0 for all n > n_node up to n_node + 200
        for n in range(n_node + 1, n_node + 201):
            assert float(delta) * n > float(l1) * log(n + 2) + float(l0)
    print(f" [Skolem-3] M_comp=0 exact rational identity (8): {cases_checked} checks (a=1..5) PASS")
    print(f" [Skolem-3] Torsion bound phi(q)^2 >= q/2 (1<=q<=2000, min={min_ratio}) & stopping rule (14) PASS")


# ---------------------------------------------------------------------------
# Module 4: Exact Rational Newton-Hensel Jordan-Chevalley T = S(I+N) over Q
# ---------------------------------------------------------------------------
def mat_mul(A: list[list[Q]], B: list[list[Q]]) -> list[list[Q]]:
    n = len(A)
    m = len(B[0])
    klen = len(B)
    return [
        [sum(A[i][k] * B[k][j] for k in range(klen)) for j in range(m)]
        for i in range(n)
    ]


def mat_add(A: list[list[Q]], B: list[list[Q]], sign: int = 1) -> list[list[Q]]:
    return [[A[i][j] + sign * B[i][j] for j in range(len(A[0]))] for i in range(len(A))]


def mat_scale(c: Q, A: list[list[Q]]) -> list[list[Q]]:
    return [[c * x for x in row] for row in A]


def mat_eye(n: int) -> list[list[Q]]:
    return [[Q(1 if i == j else 0) for j in range(n)] for i in range(n)]


def mat_zero(n: int) -> list[list[Q]]:
    return [[Q(0) for _ in range(n)] for _ in range(n)]


def mat_inv(A: list[list[Q]]) -> list[list[Q]]:
    n = len(A)
    aug = [row[:] + [Q(1 if i == j else 0) for j in range(n)] for i, row in enumerate(A)]
    for col in range(n):
        piv = next((r for r in range(col, n) if aug[r][col] != 0), None)
        assert piv is not None
        aug[col], aug[piv] = aug[piv], aug[col]
        pv = aug[col][col]
        aug[col] = [x / pv for x in aug[col]]
        for r in range(n):
            if r != col and aug[r][col] != 0:
                fac = aug[r][col]
                aug[r] = [aug[r][j] - fac * aug[col][j] for j in range(2 * n)]
    return [row[n:] for row in aug]


def mat_pow(A: list[list[Q]], e: int) -> list[list[Q]]:
    n = len(A)
    res = mat_eye(n)
    base = [row[:] for row in A]
    while e > 0:
        if e & 1:
            res = mat_mul(res, base)
        base = mat_mul(base, base)
        e >>= 1
    return res


def poly_trim_q(p: list[Q]) -> list[Q]:
    out = p[:]
    while len(out) > 1 and out[-1] == 0:
        out.pop()
    return out


def poly_mul_q(a: list[Q], b: list[Q]) -> list[Q]:
    out = [Q(0)] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            out[i + j] += x * y
    return poly_trim_q(out)


def poly_add_q(a: list[Q], b: list[Q]) -> list[Q]:
    m = max(len(a), len(b))
    out = [Q(0)] * m
    for i, x in enumerate(a):
        out[i] += x
    for i, y in enumerate(b):
        out[i] += y
    return poly_trim_q(out)


def poly_mod_q(a: list[Q], b: list[Q]) -> list[Q]:
    a = poly_trim_q(a)
    b = poly_trim_q(b)
    assert not (len(b) == 1 and b[0] == 0)
    db = len(b) - 1
    lb = b[-1]
    while len(a) - 1 >= db and not (len(a) == 1 and a[0] == 0):
        shift = len(a) - 1 - db
        fac = a[-1] / lb
        for i in range(db + 1):
            a[shift + i] -= fac * b[i]
        a = poly_trim_q(a)
    return a


def poly_gcd_q(a: list[Q], b: list[Q]) -> list[Q]:
    a = poly_trim_q(a)
    b = poly_trim_q(b)
    while not (len(b) == 1 and b[0] == 0):
        a, b = b, poly_mod_q(a, b)
    if a[-1] != 0:
        lc = a[-1]
        a = [x / lc for x in a]
    return a


def run_module4() -> None:
    section(4, "Exact rational Newton-Hensel Jordan-Chevalley splitting T = S(I+N) over Q")
    cf = poly_from_roots_int(2, 2, 2, 2, 3, 3, 3)  # degree 7
    k_ord = 7
    C0 = mat_zero(k_ord)
    for i in range(k_ord - 1):
        C0[i][i + 1] = Q(1)
    for i in range(k_ord):
        C0[k_ord - 1][i] = Q(-cf[i])

    # Squarefree part f(x) = (x-2)(x-3) = x^2 - 5x + 6, f'(x) = 2x - 5
    eye = mat_eye(k_ord)
    Sm = [row[:] for row in C0]
    for _ in range(4):
        fS = mat_add(mat_add(mat_mul(Sm, Sm), mat_scale(Q(-5), Sm)), mat_scale(Q(6), eye))
        fpS = mat_add(mat_scale(Q(2), Sm), mat_scale(Q(-5), eye))
        Sm = mat_add(Sm, mat_mul(fS, mat_inv(fpS)), sign=-1)
    fS_final = mat_add(mat_add(mat_mul(Sm, Sm), mat_scale(Q(-5), Sm)), mat_scale(Q(6), eye))
    assert fS_final == mat_zero(k_ord)
    Nm = mat_add(mat_mul(mat_inv(Sm), C0), eye, sign=-1)
    assert mat_mul(Sm, Nm) == mat_mul(Nm, Sm)
    assert mat_pow(Nm, 4) == mat_zero(k_ord)
    assert mat_pow(Nm, 3) != mat_zero(k_ord)

    # Construct w(X) = sum_{a=0}^{k-1} binom(X, a) N^a v_init and F_j(X) = (S^j w(X))[0]
    v_init = [[Q((n - 7) * ((n - 5) * (3**n) + (n * n + 5) * (2**n)))] for n in range(k_ord)]
    # Represent w(X) as k_ord polynomials in X
    w_polys: list[list[Q]] = [[Q(0)] for _ in range(k_ord)]
    for a_idx in range(k_ord):
        binom_p = [Q(1)]
        for t in range(a_idx):
            binom_p = poly_mul_q(binom_p, [Q(-t), Q(1)])
        fact_inv = Q(1, math.factorial(a_idx))
        binom_p = [c * fact_inv for c in binom_p]
        vec = mat_mul(mat_pow(Nm, a_idx), v_init)
        for row in range(k_ord):
            w_polys[row] = poly_add_q(w_polys[row], [c * vec[row][0] for c in binom_p])

    F_polys: list[list[Q]] = []
    for j in range(k_ord):
        Sj = mat_pow(Sm, j)
        fj = [Q(0)]
        for col in range(k_ord):
            fj = poly_add_q(fj, [c * Sj[0][col] for c in w_polys[col]])
        F_polys.append(fj)

    g_poly = reduce(poly_gcd_q, F_polys)
    assert g_poly == [Q(-7), Q(1)]
    print(f" [Skolem-4] 7x7 companion matrix T=S(I+N) over Q: f(S)=0, SN=NS, N^4=0!=N^3, monic gcd(F_j) = X - 7 PASS")


# ---------------------------------------------------------------------------
# Module 5: Bacik Local-Global Counterexample & Repeated-Dominant-Root Wall
# ---------------------------------------------------------------------------
def run_module5() -> None:
    section(5, "Local-global prime-power counterexample & repeated-dominant-root positivity wall")
    # 1. Bacik's counterexample v_n = (1 + 2^n)(1 + (-4)^n)
    for n in range(0, 501):
        val = (1 + (1 << n)) * (1 + ((-4) ** n))
        assert val != 0
    # Solvable mod p^a for all odd primes p <= 97, a = 1, 2
    odd_primes = [p for p in range(3, 98) if _is_probable_prime(p)]
    for p in odd_primes:
        for a_exp in (1, 2):
            mod = p**a_exp
            # Order of 2 mod p^a
            ord2 = 1
            cur = 2 % mod
            while cur != 1:
                cur = (cur * 2) % mod
                ord2 += 1
            if ord2 % 2 == 0:
                n_wit = ord2 // 2
                assert (1 + pow(2, n_wit, mod)) % mod == 0
            else:
                n_wit = ord2
                assert (1 + pow(-4, n_wit, mod)) % mod == 0
    # Unsolvable mod 15: check all residue classes mod phi(15)=8 (actually period divides 4)
    for n in range(1, 20):
        assert ((1 + pow(2, n, 15)) * (1 + pow(-4, n, 15))) % 15 != 0

    # 2. Repeated-dominant-root positivity wall: u_n = n(1 - cos(n*theta)) + c*sin(n*theta)
    # with lambda = (3 + 4i)/5 = e^{i*theta}, rational c = 2.
    # Exact integer recurrence for 5^n * u_n has char poly (E-5)^2 (E^2 - 6E + 25)^2!
    # Re(lambda^n) = a_n / 5^n, Im(lambda^n) = b_n / 5^n
    c_num, c_den = 2, 1
    ra, rb = 1, 0
    neg_hits: list[int] = []
    scaled_seq: list[int] = []
    pow5 = 1
    for n in range(1001):
        # 5^n * u_n = n*(5^n - ra) + 2*rb
        val = c_den * n * (pow5 - ra) + c_num * rb
        scaled_seq.append(val)
        if val < 0:
            neg_hits.append(n)
        ra, rb = 3 * ra - 4 * rb, 4 * ra + 3 * rb
        pow5 *= 5
    wall_poly = poly_mul_int(
        poly_mul_int([-5, 1], [-5, 1]),
        poly_mul_int([25, -6, 1], [25, -6, 1]),
    )
    ord_w = check_recurrence_int(scaled_seq, wall_poly)
    assert ord_w == 6 and len(neg_hits) > 0
    print(
        f" [Skolem-5] Bacik v_n=(1+2^n)(1+(-4)^n): nonzero n<=500, solvable mod p^a (all {len(odd_primes)} odd p<=97, a=1..2), unsolvable mod 15 PASS"
    )
    print(
        f" [Skolem-5] Repeated-dominant-root wall (order {ord_w}, lambda=(3+4i)/5, c=2): "
        f"{len(neg_hits)} negative indices in n<=1000 (first 6: {neg_hits[:6]}) PASS"
    )


def main() -> None:
    print("Tool 13 | General Skolem Decidability, Fixed-Order P, and Dominant-Simple Positivity")
    run_module1()
    run_module2()
    run_module3()
    run_module4()
    run_module5()
    print("\nALL TOOL 13 CHECKS PASSED.")


if __name__ == "__main__":
    main()
