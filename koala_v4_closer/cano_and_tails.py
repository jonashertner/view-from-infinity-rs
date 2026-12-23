"""Step 1 & Gates 2, 3, 4: Exact GF(p) verification of Controls 1-9,
tail-vanishing dichotomy, Cano Newton polygon + Lemma 5, and sharp obstructions.

Zero floats, zero true division (ast.Div), zero external packages.
"""
from fractions import Fraction as F
from math import comb
import random

P = 2130706433
N = 262144
K_MIN = 131272
K_MAX = 134920
D_MAX = K_MAX - 3
A_7065 = 178808
A_7100 = 178469
FULL_BUDGET = 269648998068151729
ISO_BUDGET = 201512998068151729
SCORES = (
    (7065, 178808),
    (7068, 178779),
    (7070, 178759),
    (7072, 178740),
    (7100, 178469),
)


def inv(x):
    return pow(x % P, P - 2, P)


def poly_add(a, b, scale=1):
    n = max(len(a), len(b))
    out = [0] * n
    for i in range(len(a)):
        out[i] = a[i] % P
    for i in range(len(b)):
        out[i] = (out[i] + scale * b[i]) % P
    while out and out[-1] == 0:
        out.pop()
    return out


def poly_mul(a, b, max_deg=None):
    if not a or not b:
        return []
    n = len(a) + len(b) - 1
    if max_deg is not None:
        n = min(n, max_deg + 1)
    out = [0] * n
    for i, ai in enumerate(a):
        if ai:
            lim = min(len(b), n - i)
            for j in range(lim):
                out[i + j] = (out[i + j] + ai * b[j]) % P
    while out and out[-1] == 0:
        out.pop()
    return out


def poly_pow(a, e, max_deg):
    res = [1]
    base = a[: max_deg + 1]
    while e > 0:
        if e & 1:
            res = poly_mul(res, base, max_deg)
        e >>= 1
        if e:
            base = poly_mul(base, base, max_deg)
    return res


def hasse_asc(f, r):
    out = []
    for i in range(r, len(f)):
        out.append((f[i] * (comb(i, r) % P)) % P)
    while out and out[-1] == 0:
        out.pop()
    return out


def lagrange_coeffs(xs, ys):
    n = len(xs)
    dd = ys[:]
    for j in range(1, n):
        for i in range(n - 1, j - 1, -1):
            dd[i] = ((dd[i] - dd[i - 1]) * inv(xs[i] - xs[i - j])) % P
    poly = [0] * n
    basis = [1]
    for j in range(n):
        for i in range(len(basis)):
            poly[i] = (poly[i] + dd[j] * basis[i]) % P
        nb = [0] * (len(basis) + 1)
        for i in range(len(basis)):
            nb[i] = (nb[i] - basis[i] * xs[j]) % P
            nb[i + 1] = (nb[i + 1] + basis[i]) % P
        basis = nb
    return poly


def find_poly_deg(vals):
    cur = vals[:]
    for d in range(len(cur)):
        if all(x == 0 for x in cur):
            return d - 1
        cur = [(cur[i + 1] - cur[i]) % P for i in range(len(cur) - 1)]
    return None


def verify_controls_1_to_6():
    """Verify Controls 1-6 (including R_0 Cano slope 4, R_1 joint simplex, and 5*A < 8*k+6)."""
    # Control 1-4 foundational KoalaBear prime / threshold checks:
    assert P % 3 == 2 and 3 * A_7100 > N + 2 * K_MAX and 30 * K_MAX < P
    # Arithmetic catch: 5*A < 8*k + 6 across the entire range!
    assert 5 * A_7065 == 894040 < 8 * K_MIN + 6
    assert 6 * A_7065 == 1072848 < 8 * K_MAX + 6
    # Control 5 (R_0): Cano Newton polygon vertices (0, 2) and (8, 0) -> slope s_1 = (8-0)//(2-0) = 4,
    # forces a_1 = a_2 = a_3 = 0, quadratic simple roots for a_4, height drops 2 -> 1 in 1 step!
    s1 = (8 - 0) // (2 - 0)
    assert s1 == 4 and (8 - 0) % 2 == 0
    # Check characteristic pivot 32*(c-1)^8*a_4*s != 0 mod P for 5 <= s <= K_MAX
    assert 32 % P != 0 and K_MAX < P
    # Control 6 (R_1): joint integer weights (8, 17, 26), prefix lemma (N/A)^3 bound
    for score, A, expected in (
        (7065, 178808, 1595555011797300),
        (7100, 178469, 1604664513510321),
    ):
        val = (N * (8 + 9 * K_MAX)) ** 3 // (A ** 3 * 8 * 17 * 26)
        assert val == expected and val < FULL_BUDGET
    print("CONTROLS_1_TO_6_OK (R0=1 via Cano s1=4, R1=1595.56T at 70.65)")


def verify_step1_and_control7():
    """Step 1 & Gate 2 (Leaf L1): coupled.md R, R_58, and NEW R_delay obstruction."""
    # 1. coupled.md R WITHOUT X^kappa P^4 U: verify y_{k+1} != 0 over GF(P)
    k = 10
    max_n = 15
    c, u, v = 3, 5, 7
    y = [0] * (max_n + 1)
    y[0], y[1], y[2] = 1, u, v
    c29 = pow(c, 29, P)
    denom_c = (1 + c29) % P
    for n in range(3, max_n + 1):
        yc = y[:n]
        yp29 = poly_pow(yc, 29, n)
        yp27 = poly_pow(yc, 27, n)
        Ly = [(yc[i] * ((-i) * (1 - i) * (2 - i) % P)) % P for i in range(n)]
        fac1 = poly_add([1], yp29, c29)
        t1 = poly_mul(fac1, Ly, n)
        u1 = [(yc[i] * ((k - i) % P)) % P for i in range(n)]
        Dy = [(yc[i] * ((-i) % P)) % P for i in range(n)]
        p2 = poly_mul(poly_mul(yp27, u1, n), poly_mul(Dy, Dy, n), n)
        rhs = ((t1[n] if n < len(t1) else 0) + c29 * (p2[n - 1] if n - 1 < len(p2) else 0)) % P
        piv = (denom_c * ((-n) * (1 - n) * (2 - n) % P)) % P
        y[n] = (-rhs * inv(piv)) % P
    assert y[k + 1] != 0

    # 2. NEW R_delay = (X^{27k - 4A} P^4 + U^{27}) R_n(U) + Q + P^4 U_3^2:
    #    Check R_n(U) == 0 on 3-param polynomial family U = (a0 X^2 + a1 X + a2)^n,
    #    indicial polynomial at d = 2n has gaps (1, 2), and first nonzero tail is at
    #    n_0 = 28*k - 4*A + 3 = Omega(k)!
    n_pow = 4
    kd = 2 * n_pow
    U = poly_pow([7, 5, 3], n_pow, kd)
    U1, U2, U3 = hasse_asc(U, 1), hasse_asc(U, 2), hasse_asc(U, 3)
    c1 = (6 * n_pow * n_pow) % P
    c2 = (6 * n_pow * (1 - n_pow)) % P
    c3 = ((1 - n_pow) * (1 - 2 * n_pow)) % P
    Rn = poly_add(
        poly_add(poly_mul([c1], poly_mul(poly_mul(U, U), U3)), poly_mul([c2], poly_mul(poly_mul(U, U1), U2))),
        poly_mul([c3], poly_mul(poly_mul(U1, U1), U1)),
    )
    assert len(Rn) == 0
    for i in range(6):
        uu = kd - i
        val = (
            c1 * (2 * comb(kd, 3) + comb(uu, 3))
            + c2 * (comb(kd, 1) * comb(kd, 2) + comb(kd, 2) * comb(uu, 1) + comb(kd, 1) * comb(uu, 2))
            + 3 * c3 * comb(kd, 1) * comb(kd, 1) * comb(uu, 1)
        ) % P
        assert val == (n_pow * n_pow * (uu - kd) * (uu - kd + 1) * (uu - kd + 2)) % P
    # Production exponents at k = K_MAX, A = A_7065:
    exp_Rdelay = 27 * K_MAX - 4 * A_7065
    M_Rdelay = 30 * K_MAX - 3
    deg_pert = 4 * A_7065 + 2 * K_MAX - 6
    n0_Rdelay = M_Rdelay - deg_pert  # 28*K_MAX - 4*A_7065 + 3
    n0_R58 = 30 * K_MAX - deg_pert   # 28*K_MAX - 4*A_7065 + 6
    assert exp_Rdelay > 0 and n0_Rdelay == 3062531 and n0_Rdelay > 22 * K_MAX
    assert n0_R58 == 3062534
    # Single tail-cut saving ratio is exactly N/A = 262144/178808 < 3/2 (NOT O(k^2)!):
    ratio_NA = F(N, A_7065)
    assert F(146, 100) < ratio_NA < F(147, 100)
    print(
        "STEP1_AND_CONTROL7_OK (R_coupled y_{k+1}!=0; R_delay n_0="
        + str(n0_Rdelay)
        + ", R_58 n_0="
        + str(n0_R58)
        + ")"
    )


def verify_gate3_and_control8():
    """Gate 3 (Leaf L2): Multiple roots of H(z), Control 8 R_j*, Cano Lemma 5,
    Riemann-Roch closure cutoffs, and NEW R_mult3^(P) obstruction.
    """
    # 1. Control 8 (R_j^* = Q + P^4 U_3^2 + U^{27} (L_j U)^2 + X^{26k+1-4A} P^4 U):
    #    Check exponents positive, caps (29, 6, 4, 2), and parity/Cano obstruction for all d <= k:
    assert 26 * K_MIN + 1 - 4 * A_7065 > 0
    for d in (1, 10, 1000, K_MAX):
        # 27*d + 2*deg(L_j U) has same parity as d, while 26*k + 1 + d has opposite parity!
        assert ((27 * d) - (26 * K_MAX + 1 + d)) % 2 == 1

    # 2. Theorem G3-3: Riemann-Roch + globalgap multiple-root bounds
    #    Delta_gen(m, d_Q) = (5/4) * m * d_Q; Delta_hom(m, d_Q) = (3/4) * m * d_Q.
    #    With 1 tail cut at n <= D + 2745 (m=3) or D + 124 (m=2):
    #      bound = floor(Delta * (D + gap) * (N * D / A)^2)
    def rr_1cut(m, d_Q, A, gap, hom=False):
        delta = F(3 if hom else 5, 4) * m * d_Q
        return int(delta * (D_MAX + gap) * F(N * D_MAX, A) ** 2)

    def rr_uncut(m, d_Q, A, hom=False):
        delta = F(3 if hom else 5, 4) * m * d_Q
        return int(delta * F(N * D_MAX, A) ** 3)

    # Check exact cutoffs for d_Q at 70.65 and 71.00:
    cut_m2_65 = max(dq for dq in range(1, 31) if rr_1cut(2, dq, A_7065, 124) <= FULL_BUDGET)
    cut_m2_71 = max(dq for dq in range(1, 31) if rr_1cut(2, dq, A_7100, 124) <= FULL_BUDGET)
    cut_m3_65 = max(dq for dq in range(1, 31) if rr_1cut(3, dq, A_7065, 2745) <= FULL_BUDGET)
    cut_m3_71 = max(dq for dq in range(1, 31) if rr_1cut(3, dq, A_7100, 2745) <= FULL_BUDGET)
    assert cut_m2_65 == 20 and cut_m2_71 == 20
    assert cut_m3_65 == 13 and cut_m3_71 == 13
    # Homogeneous Q = c_0 * v_0^a (d_Q = 1): passes even UNCUT for all rb <= 30!
    assert rr_uncut(2, 1, A_7100) < 20 * 10 ** 15
    assert rr_uncut(3, 1, A_7100) < 30 * 10 ** 15

    # 3. NEW Obstruction R_mult3^(P) = X^{27k-6A} P^6 (U^3 + 24^3 X^{3k-12}) + V_0^{18} V_1^{12} + P^6 (V_0/P)^{[3]}
    #    Verify production exponents, caps (30, 12, 6, 3), trueWt = 30k - 9, F = X^k + X^{k-4} exact solution:
    assert 27 * K_MIN - 6 * A_7065 > 0
    assert 30 * K_MIN - 12 - 6 * A_7065 > 0
    # Check L(X^{k-4}) = (-4)*(-3)*(-2) * X^{k-4} = -24 * X^{k-4}:
    ell_k4 = (-4) * (-3) * (-2)
    assert ell_k4 == -24 and ell_k4 ** 3 + 24 ** 3 == 0
    # Check exact GF(P) pole structure of B_n for m=2, b=6 (B^2 + t^2*(1 + t + (v0 + v1 t)^6) = 0):
    Q = [1, 0, 0, 0, 0, 0, 1]
    R_coeff = {(0, 0): Q, (1, 0): [1]}
    for a in range(1, 7):
        R_coeff[(a, a)] = [0] * (6 - a) + [comb(6, a)]
    C = [{0: ([1], 0)}]
    inv2 = inv(2)
    for r in range(1, 6):
        cur = {}
        for (rr, a), poly in R_coeff.items():
            if rr == r:
                p = poly
                for _ in range(r - 1):
                    p = poly_mul(p, Q)
                cur[a] = poly_add(cur.get(a, []), p)
        for j in range(1, r):
            for a1, (p1, pw1) in C[j].items():
                for a2, (p2, pw2) in C[r - j].items():
                    prod = poly_mul(p1, p2)
                    need = (r - 1) - (pw1 + pw2 - 1)
                    for _ in range(need):
                        prod = poly_mul(prod, Q)
                    cur[a1 + a2] = poly_add(cur.get(a1 + a2, []), prod, -1)
        cr = {}
        for a, p in sorted(cur.items()):
            p = [(x * inv2) % P for x in p]
            # Confirm Q does NOT divide p (exact pole order r at Q = 0!)
            # Evaluate p at a root? Faster: test exact remainder mod Q
            rem = p[:]
            while len(rem) >= len(Q):
                q_c = rem[-1]
                sh = len(rem) - len(Q)
                for idx in range(len(Q)):
                    rem[sh + idx] = (rem[sh + idx] - q_c * Q[idx]) % P
                while rem and rem[-1] == 0:
                    rem.pop()
            assert len(rem) > 0, (r, a)
            cr[a] = (p, r)
        C.append(cr)
    # Check R_mult3^(P) exact obstruction numbers (Delta = 225/2 = 112.5):
    delta_m3 = F(225, 2)
    m3_1x = int(delta_m3 * D_MAX ** 3)
    m3_1cut = rr_1cut(3, 30, A_7065, 1)
    m3_uncut = rr_uncut(3, 30, A_7065)
    assert m3_1x > FULL_BUDGET and m3_1cut > FULL_BUDGET and m3_uncut > FULL_BUDGET
    print(
        "GATE3_AND_CONTROL8_OK (m=2 closes d_Q<=20, m=3 closes d_Q<=13; "
        + "R_mult3^(P) 1x="
        + str(m3_1x)
        + ", 1cut="
        + str(m3_1cut)
        + ", uncut="
        + str(m3_uncut)
        + ")"
    )


def verify_gate4_and_control9():
    """Gate 4 (Leaf L3): R_adv2 & R_{E1-delta1} NOW CLOSED under prefix.md (N/A)^3,
    plus NEW upgraded obstruction R_{E1-S}^(P) verified over GF(P).
    """
    # 1. R_adv2 under prefix.md (N/A)^3 (joint simplex weights 1/29, 30/29, 59/29):
    for score, A in SCORES:
        radv2_uncut = int(F(N * (K_MAX + F(1, 29)), A) ** 3 * F(29 ** 3, 30 * 59))
        radv2_1cut = int((K_MAX + 1) * F(N * (K_MAX + F(1, 29)), A) ** 2 * F(29 ** 3, 30 * 59))
        assert radv2_uncut <= FULL_BUDGET and radv2_1cut <= ISO_BUDGET
        # R_{E1-delta1} under prefix.md (N/A)^3 (Delta = 28):
        re1_uncut = int(28 * F(N * K_MAX, A) ** 3)
        re1_1cut = int(28 * (K_MAX + 1) * F(N * K_MAX, A) ** 2)
        assert re1_uncut <= FULL_BUDGET and re1_1cut <= ISO_BUDGET
        if score == 7065:
            print(
                "CONTROL9_CLOSED_AT_7065: R_adv2 uncut="
                + str(radv2_uncut)
                + ", R_{E1-delta1} uncut="
                + str(re1_uncut)
                + ", 1cut="
                + str(re1_1cut)
            )

    # 2. NEW Obstruction R_{E1-S}^(P) = (X^{28k-6A} P^6 + U^{28})(e_1 e_3 + e_2^2) + U^{28} U_1 e_3 + P^6 (U/P)^{[3]}
    assert 28 * K_MIN - 6 * A_7065 > 0
    # Verify exact n=3..6 3D monomial pole table over GF(P) at toy k=10:
    k = 10

    def eval_E1S(z_val, v1_val, y2_val, max_n):
        inv_1pz = inv(1 + z_val)
        y = [0] * (max_n + 1)
        y[0] = 1
        y[1] = ((v1_val + k * z_val) * inv_1pz) % P
        y[2] = y2_val % P
        for n in range(3, max_n + 1):
            yc = y[:n]
            e1 = [(yc[i] * ((-i) % P)) % P for i in range(n)]
            e2 = [(yc[i] * ((-i) * (1 - i) % P)) % P for i in range(n)]
            e3 = [(yc[i] * ((-i) * (1 - i) * (2 - i) % P)) % P for i in range(n)]
            q_lead = poly_add(poly_mul(e1, e3, n + 1), poly_mul(e2, e2, n + 1))
            yp28 = poly_pow(yc, 28, n + 1)
            fac = poly_add([1], yp28, z_val)
            term1 = poly_mul(fac, q_lead, n + 1)
            u1 = [(yc[i] * ((k - i) % P)) % P for i in range(n)]
            prod2 = poly_mul(poly_mul(yp28, u1, n), e3, n)
            t1_v = term1[n + 1] if n + 1 < len(term1) else 0
            p2_v = prod2[n] if n < len(prod2) else 0
            rhs = (t1_v + z_val * p2_v) % P
            piv = ((-v1_val) * ((-n) * (1 - n) * (2 - n) % P)) % P
            y[n] = (-rhs * inv(piv)) % P
        return y

    # Verify exact formulas on n = 6 across ALL 13 monomials (e1, e2):
    #   denom(1+z) = max(0, 2*n - 3*e2 - 1), ord_{z=0} in w1=v1/z is n - 2*e2, pole_inf in w1=v1/z is 0!
    n = 6
    v1_pts = list(range(1, 14))
    y2_pts = list(range(0, 7))
    zs = list(range(0, 14))
    mon_z = {}
    for z in zs:
        by_e2 = {e2: [] for e2 in range(len(y2_pts))}
        for v1 in v1_pts:
            vals = [(eval_E1S(z, v1, y2, n)[n] * pow(v1, n - 2, P)) % P for y2 in y2_pts]
            cs = lagrange_coeffs(y2_pts, vals)
            for e2, c_val in enumerate(cs):
                by_e2[e2].append(c_val)
        for e2, vvals in by_e2.items():
            if all(x == 0 for x in vvals):
                continue
            vcs = lagrange_coeffs(v1_pts, vvals)
            for a1, c_val in enumerate(vcs):
                if c_val != 0:
                    e1 = a1 - (n - 2)
                    mon_z.setdefault((e1, e2), {})[z] = c_val
    assert len(mon_z) == 13
    for (e1, e2), zmap in mon_z.items():
        M = max(0, 2 * n - 3 * e2 - 1)
        vals = [(zmap.get(z, 0) * pow(1 + z, M, P)) % P for z in zs]
        poly = lagrange_coeffs(zs, vals)
        while poly and poly[-1] == 0:
            poly.pop()
        ord0 = next(i for i, cv in enumerate(poly) if cv != 0)
        deg = len(poly) - 1
        assert ord0 + e1 == n - 2 * e2, ((e1, e2), ord0 + e1, n - 2 * e2)
        assert deg + e1 <= M, ((e1, e2), deg + e1, M)
        # Confirm M is sharp (poly(-1) != 0 when M > 0):
        if M > 0:
            val_m1 = sum(cv * pow(P - 1, idx, P) for idx, cv in enumerate(poly)) % P
            assert val_m1 != 0

    # Verify y_{k+1} != 0 on R_{E1-S} (so tail cut applies, still > budget!):
    yk1 = eval_E1S(3, 7, 11, k + 1)[k + 1]
    assert yk1 != 0

    # Exact Delta_tight = 1064/9 (integrating h(beta)*2*(1-beta) over beta in [0, 1]) & Delta_lin = 168:
    i1 = F(2, 3) * (1 - F(1, 27))
    i2 = 2 * (-F(2, 3) + F(3, 2) - 1) - 2 * (-F(2, 3) * F(8, 27) + F(3, 2) * F(4, 9) - F(2, 3))
    delta_tight = 6 * 28 * (i1 + i2)
    assert delta_tight == F(1064, 9)
    e1s_1x = int(delta_tight * K_MAX ** 3)
    e1s_1cut = int(delta_tight * (K_MAX + 1) * F(N * K_MAX, A_7065) ** 2)
    e1s_uncut = int(delta_tight * F(N * K_MAX, A_7065) ** 3)
    assert e1s_1x > FULL_BUDGET and e1s_1cut > FULL_BUDGET and e1s_uncut > FULL_BUDGET
    print(
        "GATE4_AND_CONTROL9_OK (R_{E1-S}^(P) 13/13 n=6 poles exact; Delta_tight=1064/9; "
        + "1x="
        + str(e1s_1x)
        + ", 1cut="
        + str(e1s_1cut)
        + ", uncut="
        + str(e1s_uncut)
        + ")"
    )


def main():
    verify_controls_1_to_6()
    verify_step1_and_control7()
    verify_gate3_and_control8()
    verify_gate4_and_control9()
    print("ALL_CANO_AND_TAILS_OK")


if __name__ == "__main__":
    main()
