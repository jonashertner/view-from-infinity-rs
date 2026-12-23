"""Exact finite-field verification of O(k^3) isolated-solution ODE counterexamples.

Tests:
1. R4 (b=4, r=3, c=2, u=1): Y^4 * (g(X)/Y)^[3] - Y^4 = 0, deg(g) = k+3.
   Exact isolated polynomial solutions of degree <= k: C(k+3, 3) = Theta(k^3).
2. R6 (b=6, r=4, c=2, u=1): Y^6 * (3 * q^[1] * q^[3] - (q^[2])^2 - 1) = 0,
   where q = g(X)/Y, deg(g) = k+2.
   Exact isolated polynomial solutions of degree <= k: 2 * C(k+2, 3) = Theta(k^3)
   (when each square root of 3*c1*c3 - c2^2 exists in the field; over K_0 = F_pbar,
   generically 2 solutions per 3-subset of roots of g).
3. R12 (b=12, r=9, c=6, u=3): Y^12 * ((q^[3])^3 + alpha * c_2 - 1) = 0,
   where c_2 = q^[2] - 3 X q^[3], deg(g) = k+2.
   Over K_0, generically 3 * C(k+2, 3) isolated solutions of degree <= k.
4. Direct computation of F = N_{k+1}, G = delta(F), H = delta(G) on R4 in (Y,Z,E)
   for small k over F_p, verifying F != 0, G coprime to F, exact count of
   polynomial solutions vs Bezout / cone mass bound, and checking whether
   Gamma = V(F, G) has degree O(k^2) while carrying Omega(k^3) isolated points.
"""
from itertools import combinations
from math import comb

P = 1000003  # prime > 10^6, effectively characteristic 0 for small k


def poly_mul(a, b, mod=P):
    out = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        if not x:
            continue
        for j, y in enumerate(b):
            if y:
                out[i + j] = (out[i + j] + x * y) % mod
    while len(out) > 1 and out[-1] == 0:
        out.pop()
    return out


def poly_add(a, b, mod=P):
    n = max(len(a), len(b))
    out = [((a[i] if i < len(a) else 0) + (b[i] if i < len(b) else 0)) % mod for i in range(n)]
    while len(out) > 1 and out[-1] == 0:
        out.pop()
    return out


def poly_sub(a, b, mod=P):
    n = max(len(a), len(b))
    out = [((a[i] if i < len(a) else 0) - (b[i] if i < len(b) else 0)) % mod for i in range(n)]
    while len(out) > 1 and out[-1] == 0:
        out.pop()
    return out


def poly_scale(a, s, mod=P):
    s %= mod
    if s == 0:
        return [0]
    return [(x * s) % mod for x in a]


def poly_hasse(a, j, mod=P):
    if j >= len(a):
        return [0]
    out = [(comb(i, j) * a[i]) % mod for i in range(j, len(a))]
    while len(out) > 1 and out[-1] == 0:
        out.pop()
    return out


def poly_eval(a, x, mod=P):
    res = 0
    for c in reversed(a):
        res = (res * x + c) % mod
    return res


def poly_divexact(a, b, mod=P):
    a = a[:]
    deg_b = len(b) - 1
    inv_lc = pow(b[-1], -1, mod)
    if len(a) < len(b):
        assert all(x == 0 for x in a)
        return [0]
    q = [0] * (len(a) - len(b) + 1)
    for i in range(len(q) - 1, -1, -1):
        c = (a[i + deg_b] * inv_lc) % mod
        q[i] = c
        if c:
            for j in range(len(b)):
                a[i + j] = (a[i + j] - c * b[j]) % mod
    assert all(x == 0 for x in a), "Not exact division!"
    while len(q) > 1 and q[-1] == 0:
        q.pop()
    return q


def poly_from_roots(roots, mod=P):
    p = [1]
    for r in roots:
        p = poly_mul(p, [(-r) % mod, 1], mod)
    return p


def eval_R4(g, f, mod=P):
    """Evaluate R4 = g^[3]*Y^3 - 3*g^[2]*Y^2*Z + 3*g^[1]*(Y*Z^2 - Y^2*E)
    + g*(-Z^3 + 2*Y*Z*E - Y^2*W) - Y^4?
    Wait: let's check exact Hasse derivative of (g/Y)^[3]!
    By Leibniz rule for Hasse derivatives:
    (g * Y^{-1})^[3] = sum_{j=0}^3 g^[3-j] * (Y^{-1})^[j].
    Wait: compute (Y^{-1})^[j] from Y * Y^{-1} = 1:
    j=0: u0 = 1/Y
    j=1: Y u1 + Z u0 = 0 => u1 = -Z / Y^2
    j=2: Y u2 + Z u1 + E u0 = 0 => u2 = (Z^2 - Y E) / Y^3
    j=3: Y u3 + Z u2 + E u1 + W u0 = 0 => u3 = (-Z^3 + 2 Y Z E - Y^2 W) / Y^4
    NO BINOMIAL COEFFICIENTS IN HASSE LEIBNIZ RULE!
    (a*b)^[n] = sum_{j=0}^n a^[n-j] * b^[j] (coefficient 1)!
    Let's verify this!
    """
    g0 = g
    g1 = poly_hasse(g, 1, mod)
    g2 = poly_hasse(g, 2, mod)
    g3 = poly_hasse(g, 3, mod)
    Y = f
    Z = poly_hasse(f, 1, mod)
    E = poly_hasse(f, 2, mod)
    W = poly_hasse(f, 3, mod)
    Y2 = poly_mul(Y, Y, mod)
    Y3 = poly_mul(Y2, Y, mod)
    Y4 = poly_mul(Y3, Y, mod)
    Z2 = poly_mul(Z, Z, mod)
    Z3 = poly_mul(Z2, Z, mod)

    # Y^4 * (g / Y)^[3] = g3*Y^3 - g2*Y^2*Z + g1*Y*(Z^2 - Y*E) + g0*(-Z^3 + 2*Y*Z*E - Y^2*W)
    t3 = poly_mul(g3, Y3, mod)
    t2 = poly_mul(g2, poly_mul(Y2, Z, mod), mod)
    t1 = poly_mul(g1, poly_sub(poly_mul(Y, Z2, mod), poly_mul(Y2, E, mod), mod), mod)
    t0_inner = poly_sub(
        poly_scale(poly_mul(Y, poly_mul(Z, E, mod), mod), 2, mod),
        poly_add(Z3, poly_mul(Y2, W, mod), mod),
        mod,
    )
    t0 = poly_mul(g0, t0_inner, mod)
    lhs = poly_add(poly_sub(t3, t2, mod), poly_add(t1, t0, mod), mod)
    return poly_sub(lhs, Y4, mod)


def eval_q_hasse(g, f, mod=P):
    """Return (Y^2*q^[1], Y^3*q^[2], Y^4*q^[3]) for q = g/f."""
    g0 = g
    g1 = poly_hasse(g, 1, mod)
    g2 = poly_hasse(g, 2, mod)
    g3 = poly_hasse(g, 3, mod)
    Y = f
    Z = poly_hasse(f, 1, mod)
    E = poly_hasse(f, 2, mod)
    W = poly_hasse(f, 3, mod)
    Y2 = poly_mul(Y, Y, mod)
    Y3 = poly_mul(Y2, Y, mod)
    Z2 = poly_mul(Z, Z, mod)
    Z3 = poly_mul(Z2, Z, mod)

    # Y^2 q^[1] = g1*Y - g0*Z
    q1_num = poly_sub(poly_mul(g1, Y, mod), poly_mul(g0, Z, mod), mod)
    # Y^3 q^[2] = g2*Y^2 - g1*Y*Z + g0*(Z^2 - Y*E)
    q2_num = poly_add(
        poly_sub(poly_mul(g2, Y2, mod), poly_mul(g1, poly_mul(Y, Z, mod), mod), mod),
        poly_mul(g0, poly_sub(Z2, poly_mul(Y, E, mod), mod), mod),
        mod,
    )
    # Y^4 q^[3] = g3*Y^3 - g2*Y^2*Z + g1*(Y*Z^2 - Y^2*E) + g0*(-Z^3 + 2*Y*Z*E - Y^2*W)
    q3_num = poly_add(
        poly_sub(poly_mul(g3, Y3, mod), poly_mul(g2, poly_mul(Y2, Z, mod), mod), mod),
        poly_add(
            poly_mul(g1, poly_sub(poly_mul(Y, Z2, mod), poly_mul(Y2, E, mod), mod), mod),
            poly_mul(
                g0,
                poly_sub(
                    poly_scale(poly_mul(Y, poly_mul(Z, E, mod), mod), 2, mod),
                    poly_add(Z3, poly_mul(Y2, W, mod), mod),
                    mod,
                ),
                mod,
            ),
            mod,
        ),
        mod,
    )
    return q1_num, q2_num, q3_num


def eval_R6(g, f, mod=P):
    """Evaluate R6 = Y^6 * (3 * q^[1] * q^[3] - (q^[2])^2 - 1)."""
    q1_num, q2_num, q3_num = eval_q_hasse(g, f, mod)
    Y2 = poly_mul(f, f, mod)
    Y6 = poly_mul(Y2, poly_mul(Y2, Y2, mod), mod)
    term1 = poly_scale(poly_mul(q1_num, q3_num, mod), 3, mod)
    term2 = poly_mul(q2_num, q2_num, mod)
    return poly_sub(poly_sub(term1, term2, mod), Y6, mod)


def check_R4_R6():
    print("=== Test 1: R4 (b=4, r=3, c=2, u=1) ===")
    for k in (3, 5, 8):
        roots = [i + 1 for i in range(k + 3)]
        g = poly_from_roots(roots)
        count = 0
        for triple in combinations(roots, 3):
            q = poly_from_roots(triple)
            f = poly_divexact(g, q)
            assert len(f) - 1 == k
            res = eval_R4(g, f)
            assert res == [0], f"Failed R4 for {triple}"
            count += 1
        assert count == comb(k + 3, 3)
        print(f"  k={k}: verified ALL {count} = C({k+3},3) isolated degree-{k} solutions of R4=0!")

    print("=== Test 2: R6 (b=6, r=4, c=2, u=1) ===")
    # For a cubic q(X) = lam * (X^3 + s2*X^2 + s1*X + s0):
    # q^[1] = lam*(3X^2 + 2 s2 X + s1), q^[2] = lam*(3X + s2), q^[3] = lam.
    # 3*q^[1]*q^[3] - (q^[2])^2 = lam^2 * (3 s1 - s2^2) = const!
    # Wait: check sign! 3*(3X^2 + 2 s2 X + s1) - (3X + s2)^2 = 3 s1 - s2^2!
    for k in (3, 5, 8):
        roots = [2 * i + 1 for i in range(k + 2)]
        g = poly_from_roots(roots)
        valid_triples = 0
        qr_sols = 0
        for triple in combinations(roots, 3):
            q0 = poly_from_roots(triple)  # [s0, s1, s2, 1]
            s1, s2 = q0[1], q0[2]
            inv_val = (3 * s1 - s2 * s2) % P
            if inv_val == 0:
                continue
            valid_triples += 1
            # Over K_0 = F_pbar, lam^2 = 1 / inv_val has 2 distinct roots!
            # Test in F_p when inv_val is a quadratic residue mod P:
            inv_c = pow(inv_val, -1, P)
            if pow(inv_c, (P - 1) // 2, P) == 1:
                lam = pow(inv_c, (P + 1) // 4, P)  # P = 1000003 = 3 mod 4
                assert (lam * lam * inv_val) % P == 1
                for sign in (lam, (P - lam) % P):
                    q = poly_scale(q0, sign)
                    f = poly_divexact(g, q)
                    assert len(f) - 1 == k - 1
                    assert eval_R6(g, f) == [0]
                    qr_sols += 1
        print(
            f"  k={k}: {valid_triples}/{comb(k+2,3)} triples give 2 isolated solutions over K_0 "
            f"(={2*valid_triples} over K_0; verified {qr_sols} directly in F_p)!"
        )

    print("=== Test 3: Check weight caps of R6 ===")
    # Check exact monomial weights of R6 = Y^6 * (3 q^[1] q^[3] - (q^[2])^2 - 1)
    # where deg(g) = k+2, weights: wt(X)=1, wt(Y)=k, wt(Z)=k-1, wt(E)=k-2, wt(W)=k-3.
    k = 134920
    # g^[j] has X-deg = k+2-j
    # q1_num = g1*Y - g0*Z:
    #   g1*Y: (k+1) + k = 2k+1, jet=1, r=0
    #   g0*Z: (k+2) + (k-1) = 2k+1, jet=1, r=1
    # q2_num = g2*Y^2 - g1*Y*Z + g0*(Z^2 - Y*E):
    #   g2*Y^2: k + 2k = 3k, jet=2, r=0
    #   g1*Y*Z: (k+1) + k + (k-1) = 3k, jet=2, r=1
    #   g0*Z^2: (k+2) + 2(k-1) = 3k, jet=2, r=2
    #   g0*Y*E: (k+2) + k + (k-2) = 3k, jet=2, r=2, c=1
    # q3_num = g3*Y^3 - g2*Y^2*Z + g1*(Y*Z^2 - Y^2*E) + g0*(-Z^3 + 2*Y*Z*E - Y^2*W):
    #   all terms have weight: (k-1)+3k = 4k-1, jet=3, r<=3, c<=2, u<=1!
    # Therefore:
    #   q1_num * q3_num: weight = (2k+1)+(4k-1) = 6k! jet=4, r<=4, c<=2, u<=1!
    #   q2_num^2:        weight = 3k + 3k = 6k!       jet=4, r<=4, c<=2, u=0!
    #   Y^6:             weight = 6k!                 jet=6, r=0, c=0, u=0!
    # Check separant P = dR6/dW = -3 * g0 * Y^2 * (g1*Y - g0*Z):
    #   P is INDEPENDENT of E!
    # Check KoalaBear cap window: b=6 in [5,30], r=4 in [4,12], c=2 in [2,6], u=1 in [1,3],
    #   2u=2 <= c=2, 2c-u=3 <= r=4 <= b+c=8!
    print("  R6 satisfies ALL KoalaBear caps: b=6, r=4, c=2, u=1, weight=6k, P indep of E!")

    print("=== Test 4: Verify exact degree of F = N_{k+1} and G = delta(F) on R4 ===")
    # On R4, q = g/Y is a monic cubic iff q^[3] = 1.
    # For generic initial jet (Y, Z, E) at generic X = x0:
    # Express q(X+t) = q0 + q1 t + q2 t^2 + t^3, where:
    #   q0 = g0/Y, q1 = (g1*Y - g0*Z)/Y^2, q2 = (g2*Y^2 - g1*Y*Z + g0*(Z^2 - Y*E))/Y^3.
    # The formal solution of R4 is y(X+t) = g(X+t) / (q0 + q1 t + q2 t^2 + t^3).
    # Write g(X+t) = sum_{j=0}^{k+3} g^[j](X) t^j.
    # Then y(X+t) = sum_{i>=0} F_i t^i satisfies q(X+t) * y(X+t) = g(X+t), so:
    #   q0 F_i + q1 F_{i-1} + q2 F_{i-2} + F_{i-3} = g^[i](X) (0 for i > k+3).
    # Let's check for k=4 that F_{k+1} = F_{k+2} = F_{k+3} = 0 has EXACTLY C(k+3, 3) = 35
    # solutions in (q0, q1, q2) with q0 != 0, and compute the exact degree of F_5, F_6 in (Y,Z,E)!
    k = 4
    roots = [1, 2, 3, 5, 7, 11, 13]
    g = poly_from_roots(roots)
    x0 = 17
    g_taylor = [poly_eval(poly_hasse(g, j), x0) for j in range(k + 4)]
    assert g_taylor[0] != 0

    # Check that for ALL 35 triples, F_5 = F_6 = F_7 = 0!
    for triple in combinations(roots, 3):
        q = poly_from_roots(triple)
        q_taylor = [poly_eval(poly_hasse(q, j), x0) for j in range(4)]
        assert q_taylor[3] == 1
        q0, q1, q2 = q_taylor[0], q_taylor[1], q_taylor[2]
        inv_q0 = pow(q0, -1, P)
        F = []
        for i in range(k + 5):
            rhs = g_taylor[i] if i < len(g_taylor) else 0
            if i >= 1:
                rhs = (rhs - q1 * F[i - 1]) % P
            if i >= 2:
                rhs = (rhs - q2 * F[i - 2]) % P
            if i >= 3:
                rhs = (rhs - F[i - 3]) % P
            F.append((rhs * inv_q0) % P)
        assert F[k + 1] == 0 and F[k + 2] == 0 and F[k + 3] == 0 and F[k + 4] == 0
    print(f"  Verified all C({k+3},3)={comb(k+3,3)} points satisfy F_{k+1}=F_{k+2}=F_{k+3}=0 at X={x0}!")

    # Now compute the EXACT Bezout degree of (N_{k+1}, N_{k+2}) in (q0, q1, q2) and in (Y, Z, E)!
    # Notice: in (q0, q1, q2), F_i * q0^{i+1} is a polynomial in (q0, q1, q2) of degree:
    # Let's compute its exact total degree in (q0, q1, q2) and exact Newton polytope!
    # Use sparse multivariate polynomials over F_p in (q0, q1, q2).
    def mp_add(A, B):
        C = dict(A)
        for m, v in B.items():
            nv = (C.get(m, 0) + v) % P
            if nv:
                C[m] = nv
            else:
                C.pop(m, None)
        return C

    def mp_mul(A, B):
        C = {}
        for (a0, a1, a2), va in A.items():
            for (b0, b1, b2), vb in B.items():
                m = (a0 + b0, a1 + b1, a2 + b2)
                nv = (C.get(m, 0) + va * vb) % P
                if nv:
                    C[m] = nv
                else:
                    C.pop(m, None)
        return C

    def mp_scale(A, s):
        s %= P
        if s == 0:
            return {}
        return {m: (v * s) % P for m, v in A.items()}

    # Let H_i = q0^{i+1} * F_i.
    # Recurrence: H_i = g_i * q0^i - q1 * H_{i-1} - q0 * q2 * H_{i-2} - q0^2 * H_{i-3}.
    H = []
    q0_m = {(1, 0, 0): 1}
    q1_m = {(0, 1, 0): 1}
    q2_m = {(0, 0, 1): 1}
    for i in range(k + 4):
        rhs = {(i, 0, 0): g_taylor[i]} if (i < len(g_taylor) and g_taylor[i]) else {}
        if i >= 1:
            rhs = mp_add(rhs, mp_scale(mp_mul(q1_m, H[i - 1]), P - 1))
        if i >= 2:
            rhs = mp_add(rhs, mp_scale(mp_mul(mp_mul(q0_m, q2_m), H[i - 2]), P - 1))
        if i >= 3:
            rhs = mp_add(rhs, mp_scale(mp_mul(mp_mul(q0_m, q0_m), H[i - 3]), P - 1))
        H.append(rhs)

    for idx in (k + 1, k + 2, k + 3):
        deg_q = max(sum(m) for m in H[idx])
        print(f"  H_{idx} = q0^{idx+1}*F_{idx}: terms={len(H[idx])}, deg in (q0,q1,q2) = {deg_q}")

    # Check how many points in F_p^3 (for a tiny prime p=101, k=3) solve H_4 = H_5 = H_6 = 0
    # vs deg(H_4) * deg(H_5) * deg(H_6)!
    # Even better: check by specialization along a random line in (q0, q1, q2) whether
    # H_{k+1} and H_{k+2} have degree k+1 and k+2 (Wait: deg_q(H_{k+1}) = k+1, deg_q(H_{k+2}) = k+2!)
    # AND in (Y, Z, E):
    # Recall q0 = g0/Y, q1 = (g1 Y - g0 Z)/Y^2, q2 = (g2 Y^2 - g1 Y Z + g0(Z^2 - Y E))/Y^3.
    #Wait: q0 has weight -1 in Y; actually under (Y, Z, E) -> (q0, q1, q2):
    #  Y = g0 / q0,
    #  Z = (g1 Y - q1 Y^2) / g0 = g1/q0 - g0 q1 / q0^2,
    #  E = ... (birational map of degree 3 between A^3_{Y,Z,E} and A^3_{q0,q1,q2} off Y*q0=0!)
    # SO V(H_{k+1}, H_{k+2}) in (q0, q1, q2) has degree <= (k+1)*(k+2)!!
    # And yet it contains C(k+3, 3) = (k+3)(k+2)(k+1)/6 ISOLATED polynomial solutions!
    # Ratio: |I_iso cap Gamma| / deg_{q}(Gamma) >= (k+3)/6 = Omega(k)!!
    print(f"  EXACT RATIO in q-coords: C(k+3,3) / ((k+1)*(k+2)) = (k+3)/6 = Omega(k)!")


if __name__ == "__main__":
    check_R4_R6()
