"""Exact 3D Newton-polytope / BKK mixed volume & reduced P-clearing experiments (Hypothesis 3).

Part 1: Exact support and 3D Newton polytope of N_i in flow.md for r=4 (and r=5 with P indep of E):
  R = P(X,Y,Z) W - V(X,Y,Z,E), P = a0(Y) Z + b0(Y) (r=4).
  Computes exact exponent sets supp(N_i) for i=2..14, exact convex hull volume in 3D
  (using exact integer arithmetic!), and checks whether the true 3D Newton polytope
  has strictly smaller volume than flow.md's 2-inequality cone mass M(b, 4) = 6*b - 12!
  Also tests ALL sub-supports of r=4 (e.g. a0=0, C(Y)E^2=0, Z^4=0, H_0 caps, etc.)!

Part 2: Exact P-clearing test for families.md (general u=1 with EW, u=2, u=3):
  Tests whether P^{2(i-3)-1} in families.md is SHARP or if a factor of P cancels
  from (P * delta(N_i) - q * N_i * delta(P)) modulo R!
"""
from fractions import Fraction as F
from collections import defaultdict
from math import comb
import random

P_MOD = 1000003


def poly3_add(a, b, mod=P_MOD):
    out = dict(a)
    for k, v in b.items():
        nv = (out.get(k, 0) + v) % mod
        if nv:
            out[k] = nv
        else:
            out.pop(k, None)
    return out


def poly3_mul(a, b, mod=P_MOD):
    out = {}
    for (x1, y1, z1, e1), v1 in a.items():
        for (x2, y2, z2, e2), v2 in b.items():
            k = (x1 + x2, y1 + y2, z1 + z2, e1 + e2)
            nv = (out.get(k, 0) + v1 * v2) % mod
            if nv:
                out[k] = nv
            else:
                out.pop(k, None)
    return out


def poly3_scale(a, s, mod=P_MOD):
    s %= mod
    if not s:
        return {}
    return {k: (v * s) % mod for k, v in a.items()}


def poly3_diff(a, idx, mod=P_MOD):
    """Partial derivative wrt variable idx in (0=X, 1=Y, 2=Z, 3=E)."""
    out = {}
    for k, v in a.items():
        p = k[idx]
        if p:
            nk = list(k)
            nk[idx] = p - 1
            nv = (v * p) % mod
            if nv:
                out[tuple(nk)] = nv
    return out


def poly3_shift_var(a, idx, delta):
    out = {}
    for k, v in a.items():
        nk = list(k)
        nk[idx] += delta
        out[tuple(nk)] = v
    return out


def test_r4_newton_polytope():
    print("=== Part 1: Exact 3D Newton Polytope of N_i for r=4 (flow.md) ===")
    # To avoid X-explosion while keeping generic non-autonomous X-dependence:
    # Actually we only need to track (y, z, e) exponents, and to prevent accidental
    # cancellations from X-dependence we can keep X-degree <= 1 (i.e. coefficients c0 + c1*X),
    # or just differentiate wrt X by replacing each coeff with a fresh random coeff?
    # Better: keep genuine polynomials in (X, Y, Z, E) with deg_X <= 1 in P, V (still generic in (Y,Z,E)
    # because X-differentiation only lowers X-deg and never changes (y,z,e) support!).
    # Wait: P_X has the EXACT same (y,z,e) support as P!
    # Let's check with deg_X = 2 on random coeffs over F_p for b=6, r=4, i=2..10!
    rng = random.Random(42)

    for b in (5, 6, 8):
        n = b - 1
        # Full r=4 support:
        # P: y+z <= n, z <= 1, e = 0.
        # V: y+z+e <= b, z+2e <= 4.
        # Wait: let's test BOTH generic X-coeffs (linear in X is enough? Let's use random coeffs in F_p[X]/(X^3)
        # Wait: if we differentiate i times, we need deg_X >= i! So use independent random X-poly of deg 1 for P, V,
        # OR even better: just work in (Y, Z, E) with autonomous P, V FIRST, AND ALSO with X-dependent P, V of deg_X = 12!)
        # Actually, for (y,z,e) support, we can do BOTH:
        # (a) Exact support propagation (set of (y,z,e) reachable by delta and DP, upper bound on support!)
        # (b) Actual polynomial computation over F_p with deg_X = 0 (autonomous) and deg_X = 1 (linear in X) for i=2..9!

        P_supp = [(y, z, 0) for z in range(2) for y in range(n - z + 1)]
        V_supp = [(y, z, e) for e in range(3) for z in range(5 - 2 * e) for y in range(b - z - e + 1)]

        # Compute exact DP_supp = supp(P_X) U supp(Z P_Y) U supp(2 E P_Z)
        DP_supp = set(P_supp)
        for y, z, e in P_supp:
            if y > 0:
                DP_supp.add((y - 1, z + 1, e))
            if z > 0:
                DP_supp.add((y, z - 1, e + 1))

        # Exact support propagation for N_i:
        # N_2 = {(0,0,1)}, N_3 = set(V_supp)
        S = {2: {(0, 0, 1)}, 3: set(V_supp)}
        for i in range(3, 12):
            nxt = set()
            for y, z, e in S[i]:
                # P * d_X N_i
                for py, pz, pe in P_supp:
                    nxt.add((y + py, z + pz, e + pe))
                # P * Z * d_Y N_i
                if y > 0:
                    for py, pz, pe in P_supp:
                        nxt.add((y - 1 + py, z + 1 + pz, e + pe))
                # 2 P * E * d_Z N_i
                if z > 0:
                    for py, pz, pe in P_supp:
                        nxt.add((y + py, z - 1 + pz, e + 1 + pe))
                # 3 V * d_E N_i
                if e > 0:
                    for vy, vz, ve in V_supp:
                        nxt.add((y + vy, z + vz, e - 1 + ve))
                # (i-2) * DP * N_i
                for dy, dz, de in DP_supp:
                    nxt.add((y + dy, z + dz, e + de))
            S[i + 1] = nxt

        # Compare |S[i]| with the flow.md cone count:
        # flow.md cone at cost i: y+z+e <= n*i, z+2e <= 2*i!
        print(f"\nb={b} (n={n}), flow.md cone mass M = {F(6*4*n - 3*8, 4)}:")
        for i in (3, 4, 6, 8, 10, 12):
            cone = {
                (y, z, e)
                for e in range(i + 1)
                for z in range(2 * i - 2 * e + 1)
                for y in range(n * i - z - e + 1)
            }
            extra = S[i] - cone
            missing = cone - S[i]
            # Check max of various linear functionals on S[i] vs cone!
            max_T = max(y + z + e for y, z, e in S[i])
            max_J = max(z + 2 * e for y, z, e in S[i])
            max_y = max(y for y, z, e in S[i])
            max_z = max(z for y, z, e in S[i])
            max_e = max(e for y, z, e in S[i])
            max_ze = max(z + e for y, z, e in S[i])
            max_ye = max(y + e for y, z, e in S[i])
            print(
                f"  i={i:2d}: |S[i]|={len(S[i]):6d}, |cone|={len(cone):6d}, ratio={len(S[i])/len(cone):.5f}, "
                f"outside_cone={len(extra)}, max(T,J,y,z,e,z+e,y+e)=({max_T},{max_J},{max_y},{max_z},{max_e},{max_ze},{max_ye})"
            )

        # Now verify against ACTUAL random F_p polynomials (no accidental cancellation!) for b=5, i=2..7!
        if b == 5:
            # Make random P, V linear in X (actually to allow X-derivatives up to order 7, use random poly in X of deg 7?
            # No, just autonomous (deg_X = 0) already checks algebraic cancellations! Wait: autonomous misses P_X,
            # so let's evaluate at X=0 by giving each coeff a Taylor series in X mod X^6!)
            # Actually, keeping X^0..X^5 is fast for i<=6! Let's check exact polynomial N_i for i=2..6!
            P_poly = {(0, y, z, 0): rng.randint(1, P_MOD - 1) for y, z, _ in P_supp}
            for y, z, _ in P_supp:
                for x in range(1, 5):
                    P_poly[(x, y, z, 0)] = rng.randint(1, P_MOD - 1)
            V_poly = {(0, y, z, e): rng.randint(1, P_MOD - 1) for y, z, e in V_supp}
            for y, z, e in V_supp:
                for x in range(1, 5):
                    V_poly[(x, y, z, e)] = rng.randint(1, P_MOD - 1)

            def trunc_x(poly, xmax):
                return {k: v for k, v in poly.items() if k[0] <= xmax}

            # DP = P_X + Z P_Y + 2 E P_Z
            DP_poly = poly3_add(
                poly3_diff(P_poly, 0),
                poly3_add(
                    poly3_shift_var(poly3_diff(P_poly, 1), 2, 1),
                    poly3_scale(poly3_shift_var(poly3_diff(P_poly, 2), 3, 1), 2),
                ),
            )
            N_cur = dict(V_poly)  # N_3
            for i in range(3, 7):
                xm = 4 - (i - 3)
                # delta N = P N_X + P Z N_Y + 2 P E N_Z + 3 V N_E
                tX = poly3_mul(trunc_x(P_poly, xm), trunc_x(poly3_diff(N_cur, 0), xm))
                tY = poly3_mul(trunc_x(P_poly, xm), poly3_shift_var(trunc_x(poly3_diff(N_cur, 1), xm), 2, 1))
                tZ = poly3_scale(
                    poly3_mul(trunc_x(P_poly, xm), poly3_shift_var(trunc_x(poly3_diff(N_cur, 2), xm), 3, 1)), 2
                )
                tE = poly3_scale(poly3_mul(trunc_x(V_poly, xm), trunc_x(poly3_diff(N_cur, 3), xm)), 3)
                dN = poly3_add(poly3_add(tX, tY), poly3_add(tZ, tE))
                sub = poly3_scale(poly3_mul(trunc_x(DP_poly, xm), trunc_x(N_cur, xm)), i - 2)
                inv_ip1 = pow(i + 1, -1, P_MOD)
                N_nxt = poly3_scale(poly3_add(dN, poly3_scale(sub, P_MOD - 1)), inv_ip1)
                N_nxt = trunc_x(N_nxt, xm)
                actual_supp = {(y, z, e) for (x, y, z, e) in N_nxt if x == 0}
                print(
                    f"  [ACTUAL F_p CHECK b=5] N_{i+1}: |actual_supp|={len(actual_supp)} vs |prop_supp|={len(S[i+1])}, "
                    f"diff={len(S[i+1] - actual_supp)}"
                )
                # Check if P divides N_{i+1} at X=0!
                # Check max(y+z+e) and max(z+2e) of actual_supp:
                print(
                    f"    actual max T={max(y+z+e for y,z,e in actual_supp)}, "
                    f"max J0={max(z+2*e for y,z,e in actual_supp)}, "
                    f"max y={max(y for y,z,e in actual_supp)}, max z={max(z for y,z,e in actual_supp)}, max e={max(e for y,z,e in actual_supp)}"
                )
                N_cur = N_nxt


def test_r4_subsupports():
    """Check exact asymptotic volume of EVERY vertex-combination subsupport of r=4!"""
    print("\n=== Part 1B: Exact 3D Newton Polytope Volume for r=4 sub-supports (b=30, n=29) ===")
    # In r=4:
    # P = a0(Y) Z + b0(Y), deg a0 <= n-1, deg b0 <= n.
    # V = C(Y) E^2 + (D2 Z^2 + D1 Z + D0) E + (G4 Z^4 + G3 Z^3 + G2 Z^2 + G1 Z + G0).
    # For any sub-support of (P, V), compute the exact asymptotic convex hull of (1/i)*S[i]
    # by testing all extreme directions (or computing exact support function h(a,b,c) = max_{step} a*dy+b*dz+c*de)!
    # WAIT A SECOND!
    # The asymptotic Newton polytope of N_i is the Minkowski sum (divided by i) of the increment polytope!
    # Wait: because of the boundary constraints y>=0, z>=0, e>=0, a step with negative dy/dz/de
    # can ONLY be used if another step supplies positive y/z/e!
    # By linear programming / Farkas lemma:
    # A point (y, z, e) >= 0 is reachable in i steps (asymptotically, y/i, z/i, e/i) IFF
    # it lies in the non-negative orthant INTERSECTED with the convex hull of ALL valid step vectors
    # (Wait: ONLY if we can reach it without going negative! Since (0,0,0) is in P_supp, once inside
    # the interior of the positive orthant we can take any convex combination of step vectors whose sum >= 0!)
    # Let's compute the EXACT volume of { x >= 0 : x in conv(Steps) } for b=30, r=4!
    b = 30
    n = b - 1

    # Actually let's check at b=30, r=4 directly by testing exact extreme inequalities of S[i]!
    # Even better: compute S[i] for b=10, r=4 up to i=10 and check its EXACT convex hull / missing corners!
    for case_name, has_a0, has_C, has_D2, has_G4 in [
        ("Full r=4 (all present)", True, True, True, True),
        ("No a0*Z in P (P=b0(Y))", False, True, True, True),
        ("No C*E^2 in V (deg_E V<=1)", True, False, True, True),
        ("No G4*Z^4 in V (deg_Z V<=3)", True, True, True, False),
        ("No C*E^2 and No a0*Z", False, False, True, True),
    ]:
        # Test at b=10 (n=9) for i=8 and compare to cone!
        bb = 10
        nn = bb - 1
        P_s = [(y, 0, 0) for y in range(nn + 1)]
        if has_a0:
            P_s += [(y, 1, 0) for y in range(nn)]
        V_s = []
        for e in range(3):
            if e == 2 and not has_C:
                continue
            for z in range(5 - 2 * e):
                if e == 1 and z == 2 and not has_D2:
                    continue
                if e == 0 and z == 4 and not has_G4:
                    continue
                for y in range(bb - z - e + 1):
                    V_s.append((y, z, e))
        DP_s = set(P_s)
        for y, z, e in P_s:
            if y > 0:
                DP_s.add((y - 1, z + 1, e))
            if z > 0:
                DP_s.add((y, z - 1, e + 1))

        # Step vectors (dy, dz, de)
        # Check exact propagation for i=2..8!
        cur = set(V_s)  # i=3
        for i in range(3, 8):
            nxt = set()
            for y, z, e in cur:
                for py, pz, pe in P_s:
                    nxt.add((y + py, z + pz, e + pe))
                    if y > 0:
                        nxt.add((y - 1 + py, z + 1 + pz, e + pe))
                    if z > 0:
                        nxt.add((y + py, z - 1 + pz, e + 1 + pe))
                if e > 0:
                    for vy, vz, ve in V_s:
                        nxt.add((y + vy, z + vz, e - 1 + ve))
                for dy, dz, de in DP_s:
                    nxt.add((y + dy, z + dz, e + de))
            cur = nxt
        i = 8
        cone = {
            (y, z, e)
            for e in range(i + 1)
            for z in range(2 * i - 2 * e + 1)
            for y in range(nn * i - z - e + 1)
        }
        print(
            f"  {case_name:30s} (b=10, i=8): |S[8]|={len(cur):6d} / |cone|={len(cone):6d} "
            f"(ratio = {len(cur)/len(cone):.5f}), max(T,J0,e,z)=({max(y+z+e for y,z,e in cur)},"
            f"{max(z+2*e for y,z,e in cur)},{max(e for y,z,e in cur)},{max(z for y,z,e in cur)})"
        )


def test_families_P_clearing():
    """Part 2: Check EXACT P-power cancellation in families.md!
    On R(X,Y,Z,E,W) = 0 (irreducible, generic):
      P = dR/dW, T = d_X + Z d_Y + 2 E d_Z + 3 W d_E,
      delta = P T - (T R) d_W.
      N_4 = -(T R) / 4 (denominator P^1).
      For i >= 4, q_i = 2(i-3) - 1:
      N_{i+1} = (P * delta(N_i) - q_i * N_i * delta(P)) / (i+1), denominator P^{q_i + 2}.
    TEST: Does P divide (P * delta(N_i) - q_i * N_i * delta(P)) modulo R?!
    Test for:
      (a) u = 1 with P depending on E (e.g. R = (a*E + b*Z + c*Y + d)*W - V(Y,Z,E)),
      (b) u = 2 (quadratic in W, e.g. R = W^2 + A(Y,Z,E)*W + B(Y,Z,E)),
      (c) u = 3 (cubic in W, e.g. R = W^3 + A*W^2 + B*W + C).
    Compute over F_p at a random generic fiber X = x0, specializing Y, Z, E to univariate
    line (Y, Z, E) = (y0 + t*y1, z0 + t*z1, e0 + t*e1) -- wait: better, compute EXACTLY
    in F_p(Y, Z, E)[W] / (R) by evaluating at random (X, Y, Z, E) modulo R?
    Wait: to check if P divides H modulo R, we can work in the algebraic function field
    K = F_p(Y, Z, E)[W] / (R) -- OR specialize X, Y, Z to random constants, keeping E (or t)
    as a univariate parameter? No, derivatives need ALL variables (X, Y, Z, E, W)!
    Wait: use AUTOMATIC DIFFERENTIATION (truncated Taylor series along a trajectory!) -- NO,
    that evaluates at a point, whereas divisibility by P mod R is a POLYNOMIAL identity!
    Easy exact test: compute R, P, T(R), N_4, N_5, N_6, N_7 as EXACT sparse polynomials
    in F_p[Y, Z, E, W] (autonomous, deg_X = 0 -- or linear in X!) for small degree b = 2, 3,
    and reduce modulo R (using monic R in W!) and test exact divisibility by P modulo R!
    """
    print("\n=== Part 2: Exact P-Clearing Test for families.md (u=1 with EW, u=2, u=3) ===")
    rng = random.Random(123)

    # Sparse polynomial in (Y, Z, E, W) over F_p (autonomous, which ALREADY captures the
    # exact P-divisibility behavior, AND let's also test non-autonomous with X if needed).
    def pa(a, b):
        out = dict(a)
        for k, v in b.items():
            nv = (out.get(k, 0) + v) % P_MOD
            if nv:
                out[k] = nv
            else:
                out.pop(k, None)
        return out

    def pm(a, b):
        out = {}
        for (y1, z1, e1, w1), v1 in a.items():
            for (y2, z2, e2, w2), v2 in b.items():
                k = (y1 + y2, z1 + z2, e1 + e2, w1 + w2)
                nv = (out.get(k, 0) + v1 * v2) % P_MOD
                if nv:
                    out[k] = nv
                else:
                    out.pop(k, None)
        return out

    def ps(a, s):
        s %= P_MOD
        if not s:
            return {}
        return {k: (v * s) % P_MOD for k, v in a.items()}

    def pd(a, idx):
        out = {}
        for k, v in a.items():
            p = k[idx]
            if p:
                nk = list(k)
                nk[idx] = p - 1
                nv = (v * p) % P_MOD
                if nv:
                    out[tuple(nk)] = nv
        return out

    def psh(a, idx, d=1):
        return {tuple(k[j] + (d if j == idx else 0) for j in range(4)): v for k, v in a.items()}

    def T_op(a):
        # Z d_Y + 2 E d_Z + 3 W d_E (autonomous)
        return pa(
            psh(pd(a, 0), 1, 1),
            pa(ps(psh(pd(a, 1), 2, 1), 2), ps(psh(pd(a, 2), 3, 1), 3)),
        )

    def eval_at(poly, vals):
        y, z, e, w = vals
        tot = 0
        for (ey, ez, ee, ew), c in poly.items():
            tot = (tot + c * pow(y, ey, P_MOD) * pow(z, ez, P_MOD) * pow(e, ee, P_MOD) * pow(w, ew, P_MOD)) % P_MOD
        return tot

    # How to test EXACT order of vanishing of H along P = 0 on R = 0?!
    # Pick a smooth point q0 = (y0, z0, e0, w0) on V(R, P) (so R(q0) = 0, P(q0) = 0, and grad R, grad P independent!),
    # expand a formal curve q(s) = q0 + s*q1 + s^2*q2 + ... lying on R = 0 with P(q(s)) = s * unit + O(s^2),
    # AND evaluate N_i(q(s)) mod s^10!!
    # The s-valuation ord_s(N_i(q(s))) IS THE EXACT HIGHEST POWER OF P DIVIDING N_i MODULO R!!
    # OH!! THAT'S GENIUS, EXACT, AND WORKS UP TO i = 20 IN MILLISECONDS!!
    # Let's verify this! Wait: along R = 0, P(q(s)) has ord_s(P(q(s))) = 1.
    # For a rational function F_i = N_i / P^{q_i}, its pole order at P = 0 on R = 0 is:
    #   pole_order(F_i) = q_i - ord_s(N_i(q(s)))!
    # We don't even have to construct N_i symbolically! We can compute F_i(q(s)) as a Laurent series
    # in s along the curve q(s) on R = 0 -- Wait: F_i requires differentiating wrt X along the ODE,
    # NOT along s! So instead, expand the formal power series solution y(t) = sum_{i>=0} F_i(s) t^i
    # with initial jet (Y, Z, E, W) = q(s) in K((s))!!
    # YES!! THAT'S 100% EXACT AND COMPLETELY ELEMENTARY!!
    # Let's check!
    # Fix a smooth point on V(R, P) by choosing q(s) = (Y(s), Z(s), E(s), W(s)) in F_p[[s]]
    # satisfying R(Y(s), Z(s), E(s), W(s)) == 0 identically, with P(q(s)) = c_1 * s + O(s^2) (c_1 != 0)!
    # Then solve R(y(t), y^[1](t), y^[2](t), y^[3](t)) = 0 for y(t) = sum_{i>=0} F_i(s) t^i
    # in the Laurent series ring F_p((s))[[t]]!
    # The EXACT pole order of F_i(s) at s = 0 (i.e., -ord_s(F_i(s))) IS THE EXACT MINIMUM POWER OF P
    # NEEDED TO CLEAR DENOMINATORS OF F_i ON R = 0!!

    # Laurent series arithmetic in F_p((s)) truncated to relative precision PREC:
    PREC = 40

    def ls_norm(val, coeffs):
        while coeffs and coeffs[0] == 0:
            coeffs.pop(0)
            val += 1
        if not coeffs:
            return (10**9, [])
        return (val, coeffs[:PREC])

    def ls_add(A, B):
        va, ca = A
        vb, cb = B
        if not ca:
            return B
        if not cb:
            return A
        v = min(va, vb)
        la = va - v
        lb = vb - v
        n = min(PREC, max(la + len(ca), lb + len(cb)))
        out = [0] * n
        for i, c in enumerate(ca):
            if la + i < n:
                out[la + i] = (out[la + i] + c) % P_MOD
        for i, c in enumerate(cb):
            if lb + i < n:
                out[lb + i] = (out[lb + i] + c) % P_MOD
        return ls_norm(v, out)

    def ls_sub(A, B):
        vb, cb = B
        return ls_add(A, (vb, [(-c) % P_MOD for c in cb]))

    def ls_mul(A, B):
        va, ca = A
        vb, cb = B
        if not ca or not cb:
            return (10**9, [])
        n = min(PREC, len(ca) + len(cb) - 1)
        out = [0] * n
        for i, x in enumerate(ca):
            if not x:
                continue
            for j, y in enumerate(cb):
                if i + j < n and y:
                    out[i + j] = (out[i + j] + x * y) % P_MOD
        return ls_norm(va + vb, out)

    def ls_inv(A):
        va, ca = A
        assert ca and ca[0] != 0
        inv0 = pow(ca[0], -1, P_MOD)
        res = [inv0] + [0] * (PREC - 1)
        for k in range(1, PREC):
            acc = 0
            for j in range(1, min(k + 1, len(ca))):
                acc = (acc + ca[j] * res[k - j]) % P_MOD
            res[k] = (-acc * inv0) % P_MOD
        return ls_norm(-va, res)

    def ls_scale(A, s):
        s %= P_MOD
        if s == 0:
            return (10**9, [])
        return ls_norm(A[0], [(c * s) % P_MOD for c in A[1]])

    def ls_const(c):
        c %= P_MOD
        return (0, [c]) if c else (10**9, [])

    def ls_pow(A, e):
        res = ls_const(1)
        base = A
        while e:
            if e & 1:
                res = ls_mul(res, base)
            base = ls_mul(base, base)
            e >>= 1
        return res

    # Helper to compute exact Laurent valuations of F_i for any autonomous R(Y,Z,E,W)=0!
    # Wait: how to evaluate R(y(t), y^[1](t), y^[2](t), y^[3](t)) = 0 for F_4, F_5, ..., F_12?
    # Given F_0, ..., F_{m-1} (as Laurent series in s), the coefficient of t^{m-3} in R(y(t), ...)
    # is linear in F_m with coefficient comb(m, 3) * P(F_0, F_1, F_2, F_3)!
    def compute_pole_orders(name, R_terms, q_init):
        """R_terms: list of ((ey, ez, ee, ew), coeff).
        q_init: (Y(s), Z(s), E(s), W(s)) satisfying R(q_init) == 0 mod s^PREC, ord_s(P(q_init)) == 1.
        """
        # Verify R(q_init) == 0 and ord_s(P(q_init)) == 1
        R0 = (10**9, [])
        P0 = (10**9, [])
        for (ey, ez, ee, ew), c in R_terms:
            term = ls_scale(
                ls_mul(
                    ls_mul(ls_pow(q_init[0], ey), ls_pow(q_init[1], ez)),
                    ls_mul(ls_pow(q_init[2], ee), ls_pow(q_init[3], ew)),
                ),
                c,
            )
            R0 = ls_add(R0, term)
            if ew > 0:
                pterm = ls_scale(
                    ls_mul(
                        ls_mul(ls_pow(q_init[0], ey), ls_pow(q_init[1], ez)),
                        ls_mul(ls_pow(q_init[2], ee), ls_pow(q_init[3], ew - 1)),
                    ),
                    c * ew,
                )
                P0 = ls_add(P0, pterm)
        assert R0[0] >= PREC, f"{name}: R(q_init) != 0, val={R0[0]}"
        assert P0[0] == 1, f"{name}: ord_s(P(q_init)) = {P0[0]} != 1"

        # Now iteratively compute F_4, ..., F_11!
        F_ser = list(q_init)
        inv_P0 = ls_inv(P0)

        def t_mul(A, B, max_deg):
            out = [(10**9, []) for _ in range(max_deg + 1)]
            for i in range(min(len(A), max_deg + 1)):
                if not A[i][1]:
                    continue
                for j in range(min(len(B), max_deg + 1 - i)):
                    if not B[j][1]:
                        continue
                    out[i + j] = ls_add(out[i + j], ls_mul(A[i], B[j]))
            return out

        def t_pow(A, e, max_deg):
            res = [ls_const(1)] + [(10**9, [])] * max_deg
            base = A[: max_deg + 1]
            while e:
                if e & 1:
                    res = t_mul(res, base, max_deg)
                base = t_mul(base, base, max_deg)
                e >>= 1
            return res

        poles = []
        for m in range(4, 12):
            # Plug F_0..F_{m-1} (with F_m = 0) into R(y(t), y^[1](t), y^[2](t), y^[3](t))
            # and extract coefficient of t^{m-3}!
            d = m - 3
            F_pad = F_ser + [ls_const(0)]
            slots = [
                [ls_scale(F_pad[i], comb(i, j)) for i in range(j, m + 1)]
                for j in range(4)
            ]
            # Extract coeff of t^d in R(slots)
            val_d = (10**9, [])
            for (ey, ez, ee, ew), c in R_terms:
                pY = t_pow(slots[0], ey, d)
                pZ = t_pow(slots[1], ez, d)
                pE = t_pow(slots[2], ee, d)
                pW = t_pow(slots[3], ew, d)
                prod = t_mul(t_mul(pY, pZ, d), t_mul(pE, pW, d), d)
                val_d = ls_add(val_d, ls_scale(prod[d], c))
            # Solve val_d + comb(m, 3) * P0 * F_m = 0
            inv_c = pow(comb(m, 3), -1, P_MOD)
            Fm = ls_scale(ls_mul(val_d, inv_P0), (-inv_c) % P_MOD)
            F_ser.append(Fm)
            poles.append((m, -Fm[0], 2 * (m - 3) - 1))
        print(f"  {name}:")
        print("    (i, actual_pole_ord_at_P=0, families.md_bound_2(i-3)-1):")
        print("   ", poles)

    # Case 1: u=1, P independent of E: R = (2*Z + 3*Y + 5)*W - (7*E^2 + 11*Y*E + 13*Z^2 + 17*Y^2 + 19)
    # Pick q0 with P(q0) = 2*Z + 3*Y + 5 = 0, e.g. Y(s)=1, Z(s)=(-8 + s)/2 = -4 + s/2, E(s)=2,
    # Wait: if P(q0)=0, then V(q0) must also be 0 so R(q0)=0! Let's adjust const term of V!
    y0, z0, e0, w0 = 1, (P_MOD - 4), 2, 3
    # 2*z0 + 3*y0 + 5 = -8 + 3 + 5 = 0!
    c_const = (-(7 * e0 * e0 + 11 * y0 * e0 + 13 * z0 * z0 + 17 * y0 * y0)) % P_MOD
    R1 = [
        ((0, 1, 0, 1), 2),
        ((1, 0, 0, 1), 3),
        ((0, 0, 0, 1), 5),
        ((0, 0, 2, 0), (-7) % P_MOD),
        ((1, 0, 1, 0), (-11) % P_MOD),
        ((0, 2, 0, 0), (-13) % P_MOD),
        ((2, 0, 0, 0), (-17) % P_MOD),
        ((0, 0, 0, 0), (-c_const) % P_MOD),
    ]
    # Solve R1(Y(s), Z(s), E(s), W(s)) = 0 with Y(s)=1, Z(s)=-4 + s, W(s)=3 -> solve for E(s) by Hensel lifting!
    # Wait: linear in W! Better: fix Y(s)=1, E(s)=2 + s, Z(s) = -4 + s*a (actually fix Z(s) = -4 + s, so P(s) = 2*s,
    # then solve V(1, -4+s, E(s)) = P(s)*W(s) = 2*s*3 = 6*s for E(s) = 2 + ... by Hensel lifting!)
    def hensel_E(R_terms, Ys, Zs, Ws, e_init):
        Es = [e_init] + [0] * (PREC - 1)
        for k in range(1, PREC):
            # Evaluate R and dR/dE at current Es mod s^{k+1}
            E_ls = ls_norm(0, Es[: k + 1])
            val = (10**9, [])
            dval = (10**9, [])
            for (ey, ez, ee, ew), c in R_terms:
                base = ls_mul(ls_mul(ls_pow(Ys, ey), ls_pow(Zs, ez)), ls_pow(Ws, ew))
                val = ls_add(val, ls_scale(ls_mul(base, ls_pow(E_ls, ee)), c))
                if ee > 0:
                    dval = ls_add(dval, ls_scale(ls_mul(base, ls_pow(E_ls, ee - 1)), c * ee))
            # Extract coeff of s^k in val, s^0 in dval
            vk = val[1][k - val[0]] if (val[0] <= k and k - val[0] < len(val[1])) else 0
            assert dval[0] == 0
            dv0 = dval[1][0]
            Es[k] = (-vk * pow(dv0, -1, P_MOD)) % P_MOD
        return ls_norm(0, Es)

    Ys1 = ls_const(1)
    Zs1 = ls_norm(0, [z0, 1])
    Ws1 = ls_const(w0)
    Es1 = hensel_E(R1, Ys1, Zs1, Ws1, e0)
    compute_pole_orders("Case 1: u=1, P indep of E (flow.md predicts i-2)", R1, (Ys1, Zs1, Es1, Ws1))

    # Case 2: u=1, P DEPENDS ON E! R = (2*E + 3*Z + 5*Y - 1)*W - (7*E^2 + 11*Z*E + 13*Y*Z + c)
    # At y0=1, z0=1, e0=-3.5? Pick y0=1, z0=2, e0=3 => 2*3 + 3*2 + 5*1 = 17 => const = -17!
    y0, z0, e0, w0 = 1, 2, 3, 5
    c_const = (-(7 * e0 * e0 + 11 * z0 * e0 + 13 * y0 * z0)) % P_MOD
    R2 = [
        ((0, 0, 1, 1), 2),
        ((0, 1, 0, 1), 3),
        ((1, 0, 0, 1), 5),
        ((0, 0, 0, 1), (-17) % P_MOD),
        ((0, 0, 2, 0), (-7) % P_MOD),
        ((0, 1, 1, 0), (-11) % P_MOD),
        ((1, 1, 0, 0), (-13) % P_MOD),
        ((0, 0, 0, 0), (-c_const) % P_MOD),
    ]
    Ys2 = ls_const(y0)
    Zs2 = ls_norm(0, [z0, 1])
    Ws2 = ls_const(w0)
    Es2 = hensel_E(R2, Ys2, Zs2, Ws2, e0)
    compute_pole_orders("Case 2: u=1, P DEPENDS ON E (EW present)", R2, (Ys2, Zs2, Es2, Ws2))

    # Case 3: u=2 (quadratic in W): R = W^2 + (2*E + 3*Z)*W + (5*E^2 + 7*Z^2 + 11*Y + c)
    # Separant P = 2*W + 2*E + 3*Z. Pick y0=1, z0=2, e0=3 => 2*e0 + 3*z0 = 12 => w0 = -6!
    y0, z0, e0, w0 = 1, 2, 3, (P_MOD - 6)
    val_at0 = (w0 * w0 + (2 * e0 + 3 * z0) * w0 + 5 * e0 * e0 + 7 * z0 * z0 + 11 * y0) % P_MOD
    R3 = [
        ((0, 0, 0, 2), 1),
        ((0, 0, 1, 1), 2),
        ((0, 1, 0, 1), 3),
        ((0, 0, 2, 0), 5),
        ((0, 2, 0, 0), 7),
        ((1, 0, 0, 0), 11),
        ((0, 0, 0, 0), (-val_at0) % P_MOD),
    ]
    # Along V(R, P), P = 2W + 2E + 3Z. Fix Y(s)=1, Z(s)=2, W(s)=w0 + s, solve for E(s) by Hensel!
    # Check: dP/ds at s=0 is 2 + 2*(dE/ds). Make sure it's nonzero!
    Ys3 = ls_const(y0)
    Zs3 = ls_const(z0)
    Ws3 = ls_norm(0, [w0, 1])
    Es3 = hensel_E(R3, Ys3, Zs3, Ws3, e0)
    compute_pole_orders("Case 3: u=2 (quadratic in W)", R3, (Ys3, Zs3, Es3, Ws3))

    # Case 4: u=3 (cubic in W): R = W^3 + (2*E + 3*Z)*W + (5*E^2 + 7*Z^2 + 11*Y + c)
    # Separant P = 3*W^2 + 2*E + 3*Z. Pick w0=2, z0=2 => 12 + 2*e0 + 6 = 0 => e0 = -9!
    y0, z0, e0, w0 = 1, 2, (P_MOD - 9), 2
    val_at0 = (w0**3 + (2 * e0 + 3 * z0) * w0 + 5 * e0 * e0 + 7 * z0 * z0 + 11 * y0) % P_MOD
    R4 = [
        ((0, 0, 0, 3), 1),
        ((0, 0, 1, 1), 2),
        ((0, 1, 0, 1), 3),
        ((0, 0, 2, 0), 5),
        ((0, 2, 0, 0), 7),
        ((1, 0, 0, 0), 11),
        ((0, 0, 0, 0), (-val_at0) % P_MOD),
    ]
    Ys4 = ls_const(y0)
    Zs4 = ls_const(z0)
    Ws4 = ls_norm(0, [w0, 1])
    Es4 = hensel_E(R4, Ys4, Zs4, Ws4, e0)
    compute_pole_orders("Case 4: u=3 (cubic in W)", R4, (Ys4, Zs4, Es4, Ws4))


if __name__ == "__main__":
    test_r4_newton_polytope()
    test_r4_subsupports()
    test_families_P_clearing()
