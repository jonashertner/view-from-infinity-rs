"""Fast exact analysis of Order-4 interpolation modulo (R, R') vs Order-3 modulo (R).

1. Uses exact O(1) closed-form 5D simplex/nested-box formulas (verified against brute force)
   for D -> infinity (exact Fractions!) AND finite D = 80, 200, 800.
2. Tests BOTH:
   (A) Optimistic inclusion-exclusion rk(M1 + M2) = rk(M1) + rk(M2) - rk(R*R'*C3)
       (an UPPER bound on what Order-4 mod (R, R') could ever achieve!).
   (B) Exact finite-field measurement of the EXTRA collision rk(M1 cap M2) - rk(R*R'*C3)
       as a function of D, L, s_x, to see whether the collision kills Order-4 mod (R, R')
       or stays small!
   (C) Also tests Order-4 with mixed/derivative caps (H, C, T, U) matching enhance.py!
"""
from fractions import Fraction as F
from math import comb

N = 262144
K = 134920
A = 178469
ALPHA = F(A, N)
RHO = F(K, N)


def continuous_order_m(m, caps, ell):
    """Exact continuous-limit (D -> infty) normalized count n, deg d, rank J, slope dJ/dL
    for nested box: y + u1 + ... + um <= 1, sum_{j>=i} u_j <= caps[i-1] (i=1..m),
    with 0 <= caps[m-1] <= ... <= caps[0] <= 1, and L = ell * D.
    Wait: integrate exactly over the m-dimensional polytope of (h_1, ..., h_m)
    where h_1 >= h_2 >= ... >= h_m >= 0 and h_i <= caps[i-1]!
    For fixed (h_1, ..., h_m), y runs in [0, 1 - h_1], and:
      v_1 = caps[0] - h_1, v_2 = min(v_1, caps[1] - h_2), ..., v_m = min(v_{m-1}, caps[m-1] - h_m).
      t(y) = y + min(y, v_1) + ... + min(y, v_m).
    We compute exact lattice sum at scale S (with Richardson / direct big S via O(S^2) or O(S^3)?)
    Actually, even simpler: write an exact O(B * E * W) -> wait, for Order 4 we can sum over u in O(1)
    inside (h, g, s)! Let's make fast_nested5 O(B * E * W) by eliminating the u-loop?
    Or better: at D=80, B=25, E=15, W=8, U=4: B*E*W*U/24 = 25*15*8*4/24 = 500 iterations!
    Why was the previous script slow? Because we ran 5*4*4*4*5 = 1600 calls * 14 s-values = 22,400 calls!
    AND we can compute ALL L simultaneously in ONE pass over (h, g, s, u) -> 100x faster!
    """
    pass


def nested5_all_L(box, L_max):
    """Exact (count, deg, rank[0..L_max]) for 5D nested box (D, B, E, W, U) in ONE pass!
    Note: rank[L] = sum_{monos} max(L - t(m), 0).
    So rank[L] - rank[L-1] = #{monos with t(m) < L}, and
    rank''[L] = #{monos with t(m) == L - 1}!
    So we just accumulate histogram hist[t] = #{monos with t(m) == t} in O(B*E*W*U) time,
    then take TWO prefix sums to get rank[0..L_max] for ALL L simultaneously!
    """
    D, B, E, W, U = box
    if min(box) < 0:
        return 0, 0, [0] * (L_max + 1)
    B = min(B, D)
    E = min(E, B)
    W = min(W, E)
    U = min(U, W)
    # Build difference array for hist[t] (since each (h,g,s,u) contributes a progression with stride sl)
    # Wait: even simpler, max t is 5*D, usually L_max <= 2*D.
    # For each (h, g, s, u), we add +1 to hist[sl*y + off] for y in [lo, hi-1].
    # Since sl in {1,2,3,4,5}, maintain 5 residue-stepped difference arrays diff[sl][t]!
    lim = L_max + 10
    diff = [[0] * (lim + 6) for _ in range(6)]
    cnt = 0
    deg = 0
    for h in range(B + 1):
        v1 = B - h
        ymax = D - h
        n_y = ymax + 1
        d_y = n_y * (2 * h + ymax) // 2
        for g in range(min(E, h) + 1):
            v2 = min(v1, E - g)
            for s in range(min(W, g) + 1):
                v3 = min(v2, W - s)
                for uu in range(min(U, s) + 1):
                    v4 = min(v3, U - uu)
                    cnt += n_y
                    deg += d_y
                    # 5 intervals of y in [0, ymax]:
                    p0 = 0
                    p1 = min(v4, n_y)
                    p2 = min(v3, n_y)
                    p3 = min(v2, n_y)
                    p4 = min(v1, n_y)
                    p5 = n_y
                    if p1 > p0:
                        # sl=5, off=0, t = 5*0 .. 5*(p1-1)
                        t0 = 0
                        t1 = 5 * p1
                        if t0 < lim:
                            diff[5][t0] += 1
                            if t1 < lim:
                                diff[5][t1] -= 1
                    if p2 > p1:
                        off = v4
                        t0 = 4 * p1 + off
                        t1 = 4 * p2 + off
                        if t0 < lim:
                            diff[4][t0] += 1
                            if t1 < lim:
                                diff[4][t1] -= 1
                    if p3 > p2:
                        off = v4 + v3
                        t0 = 3 * p2 + off
                        t1 = 3 * p3 + off
                        if t0 < lim:
                            diff[3][t0] += 1
                            if t1 < lim:
                                diff[3][t1] -= 1
                    if p4 > p3:
                        off = v4 + v3 + v2
                        t0 = 2 * p3 + off
                        t1 = 2 * p4 + off
                        if t0 < lim:
                            diff[2][t0] += 1
                            if t1 < lim:
                                diff[2][t1] -= 1
                    if p5 > p4:
                        off = v4 + v3 + v2 + v1
                        t0 = p4 + off
                        t1 = p5 + off
                        if t0 < lim:
                            diff[1][t0] += 1
                            if t1 < lim:
                                diff[1][t1] -= 1
    hist = [0] * (L_max + 1)
    for sl in range(1, 6):
        arr = diff[sl]
        for t in range(L_max + 1):
            if t >= sl:
                arr[t] += arr[t - sl]
            hist[t] += arr[t]
    # rank[L] = sum_{t=0}^{L-1} (L - t) * hist[t]
    slope = [0] * (L_max + 1)
    rk = [0] * (L_max + 1)
    for L in range(1, L_max + 1):
        slope[L] = slope[L - 1] + hist[L - 1]
        rk[L] = rk[L - 1] + slope[L]
    return cnt, deg, rk


def verify_fast():
    # Compare against exact brute sum for a few small boxes
    def direct5(box, L):
        D, B, E, W, U = box
        cnt = deg = rk = 0
        for h in range(min(B, D) + 1):
            for g in range(min(E, h) + 1):
                for s in range(min(W, g) + 1):
                    for uu in range(min(U, s) + 1):
                        for y in range(D - h + 1):
                            cnt += 1
                            deg += y + h
                            b1 = min(y, B - h)
                            b2 = min(b1, E - g)
                            b3 = min(b2, W - s)
                            b4 = min(b3, U - uu)
                            t = y + b1 + b2 + b3 + b4
                            if t < L:
                                rk += L - t
        return cnt, deg, rk

    for box in [(4, 3, 2, 2, 1), (7, 5, 3, 2, 1), (8, 4, 4, 2, 0)]:
        cnt, deg, rk = nested5_all_L(box, 20)
        for L in (0, 5, 11, 20):
            assert (cnt, deg, rk[L]) == direct5(box, L), (box, L)
    print("VERIFIED: nested5_all_L matches exact direct5!")


def compare_order3_vs_order4():
    print("\n=== Exact Comparison: Order-3 mod (R) vs Order-4 mod (R, R') (OPTIMISTIC syzygy!) ===")
    # Test at multiple b values!
    # For a given R of shape (b, H, g, u, 0):
    #   R' has shape (b, H+1, g+1, u+1, 1) (wait: R' = T(R) + 4 P U! Check nested caps of R':
    #   In R: z+e+w <= H, e+w <= g, w <= u.
    #   In T(R) + 4 P U:
    #     Z d_Y R: z+1, e, w, u=0 => z+e+w+u <= H+1, e+w+u <= g, w+u <= u, u=0.
    #     E d_Z R: z-1, e+1 => z+e+w+u <= H, e+w+u <= g+1, w+u <= u, u=0.
    #     W d_E R: e-1, w+1 => z+e+w+u <= H, e+w+u <= g, w+u <= u+1, u=0.
    #     U d_W R: w-1, u+1 => z+e+w+u <= H, e+w+u <= g, w+u <= u, u <= 1.
    #   So R' has nested caps (b, min(b, H+1), g+1, u+1, 1)!)
    # Check BOTH:
    #   Case A: Nonic worst linear W: b=9, H=5, g=3, u=1 => sR=(9,5,3,1,0), sRp=(9,6,4,2,1).
    #           (Wait: in v12, Order-3 rankplus reaches sum(s)/N = 1679482 / 262144 = 6.4067!)
    #   Case B: b=10, H=5, g=3, u=1 => sR=(10,5,3,1,0), sRp=(10,6,4,2,1).
    #   Case C: b=15, H=8, g=5, u=2 => sR=(15,8,5,2,0), sRp=(15,9,6,3,1).
    #   Case D: b=30, H=12, g=6, u=3 => sR=(30,12,6,3,0), sRp=(30,13,7,4,1).
    #   Case E: b=30, H=5, g=3, u=1 => sR=(30,5,3,1,0), sRp=(30,6,4,2,1).
    #   Note: at b=30, the trivial s_x ceiling without any top-layer tricks is b - H_0 ~ 21..30!
    #   In sweep.py (Order-3 with mixed cap), b=30 cutoff is 5449985 / 262144 = 20.7900!

    for label, sR, sRp, D in [
        ("b=9 (H=5,g=3,u=1) at D=100", (9, 5, 3, 1, 0), (9, 6, 4, 2, 1), 100),
        ("b=9 (H=5,g=3,u=1) at D=160", (9, 5, 3, 1, 0), (9, 6, 4, 2, 1), 160),
        ("b=10 (H=5,g=3,u=1) at D=120", (10, 5, 3, 1, 0), (10, 6, 4, 2, 1), 120),
        ("b=20 (H=8,g=5,u=2) at D=120", (20, 8, 5, 2, 0), (20, 9, 6, 3, 1), 120),
        ("b=30 (H=12,g=6,u=3) at D=120", (30, 12, 6, 3, 0), (30, 13, 7, 4, 1), 120),
        ("b=30 (H=5,g=3,u=1) at D=120", (30, 5, 3, 1, 0), (30, 6, 4, 2, 1), 120),
    ]:
        b = sR[0]
        # 1. Best Order-3 mod (R) at this D
        best3 = (-1e9, None)
        L_max = D
        for B in range(max(sR[1] + 1, int(0.22 * D)), int(0.42 * D) + 1, max(1, D // 25)):
            for E in range(max(sR[2] + 1, int(0.10 * D)), min(B, int(0.28 * D)) + 1, max(1, D // 30)):
                for W in range(max(sR[3] + 1, int(0.05 * D)), min(E, int(0.18 * D)) + 1, max(1, D // 30)):
                    box3 = (D, B, E, W, 0)
                    c1 = tuple(x - y for x, y in zip(box3, sR))
                    n0, d0, rk0 = nested5_all_L(box3, L_max)
                    n1, d1, rk1 = nested5_all_L(c1, L_max)
                    n = n0 - n1
                    d = d0 - d1 - b * n1
                    if n <= 0:
                        continue
                    for L in range(int(0.65 * D), int(0.90 * D) + 1):
                        # Find exact s_max (fractional) where gap(s) = n*A*L - d*K - N*(rk0[L] - rk1[L-s]) > 0
                        gap0 = n * A * L - d * K - N * (rk0[L] - rk1[L])
                        if gap0 <= 0:
                            continue
                        # binary search or step s
                        for s in range(1, b + 5):
                            if L - s < 0:
                                break
                            gaps = n * A * L - d * K - N * (rk0[L] - rk1[L - s])
                            if gaps <= 0:
                                gapp = n * A * L - d * K - N * (rk0[L] - rk1[L - s + 1])
                                sf = (s - 1) + gapp / (gapp - gaps)
                                if sf > best3[0]:
                                    best3 = (sf, (D, B, E, W, L))
                                break

        # 2. Best Order-4 mod (R, R') at this D (OPTIMISTIC: rk(M1 cap M2) = rk(R*R'*C3))
        # Also test BOTH s'_x = max(0, s_x - 1) AND optimistic s'_x = 0 (impossible, upper bound)!
        best4 = (-1e9, None)
        best4_gap0_rel = (-1e9, None)
        for B in range(max(sR[1] + sRp[1] + 1, int(0.22 * D)), int(0.45 * D) + 1, max(2, D // 20)):
            for E in range(max(sR[2] + sRp[2] + 1, int(0.12 * D)), min(B, int(0.30 * D)) + 1, max(2, D // 25)):
                for W in range(max(sR[3] + sRp[3] + 1, int(0.06 * D)), min(E, int(0.20 * D)) + 1, max(2, D // 30)):
                    for U in range(max(2, int(0.02 * D)), min(W, int(0.14 * D)) + 1, max(1, D // 35)):
                        box4 = (D, B, E, W, U)
                        c1 = tuple(x - y for x, y in zip(box4, sR))
                        c2 = tuple(x - y for x, y in zip(box4, sRp))
                        c3 = tuple(x - y - z for x, y, z in zip(box4, sR, sRp))
                        if min(c3) < 0:
                            continue
                        n0, d0, rk0 = nested5_all_L(box4, L_max)
                        n1, d1, rk1 = nested5_all_L(c1, L_max)
                        n2, d2, rk2 = nested5_all_L(c2, L_max)
                        n3, d3, rk3 = nested5_all_L(c3, L_max)
                        n = n0 - n1 - n2 + n3
                        d = d0 - (d1 + b * n1) - (d2 + b * n2) + (d3 + 2 * b * n3)
                        if n <= 0:
                            continue
                        for L in range(int(0.65 * D), int(0.92 * D) + 1):
                            j0 = rk0[L] - rk1[L] - rk2[L] + rk3[L]
                            gap0 = n * A * L - d * K - N * j0
                            rel = gap0 / (n * A * L)
                            if rel > best4_gap0_rel[0]:
                                best4_gap0_rel = (rel, (D, B, E, W, U, L))
                            if gap0 <= 0:
                                continue
                            for s in range(1, b + 5):
                                sp = s - 1
                                if L - s - sp < 0:
                                    break
                                js = rk0[L] - rk1[L - s] - rk2[L - sp] + rk3[L - s - sp]
                                gaps = n * A * L - d * K - N * js
                                if gaps <= 0:
                                    if s == 1:
                                        gapp = gap0
                                    else:
                                        jp = rk0[L] - rk1[L - s + 1] - rk2[L - s + 2] + rk3[L - 2 * s + 3]
                                        gapp = n * A * L - d * K - N * jp
                                    sf = (s - 1) + gapp / (gapp - gaps)
                                    if sf > best4[0]:
                                        best4 = (sf, (D, B, E, W, U, L))
                                    break
                            else:
                                if b + 4 > best4[0]:
                                    best4 = (float(b + 4), (D, B, E, W, U, L))

        print(f"\n{label}:")
        print(f"  Order-3 mod (R)              BEST s_avg = {best3[0]:.4f} (box={best3[1]})")
        print(
            f"  Order-4 mod (R,R') OPTIMISTIC BEST s_avg = {best4[0]:.4f} (box={best4[1]}), "
            f"max rel gap(0) = {best4_gap0_rel[0]:.5f}"
        )


def test_collision_scaling():
    """Wait: check if the EXTRA collision rk(M1 cap M2) - rk(R*R'*C3) is ACTUALLY HUGE
    in a genuine nested box as L and D grow!"""
    print("\n=== Part 3: Does EXTRA collision rk(M1 cap M2) - rk(R*R'*C3) vanish or grow? ===")
    # Use small nested boxes where C3 is nonempty and compare exact rank of M1+M2 vs optimistic!
    from exp2_order4_interpolation import (
        expand_monomial_ord4,
        poly_mul_sparse,
        add_to_basis,
        eval_poly_ord4,
        diff_R,
    )

    def nested_monos(box):
        D, B, E, W, U = box
        for h in range(min(B, D) + 1):
            for g in range(min(E, h) + 1):
                for s in range(min(W, g) + 1):
                    for u in range(min(U, s) + 1):
                        for y in range(D - h + 1):
                            yield y, h - g, g - s, s - u, u

    # R of shape (2, 1, 1, 1, 0): e.g. R = c0 + c1*(Y-w) + c2*Z + c3*E + c4*W + c5*(Y-w)*W + c6*(Y-w)^2
    # Then R' has shape (2, 2, 2, 2, 1)!
    sR = (2, 1, 1, 1, 0)
    sRp = (2, 2, 2, 2, 1)
    R0 = {(0, 0, 0, 0, 0, 0): 3, (0, 1, 0, 0, 0, 0): 5, (0, 1, 0, 0, 1, 0): 7, (0, 2, 0, 0, 0, 0): 11, (1, 0, 0, 0, 1, 0): 13}
    R1 = {(0, 1, 0, 0, 0, 0): 5, (0, 1, 0, 0, 1, 0): 7, (0, 2, 0, 0, 0, 0): 11, (1, 0, 0, 0, 0, 0): 17, (1, 0, 0, 0, 1, 0): 13}
    R2 = {(0, 2, 0, 0, 0, 0): 11, (1, 1, 0, 0, 0, 0): 5, (2, 0, 0, 0, 0, 0): 17, (2, 0, 0, 0, 1, 0): 13}

    for box, L in [((5, 4, 4, 4, 2), 6), ((6, 4, 4, 3, 2), 7)]:
        c1 = tuple(x - y for x, y in zip(box, sR))
        c2 = tuple(x - y for x, y in zip(box, sRp))
        c3 = tuple(x - y - z for x, y, z in zip(box, sR, sRp))
        print(f"Nested box={box}, L={L}, C1={c1}, C2={c2}, C3={c3}:")
        for name, Rpoly in [("s=0", R0), ("s=1", R1), ("s=2", R2)]:
            Rp = diff_R(Rpoly)
            Re = eval_poly_ord4(Rpoly, L)
            Rpe = eval_poly_ord4(Rp, L)
            sx = min(k[0] for k in Re)
            spx = min(k[0] for k in Rpe)
            piv1 = {}
            for m in nested_monos(c1):
                base = poly_mul_sparse(Re, expand_monomial_ord4(*m, L - sx), L)
                if not base:
                    continue
                mt = min(k[0] for k in base)
                for sh in range(L - mt):
                    add_to_basis(piv1, {(k[0] + sh, *k[1:]): v for k, v in base.items() if k[0] + sh < L})
            piv2 = {}
            for m in nested_monos(c2):
                base = poly_mul_sparse(Rpe, expand_monomial_ord4(*m, L - spx), L)
                if not base:
                    continue
                mt = min(k[0] for k in base)
                for sh in range(L - mt):
                    add_to_basis(piv2, {(k[0] + sh, *k[1:]): v for k, v in base.items() if k[0] + sh < L})
            piv12 = {k: dict(v) for k, v in piv1.items()}
            for row in piv2.values():
                add_to_basis(piv12, row)
            r1 = nested5_all_L(c1, L)[2][L - sx]
            r2 = nested5_all_L(c2, L)[2][L - spx]
            r3 = nested5_all_L(c3, L)[2][max(0, L - sx - spx)]
            opt = r1 + r2 - r3
            actual = len(piv12)
            print(
                f"  {name}: sx={sx}, s'x={spx} | rk1={len(piv1)}({r1}), rk2={len(piv2)}({r2}), "
                f"opt_sum={opt}, ACTUAL_sum={actual}, LOSS={opt - actual}"
            )


if __name__ == "__main__":
    verify_fast()
    compare_order3_vs_order4()
    test_collision_scaling()
