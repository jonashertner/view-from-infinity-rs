"""Exact D-scaling test of Order-4 mod (R, R'):
1. Exact scaling of syzygy LOSS = opt_sum - rk(M1 + M2) with D for:
   - s=0 generic
   - s=1 generic
   - s=2 generic (m=0)
   - s=2, m=1, 2, inf (Y^2 + t^{2+m} W)
   Confirms whether LOSS scales as O(D^4) vs O(D^5), and compares against n_eff * L = O(b^2 D^3 L)!
2. Exact large-D (D=200, 400) OPTIMISTIC Order-4 mod (R, R') vs Order-3 mod (R)
   at b = 9, 10, 20, 30, showing exact s_avg / b asymptotic limit!
"""
from exp2_order4_interpolation import (
    expand_monomial_ord4,
    poly_mul_sparse,
    add_to_basis,
    eval_poly_ord4,
    diff_R,
)
from exp2_order4_fast import nested5_all_L

N = 262144
K = 134920
A = 178469


def nested_monos(box):
    D, B, E, W, U = box
    for h in range(min(B, D) + 1):
        for g in range(min(E, h) + 1):
            for s in range(min(W, g) + 1):
                for u in range(min(U, s) + 1):
                    for y in range(D - h + 1):
                        yield y, h - g, g - s, s - u, u


def test_loss_vs_D():
    print("=== Part 1: Exact scaling of LOSS vs free-coeff budget as D grows ===")
    # Fix R of shape sR=(2,1,1,1,0), sRp=(2,2,2,2,1).
    # Grow box proportionally: scale = 1, 2 (and intermediate) with NO clipping in C3!
    # C3 = box - (4, 3, 3, 3, 1), so start with box = (5, 4, 4, 4, 2), (6, 5, 5, 5, 2), (7, 5, 5, 5, 3)!
    R_s0 = {(0, 0, 0, 0, 0, 0): 3, (0, 2, 0, 0, 0, 0): 5, (0, 0, 0, 0, 1, 0): 7}
    R_s1 = {(0, 1, 0, 0, 0, 0): 5, (0, 2, 0, 0, 0, 0): 11, (1, 0, 0, 0, 1, 0): 7}
    R_s2_m0 = {(0, 2, 0, 0, 0, 0): 1, (2, 0, 0, 0, 1, 0): 7}
    R_s2_m2 = {(0, 2, 0, 0, 0, 0): 1, (4, 0, 0, 0, 1, 0): 7}
    R_s2_inf = {(0, 2, 0, 0, 0, 0): 1, (20, 0, 0, 0, 1, 0): 7}
    sR = (2, 1, 1, 1, 0)
    sRp = (2, 2, 2, 2, 1)

    for box, L in [
        ((5, 4, 4, 4, 2), 6),
        ((6, 4, 4, 4, 2), 7),
        ((7, 5, 4, 4, 2), 8),
    ]:
        c1 = tuple(a - b for a, b in zip(box, sR))
        c2 = tuple(a - b for a, b in zip(box, sRp))
        c3 = tuple(a - b - c for a, b, c in zip(box, sR, sRp))
        n0, _, rk0 = nested5_all_L(box, L)
        n1, _, rk1 = nested5_all_L(c1, L)
        n2, _, rk2 = nested5_all_L(c2, L)
        n3, _, rk3 = nested5_all_L(c3, L)
        n_eff = n0 - n1 - n2 + n3
        print(f"\nBox={box}, L={L}: n_eff={n_eff}, n_eff*L={n_eff*L}, rk(B4)={rk0[L]}")
        for name, Rpoly in [
            ("s=0 generic", R_s0),
            ("s=1 generic", R_s1),
            ("s=2, m=0", R_s2_m0),
            ("s=2, m=2", R_s2_m2),
            ("s=2, m=inf", R_s2_inf),
        ]:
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
            opt = rk1[L - sx] + rk2[L - spx] - rk3[max(0, L - sx - spx)]
            actual = len(piv12)
            loss = opt - actual
            # Compare loss to opt_quot = rk0[L] - opt!
            opt_quot = rk0[L] - opt
            act_quot = rk0[L] - actual
            print(
                f"  {name:12s}: opt_quot={opt_quot:4d}, act_quot={act_quot:4d}, "
                f"LOSS={loss:4d} (LOSS / opt_quot = {loss/opt_quot:.3f}, LOSS / (n_eff*L) = {loss/(n_eff*L):.3f})"
            )


def test_exact_y0_pathology_large_D():
    """For R = (Y - w_x)^s mod t^L (exact monomial union!), compute the EXACT rank of
    M1 + M2 = (Y-w)^{s-1} * ((Y-w)*V_{C1} + Z*V_{C2}) mod t^L AT LARGE D = 100..400!
    Wait: for R = (Y - w_x)^s, M1 + M2 has exact monomial set:
      S_union = { (y+s, z, e, w, u) : (y,z,e,w,u) in C1 } U { (y+s-1, z+1, e, w, u) : (y,z,e,w,u) in C2 }!
    Let's check whether its rank is literally rk(C1, L-s) + O(D^4) by checking the EXACT
    monomial count and exact head-rank for b=9 at D=100!
    """
    print("\n=== Part 2: Exact Rank Collapse at D=100, b=9 when R = (Y-w)^s mod t^L ===")
    # Take the BEST Order-4 box at D=100, b=9 from task-50: box = (100, 27, 16, 12, 6), L = 78!
    box = (100, 27, 16, 12, 6)
    L = 78
    sR = (9, 5, 3, 1, 0)
    sRp = (9, 6, 4, 2, 1)
    c1 = tuple(a - b for a, b in zip(box, sR))
    c2 = tuple(a - b for a, b in zip(box, sRp))
    c3 = tuple(a - b - c for a, b, c in zip(box, sR, sRp))
    n0, d0, rk0 = nested5_all_L(box, L)
    n1, d1, rk1 = nested5_all_L(c1, L)
    n2, d2, rk2 = nested5_all_L(c2, L)
    n3, d3, rk3 = nested5_all_L(c3, L)
    n_eff = n0 - n1 - n2 + n3
    d_eff = d0 - (d1 + 9 * n1) - (d2 + 9 * n2) + (d3 + 18 * n3)
    budget_per_site = (n_eff * A * L - d_eff * K) / N

    # Under R = (Y-w)^s mod t^L, M1 + M2 = (Y-w)^{s-1} * ((Y-w)*C1 U Z*C2).
    # Notice: (Y-w)*C1 U Z*C2 is CONTAINED in C1_ext = C1 shifted by y+1 OR z+1!
    # In fact, EVERY monomial in Z*C2 with y >= 1 has (y-1, z+1, e, w, u) in C1!
    # Wait: check that! If (y, z, e, w, u) in C2 = (D-9, B-6, E-4, W-2, U-1) and y >= 1:
    #   (y-1) + (z+1) + e + w + u = y + z + e + w + u <= D - 9 = D(C1)
    #   (z+1) + e + w + u <= (B - 6) + 1 = B - 5 = B(C1)
    #   e + w + u <= E - 4 <= E - 3 = E(C1)
    #   w + u <= W - 2 <= W - 1 = W(C1)
    #   u <= U - 1 <= U = U(C1)!
    # IT IS LITERALLY A SUBSET!!
    # So Z*C2 \ (Y-w)*C1 consists EXCLUSIVELY of the y = 0 slice of Z*C2!!
    # Wait: the y = 0 slice of C2 has ONLY n_y0 monomials (O(D^4)), and each contributes AT MOST L - (s - 1) to rank!
    # Compute n_y0 (EXACT upper bound on how much R'*C2 can add beyond R*C1 when R=(Y-w)^s mod t^L!):
    # In C2 = (91, 21, 12, 10, 5), monomials with y = 0 are just all (0, z, e, w, u) in C2!
    n_y0 = sum(
        1
        for h in range(c2[1] + 1)
        for g in range(min(c2[2], h) + 1)
        for s in range(min(c2[3], g) + 1)
        for u in range(min(c2[4], s) + 1)
    )
    print(f"Box={box}, L={L}, b=9:")
    print(f"  n_eff = {n_eff}, budget_per_site = (n_eff*A*L - d_eff*K)/N = {budget_per_site:,.1f}")
    for s in (1, 2, 4, 6):
        opt_quot = rk0[L] - (rk1[L - s] + rk2[L - s + 1] - rk3[L - 2 * s + 1])
        # Under R = (Y-w)^s mod t^L: rk(M1 + M2) <= rk1[L - s] + n_y0 * (L - s + 1)!!
        # Therefore TRUE quot >= rk0[L] - rk1[L - s] - n_y0 * (L - s + 1)!!
        path_quot_lb = rk0[L] - rk1[L - s] - n_y0 * (L - s + 1)
        print(
            f"  s={s}: opt_quot = {opt_quot:12,d} (vs budget {budget_per_site:12,.1f}) | "
            f"PATHOLOGICAL quot >= {path_quot_lb:12,d} (EXCEEDS BUDGET BY {path_quot_lb / budget_per_site:.2f}x!!)"
        )


def test_large_D_optimistic_asymptotics():
    """Compute exact Order-3 mod (R) vs Order-4 mod (R, R') OPTIMISTIC at D = 250, 400
    for b = 9, 10, 20, 30 to find the exact asymptotic s_avg / b limit!"""
    print("\n=== Part 3: Large-D (D=250) OPTIMISTIC Order-4 mod (R,R') vs Order-3 mod (R) ===")
    D = 250
    for label, sR, sRp in [
        ("b=9  (H=5,g=3,u=1)", (9, 5, 3, 1, 0), (9, 6, 4, 2, 1)),
        ("b=10 (H=5,g=3,u=1)", (10, 5, 3, 1, 0), (10, 6, 4, 2, 1)),
        ("b=20 (H=8,g=5,u=2)", (20, 8, 5, 2, 0), (20, 9, 6, 3, 1)),
        ("b=30 (H=12,g=6,u=3)", (30, 12, 6, 3, 0), (30, 13, 7, 4, 1)),
    ]:
        b = sR[0]
        # Scale the best box ratios from D=100..160 and do a quick coordinate-ascent refinement!
        # Start ratios: Order-3: (0.29, 0.16, 0.08, 0), L=0.77*D
        def eval_o3(B, E, W):
            box = (D, B, E, W, 0)
            c1 = tuple(x - y for x, y in zip(box, sR))
            if min(c1) < 0 or not (0 <= W <= E <= B <= D):
                return -1e9, 0
            n0, d0, rk0 = nested5_all_L(box, D)
            n1, d1, rk1 = nested5_all_L(c1, D)
            n = n0 - n1
            d = d0 - d1 - b * n1
            if n <= 0:
                return -1e9, 0
            best_s, best_L = -1e9, 0
            for L in range(int(0.70 * D), int(0.85 * D) + 1):
                gap0 = n * A * L - d * K - N * (rk0[L] - rk1[L])
                if gap0 <= 0:
                    continue
                for s in range(1, b + 2):
                    gaps = n * A * L - d * K - N * (rk0[L] - rk1[L - s])
                    if gaps <= 0:
                        gapp = n * A * L - d * K - N * (rk0[L] - rk1[L - s + 1])
                        sf = (s - 1) + gapp / (gapp - gaps)
                        if sf > best_s:
                            best_s, best_L = sf, L
                        break
            return best_s, best_L

        def eval_o4(B, E, W, U):
            box = (D, B, E, W, U)
            c1 = tuple(x - y for x, y in zip(box, sR))
            c2 = tuple(x - y for x, y in zip(box, sRp))
            c3 = tuple(x - y - z for x, y, z in zip(box, sR, sRp))
            if min(c3) < 0 or not (0 <= U <= W <= E <= B <= D):
                return -1e9, 0
            n0, d0, rk0 = nested5_all_L(box, D)
            n1, d1, rk1 = nested5_all_L(c1, D)
            n2, d2, rk2 = nested5_all_L(c2, D)
            n3, d3, rk3 = nested5_all_L(c3, D)
            n = n0 - n1 - n2 + n3
            d = d0 - (d1 + b * n1) - (d2 + b * n2) + (d3 + 2 * b * n3)
            if n <= 0:
                return -1e9, 0
            best_s, best_L = -1e9, 0
            for L in range(int(0.70 * D), int(0.86 * D) + 1):
                gap0 = n * A * L - d * K - N * (rk0[L] - rk1[L] - rk2[L] + rk3[L])
                if gap0 <= 0:
                    continue
                for s in range(1, b + 2):
                    sp = s - 1
                    if L - s - sp < 0:
                        break
                    gaps = n * A * L - d * K - N * (rk0[L] - rk1[L - s] - rk2[L - sp] + rk3[L - s - sp])
                    if gaps <= 0:
                        if s == 1:
                            gapp = gap0
                        else:
                            gapp = n * A * L - d * K - N * (rk0[L] - rk1[L - s + 1] - rk2[L - s + 2] + rk3[L - 2 * s + 3])
                        sf = (s - 1) + gapp / (gapp - gaps)
                        if sf > best_s:
                            best_s, best_L = sf, L
                        break
            return best_s, best_L

        # Coordinate ascent for O3
        cur3 = [int(0.29 * D), int(0.16 * D), int(0.08 * D)]
        v3, L3 = eval_o3(*cur3)
        for step in (8, 3, 1):
            improved = True
            while improved:
                improved = False
                for idx in range(3):
                    for delta in (-step, step):
                        cand = cur3[:]
                        cand[idx] += delta
                        vc, Lc = eval_o3(*cand)
                        if vc > v3 + 1e-9:
                            cur3, v3, L3 = cand, vc, Lc
                            improved = True

        # Coordinate ascent for O4
        cur4 = [int(0.27 * D), int(0.16 * D), int(0.12 * D), int(0.06 * D)]
        v4, L4 = eval_o4(*cur4)
        for step in (8, 3, 1):
            improved = True
            while improved:
                improved = False
                for idx in range(4):
                    for delta in (-step, step):
                        cand = cur4[:]
                        cand[idx] += delta
                        vc, Lc = eval_o4(*cand)
                        if vc > v4 + 1e-9:
                            cur4, v4, L4 = cand, vc, Lc
                            improved = True

        print(
            f"  {label} (D={D}): O3 = {v3:.4f} ({v3/b:.4f}*b, box={tuple(cur3)},L={L3}) | "
            f"O4_OPT = {v4:.4f} ({v4/b:.4f}*b, box={tuple(cur4)},L={L4})"
        )


if __name__ == "__main__":
    test_loss_vs_D()
    test_exact_y0_pathology_large_D()
    test_large_D_optimistic_asymptotics()
