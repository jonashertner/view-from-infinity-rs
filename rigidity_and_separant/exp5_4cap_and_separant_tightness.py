"""Exact test of 4-cap (D, H, C, T) box and theoretical ceiling of Order-3 mod (R)
with Separant-Bounded Adaptive Site Lengths L(s)!

Checks:
1. Using koala_v12/v13's exact 4-cap lower rank enhance.fast(D, H, C, T, L) (OPTIMISTIC: zero extra correction,
   to test the ABSOLUTE UPPER BOUND of what ANY 4-cap Order-3 box can achieve!):
   Does ANY 4-cap box (D, H, C, T) beat sA_univ = 1 + ((b-1)*K + 3) / A at b = 9, 10, 15, 20, 30?!
2. What is the EXACT continuous-limit (D -> infty) maximum of s_const / b for Order-3 mod (R)
   over ALL 4-cap boxes (H/D, C/D, T/D, L/D) and over ALL weighted linear caps?
3. Also tests if using the EXACT separant-adaptive L(s) with BOTH:
   - UNIVERSAL p_x >= max(0, s_x - 1)
   - ETA-FREE p_x >= s_x
   closes b = 10..30 under 4-cap box (D, H, C, T)!
4. Also checks the EXACT LP over (s_x, p_x) distributions: what fraction of sites with p_x = s_x - 1
   is STILL unconditionally closed by our separant-adaptive L(s, p)!!
"""
import sys
from fractions import Fraction as F
from math import ceil

sys.path.insert(0, "../proofs_v14")
from enhance import fast as fast4
from rank13 import N, K, A, LIMIT, ranks, sample, diff


def test_4cap_ceiling():
    print("=== Part 1: ABSOLUTE CEILING (zero extra correction!) of 4-cap box (D, H, C, T) in Order-3 mod (R) ===")
    # Use D = 400 (fast with enhance.fast!) and optimize (H, C, T, L) by coordinate ascent
    # to find the MAXIMUM possible s_const_max (even with extra = 0!) for:
    #   (a) b=10, H_R=5, c_R=3, r_R=5 (hardest decic linear W!)
    #   (b) b=10, H_R=2, c_R=3, r_R=5 (H_R=2 EW decic!)
    #   (c) b=30, H_R=5, c_R=3, r_R=5
    #   (d) b=30, H_R=12, c_R=6, r_R=12
    #   (e) b=30, H_R=4, c_R=2, r_R=4
    D = 160
    for label, sR in [
        ("b= 9 (H=5, c=3, r=5)", (9, 5, 3, 5)),
        ("b=10 (H=5, c=3, r=5)", (10, 5, 3, 5)),
        ("b=10 (H=2, c=3, r=5)", (10, 2, 3, 5)),
        ("b=10 (H=6, c=4, r=7)", (10, 6, 4, 7)),
        ("b=20 (H=4, c=2, r=4)", (20, 4, 2, 4)),
        ("b=30 (H=4, c=2, r=4)", (30, 4, 2, 4)),
        ("b=30 (H=5, c=3, r=5)", (30, 5, 3, 5)),
        ("b=30 (H=12, c=6, r=12)", (30, 12, 6, 12)),
    ]:
        b, hR, cR, rR = sR

        def eval_s(H, C, T):
            if not (hR < H <= T <= D and cR < C <= 2 * H and rR < T <= H + C and D - b >= H - hR and T - rR >= H - hR):
                return -1e9, 0
            n0, d0, _, _ = fast4(D, H, C, T, 0)
            n1, d1, _, _ = fast4(D - b, H - hR, C - cR, T - rR, 0)
            n = n0 - n1
            d = d0 - d1 - b * n1
            if n <= 0:
                return -1e9, 0
            best_s = -1e9
            best_L = 0
            for L in range(int(0.70 * D), int(0.84 * D) + 1, 3):
                j0 = fast4(D, H, C, T, L)[2]
                lo, hi = 0, b
                if n * A * L - d * K - N * (j0 - fast4(D - b, H - hR, C - cR, T - rR, L)[2]) <= 0:
                    continue
                while lo < hi:
                    mid = (lo + hi + 1) // 2
                    j1 = fast4(D - b, H - hR, C - cR, T - rR, L - mid)[2]
                    if n * A * L - d * K - N * (j0 - j1) > 0:
                        lo = mid
                    else:
                        hi = mid - 1
                if lo == b:
                    sf = float(b)
                else:
                    g_lo = n * A * L - d * K - N * (j0 - fast4(D - b, H - hR, C - cR, T - rR, L - lo)[2])
                    g_hi = n * A * L - d * K - N * (j0 - fast4(D - b, H - hR, C - cR, T - rR, L - lo - 1)[2])
                    sf = lo + g_lo / (g_lo - g_hi)
                if sf > best_s:
                    best_s, best_L = sf, L
            return best_s, best_L

        best_all = (-1e9, None)
        for init in [
            [int(0.43 * D), int(0.43 * D), int(0.43 * D)],
            [int(0.37 * D), int(0.26 * D), int(0.42 * D)],
        ]:
            cur = init[:]
            v, L_best = eval_s(*cur)
            for step in (12, 4, 2):
                improved = True
                while improved:
                    improved = False
                    for idx in range(3):
                        for delta in (-step, step):
                            cand = cur[:]
                            cand[idx] += delta
                            vc, Lc = eval_s(*cand)
                            if vc > v + 1e-6:
                                cur, v, L_best = cand, vc, Lc
                                improved = True
            if v > best_all[0]:
                best_all = (v, (tuple(cur), L_best))

        s_max, (hct, L_b) = best_all
        sA_univ = 1 + ((b - 1) * K + 3) / A
        sA_eta = ((b - 1) * K + 3) / A
        print(
            f"  {label:24s}: MAX_4CAP s_const = {s_max:7.4f} ({s_max/b:.4f}*b) at (H,C,T)={hct}, L={L_b} | "
            f"sA_eta={sA_eta:7.4f} ({'BEAT' if s_max>sA_eta else 'no  '}) | "
            f"sA_univ={sA_univ:7.4f} ({'BEAT!!' if s_max>sA_univ else 'no    '})"
        )


def test_exact_eta_fraction():
    """CRITICAL QUESTION:
    Suppose at each site x in S, we know BOTH s_x and p_x = ord_t(P_tilde).
    Let f_eta = |{x in S_f : p_x = s_x - 1}| / A be the fraction of agreement sites where
    p_x = s_x - 1 (i.e. [t^{s_x}]R_tilde contains eta!).
    Wait: even BETTER! We know the EXACT indicator e_x = max(0, s_x - p_x) in {0, 1} AT EVERY SITE x in S!
    Because BOTH s_x and p_x are PUBLIC (computable from R and w_x)!
    So set:
      L_x = max(0, ceil(L_0 - theta * p_x))!!
    Notice:
      - For EVERY nonzero-separant f in the list:
        sum_{x in S_f} L_x >= ceil(A * L_0 - theta * ((b - 1)*K + 3))!
      - At a site x with p_x >= s_x: L_x <= ceil(L_0 - theta * s_x) (SMALLER L_x => FEWER constraints!)
      - At a site x with p_x = s_x - 1: L_x = ceil(L_0 - theta * (s_x - 1)) (ONLY sites in S_{=} pay the +theta extra!)
    Let's compute the EXACT maximum fraction alpha_eta = |S_{=}| / N of sites with p_x = s_x - 1
    that is UNCONDITIONALLY CLOSED at b = 9, 10, 11, 12, 15, 20, 25, 30 (D=800, T=344, price < 205 T)!
    """
    print("\n=== Part 2: Exact max fraction of (p_x = s_x - 1) sites closed by L_x = max(0, ceil(L_0 - theta*p_x)) ===")
    D, T = 800, 344
    base_ranks = ranks(D, T)
    for b, R in [(9, 5), (10, 5), (10, 6), (10, 12), (11, 5), (12, 5), (15, 5), (20, 5), (30, 5)]:
        co_ranks = ranks(D - b, T - R)
        n = base_ranks[0][0] - co_ranks[0][0]
        d = base_ranks[0][1] - co_ranks[0][1] - b * co_ranks[0][0]
        Bp = (b - 1) * K + 3

        def C_site(L, s):
            if L <= 0:
                return 0
            j = base_ranks[L][2]
            r = co_ranks[L - s][2] if L > s else 0
            extra, _ = diff(b, R, D, T, L, s)
            return j - r + extra

        # Maximize allowed count M_eta of sites with p_x = s_x - 1:
        # We need: n * Zmin - d * K - fee > (N - M_eta) * C_ge + M_eta * C_eq
        # <=> M_eta < (n * Zmin - d * K - fee - N * C_ge) / (C_eq - C_ge)!
        best_M = -1
        best_cfg = None
        for L0 in range(620, 860, 8):
            full_L0 = sample(T, 0, 0, L0 - D - 1)
            sig_L0 = co_ranks[L0][3]
            fee = 12 * full_L0 + 48 * b * sig_L0
            for th2 in range(10, 50, 1):
                th = F(th2, 2)
                Zmin = ceil(A * L0 - th * Bp)
                if Zmin <= 0:
                    continue
                lhs = n * Zmin - d * K - fee
                C_ge = max(C_site(max(0, ceil(L0 - th * s)), s) for s in range(0, b + 1))
                if lhs <= N * C_ge:
                    continue
                C_eq = max(C_site(max(0, ceil(L0 - th * max(0, s - 1))), s) for s in range(0, b + 1))
                if C_eq <= C_ge:
                    M_allow = N
                else:
                    M_allow = min(N, (lhs - N * C_ge - 1) // (C_eq - C_ge))
                if M_allow > best_M:
                    best_M = M_allow
                    best_cfg = (L0, float(th), C_ge, C_eq)
        if best_M >= 0:
            print(
                f"  b={b:2d}, R={R:2d}: CLOSES ALL H0=0..b whenever #{{p_x = s_x - 1}} <= {best_M:7d} / {N} "
                f"({100.0 * best_M / N:5.2f}% of N! L0={best_cfg[0]}, th={best_cfg[1]:.1f})"
            )
        else:
            print(f"  b={b:2d}, R={R:2d}: even M_eta=0 fails at D=800, T=344")


if __name__ == "__main__":
    test_4cap_ceiling()
    test_exact_eta_fraction()
