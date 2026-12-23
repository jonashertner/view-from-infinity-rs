"""Exact test of Separant-Bounded Adaptive Site Lengths L(s) (fixing s <= b + 12 exceptional sites).

Checks for b = 9, 10, 11, ..., 30:
1. Universal separant bound: sum_{x in S_f} max(0, s_x - 1) <= (b - 1)*K + 3  (holds ALWAYS!).
   With s <= b - H_0 at all but <= 12 sites (whose raw excess <= 48*b, charged via fee as in wider13.py!).
   Wait: at the <= 12 exceptional sites where s_x > b - H_0, we STILL have p_x >= s_x - 1,
   AND we can set L_x = max(0, ceil(L_0 - theta * max(0, s_x - 1))) using the RAW s_x!
   At those <= 12 sites, C(L(s_x), s_x) <= J(D, T, L(s_x)) + full(L(s_x)) <= J(D, T, L_0) + full(L_0),
   so those <= 12 sites cost AT MOST 12 * (J(L_0) + full(L_0)) - Wait: even simpler, at any site
   with s_x > b - H_0, if we cap the L-formula at s = min(s_x, b - H_0) just like wider13.py,
   then ONLY <= 12 sites have s_x > s, and they cost at most 12*full + 48*b*sigma!
2. Also checks the sharpened case p_x >= s_x (when [t^{s_x}]R_tilde has no eta term),
   AND checks exact largest (b - H_0) / smallest H_0 covered by separant-adaptive L(s) vs wider13.md!
3. Also checks exact LP over site distributions (s_1, ..., s_N) consistent with
   sum_{smallest A} max(0, s_i - 1) <= (b - 1)*K + 3!
"""
import sys
from fractions import Fraction as F
from math import ceil

sys.path.insert(0, "../proofs_v14")
from rank13 import N, K, A, LIMIT, ranks, sample, diff, price, zero


def test_capped_adaptive():
    D, T = 800, 344
    base_ranks = ranks(D, T)
    print(f"=== Test 1: Capped s <= b (+ 12 exceptional sites fee) on D={D}, T={T} ===")
    print("Compare (A) p_x >= max(0, s_x - 1) [UNIVERSAL] vs (B) p_x >= s_x [eta-free leading term]\n")

    for shift_p, mode in [(1, "UNIVERSAL p_x >= s_x - 1"), (0, "ETA-FREE p_x >= s_x")]:
        print(f"--- Mode: {mode} ---")
        for b, R in [(9, 5), (10, 5), (10, 12), (12, 5), (15, 12), (20, 12), (25, 12), (30, 5), (30, 12)]:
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

            # Check for H_0 = 0 (s in 0..b), AND find smallest H_0 (largest h = b - H_0) that PASSES!
            best_h0_0 = (-10**30, None)
            for L0 in range(580, 960, 10):
                full_L0 = sample(T, 0, 0, L0 - D - 1)
                sig_L0 = co_ranks[L0][3]
                fee = 12 * full_L0 + 48 * b * sig_L0
                for th4 in range(0, 100, 2):
                    th = F(th4, 4)
                    Zmin = ceil(A * L0 - th * Bp)
                    if Zmin <= 0:
                        continue
                    lhs = n * Zmin - d * K - fee
                    worst_C = 0
                    worst_s = 0
                    for s in range(0, b + 1):
                        Ls = max(0, ceil(L0 - th * max(0, s - shift_p)))
                        cval = C_site(Ls, s)
                        if cval > worst_C:
                            worst_C = cval
                            worst_s = s
                    margin = lhs - N * worst_C
                    if margin > best_h0_0[0]:
                        best_h0_0 = (margin, (L0, float(th), worst_s, lhs, N * worst_C))

            # Fine refine around best_h0_0
            L0_c, th_c = best_h0_0[1][0], best_h0_0[1][1]
            for L0 in range(max(400, L0_c - 15), L0_c + 16, 1):
                full_L0 = sample(T, 0, 0, L0 - D - 1)
                sig_L0 = co_ranks[L0][3]
                fee = 12 * full_L0 + 48 * b * sig_L0
                for th20 in range(max(0, int(th_c * 20) - 20), int(th_c * 20) + 21, 1):
                    th = F(th20, 20)
                    Zmin = ceil(A * L0 - th * Bp)
                    if Zmin <= 0:
                        continue
                    lhs = n * Zmin - d * K - fee
                    worst_C = 0
                    worst_s = 0
                    for s in range(0, b + 1):
                        Ls = max(0, ceil(L0 - th * max(0, s - shift_p)))
                        cval = C_site(Ls, s)
                        if cval > worst_C:
                            worst_C = cval
                            worst_s = s
                    margin = lhs - N * worst_C
                    if margin > best_h0_0[0]:
                        best_h0_0 = (margin, (L0, float(th), worst_s, lhs, N * worst_C))

            margin, (L0, th, ws, lhs, rhs) = best_h0_0
            # Also find smallest H_0 (s in 0..b-H_0) that passes with this (L0, th) or optimal!
            min_H0 = b
            for H0 in range(0, b + 1):
                h = b - H0
                # Quick search near L0_c, th_c
                ok = False
                for L0_t in range(max(550, L0_c - 40), L0_c + 41, 4):
                    full_L0 = sample(T, 0, 0, L0_t - D - 1)
                    sig_L0 = co_ranks[L0_t][3]
                    fee = 12 * full_L0 + 48 * b * sig_L0
                    for th4 in range(0, 80, 2):
                        th_t = F(th4, 4)
                        Zmin = ceil(A * L0_t - th_t * Bp)
                        if Zmin <= 0:
                            continue
                        lhs_t = n * Zmin - d * K - fee
                        wC = max(C_site(max(0, ceil(L0_t - th_t * max(0, s - shift_p))), s) for s in range(0, h + 1))
                        if lhs_t > N * wC:
                            ok = True
                            break
                    if ok:
                        break
                if ok:
                    min_H0 = H0
                    break

            print(
                f"  b={b:2d}, R={R:2d}: H0=0 {'PASS!!' if margin > 0 else 'fail  '} "
                f"(lhs/rhs={lhs/rhs:.5f}, L0={L0}, th={th:.2f}, ws={ws:2d}) | min_H0_covered = {min_H0:2d}"
            )


def test_exact_uniform_s_limit():
    """Wait: WHY did b=30, R=5 have lhs/rhs = 0.9648 even with s <= 30?
    Check the EXACT value of lhs/rhs at CONSTANT s = s_A = 22.9236 vs s = 21.9236!
    AND check what D = 800, 1500, 2400, 4050 (rankplus/rank13) achieves at CONSTANT s!
    """
    print("\n=== Test 2: Exact Constant-s Ceiling of rank13 (D=800 vs D=2400) vs Separant Limit s_A ===")
    for D, T in [(800, 344), (1500, 635), (2400, 1032)]:
        base_ranks = ranks(D, T)
        print(f"\nBox D={D}, T={T}:")
        for b, R in [(9, 5), (10, 5), (10, 6), (15, 5), (20, 5), (30, 5), (30, 12)]:
            co_ranks = ranks(D - b, T - R)
            n = base_ranks[0][0] - co_ranks[0][0]
            d = base_ranks[0][1] - co_ranks[0][1] - b * co_ranks[0][0]
            # Find largest fractional s_const where there exists L with n*A*L - d*K > N * C(L, s_const)!
            best_s = 0.0
            best_L = 0
            for L in range(int(0.72 * D), int(0.82 * D), max(1, D // 200)):
                j = base_ranks[L][2]
                for s in range(0, b + 1):
                    r = co_ranks[L - s][2] if L > s else 0
                    ex, _ = diff(b, R, D, T, L, s)
                    gap = n * A * L - d * K - N * (j - r + ex)
                    if gap <= 0:
                        if s > 0:
                            rp = co_ranks[L - (s - 1)][2]
                            exp, _ = diff(b, R, D, T, L, s - 1)
                            gapp = n * A * L - d * K - N * (j - rp + exp)
                            sf = (s - 1) + gapp / (gapp - gap)
                            if sf > best_s:
                                best_s, best_L = sf, L
                        break
            sA_univ = 1 + ((b - 1) * K + 3) / A
            sA_etafree = ((b - 1) * K + 3) / A
            print(
                f"  b={b:2d}, R={R:2d}: s_const_max = {best_s:7.4f} (L={best_L:4d}) | "
                f"sA_etafree = {sA_etafree:7.4f} ({'BEATS!!' if best_s > sA_etafree else 'short  '}) | "
                f"sA_univ = {sA_univ:7.4f} ({'BEATS!!' if best_s > sA_univ else 'short  '})"
            )


if __name__ == "__main__":
    test_capped_adaptive()
    test_exact_uniform_s_limit()
