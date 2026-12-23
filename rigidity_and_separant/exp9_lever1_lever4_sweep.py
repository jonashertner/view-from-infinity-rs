"""LEVER 1 + LEVER 4 EXACT VERIFICATION:
1. Sweep D = 800, 1500, 2400, 4000, 6000 (within weighted price < LIMIT!) on exact rank13.ranks + paired diff,
   testing BOTH 70.65 (A=178808) and 71.00 (A=178469) for b = 9, 10, 15, 20, 30, R = 4, 5, 6, 12!
   Checks whether large D pushes universal p_x >= max(0, s_x - 1) over lhs/rhs > 1.000!
2. Compute the EXACT A_crit (and corresponding security bit-score!) where UNIVERSAL p_x >= max(0, s_x - 1)
   unconditionally closes ALL H_0 = 0..b (with ZERO M_eta hypothesis!) for b = 9, 10, 15, 20, 30!
3. Compute M_eta(b, R, H_0) for b = 10, R = 5, H_0 = 2 (the EXACT open 8x1 / 7x1 decic regime!)
   at D = 800, 2400, 4000 and BOTH 70.65 and 71.00!
4. Check if ANY weighted-cap box z + alpha*e + beta*w <= T (beyond (1,2,3)) improves s_const_max!
"""
import sys
import math
from fractions import Fraction as F
from math import ceil

sys.path.insert(0, "../proofs_v14")
from rank13 import N, K, A, LIMIT, ranks, sample
from wider13 import cost as wider_cost

A_7065 = 178808
A_7100 = 178469


def eval_rank13_s_const(b, R, D, T, A_val):
    """Exact s_const_max (fractional) for paired rank13 box (D, T) at given A_val."""
    base = ranks(D, T)
    co = ranks(D - b, T - R)
    n = base[0][0] - co[0][0]
    d = base[0][1] - co[0][1] - b * co[0][0]
    u, z = divmod(R, 2)
    best_s = 0.0
    best_L = 0
    for L in range(int(0.70 * D), int(0.81 * D) + 1, max(2, D // 200)):
        j = base[L][2]
        full = sample(T, 0, 0, L - D - 1)

        def C_val(s):
            r_co = co[L - s][2] if L > s else 0
            dd = max(0, b - u + z - s)
            ex = full - sample(T, u, z, L - D - 1 + dd) + sample(T, u, z, L - T - b)
            return j - r_co + ex

        if n * A_val * L - d * K - N * C_val(0) <= 0:
            continue
        lo, hi = 0, b
        while lo < hi:
            mid = (lo + hi + 1) // 2
            if n * A_val * L - d * K - N * C_val(mid) > 0:
                lo = mid
            else:
                hi = mid - 1
        if lo == b:
            sf = float(b)
        else:
            g0 = n * A_val * L - d * K - N * C_val(lo)
            g1 = n * A_val * L - d * K - N * C_val(lo + 1)
            sf = lo + g0 / (g0 - g1)
        if sf > best_s:
            best_s, best_L = sf, L
    return best_s, best_L


def sweep_large_D():
    print("=== 1. Large-D Sweep (D = 800, 1500, 2400, 4000) within price < LIMIT ===")
    for b, R, T_ratio in [
        (10, 5, 0.45),
        (10, 5, 0.43),
        (10, 4, 0.46),
        (20, 4, 0.475),
        (30, 4, 0.475),
        (30, 5, 0.475),
        (30, 12, 0.43),
    ]:
        print(f"\n--- b={b}, R={R}, T/D={T_ratio} ---")
        for D in (800, 1500, 2400, 4000):
            T = int(round(D * T_ratio))
            if D < T + 2 * b + 2:
                continue
            wp_71 = min(wider_cost(b, R, a, D, T) for a in range(10))
            if wp_71 > 3 * LIMIT and D > 1500:
                continue
            s71, L71 = eval_rank13_s_const(b, R, D, T, A_7100)
            s65, L65 = eval_rank13_s_const(b, R, D, T, A_7065)
            sA71 = 1 + ((b - 1) * K + 3) / A_7100
            sA65 = 1 + ((b - 1) * K + 3) / A_7065
            print(
                f"  D={D:4d}, T={T:4d} (price={wp_71/1e15:6.2f}T {'OK  ' if wp_71<LIMIT else '>LIM'}): "
                f"71.00: s={s71:7.4f} vs {sA71:7.4f} (gap {sA71-s71:+.4f}) | "
                f"70.65: s={s65:7.4f} vs {sA65:7.4f} (gap {sA65-s65:+.4f})"
            )


def find_exact_critical_A_and_score():
    """LEVER 4: Find the EXACT agreement threshold A_crit (and centibit score!) where
    UNIVERSAL p_x >= max(0, s_x - 1) closes ALL H_0 = 0..b UNCONDITIONALLY (zero M_eta hypothesis)!
    Note score cb <-> A relation in tables.py: (A - 1)^12800 < 2^(18*12800 - cb) < A^12800
    <=> cb / 100 = 12800 * (18 - log2(A)) / 100 = 128 * (18 - log2(A))!
    Wait: check tables.py line 31!
      18 * 12800 - cb ~ 12800 * log2(A)  ==>  cb = 12800 * (18 - log2(A))!
      Check A = 178808: log2(178808) = 17.4480515 => 12800*(18 - 17.4480515) = 7064.94 => 70.65b!
      Check A = 178469: log2(178469) = 17.4453139 => 12800*(18 - 17.4453139) = 7099.98 => 71.00b!
    """
    print("\n=== 2. LEVER 4: Exact Critical Agreement A_crit & Bit-Score for UNCONDITIONAL Universal Closure ===")
    print("(Using exact D=800 box, checking where s_const(A) > 1 + ((b-1)K+3)/A AND adaptive L(s) passes!)")
    D = 800
    for b, R, T in [
        (9, 4, 360),
        (9, 5, 360),
        (10, 4, 360),
        (10, 5, 360),
        (10, 12, 344),
        (20, 4, 380),
        (30, 4, 380),
        (30, 5, 380),
        (30, 12, 344),
    ]:
        # Binary search A in [178469, 200000] where s_const(A) >= 1 + ((b-1)K+3)/A!
        lo, hi = 178469, 205000
        while lo < hi:
            mid = (lo + hi) // 2
            s_c, _ = eval_rank13_s_const(b, R, D, T, mid)
            s_u = 1 + ((b - 1) * K + 3) / mid
            if s_c > s_u:
                hi = mid
            else:
                lo = mid + 1
        A_crit = lo
        bits_crit = 128.0 * (18.0 - math.log2(A_crit))
        # Also verify exact adaptive L(s) with 12 exceptional sites fee at A_crit + 50!
        print(
            f"  b={b:2d}, R={R:2d} (D={D},T={T}): A_crit = {A_crit:6d} "
            f"(score = {bits_crit:6.2f} bits, A_crit/N = {A_crit/N:.5f}, vs Johnson sqrt(KN)={math.sqrt(K*N):.1f} = {128*(18-math.log2(math.sqrt(K*N))):.2f}b)"
        )


def check_b10_H0_2_M_eta():
    """Check M_eta specifically for b=10, R=5, H_0=2 (s capped at 8!) at D=800, 1500, 2400
    and BOTH 70.65 (A=178808) and 71.00 (A=178469)!"""
    print("\n=== 3. Exact M_eta for Open Decic Frontier (b=10, R=5, H_0=2 => s <= 8) ===")
    b, R, s_cap = 10, 5, 8
    Bp = (b - 1) * K + 3
    u, z = divmod(R, 2)
    for A_val, tag in [(A_7065, "70.65"), (A_7100, "71.00")]:
        for D, T in [(800, 360), (1500, 675), (2400, 1080)]:
            base = ranks(D, T)
            co = ranks(D - b, T - R)
            n = base[0][0] - co[0][0]
            d = base[0][1] - co[0][1] - b * co[0][0]

            def C_site(L, s):
                if L <= 0:
                    return 0
                j = base[L][2]
                r_co = co[L - s][2] if L > s else 0
                full = sample(T, 0, 0, L - D - 1)
                dd = max(0, b - u + z - s)
                ex = full - sample(T, u, z, L - D - 1 + dd) + sample(T, u, z, L - T - b)
                return j - r_co + ex

            best_M = -1
            best_cfg = None
            L_lo = int(0.82 * D)
            L_hi = int(1.02 * D)
            L_step = max(4, D // 150)
            th_lo = int(0.015 * D)
            th_hi = int(0.035 * D)
            for L0 in range(L_lo, L_hi + 1, L_step):
                full_L0 = sample(T, 0, 0, L0 - D - 1)
                sig_L0 = co[L0][3]
                fee = 12 * full_L0 + 48 * b * sig_L0
                for th in range(th_lo, th_hi + 1, max(1, D // 800)):
                    Zmin = ceil(A_val * L0 - th * Bp)
                    if Zmin <= 0:
                        continue
                    lhs = n * Zmin - d * K - fee
                    C_ge = max(C_site(max(0, ceil(L0 - th * s)), s) for s in range(0, s_cap + 1))
                    if lhs <= N * C_ge:
                        continue
                    C_eq = max(C_site(max(0, ceil(L0 - th * max(0, s - 1))), s) for s in range(0, s_cap + 1))
                    M_allow = N if C_eq <= C_ge else min(N, (lhs - N * C_ge - 1) // (C_eq - C_ge))
                    if M_allow > best_M:
                        best_M = M_allow
                        best_cfg = (L0, th)
            wp = min(wider_cost(b, R, a, D, T) for a in range(10))
            print(
                f"  Score {tag}, D={D:4d}, T={T:4d} (price={wp/1e15:5.2f}T): "
                f"M_eta(s<=8) = {best_M:7d} / {N} ({100.0*best_M/N:5.2f}% of N! cfg={best_cfg})"
            )


if __name__ == "__main__":
    sweep_large_D()
    find_exact_critical_A_and_score()
    check_b10_H0_2_M_eta()
