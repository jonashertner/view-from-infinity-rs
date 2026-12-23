"""TEST IF OPTIMAL 2-CAP / 4-CAP BOX AT D=800..1500 CROSSES UNIVERSAL sA_univ FOR r=4,5 THROUGH b=30!

Wait: in task-110 at D=160 (where b/D = 30/160 = 18.75%!), b=30 r=4 ALREADY reached 22.5142
(only 0.41 below sA_univ = 22.9236!) by using T/D ~ 0.60 instead of wider13's T/D = 0.43!
Let's test D = 800, 1200, 1500 with OPTIMAL T/D (using fast exact rank13.ranks + exact paired diff!)
for b = 20..30 at r = 4, 5, 6, 12, AND check the exact weighted price vs LIMIT = 269.65 T!
"""
import sys
from fractions import Fraction as F
from math import ceil

sys.path.insert(0, "../proofs_v14")
from rank13 import N, K, A, LIMIT, ranks, sample, diff, price, zero
from wider13 import cost as wider_cost


def test_optimal_T_for_r4_r5():
    print("=== Optimizing T/D in exact rank13 (2-cap paired!) for b = 10..30, R = 4, 5, 6, 12 ===")
    print("Goal: Check if s_const_max AND exact separant-adaptive L(s) beat UNIVERSAL sA_univ = 1 + ((b-1)K+3)/A!\n")

    # Check BOTH A = 178469 (71.00) and A = 178808 (70.65)!
    for D in (800, 1200):
        print(f"--- D = {D} ---")
        for b, R in [(10, 4), (10, 5), (20, 4), (21, 4), (25, 4), (30, 4), (30, 5), (30, 6), (30, 12)]:
            best_s = 0.0
            best_info = None
            # Scan T from 0.35*D to 0.72*D!
            for T in range(int(0.35 * D), int(0.72 * D) + 1, max(10, D // 40)):
                if D < T + 2 * b + 2:
                    continue
                # Check weighted price FIRST (must be < LIMIT!)
                wprice = min(wider_cost(b, R, a, D, T) for a in range(10))
                base = ranks(D, T)
                co = ranks(D - b, T - R)
                n = base[0][0] - co[0][0]
                d = base[0][1] - co[0][1] - b * co[0][0]
                if n <= 0:
                    continue
                for L in range(int(0.65 * D), int(0.84 * D) + 1, max(5, D // 120)):
                    j = base[L][2]
                    # Check gap at s = 0
                    # Use rank13.diff (valid for R >= 5; for R == 4 use wider13.shift!)
                    u, z = divmod(R, 2)
                    full = sample(T, 0, 0, L - D - 1)
                    # Binary search s in 0..b
                    def C_val(s):
                        r_co = co[L - s][2] if L > s else 0
                        dd = max(0, b - u + z - s)
                        ex = full - sample(T, u, z, L - D - 1 + dd) + sample(T, u, z, L - T - b)
                        return j - r_co + ex

                    if n * A * L - d * K - N * C_val(0) <= 0:
                        continue
                    lo, hi = 0, b
                    while lo < hi:
                        mid = (lo + hi + 1) // 2
                        if n * A * L - d * K - N * C_val(mid) > 0:
                            lo = mid
                        else:
                            hi = mid - 1
                    if lo == b:
                        sf = float(b)
                    else:
                        g0 = n * A * L - d * K - N * C_val(lo)
                        g1 = n * A * L - d * K - N * C_val(lo + 1)
                        sf = lo + g0 / (g0 - g1)
                    if sf > best_s:
                        best_s = sf
                        best_info = (T, L, wprice)

            sA_eta = ((b - 1) * K + 3) / A
            sA_univ = 1 + sA_eta
            T_b, L_b, wp_b = best_info
            print(
                f"  b={b:2d}, R={R:2d}: s_const_max = {best_s:7.4f} (T={T_b:4d}, L={L_b:4d}, price={wp_b/1e15:6.2f}T {'<LIM' if wp_b<LIMIT else '>LIM'}) | "
                f"sA_eta={sA_eta:7.4f} ({'BEAT' if best_s>sA_eta else 'no  '}) | "
                f"sA_univ={sA_univ:7.4f} ({'BEAT!!' if best_s>sA_univ else 'no    '})"
            )


def test_exact_adaptive_b30_r4():
    """Wait: if b=30, R=4 beats sA_univ (or gets super close!), run the EXACT
    integer separant-adaptive L(s) verifier (with 12 exceptional sites fee) on b=21..30, R=4!"""
    print("\n=== EXACT Integer Separant-Adaptive L(s) Test for b=21..30, R=4 (UNIVERSAL p_x >= s_x - 1!) ===")
    D = 800
    for b in (21, 25, 30):
        R = 4
        u, z = divmod(R, 2)
        Bp = (b - 1) * K + 3
        best_res = (-10**30, None)
        for T in range(380, 560, 20):
            if D < T + 2 * b + 2:
                continue
            wprice = min(wider_cost(b, R, a, D, T) for a in range(10))
            if wprice >= LIMIT:
                continue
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

            for L0 in range(620, 860, 10):
                full_L0 = sample(T, 0, 0, L0 - D - 1)
                sig_L0 = co[L0][3]
                fee = 12 * full_L0 + 48 * b * sig_L0
                for th2 in range(10, 45, 2):
                    th = F(th2, 2)
                    Zmin = ceil(A * L0 - th * Bp)
                    if Zmin <= 0:
                        continue
                    lhs = n * Zmin - d * K - fee
                    wC = max(C_site(max(0, ceil(L0 - th * max(0, s - 1))), s) for s in range(0, b + 1))
                    margin = lhs - N * wC
                    if margin > best_res[0]:
                        best_res = (margin, (T, L0, float(th), lhs, N * wC, wprice))
        margin, (Tb, L0b, thb, lhs, rhs, wp) = best_res
        print(
            f"  b={b:2d}, R=4 (D={D}, T={Tb}, price={wp/1e15:.2f}T): "
            f"{'UNCONDITIONAL PASS!!' if margin > 0 else 'fail                '} | "
            f"L0={L0b}, th={thb:.1f}, lhs/rhs={lhs/rhs:.5f}"
        )


if __name__ == "__main__":
    test_optimal_T_for_r4_r5()
    test_exact_adaptive_b30_r4()
