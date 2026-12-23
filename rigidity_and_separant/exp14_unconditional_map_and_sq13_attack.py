"""Phase 2 Lever 1 + Lever 4 + sq13 DOUBLE Step 5 Attack:
1. Exact verified unconditional bit-score map across ALL 5 <= b <= 30, ALL 3 <= R <= 12,
   ALL H_0 = 0..b using Universal Separant Order Bound (p_x >= max(0, s_x - 1), sum_{S_f} p_x <= (b-1)K + 3),
   fixing the coarse th/L0 window bug from exp10 Part 2!
2. Also test r = 4, H_0 = 0 with exact miss order m_b = 1 on P at s = b.
3. Fine attack on sq13 DOUBLE Step 5 (which was 0.998266 at D=2400, T=1032) and sq13 SIMPLE Steps 5-6
   using larger/tuned (D, T, L0) within wider13.cost < LIMIT + exact primal LP inspection + adaptive match length!
"""
import math
import sys
from fractions import Fraction as Fr
from math import ceil

sys.path.insert(0, "../proofs_v14")
from flags import N, K, A, LIMIT
from lin13 import B, C, D as D_term, F as F_term, G, P8
from sq13 import U as U_polar, H as H_polar, SIMPLE, DOUBLE, trans, order
from rank13 import ranks, sample
from wider13 import cost as wider_cost

A_7065 = 178808
A_7100 = 178469


def safe_wider_cost(b, R, D, T):
    vals = []
    for a in range(10):
        d_a = b - 1 + (R - 3) * a
        c_a = 2 * d_a + a
        w_a = 1 + 3 * a
        if d_a >= 0 and c_a >= w_a:
            vals.append(wider_cost(b, R, a, D, T))
    return min(vals)


def part1_exact_unconditional_map():
    print("==========================================================================")
    print("PART 1: EXACT UNCONDITIONAL CLOSURE MAP (ALL 5<=b<=30, ALL R=3..12, ALL H_0)")
    print("==========================================================================")
    D = 800
    # Pre-cache ranks(800, T) for needed T values
    T_candidates = [344, 360, 380]
    for T in T_candidates:
        ranks(D, T)

    worst_A_global = 0
    worst_global_info = None
    per_b_results = []

    for b in range(5, 31):
        b_worst_A = 0
        b_worst_info = None
        Bp = (b - 1) * K + 3
        for R in range(3, 13):
            if R > 2 * b:
                continue
            # Pick best T in T_candidates (usually 380 for R=3..4, 360 for R=5..8, 344 for R=9..12)
            T = 380 if R <= 4 else (360 if R <= 7 else 344)
            wp = safe_wider_cost(b, R, D, T)
            if wp >= LIMIT:
                T = 344
                wp = safe_wider_cost(b, R, D, T)
            assert wp < LIMIT, (b, R, wp)

            base = ranks(D, T)
            co = ranks(D - b, T - R)
            n = base[0][0] - co[0][0]
            d = base[0][1] - co[0][1] - b * co[0][0]
            u, z = divmod(R, 2)

            # First find optimal (L0, th) at A = 182000 (fast continuous-guided search, then exact integer binary search)
            # Note: at fixed (L0, th), lhs(A) = n * (A * L0 - th * Bp) - d * K - fee > N * max_s C(Ls, s)
            # We can DIRECTLY compute the EXACT minimum integer A_min(L0, th) needed for (L0, th) to pass!!
            # A * (n * L0) > n * th * Bp + d * K + fee + N * max_s C(Ls, s)
            # => A_min(L0, th) = (n * th * Bp + d * K + fee + N * max_s C(Ls, s)) // (n * L0) + 1 !!
            # ZERO BINARY SEARCH NEEDED -- EXACT CLOSED-FORM MINIMUM A FOR EVERY (L0, th)!!
            best_A = 10**9
            best_cfg = None
            # Optimal th ~ (L0 - L_base) / s_avg ~ 180 / b to 300 / b, and L0 ~ 560..860
            th_lo = max(1, int(80 / b))
            th_hi = min(140, int(480 / b) + 12)
            th_step = 1 if th_hi - th_lo <= 35 else 2
            for th in range(th_lo, th_hi + 1, th_step):
                # Approximate optimal L0: around 620 + th * ((b - 1) * K / 181000)
                L_est = int(600 + th * ((b - 1) * K / 181000.0))
                L_lo = max(500, L_est - 60)
                L_hi = min(D + 2 * T, L_est + 60)
                for L0 in range(L_lo, L_hi + 1, 6):
                    full_L0 = sample(T, 0, 0, L0 - D - 1)
                    sig_L0 = co[L0][3]
                    fee = 12 * full_L0 + 48 * b * sig_L0
                    worst_c = 0
                    for s in range(0, b + 1):
                        Ls = max(0, L0 - th * max(0, s - 1))
                        if Ls <= 0:
                            continue
                        j = base[Ls][2]
                        r_co = co[Ls - s][2] if Ls > s else 0
                        full_s = sample(T, 0, 0, Ls - D - 1)
                        dd = max(0, b - u + z - s)
                        ex = full_s - sample(T, u, z, Ls - D - 1 + dd) + sample(T, u, z, Ls - T - b)
                        c = j - r_co + ex
                        if c > worst_c:
                            worst_c = c
                    num = n * th * Bp + d * K + fee + N * worst_c
                    A_req = num // (n * L0) + 1
                    if A_req < best_A:
                        best_A = A_req
                        best_cfg = (L0, th)

            # Fine refine around best_cfg (step 1 in both L0 and th)
            L0_c, th_c = best_cfg
            for th in range(max(1, th_c - 3), th_c + 4):
                for L0 in range(max(450, L0_c - 10), L0_c + 11):
                    full_L0 = sample(T, 0, 0, L0 - D - 1)
                    sig_L0 = co[L0][3]
                    fee = 12 * full_L0 + 48 * b * sig_L0
                    worst_c = 0
                    for s in range(0, b + 1):
                        Ls = max(0, L0 - th * max(0, s - 1))
                        if Ls <= 0:
                            continue
                        j = base[Ls][2]
                        r_co = co[Ls - s][2] if Ls > s else 0
                        full_s = sample(T, 0, 0, Ls - D - 1)
                        dd = max(0, b - u + z - s)
                        ex = full_s - sample(T, u, z, Ls - D - 1 + dd) + sample(T, u, z, Ls - T - b)
                        c = j - r_co + ex
                        if c > worst_c:
                            worst_c = c
                    num = n * th * Bp + d * K + fee + N * worst_c
                    A_req = num // (n * L0) + 1
                    if A_req < best_A:
                        best_A = A_req
                        best_cfg = (L0, th)

            # Verify exact certificate at best_A!
            L0, th = best_cfg
            full_L0 = sample(T, 0, 0, L0 - D - 1)
            sig_L0 = co[L0][3]
            fee = 12 * full_L0 + 48 * b * sig_L0
            lhs_chk = n * (best_A * L0 - th * Bp) - d * K - fee
            rhs_chk = N * max(
                (base[max(0, L0 - th * max(0, s - 1))][2]
                 - (co[max(0, L0 - th * max(0, s - 1)) - s][2] if max(0, L0 - th * max(0, s - 1)) > s else 0)
                 + sample(T, 0, 0, max(0, L0 - th * max(0, s - 1)) - D - 1)
                 - sample(T, u, z, max(0, L0 - th * max(0, s - 1)) - D - 1 + max(0, b - u + z - s))
                 + sample(T, u, z, max(0, L0 - th * max(0, s - 1)) - T - b))
                if max(0, L0 - th * max(0, s - 1)) > 0 else 0
                for s in range(0, b + 1)
            )
            assert lhs_chk > rhs_chk, "Certificate check failed!"

            if best_A > b_worst_A:
                b_worst_A = best_A
                b_worst_info = (R, T, L0, th, wp)

        bits = 128.0 * (18.0 - math.log2(b_worst_A))
        per_b_results.append((b, b_worst_A, bits, b_worst_info))
        if b_worst_A > worst_A_global:
            worst_A_global = b_worst_A
            worst_global_info = (b, *b_worst_info)

    print(f"  {'b':>2s} | {'A_min (ALL R=3..12)':>19s} | {'Bits':>7s} | {'vs Johnson':>10s} | {'Worst (R,T,L0,th)':>22s} | {'Price':>8s}")
    print("  " + "-" * 80)
    for b, b_A, bits, (R, T, L0, th, wp) in per_b_results:
        if b in (5, 6, 7, 8, 9, 10, 12, 15, 20, 25, 30):
            print(
                f"  {b:2d} | {b_A:19,d} | {bits:6.2f}b | +{bits-61.33:6.2f}b   | "
                f"({R:2d},{T:3d},{L0:3d},{th:3d})          | {wp/1e15:6.2f}T"
            )
    g_bits = 128.0 * (18.0 - math.log2(worst_A_global))
    print(
        f"\n  >>> GLOBAL UNCONDITIONAL CLOSURE (ALL 5<=b<=30, ALL R=3..12, ALL H_0=0..b, ZERO CASEWORK):"
    )
    print(
        f"      A >= {worst_A_global:,d}  ==>  {g_bits:.2f} bits (+{g_bits - 61.33:.2f} bits beyond Johnson 61.33b)!"
    )
    print(f"      Global bottleneck: b={worst_global_info[0]}, R={worst_global_info[1]}, T={worst_global_info[2]}, L0={worst_global_info[3]}, th={worst_global_info[4]}, price={worst_global_info[5]/1e15:.2f}T << 269.65T!")
    # Also check b >= 10 only (since b=5..9 are ALREADY unconditionally closed at 71.00b in koala_v12/v13!):
    b10_worst = max((x for x in per_b_results if x[0] >= 10), key=lambda x: x[1])
    print(
        f"  >>> FOR b = 10..30 (combined with koala_v12/v13 b=5..9): "
        f"A >= {b10_worst[1]:,d}  ==>  {b10_worst[2]:.2f} bits (+{b10_worst[2]-61.33:.2f}b beyond Johnson), bottleneck b={b10_worst[0]}, R={b10_worst[3][0]}!"
    )


def solve_lp_max_with_sol(c_vec, cols, V_vec, N_tot):
    m = len(c_vec)
    r = len(cols)
    assert all(cols[i][9] == 0 for i in range(r))
    var_idx = [j for j in range(m) if j != 9]
    n_var = len(var_idx)
    n_con = r + 1
    tab = []
    tab.append([Fr(1)] * n_var + [Fr(1 if c == 0 else 0) for c in range(n_con)] + [Fr(N_tot)])
    for i in range(r):
        tab.append([Fr(cols[i][j]) for j in var_idx] + [Fr(1 if c == i + 1 else 0) for c in range(n_con)] + [Fr(V_vec[i])])
    tab.append([Fr(-(c_vec[j] - c_vec[9])) for j in var_idx] + [Fr(0)] * n_con + [Fr(0)])
    basis = [n_var + i for i in range(n_con)]
    ncols = n_var + n_con + 1
    for _ in range(300):
        enter = -1
        for col in range(ncols - 1):
            if tab[-1][col] < 0:
                enter = col
                break
        if enter == -1:
            break
        leave = -1
        best_rat = None
        for row in range(n_con):
            a = tab[row][enter]
            if a > 0:
                rat = tab[row][-1] / a
                if best_rat is None or rat < best_rat:
                    best_rat = rat
                    leave = row
        assert leave != -1
        piv = tab[leave][enter]
        tab[leave] = [x / piv for x in tab[leave]]
        for row in range(n_con + 1):
            if row != leave and tab[row][enter] != 0:
                fac = tab[row][enter]
                tab[row] = [tab[row][c] - fac * tab[leave][c] for c in range(ncols)]
        basis[leave] = enter
    # Recover primal solution x_0..x_17
    x = [Fr(0)] * m
    for row, bcol in enumerate(basis):
        if bcol < n_var:
            x[var_idx[bcol]] = tab[row][-1]
    x[9] = Fr(N_tot) - sum(x)
    obj = Fr(c_vec[9] * N_tot) + tab[-1][-1]
    return obj, x


def part2_attack_sq13_double_step5():
    print("\n==========================================================================")
    print("PART 2: DEEP ATTACK ON sq13 DOUBLE STEP 5 (was 0.998266 at 70.65b!)")
    print("==========================================================================")
    # Build Step 5 of sq13 DOUBLE
    prev = [P8, U_polar, H_polar, ((F_term, 7, 1),)]
    for idx in range(5):
        prev.append(DOUBLE[idx][0])
    pol = DOUBLE[5][0]
    t = trans(prev)
    cols = [
        order(t, ((C, 4, 1),)),
        order(t, ((F_term, 8, 1),)),
        [1] * 9 + [0] * 9,
        order(t, pol),
    ]
    grades = {(sum(q) + j, q[0] + 2 * q[1] + 3 * q[2]) for q, j, _ in pol}
    l_g, _ = grades.pop()
    prices_base = [(2, 5), (0, 5), (1, N + 5), (10 - l_g, 50)]
    print(f"  Step 5 polar (grade={l_g}, M={(10-l_g)}K+50):")
    for nm, cl in zip(["C^[4]", "F^[8]", "match", "pol  "], cols):
        print(f"    {nm}: match={cl[:9]}, mismatch={cl[9:]}")

    b, R = 10, 5
    u, z = divmod(R, 2)
    # Test tuned boxes (D, T) within wider13.cost < LIMIT!
    # Also test adaptive length on 1_{match} (Q = L*Y - M has sum_{S_f} 1_{match} <= K + 5, ZERO N-A penalty!!)
    # AND adaptive length on H (j_H = [0..0, 1, 2], M_H = 2*K + 5)!!
    boxes = [
        (2400, 1032),
        (2440, 990),
        (3200, 1344),
        (4000, 1660),
    ]
    for D, T in boxes:
        wp = safe_wider_cost(b, R, D, T)
        if wp >= LIMIT:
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
            ex_c = full - sample(T, u, z, L - D - 1 + dd) + sample(T, u, z, L - T - b)
            return j - r_co + ex_c

        for A_val, tag in [(A_7065, "70.65"), (A_7100, "71.00")]:
            V_vec = [nk * K + jj - (A_val if i == 2 else 0) for i, (nk, jj) in enumerate(prices_base)]
            # 1) Uniform L0 (fine sweep around 0.76*D)
            best_u = (-1e9, None)
            L_center = int(0.762 * D)
            for L0 in range(L_center - 40, L_center + 41, 4):
                full_L0 = sample(T, 0, 0, L0 - D - 1)
                sig_L0 = co[L0][3]
                fee = 12 * full_L0 + 48 * b * sig_L0 + 5 * C_site(L0, 8)
                lhs = n * A_val * L0 - d * K - fee
                c_vec = [C_site(L0, s % 9) for s in range(18)]
                rhs, x_sol = solve_lp_max_with_sol(c_vec, cols, V_vec, N)
                rat = float(lhs) / float(rhs)
                if rat > best_u[0]:
                    best_u = (rat, (L0, lhs - rhs, x_sol))
            L0_best = best_u[1][0]
            # 2) Adaptive L_x = L0 - th_m * 1_{match} (using sum_{S_f} 1_{match} <= K + 5 for f != u!)
            #    Wait: ALSO try L_x = L0 - th_m * 1_{match, s>=7} (still <= K + 5 on S_f!!)!
            #    AND L_x = L0 - th_m * 1_{match, s==8} (still <= K + 5 on S_f!!)!
            #    AND L_x = L0 - th_H * j_H(s) (M_H = 2*K + 5)!
            best_ad = (-1e9, None)
            for mode in ("match_s8", "match_s78", "match_all"):
                for L0 in range(L0_best - 12, L0_best + 80, 8):
                    full_L0 = sample(T, 0, 0, L0 - D - 1)
                    sig_L0 = co[L0][3]
                    fee = 12 * full_L0 + 48 * b * sig_L0 + 5 * C_site(L0, 8)
                    for th_m in range(4, int(0.06 * D), 4):
                        lhs = n * (A_val * L0 - th_m * (K + 5)) - d * K - fee
                        if lhs <= 0:
                            continue
                        c_vec = []
                        for s in range(18):
                            is_m = (s < 9)
                            so = s % 9
                            dec = 0
                            if is_m:
                                if mode == "match_all":
                                    dec = th_m
                                elif mode == "match_s78" and so >= 7:
                                    dec = th_m
                                elif mode == "match_s8" and so == 8:
                                    dec = th_m
                            c_vec.append(C_site(max(0, L0 - dec), so))
                        rhs, x_sol = solve_lp_max_with_sol(c_vec, cols, V_vec, N)
                        rat = float(lhs) / float(rhs)
                        if rat > best_ad[0]:
                            best_ad = (rat, (mode, L0, th_m, lhs - rhs, x_sol))
            st_u = "PASS!!" if best_u[0] > 1.0 else "fail  "
            st_a = "PASS!!" if best_ad[0] > 1.0 else "fail  "
            print(
                f"  D={D:4d}, T={T:4d} ({wp/1e15:5.2f}T) {tag}: "
                f"Unif {st_u} {best_u[0]:.6f} (L0={best_u[1][0]}) | "
                f"AdapMatch {st_a} {best_ad[0]:.6f} ({best_ad[1][:3]})"
            )
            if D == 2400 and tag == "70.65":
                x_s = best_u[1][2]
                active = [(f"{'M' if j<9 else 'X'}{j%9}", float(v)) for j, v in enumerate(x_s) if v > 0]
                print(f"    Uniform LP active sites (70.65): {active}")
                x_a = best_ad[1][4]
                active_a = [(f"{'M' if j<9 else 'X'}{j%9}", float(v)) for j, v in enumerate(x_a) if v > 0]
                print(f"    AdapMatch LP active sites (70.65): {active_a}")


if __name__ == "__main__":
    part1_exact_unconditional_map()
    part2_attack_sq13_double_step5()
