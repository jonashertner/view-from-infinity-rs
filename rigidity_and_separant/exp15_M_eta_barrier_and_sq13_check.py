"""Three decisive exact checks:
1. Exact unconditional score for the ACTUAL open KoalaBear window (excluding v12/v13 already-closed cases:
   b=5..9, R=3 for all b<=30, R=4 for b<=20), checking D=800 and D=1600 within wider13.cost < LIMIT!
2. sq13 DOUBLE Step 5: check (a) alternative polar orderings / linear combos in grade 4 & 5 at Step 5;
   (b) 3-cap (D, T, C) with c_R = 3 for b=10, r=5, c=3 (comparing enhance.fast upper bound AND exact E^2-paired lower bound)!
3. Lever 3 (M_eta barrier): exact finite-field construction & dimension-count test for irreducible R
   achieving BOTH sum s_x > rank13 AND M_eta > M_eta_crit at b=30, r=4 and b=10, r=5!
"""
import math
import sys
from fractions import Fraction as Fr
from math import comb

sys.path.insert(0, "../proofs_v14")
from flags import N, K, A, P, LIMIT
from lin13 import B, C, D as D_term, F as F_term, G, residual, P8
from sq13 import U as U_polar, H as H_polar, SIMPLE, DOUBLE, trans, order
from rank13 import ranks, sample, CUTOFF
from wider13 import cost as wider_cost
from enhance import fast as enhance_fast
from sensitiv import cutoff as sens_cutoff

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


def part1_open_window_unconditional_score():
    print("==========================================================================")
    print("1. EXACT UNCONDITIONAL PROTOCOL SCORE FOR THE ACTUAL OPEN WINDOW (v12/v13 + Separant)")
    print("==========================================================================")
    # Already closed unconditionally at 71.00b (h=201..3849) in koala_v12/v13:
    #   - ALL b = 5..9
    #   - ALL R = 3 (b = 5..30)
    #   - ALL R = 4 for b = 5..20
    # So the ONLY open pairs (b, R) in 5 <= b <= 30, 3 <= R <= 12 are:
    #   - b = 10..20, R = 5..12
    #   - b = 21..30, R = 4..12
    # Let's compute exact A_min for EVERY open pair at D=800 (and check D=1200 for the worst ones!).
    D = 800
    for T in (344, 360, 380):
        ranks(D, T)

    worst_all_open = (0, None)
    worst_b11_30 = (0, None)
    worst_b21_30 = (0, None)
    b_summary = {}

    for b in range(10, 31):
        R_start = 5 if b <= 20 else 4
        b_worst = (0, None)
        Bp = (b - 1) * K + 3
        for R in range(R_start, 13):
            T = 380 if R <= 4 else (360 if R <= 7 else 344)
            wp = safe_wider_cost(b, R, D, T)
            if wp >= LIMIT:
                T = 344
                wp = safe_wider_cost(b, R, D, T)
            assert wp < LIMIT
            base = ranks(D, T)
            co = ranks(D - b, T - R)
            n = base[0][0] - co[0][0]
            d = base[0][1] - co[0][1] - b * co[0][0]
            u, z = divmod(R, 2)

            best_A = 10**9
            best_cfg = None
            th_lo = max(1, int(80 / b))
            th_hi = min(80, int(360 / b) + 12)
            for th in range(th_lo, th_hi + 1):
                L_est = int(600 + th * ((b - 1) * K / 181000.0))
                for L0 in range(max(520, L_est - 45), min(D + 2 * T, L_est + 46), 4):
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
                    A_req = (n * th * Bp + d * K + fee + N * worst_c) // (n * L0) + 1
                    if A_req < best_A:
                        best_A = A_req
                        best_cfg = (L0, th)
            # Fine refine L0
            L0_c, th_c = best_cfg
            for L0 in range(max(450, L0_c - 4), L0_c + 5):
                full_L0 = sample(T, 0, 0, L0 - D - 1)
                sig_L0 = co[L0][3]
                fee = 12 * full_L0 + 48 * b * sig_L0
                worst_c = 0
                for s in range(0, b + 1):
                    Ls = max(0, L0 - th_c * max(0, s - 1))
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
                A_req = (n * th_c * Bp + d * K + fee + N * worst_c) // (n * L0) + 1
                if A_req < best_A:
                    best_A = A_req
                    best_cfg = (L0, th_c)

            if best_A > b_worst[0]:
                b_worst = (best_A, (R, T, best_cfg[0], best_cfg[1], wp))
        b_summary[b] = b_worst
        if b_worst[0] > worst_all_open[0]:
            worst_all_open = (b_worst[0], (b, *b_worst[1]))
        if b >= 11 and b_worst[0] > worst_b11_30[0]:
            worst_b11_30 = (b_worst[0], (b, *b_worst[1]))
        if b >= 21 and b_worst[0] > worst_b21_30[0]:
            worst_b21_30 = (b_worst[0], (b, *b_worst[1]))

    for b in (10, 11, 12, 15, 20, 21, 25, 30):
        A_v, (R, T, L0, th, wp) = b_summary[b]
        bits = 128.0 * (18.0 - math.log2(A_v))
        print(f"  b={b:2d} (open R>={5 if b<=20 else 4}): A >= {A_v:,d} ({bits:.2f}b, +{bits-61.33:.2f}b vs Johnson), worst R={R:2d}, (T,L0,th)=({T},{L0},{th}), price={wp/1e15:.2f}T")

    # Also test D=1600 on the single bottleneck (b=10, R=5) and (b=11, R=5)!
    print("\n  Checking D=1600 on the b=10,11 R=5 bottlenecks:")
    for b, R in [(10, 5), (11, 5), (21, 4)]:
        D2, T2 = 1600, (760 if R == 4 else 720)
        wp2 = safe_wider_cost(b, R, D2, T2)
        if wp2 >= LIMIT:
            continue
        base = ranks(D2, T2)
        co = ranks(D2 - b, T2 - R)
        n = base[0][0] - co[0][0]
        d = base[0][1] - co[0][1] - b * co[0][0]
        u, z = divmod(R, 2)
        Bp = (b - 1) * K + 3
        best_A = 10**9
        best_cfg = None
        for th in range(max(2, int(250 / b)), int(620 / b), 2):
            L_est = int(1220 + th * ((b - 1) * K / 181000.0))
            for L0 in range(L_est - 60, L_est + 61, 8):
                full_L0 = sample(T2, 0, 0, L0 - D2 - 1)
                sig_L0 = co[L0][3]
                fee = 12 * full_L0 + 48 * b * sig_L0
                worst_c = 0
                for s in range(0, b + 1):
                    Ls = max(0, L0 - th * max(0, s - 1))
                    if Ls <= 0:
                        continue
                    j = base[Ls][2]
                    r_co = co[Ls - s][2] if Ls > s else 0
                    full_s = sample(T2, 0, 0, Ls - D2 - 1)
                    dd = max(0, b - u + z - s)
                    ex = full_s - sample(T2, u, z, Ls - D2 - 1 + dd) + sample(T2, u, z, Ls - T2 - b)
                    c = j - r_co + ex
                    if c > worst_c:
                        worst_c = c
                A_req = (n * th * Bp + d * K + fee + N * worst_c) // (n * L0) + 1
                if A_req < best_A:
                    best_A = A_req
                    best_cfg = (L0, th)
        bits2 = 128.0 * (18.0 - math.log2(best_A))
        print(f"    b={b:2d}, R={R}, D={D2}, T={T2} ({wp2/1e15:.2f}T): A >= {best_A:,d} ({bits2:.2f}b, +{bits2-61.33:.2f}b vs Johnson), cfg={best_cfg}")

    for label, (Av, info) in [
        ("ALL OPEN (b=5..30, all R, with v12 b<=9 & R<=4/b<=20)", worst_all_open),
        ("ALL b=11..30 (open R)", worst_b11_30),
        ("ALL b=21..30 (open R=4..12)", worst_b21_30),
    ]:
        bits = 128.0 * (18.0 - math.log2(Av))
        print(f"  >>> {label}: A >= {Av:,d} ({bits:.2f}b, +{bits-61.33:.2f}b beyond Johnson), bottleneck={info[:5]}")


def part2_sq13_double_alternatives_and_3cap():
    print("\n==========================================================================")
    print("2A. sq13 DOUBLE Step 5: Can reordering Steps 5..10 or a different polar beat 1,896,735?")
    print("==========================================================================")
    prev = [P8, U_polar, H_polar, ((F_term, 7, 1),)]
    for idx in range(5):
        prev.append(DOUBLE[idx][0])
    t = trans(prev)
    ord_c4 = order(t, ((C, 4, 1),))
    ord_f8 = order(t, ((F_term, 8, 1),))
    match_v = [1] * 9 + [0] * 9

    def quick_cap(pol):
        grades = {(sum(q) + j, q[0] + 2 * q[1] + 3 * q[2]) for q, j, _ in pol}
        l_g, _ = grades.pop()
        ord_p = order(t, pol)
        # Note: if ord_p is identically s%9 for all 18 entries, polar is ALREADY forced 0!
        if ord_p == list(range(9)) * 2:
            return 0, l_g, ord_p
        best_70 = 10**12
        best_71 = 10**12
        for bm in range(1, 7):
            for cc in range(0, 5):
                for cf in range(0, 7):
                    for cm in range(0, 5):
                        for cp in range(1, 6):
                            a_n = max(
                                bm * (s % 9) - cc * ord_c4[s] - cf * ord_f8[s] - cm * match_v[s] - cp * ord_p[s]
                                for s in range(18)
                            )
                            if a_n < 0:
                                a_n = 0
                            v70 = 40 + (N * a_n + cc * (2 * K + 5) + cf * 5 + cm * (K + 5 + N - A_7065) + cp * ((10 - l_g) * K + 50)) // bm
                            v71 = 40 + (N * a_n + cc * (2 * K + 5) + cf * 5 + cm * (K + 5 + N - A_7100) + cp * ((10 - l_g) * K + 50)) // bm
                            if v70 < best_70:
                                best_70 = v70
                                best_71 = v71
        return (best_70, best_71), l_g, ord_p

    # Check Steps 5..10 evaluated BEFORE Step 5!
    print("  Testing Steps 5..10 directly at Step 5 state:")
    for idx in range(5, len(DOUBLE)):
        pol = DOUBLE[idx][0]
        res, lg, op = quick_cap(pol)
        print(f"    DOUBLE[{idx:2d}] (grade={lg}): cap(70.65, 71.00)={res}, match={op[:9]}, mis={op[9:]}")

    # Also test ALL grade-5 polars (F^[3], B^[2], G^[2], C^[1], D) and grade-4 polars (F^[2], B^[1], G^[1], C)!
    print("  Searching grade-5 polars a*F^[3] + b*B^[2] + c*G^[2] + d*C^[1] + e*D at Step 5:")
    # Note: prev already has (B^[2]+G^[2]+2C^[1]+3D) at Step 0! So reduce to F^[3] + c1*G^[2] + c2*C^[1] + c3*D!
    best_g5 = None
    for c1 in range(-3, 4):
        for c2 in range(-4, 5):
            for c3 in range(-4, 5):
                pol = tuple(x for x in ((F_term, 3, 1), (G, 2, c1), (C, 1, c2), (D_term, 0, c3)) if x[2] != 0)
                op = order(t, pol)
                if op == list(range(9)) * 2:
                    continue
                score = (op[8], op[17], op[7], op[16], sum(op))
                if best_g5 is None or score > best_g5[0]:
                    best_g5 = (score, (c1, c2, c3), pol, op)
    if best_g5:
        res5, lg5, op5 = quick_cap(best_g5[2])
        print(f"    Best grade-5 polar (G2,C1,D)={best_g5[1]}: cap(70.65, 71.00)={res5}, match={op5[:9]}, mis={op5[9:]}")

    print("\n==========================================================================")
    print("2B. 3-CAP BOX (D, H=T, C, T) FOR b=10, r=5, c=3 (UPPER-BOUND CEILING FROM enhance.fast)")
    print("==========================================================================")
    # Test if adding C-cap (c_R = 3 instead of 5!) EVEN AT enhance.fast (extra=0 ceiling!) beats rank13!
    b, r_R, c_R = 10, 5, 3
    D, T = 800, 344
    # Compare C = T (2-cap rank13!) vs C = 280, 250, 220, 200 (3-cap!) at enhance.fast!
    for C_cap in (344, 300, 260, 230, 200, 180):
        n, d, _, _ = enhance_fast(D, T, C_cap, T, 0)
        m, e, _, _ = enhance_fast(D - b, T - r_R, C_cap - c_R, T - r_R, 0)
        n_q = n - m
        d_q = d - e - b * m
        best_cut_7065 = 0
        best_cut_7100 = 0
        for L in range(580, 645, 4):
            j = enhance_fast(D, T, C_cap, T, L)[2]
            # Use exact slope between s=7 and s=8
            c7 = j - enhance_fast(D - b, T - r_R, C_cap - c_R, T - r_R, L - 7)[2]
            c8 = j - enhance_fast(D - b, T - r_R, C_cap - c_R, T - r_R, L - 8)[2]
            sl = c8 - c7
            if sl <= 0:
                continue
            q_deb = max((j - enhance_fast(D - b, T - r_R, C_cap - c_R, T - r_R, L - s)[2]) - sl * s for s in range(11))
            cut70 = (n_q * A_7065 * L - d_q * K - N * q_deb - 1) // sl
            cut71 = (n_q * A_7100 * L - d_q * K - N * q_deb - 1) // sl
            if cut70 > best_cut_7065:
                best_cut_7065 = cut70
                best_cut_7100 = cut71
        print(f"  D={D}, T={T}, C={C_cap:3d} (c_R=3, extra=0 ceiling): cut(70.65)={best_cut_7065:,d}, cut(71.00)={best_cut_7100:,d}")


def part3_M_eta_exact_existence_audit():
    print("\n==========================================================================")
    print("3. LEVER 3 (M_eta): EXACT DIMENSION COUNT & IRREDUCIBLE EXISTENCE AUDIT")
    print("==========================================================================")
    # Test our exact question:
    # For a fixed word w_x = 0 at ALL N sites (or w_x = 0 on E, arbitrary on S\E):
    # Can an IRREDUCIBLE R(X, Y, Z, E, W) of weight <= b*K exist with:
    #   (i)  b=30, r=4, c=2, u=1: s_x = 23, p_x = 22 on E (|E| = 220,000), s_x = 22, p_x = 21 on S\E (42,144)?
    #   (ii) b=10, r=5, c=3, u=1 (residual(2)): s_x = 8, p_x = 7 on E (|E| > 106,335) AND sum s_x > 1,889,354?
    # Let's count EXACT linear degrees of freedom vs local physical-shift equations for each jet-degree slice!
    # Wait: when w_x = 0 everywhere, the physical shift Y -> t Z - t^2 E + t^3 W + t^4 eta PRESERVES total jet degree d = y+z+e+w!
    # WHOA!! WAIT A SECOND!! STOP AND NOTICE THAT!!
    # At w_x = 0, Y = t Z - t^2 E + t^3 W + t^4 eta is HOMOGENEOUS OF DEGREE 1 IN (Z, E, W, eta)!!
    # Therefore, each homogeneous jet layer R_d (of total degree d in Y, Z, E, W) decouples COMPLETELY
    # in R_tilde(x+t, t Z - t^2 E + t^3 W + t^4 eta, Z, E, W) mod t^{s_x}!!
    print("  Homogeneous jet-layer decoupling at w_x = 0 (exact unknowns vs equations per layer d!):")
    for case_name, b, r_cap, c_cap, u_cap, s_target in [
        ("b=30, r=4, c=2, u=1 (s=23 everywhere)", 30, 4, 2, 1, 23),
        ("b=10, r=5, c=3, u=1 (s=8 everywhere)", 10, 5, 3, 1, 8),
        ("b=10, r=5, c=3, u=1 (s=8 on 178808 sites only)", 10, 5, 3, 1, 8),
    ]:
        N_sites = A_7065 if "178808" in case_name else N
        print(f"\n  Case: {case_name} (N_sites={N_sites:,d})")
        for d in range(1, min(b + 1, 9)):
            # Monomials of jet degree d in R: (y, z, e, w) with y+z+e+w = d, z+2e+3w <= r_cap, e+2w <= c_cap, w <= u_cap
            mons_R = [
                (d - z - e - w, z, e, w)
                for z in range(r_cap + 1)
                for e in range(c_cap + 1)
                for w in range(u_cap + 1)
                if z + e + w <= d and z + 2 * e + 3 * w <= r_cap and e + 2 * w <= c_cap
            ]
            # Unknown X-coefficients in layer d: each (y,z,e,w) has deg_X <= (b - d)*K + z + 2*e + 3*w
            n_unk = sum((b - d) * K + (z + 2 * e + 3 * w) + 1 for y, z, e, w in mons_R)
            # Monomials in (Z, E, W, eta) of degree d appearing in R_d(x+t, tZ - t^2 E + t^3 W + t^4 eta, Z, E, W) mod t^{s_target}:
            # Wait: a monomial Z^a E^b1 W^c1 eta^e1 (a+b1+c1+e1 = d) appears with MIN t-power t_min(a,b1,c1,e1)
            # over all (y,z,e,w) in mons_R that can produce it (i.e. a>=z, b1>=e, c1>=w, e1>=0, sum excess = y)!
            # Its t-shift from Y^y is (a-z) + 2*(b1-e) + 3*(c1-w) + 4*e1!
            t_min_map = {}
            for y, z, e, w in mons_R:
                # Partition y into (da, db, dc, de)
                for da in range(y + 1):
                    for db in range(y - da + 1):
                        for dc in range(y - da - db + 1):
                            de = y - da - db - dc
                            t_pow = da + 2 * db + 3 * dc + 4 * de
                            if t_pow >= s_target:
                                continue
                            key = (z + da, e + db, w + dc, de)
                            if key not in t_min_map or t_pow < t_min_map[key]:
                                t_min_map[key] = t_pow
            # Number of equations per site (upper bound = sum (s_target - t_min), exact rank may be even smaller!)
            eqs_per_site_ub = sum(s_target - tp for tp in t_min_map.values())
            eqs_tot_ub = eqs_per_site_ub * N_sites
            # Also check specifically if mons_R has ANY y=0 term (needed for Y-indivisibility!)
            has_y0 = any(y == 0 for y, z, e, w in mons_R)
            # Check exact ratio n_unk / eqs_tot_ub!
            verdict = "NONZERO LAYER GUARANTEED (unk > eqs)!" if n_unk > eqs_tot_ub else f"overdetermined ({n_unk/eqs_tot_ub:.3f}x)"
            print(
                f"    d={d}: |mons_R|={len(mons_R):2d} (has Y=0: {str(has_y0):5s}), "
                f"unk={n_unk:11,d}, eqs_ub={eqs_tot_ub:11,d} ({eqs_per_site_ub:3d}/site) -> {verdict}"
            )


if __name__ == "__main__":
    part1_open_window_unconditional_score()
    part2_sq13_double_alternatives_and_3cap()
    part3_M_eta_exact_existence_audit()
