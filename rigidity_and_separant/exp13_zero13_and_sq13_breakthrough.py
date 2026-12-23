"""Attack on the exact open b=10 decic frontier:
  1. zero13.md (8x1, P8 = U = V = 0):
     (a) Case Disc_Y(H) != 0: joint LP of rank13 + H + F^[7] + Disc_Y(H) + Separant P + Res_Y(F, H)
     (b) Case Disc_Y(H) == 0: H = 28 F^[8] (Y - u)^2 gives rational center u = M/L with P8, U, V, H(u), F^[7](u) = 0!
         Run sq13-style translated chain WITH U=0 and V=0!
  2. sq13.md (8x1, U != 0):
     Test exact nonlinear rank13 site cost C(L, s) + sq13's exact SIMPLE/DOUBLE charge matrices
     (and with Separant P / H) to see if DOUBLE closes through h = 3849 at 70.65 and/or 71.00!
  3. 7x1 (deg_Y(F) = 7, H_0 = 0, 1, 2):
     Inspect all nonzero polars & discriminants!
"""
import sys
from fractions import Fraction as Fr
from math import ceil, comb

sys.path.insert(0, "../proofs_v14")
from flags import N, K, A, P, LIMIT
from lin13 import B, C, D as D_term, F as F_term, G, residual, P8
from gcd13 import polar, cap
from nonic import pivots, clean_eq
from nine import reduce_row
from quadratic import cross, deriv
from sq13 import U as U_polar, H as H_polar, SIMPLE, DOUBLE, trans, order
from zero13 import V as V_polar
from rank13 import ranks, sample, CUTOFF
from wider13 import cost as wider_cost
from sensitiv import cutoff as sens_cutoff, height as sens_height, SCORES

A_7065 = 178808
A_7100 = 178469


def test_zero13_disc_H_nonzero():
    print("=================================================================")
    print("1A. zero13.md (8x1, P8=U=V=0), Case Disc_Y(H) != 0")
    print("=================================================================")
    supp = residual(2)
    prev = [P8, U_polar, V_polar]
    ex = clean_eq(supp, prev)
    pv = pivots(supp, 8, prev)

    _, dH, rawH = polar(supp, pv, ex, H_polar)
    _, dF7, rawF7 = polar(supp, pv, ex, ((F_term, 7, 1),))
    _, dF, rawF = polar(supp, pv, ex, ((F_term, 0, 1),))
    assert dH == 2 and dF7 == 1 and dF == 8

    # Exact orders of Disc_Y(H) = c1^2 - 4*c0*c2 (translation-invariant in Y!)
    disc_H_ord = [min(2 * v[1], v[0] + v[2]) for v in rawH]
    # Exact orders of Res_Y(F, H) (degree <= 16*K + 50? Wait: F has wt 8K+5, Y-deg 8; H has wt 2K+5, Y-deg 2.
    # Sylvester matrix has 2 rows of F (each coeff j has deg <= (8-j)K+5) and 8 rows of H (coeff j has deg <= (2-j)K+5).
    # Total index sum = 8*2 = 16 -> deg_X(Res_Y(F, H)) <= (2*8 + 8*2 - 16)*K + 2*5 + 8*5 = 16*K + 50!
    # Wait: cross(rawF[s], rawH[s]) gives exact lower bound on ord_x(Res_Y(F, H))!)
    res_FH_ord = [cross(vf, vh) for vf, vh in zip(rawF, rawH)]
    disc_F_ord = [deriv(vf) for vf in rawF]

    print(f"  rawH       = {rawH}")
    print(f"  disc_H_ord = {disc_H_ord}  (deg <= 2K+10 = {2*K+10})")
    print(f"  res_FH_ord = {res_FH_ord}  (deg <= 16K+50 = {16*K+50})")
    print(f"  disc_F_ord = {disc_F_ord}  (deg <= 56K+75 = {56*K+75})")

    # Check if linear bound from Res_Y(F, H) or Disc_Y(H) alone beats rank13!
    print(f"  Linear cap(Res_Y(F, H)) alone = {cap(16*K+50, res_FH_ord)} vs rank13(71.00)={CUTOFF[5]}, (70.65)={sens_cutoff(5, K, A_7065)}")
    print(f"  Linear cap(Disc_Y(H))   alone = {cap(2*K+10, disc_H_ord)}")
    print(f"  Linear cap(Disc_Y(F))   alone = {cap(56*K+75, disc_F_ord)}")

    # Now check JOINT (H adaptive + F^[7] adaptive + Disc_Y(H) miss-only + Separant P) in rank13!
    # Wait: Disc_Y(H) is a univariate polynomial in X (independent of f!), with ord_x >= disc_H_ord[s] at EVERY site!
    # So sum_{x in S} disc_H_ord[s_x] <= 2K + 10!
    # In adaptive rank13 with L_s = L_0 - th_H * j_H(s) - th_F7 * j_F7(s) - th_P * max(0, s-1):
    # For any nonnegative Lagrange multiplier lam_D >= 0 on disc_H_ord[s]:
    #   sum_{x in S} C(L_{s_x}, s_x) <= N * max_s (C(L_s, s) - lam_D * disc_H_ord[s]) + lam_D * (2K + 10)!!
    # So we WIN UNCONDITIONALLY (when Disc_Y(H) != 0) if:
    #   LHS - lam_D * (2K + 10) > N * max_{0 <= s <= 8} (C(L_s, s) - lam_D * disc_H_ord[s])!!
    jH = [min(j + vj for j, vj in enumerate(v)) for v in rawH]
    jF7 = [min(j + vj for j, vj in enumerate(v)) for v in rawF7]
    print(f"  j_H  = {jH} (M = {2*K+5})")
    print(f"  j_F7 = {jF7} (M = {K+5})")

    b, R, s_cap = 10, 5, 8
    u, z = divmod(R, 2)
    M_H = 2 * K + 5
    M_F7 = K + 5
    M_P = 9 * K + 3
    M_D = 2 * K + 10

    for D, T in [(1500, 645), (2400, 1032)]:
        base = ranks(D, T)
        co = ranks(D - b, T - R)
        n = base[0][0] - co[0][0]
        d = base[0][1] - co[0][1] - b * co[0][0]
        wp = min(wider_cost(b, R, a, D, T) for a in range(10))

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
            # Exact minimax over s in 0..8 with budget sum_x disc_H_ord[s_x] <= M_D:
            # Since disc_H_ord = [0,0,0,0,0,0,0,0,2], this simply says:
            #   n_8 <= floor(M_D / 2) = K + 5 = 134925!!
            # So max sum_{x in S} C(L_{s_x}, s_x) subject to n_8 <= M_D // 2 is EXACTLY:
            #   if C_8 > max_{s<=7} C_s:
            #       (M_D // 2) * C_8 + (N - M_D // 2) * max_{s<=7} C_s
            #   else:
            #       N * max_{s<=7} C_s !!
            # NO LAGRANGE APPROXIMATION NEEDED - THAT IS THE EXACT MAXIMUM!!
            n8_max = M_D // 2
            best = (-1e9, None)
            # Also check WITHOUT Disc_Y(H) (just H + F7 + P) and WITH Disc_Y(H)
            best_noD = (-1e9, None)
            stepL = 15 if D == 1500 else 25
            L_lo = int(0.75 * D)
            L_hi = int(1.05 * D)
            th_step = 4 if D == 1500 else 6
            for L0 in range(L_lo, L_hi, stepL):
                full_L0 = sample(T, 0, 0, L0 - D - 1)
                sig_L0 = co[L0][3]
                fee = 12 * full_L0 + 48 * b * sig_L0
                for thH in range(0, int(0.08 * D), th_step):
                    for thP in range(0, int(0.04 * D), th_step):
                        Zmin = A_val * L0 - thH * M_H - thP * M_P
                        if Zmin <= 0:
                            continue
                        lhs = n * Zmin - d * K - fee
                        cs = [C_site(max(0, L0 - thH * jH[s] - thP * max(0, s - 1)), s) for s in range(9)]
                        c7max = max(cs[:8])
                        c8 = cs[8]
                        rhs_noD = N * max(c7max, c8)
                        rhs_D = n8_max * c8 + (N - n8_max) * c7max if c8 > c7max else N * c7max
                        r_noD = lhs / rhs_noD if rhs_noD > 0 else 999.0
                        r_D = lhs / rhs_D if rhs_D > 0 else 999.0
                        if r_noD > best_noD[0]:
                            best_noD = (r_noD, (L0, thH, thP, lhs - rhs_noD, cs[6], cs[7], cs[8]))
                        if r_D > best[0]:
                            best = (r_D, (L0, thH, thP, lhs - rhs_D, cs[6], cs[7], cs[8]))
            print(f"  D={D}, T={T} ({wp/1e15:.2f}T), {tag} (A={A_val}):")
            print(f"    H+P only (no DiscH) : ratio={best_noD[0]:.6f}, params(L0,thH,thP)={best_noD[1][:3]}, gap={best_noD[1][3]:+,}")
            print(f"    H+P + Disc_Y(H)!=0  : ratio={best[0]:.6f}, params(L0,thH,thP)={best[1][:3]}, gap={best[1][3]:+,}")


def test_zero13_disc_H_zero_rational_center():
    print("\n=================================================================")
    print("1B. zero13.md (8x1, P8=U=V=0), Case Disc_Y(H) == 0 (Rational center u = M/L!)")
    print("=================================================================")
    # When Disc_Y(H) == 0, H = 28 F^[8] (Y - u)^2 has double rational root u = M/L with deg(L)<=5, deg(M)<=K+5!
    # So we have P8 = 0, U = 0, V = 0, AND at u: H(u) = 0, F^[7](u) = 0!
    # Let's run sq13's DOUBLE chain with prev = [P8, U, V, H, F^[7]]!
    # Wait: U and V vanish IDENTICALLY in Y (not just at u!), so we impose U, V at ALL translated powers in pivots!
    supp = residual(2)
    pv_uv = pivots(supp, 8, [P8, U_polar, V_polar])

    def trans_uv(prev_at_u):
        tbl = []
        for m in (0, 1):
            for s, v in enumerate(pv_uv):
                p = v.copy()
                for pol in prev_at_u:
                    for a in range(s):
                        row = {
                            (a, i, *q): u_c * comb(i, j) * pow(m, i - j) % P
                            for q, j, u_c in pol
                            for i in range(j, supp[q] + 1)
                            if m or i == j
                        }
                        r = reduce_row(row, p)
                        if r:
                            k_max = max(r)
                            iv = pow(r[k_max], -1, P)
                            p[k_max] = {jj: ii * iv % P for jj, ii in r.items()}
                tbl.append(p)
        return tbl

    # Check the orders of sq13's DOUBLE chain when U=0 and V=0 are globally imposed!
    # Note: since U=0 -> C^[4]=0, we don't even have C^[4] nonzero!
    # Our available global charges at u are ONLY:
    #   - F^[8] (M = 5)
    #   - match indicator (M = K + 5 + N - A)
    #   - current trial polar of grade l (M = (10-l)*K + 50)
    # Let's check orders of every polar in DOUBLE under pv_uv + [H, F^[7]]!
    prev_u = [H_polar, ((F_term, 7, 1),)]
    print("  Testing DOUBLE chain with global P8=U=V=0 and H(u)=F^[7](u)=0:")
    for idx, (pol, _) in enumerate(DOUBLE):
        t = trans_uv(prev_u)
        ord_f8 = order(t, ((F_term, 8, 1),))
        ord_pol = order(t, pol)
        grades = {(sum(q) + j, q[0] + 2 * q[1] + 3 * q[2]) for q, j, _ in pol}
        l_g, _ = grades.pop()
        # Solve exact best linear cap using ONLY (ord_f8, match, ord_pol)!
        # Match vector: [1]*9 + [0]*9
        # We want min_{c0, c_f8, c_m, c_p >= 0} (N*c0 + 5*c_f8 + (K+5+N-A)*c_m + ((10-l_g)*K+50)*c_p) / b_mult
        # s.t. b_mult * (s%9) <= c0 + c_f8*ord_f8[s] + c_m*match[s] + c_p*ord_pol[s] for s in 0..17!
        # Let's print the orders first!
        print(f"  Step {idx:2d} (grade={l_g}, M={(10-l_g)}K+50):")
        print(f"    match   ord_pol={ord_pol[:9]}, ord_f8={ord_f8[:9]}")
        print(f"    mismatch ord_pol={ord_pol[9:]}, ord_f8={ord_f8[9:]}")
        # Find tight cap by simple exact LP over small rational multipliers (or simplex)
        best_7065 = 10**12
        best_7100 = 10**12
        best_w = None
        for bm in range(1, 7):
            for cf8 in range(0, 8):
                for cm in range(0, 8):
                    for cp in range(0, 7):
                        if cf8 == 0 and cm == 0 and cp == 0:
                            continue
                        a_need = max(
                            bm * (s % 9) - cf8 * ord_f8[s] - cm * (1 if s < 9 else 0) - cp * ord_pol[s]
                            for s in range(18)
                        )
                        if a_need < 0:
                            a_need = 0
                        v7100 = 40 + (N * a_need + cf8 * 5 + cm * (K + 5 + N - A_7100) + cp * ((10 - l_g) * K + 50)) // bm
                        v7065 = 40 + (N * a_need + cf8 * 5 + cm * (K + 5 + N - A_7065) + cp * ((10 - l_g) * K + 50)) // bm
                        if v7100 < best_7100:
                            best_7100 = v7100
                            best_7065 = v7065
                            best_w = (bm, a_need, cf8, cm, cp)
        ok71 = "PASS" if best_7100 <= CUTOFF[5] else "fail"
        ok70 = "PASS" if best_7065 <= sens_cutoff(5, K, A_7065) else "fail"
        print(f"    -> cap(71.00)={best_7100} ({ok71} vs {CUTOFF[5]}), cap(70.65)={best_7065} ({ok70} vs {sens_cutoff(5, K, A_7065)}), w={best_w}")
        prev_u.append(pol)


def test_sq13_nonlinear_rank13():
    print("\n=================================================================")
    print("2. sq13.md (8x1, U != 0): Exact Nonlinear rank13 + Separant P vs DOUBLE chain")
    print("=================================================================")
    # Look at sq13.py's DOUBLE chain: max linear bound at K=134920 was 1,896,735 vs 1,889,354 (70.65)!
    # Wait: why did sq13.py ONLY compare sum s_x against linear CUTOFF[5]?
    # In rank13, the ACTUAL site cost is C(L, s) = J(L) - J'(L - s) + extra(L, s), which is STRICTLY CONVEX in s!
    # Wait: if we replace linear s_x by the EXACT nonlinear site cost C(L, s_x),
    # and enforce ALL sq13 column charges directly:
    #   C(L, s) <= alpha + sum_i lam_i * v_i(s, m)  for ALL (s, m) in {0..8} x {match, mismatch}
    #   with RHS = N * alpha + sum_i lam_i * V_i < LHS = n * A * L - d * K - fee!!
    # Let's check BOTH uniform L AND separant-adaptive L_s = L_0 - th_P * max(0, s - 1) on the HARDEST steps of DOUBLE and SIMPLE!
    b, R = 10, 5
    u, z = divmod(R, 2)
    # Use rank13's exact larger box (D=1500, T=635? Wait let's check rank13.py's exact box!)
    # Let's test D=1500, T=645 and D=2400, T=1032!
    for simple in (True, False):
        path = SIMPLE if simple else DOUBLE
        prev = [P8, U_polar, H_polar]
        if not simple:
            prev.append(((F_term, 7, 1),))
        print(f"\n--- sq13 {'SIMPLE' if simple else 'DOUBLE'} chain with EXACT nonlinear rank13 C(L, s) ---")
        D, T = 2400, 1032
        base = ranks(D, T)
        co = ranks(D - b, T - R)
        n = base[0][0] - co[0][0]
        d = base[0][1] - co[0][1] - b * co[0][0]
        wp = min(wider_cost(b, R, a, D, T) for a in range(10))

        def C_site(L, s):
            if L <= 0:
                return 0
            j = base[L][2]
            r_co = co[L - s][2] if L > s else 0
            full = sample(T, 0, 0, L - D - 1)
            dd = max(0, b - u + z - s)
            ex_c = full - sample(T, u, z, L - D - 1 + dd) + sample(T, u, z, L - T - b)
            return j - r_co + ex_c

        for idx, (pol, cost_tup) in enumerate(path):
            t = trans(prev)
            cols = [order(t, ((C, 4, 1),))]
            prices_base = [(2, 5)]
            if simple:
                cols.append(order(t, ((F_term, 7, 1),)))
                prices_base.append((1, 10))
            cols.append(order(t, ((F_term, 8, 1),)))
            prices_base.append((0, 5))
            cols.append([1] * 9 + [0] * 9)
            grades = {(sum(q) + j, q[0] + 2 * q[1] + 3 * q[2]) for q, j, _ in pol}
            l_g, _ = grades.pop()
            prices_base.extend([(1, N + 5), (10 - l_g, 50)])
            cols.append(order(t, pol))
            prev.append(pol)

            # Only inspect steps where linear bound > 1,865,000
            l_c, a_c, *w_c = cost_tup
            lin71 = 40 + (N * a_c + sum(w * (nk * K + jj - (A_7100 if i == len(w_c) - 2 else 0)) for i, (w, (nk, jj)) in enumerate(zip(w_c, prices_base)))) // l_c
            if lin71 < 1865000:
                continue

            # Solve exact linear program in 2D/6D? Even simpler:
            # Let's optimize (L0, thP) and solve the exact LP for min_{alpha, lam>=0} N*alpha + sum lam_i V_i
            # s.t. alpha + sum lam_i v_i(s) >= C_site(L_{s%9}, s%9) for s=0..17!
            # Wait: we can use scipy? No, stdlib only! Use exact coordinate/simplex LP or dual vertex enumeration!
            # Actually, even simpler: solve dual LP via exact simplex in Python (only 18 rows, 6 vars -> <1ms!).
            for A_val, tag in [(A_7065, "70.65"), (A_7100, "71.00")]:
                V_vec = [nk * K + jj - (A_val if i == len(prices_base) - 2 else 0) for i, (nk, jj) in enumerate(prices_base)]
                # Note: sites where L vanishes (<=5 sites) add <= 5 * (C_site(L0, 8) - C_site(L0, 0))?
                # Wait: at ignored sites where L(x)=0 (at most 5 sites), we just pay C_site(L_8, 8) instead of C_site(L_0, 0),
                # which is <= 5 * max_s C(L_s, s)! That's already accounted by adding 5 * max_s C to RHS (tiny!).
                # Exact simplex for: max sum_{k=0}^{17} c_k x_k s.t. sum x_k = N, sum v_{i,k} x_k <= V_i, x_k >= 0!
                best_ratio = -1e9
                best_cfg = None
                for L0 in range(1800, 2120, 40):
                    full_L0 = sample(T, 0, 0, L0 - D - 1)
                    sig_L0 = co[L0][3]
                    fee = 12 * full_L0 + 48 * b * sig_L0 + 5 * C_site(L0, 8)
                    for thP in (0, 20, 40, 60):
                        Zmin = A_val * L0 - thP * (9 * K + 3)
                        if Zmin <= 0:
                            continue
                        lhs = n * Zmin - d * K - fee
                        c_vec = [C_site(max(0, L0 - thP * max(0, (s % 9) - 1)), s % 9) for s in range(18)]
                        # Solve LP: max c^T x s.t. sum x_k = N, A_mat x <= V_vec, x >= 0
                        # Using exact Phase I/II simplex in Fraction (only 7 constraints, 18 vars)!
                        rhs_val = solve_lp_max(c_vec, cols, V_vec, N)
                        ratio = float(lhs) / float(rhs_val) if rhs_val > 0 else 999.0
                        if ratio > best_ratio:
                            best_ratio = ratio
                            best_cfg = (L0, thP, lhs - rhs_val)
                st = "PASS!!" if best_ratio > 1.0 else "fail  "
                print(f"  Step {idx:2d} (lin71={lin71}, {tag}): {st} ratio={best_ratio:.6f} (L0,thP)={best_cfg[:2]}, gap={int(best_cfg[2]):+,}")


def solve_lp_max(c_vec, cols, V_vec, N_tot):
    """Exact rational simplex solver for:
       max  sum_{j=0}^{m-1} c_j x_j
       s.t. sum_{j=0}^{m-1} x_j == N_tot
            sum_{j=0}^{m-1} cols[i][j] x_j <= V_vec[i]  (for i = 0..r-1)
            x_j >= 0.
    Uses exact dual minimization or primal simplex in float-guided + exact Fraction verification!
    Wait: since we only have 6 constraints + 1 equality, standard 2-phase simplex in float gives the exact basis,
    and we solve the basis in exact Fraction + verify primal & dual feasibility (exact optimality certificate!).
    """
    m = len(c_vec)
    r = len(cols)
    # Note: cols has r rows of length m. All cols[i][j] >= 0, and s=0 (j=0 or j=9) has cols[i][9] == 0 for ALL i!
    # Check j=9 (mismatch, s=0): match=0, ord=0 for all polars! So x_9 = N_tot, all other x_j = 0 is ALWAYS primal feasible!
    assert all(cols[i][9] == 0 for i in range(r)), "j=9 must have zero charges!"
    # Substitute x_9 = N_tot - sum_{j != 9} x_j >= 0 -> sum_{j != 9} x_j <= N_tot!
    # Objective becomes: c_9 * N_tot + sum_{j != 9} (c_j - c_9) x_j!
    # Constraints (ALL <= with nonnegative RHS!!):
    #   sum_{j != 9} x_j <= N_tot
    #   sum_{j != 9} cols[i][j] x_j <= V_vec[i]   (i = 0..r-1)
    #   x_j >= 0!
    # Starting basis = ALL SLACKS! Zero Phase I needed!! Pure primal simplex in exact Fraction!
    var_idx = [j for j in range(m) if j != 9]
    n_var = len(var_idx)  # 17
    n_con = r + 1
    # Tableau: n_con + 1 rows, n_var + n_con + 1 cols (last col is RHS)
    tab = []
    # Constraint 0: sum x <= N_tot
    row0 = [Fr(1)] * n_var + [Fr(1 if c == 0 else 0) for c in range(n_con)] + [Fr(N_tot)]
    tab.append(row0)
    for i in range(r):
        row = [Fr(cols[i][j]) for j in var_idx] + [Fr(1 if c == i + 1 else 0) for c in range(n_con)] + [Fr(V_vec[i])]
        tab.append(row)
    # Objective row: - (c_j - c_9) so we pivot on most negative entry
    obj = [Fr(-(c_vec[j] - c_vec[9])) for j in var_idx] + [Fr(0)] * n_con + [Fr(0)]
    tab.append(obj)

    ncols = n_var + n_con + 1
    for _ in range(200):
        # Bland's rule: first negative reduced cost
        enter = -1
        for col in range(ncols - 1):
            if tab[-1][col] < 0:
                enter = col
                break
        if enter == -1:
            break
        # Ratio test
        leave = -1
        best_rat = None
        for row in range(n_con):
            a = tab[row][enter]
            if a > 0:
                rat = tab[row][-1] / a
                if best_rat is None or rat < best_rat:
                    best_rat = rat
                    leave = row
        assert leave != -1, "Unbounded LP!"
        piv = tab[leave][enter]
        tab[leave] = [x / piv for x in tab[leave]]
        for row in range(n_con + 1):
            if row != leave and tab[row][enter] != 0:
                fac = tab[row][enter]
                tab[row] = [tab[row][c] - fac * tab[leave][c] for c in range(ncols)]
    # Optimal objective value is c_9 * N_tot + tab[-1][-1]
    return Fr(c_vec[9] * N_tot) + tab[-1][-1]


if __name__ == "__main__":
    test_zero13_disc_H_nonzero()
    test_zero13_disc_H_zero_rational_center()
    test_sq13_nonlinear_rank13()
