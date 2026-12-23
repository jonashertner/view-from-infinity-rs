"""Final Phase 2 exact verifications:
1. Pigeonhole unk(R) vs rk_R(s) for b=30, r=12, c=6, u=3 (and b=10, r=12) to complete the exact barrier table.
2. Explicit irreducible finite-field R over F_p (p = 2130706433) with P(f_0) != 0 and M_eta = 100% of N_s!
3. Exact new certified heights for sq13 DOUBLE and SIMPLE using exact nonlinear rank13 C(L, s) LP at D=4000, T=1660
   (wider13 price = 30.11T << 269.65T) compared against koala_v13's 3639 (70.65) and 3166 (71.00)!
4. Check r = 4, H_0 = 0 at b = 21..30 with exact miss order m_b = 1 on P at s = b (from exp11)
   to see if m_b = 1 shifts A_min or M_eta(30, 4).
"""
import math
import random
import sys
from collections import defaultdict
from fractions import Fraction as Fr
from math import comb, factorial

sys.path.insert(0, "../proofs_v14")
from flags import N, K, A, P, LIMIT
from lin13 import B, C, D as D_term, F as F_term, G, P8
from sq13 import U as U_polar, H as H_polar, SIMPLE, DOUBLE, trans, order
from nine import reduce_row
from rank13 import ranks, sample
from wider13 import cost as wider_cost

from exp14_unconditional_map_and_sq13_attack import solve_lp_max_with_sol, safe_wider_cost
from exp17_pigeonhole_M_eta_barrier_exact import exact_full_rk_and_unk, max_pigeonhole_sum_s

A_7065 = 178808
A_7100 = 178469


def part1_pigeonhole_r12():
    print("==========================================================================")
    print("1. EXACT PIGEONHOLE UNK vs RK FOR HIGH DERIVATIVE WEIGHT (r=12, c=6, u=3)")
    print("==========================================================================")
    for name, b, rc, cc, uc, smax in [
        ("b=10, r=12, c=6, u=3 (FULL)", 10, 12, 6, 3, 10),
        ("b=20, r=12, c=6, u=3 (FULL)", 20, 12, 6, 3, 17),
        ("b=30, r=12, c=6, u=3 (FULL)", 30, 12, 6, 3, 25),
    ]:
        unk, rks, _ = exact_full_rk_and_unk(b, rc, cc, uc, smax)
        sum0, desc0 = max_pigeonhole_sum_s(unk, rks, N, extra_eqs=0)
        sum1, desc1 = max_pigeonhole_sum_s(unk, rks, N, extra_eqs=b * K + 1)
        print(f"\n  Case: {name}")
        print(f"    unk(R) = {unk:,d}, rk_R({smax-4}..{smax}) = {rks[smax-4:]}")
        print(f"    Any word w (0 forced sols): max sum s_x = {sum0:,d} -> {desc0}")
        print(f"    With 1 forced sol f_0     : max sum s_x = {sum1:,d} -> {desc1}")


def part2_explicit_fp_counterexample():
    print("\n==========================================================================")
    print("2. EXPLICIT IRREDUCIBLE F_p COUNTEREXAMPLE WITH P(f_0)!=0 AND M_eta=100%!")
    print("==========================================================================")
    # b = 6, r = 4, c = 2, u = 1; K_s = 6, N_s = 11 (K/N = 0.545), A_s = 8 (A/N = 0.727), s_req = 4!
    # Check: (b-1)*K_s + 3 = 33; at s_req = 4, p_x = 3 -> sum_{S_f0} p_x = 3*8 = 24 <= 33!
    # Check: rk_R(4) = 72 (from exp17 for r=4, c=2, u=1!), 72 * 11 = 792 vs unk ~ 950 -> POSITIVE NULLITY!
    b, rc, cc, uc = 6, 4, 2, 1
    Ks, Ns, As, s_req = 6, 11, 8, 4
    mons = [
        (y, z, e, w)
        for y in range(b + 1)
        for z in range(rc + 1)
        for e in range(cc + 1)
        for w in range(uc + 1)
        if y + z + e + w <= b and z + 2 * e + 3 * w <= rc and e + 2 * w <= cc
    ]
    cols = []
    for y, z, e, w in mons:
        dmax = (b - (y + z + e + w)) * Ks + (z + 2 * e + 3 * w)
        for a in range(dmax + 1):
            cols.append((y, z, e, w, a))
    col_idx = {c: i for i, c in enumerate(cols)}
    n_unk = len(cols)
    max_a = max(c[4] for c in cols)

    rng = random.Random(137)
    sites = list(range(1, Ns + 1))
    w_word = [0] * As + [rng.randrange(1, P) for _ in range(Ns - As)]

    def site_rows(xv, wv, s_ord):
        eqs = defaultdict(dict)
        x_pows = {a: [(k, comb(a, k) * pow(xv, a - k, P) % P) for k in range(min(a, s_ord - 1) + 1)] for a in range(max_a + 1)}
        for y, z, e, w in mons:
            dmax = (b - (y + z + e + w)) * Ks + (z + 2 * e + 3 * w)
            fy = factorial(y)
            y_terms = []
            for d0 in range(y + 1):
                if wv == 0 and d0 > 0:
                    continue
                w0p = pow(wv, d0, P)
                rem1 = y - d0
                for da in range(rem1 + 1):
                    if da >= s_ord:
                        break
                    for db in range(rem1 - da + 1):
                        if da + 2 * db >= s_ord:
                            break
                        for dc in range(rem1 - da - db + 1):
                            if da + 2 * db + 3 * dc >= s_ord:
                                break
                            de = rem1 - da - db - dc
                            tp = da + 2 * db + 3 * dc + 4 * de
                            if tp >= s_ord:
                                continue
                            cf = fy // (factorial(d0) * factorial(da) * factorial(db) * factorial(dc) * factorial(de))
                            if db % 2 == 1:
                                cf = -cf
                            cf = (cf * w0p) % P
                            if cf:
                                y_terms.append((tp, z + da, e + db, w + dc, de, cf))
            for a in range(dmax + 1):
                ci = col_idx[(y, z, e, w, a)]
                for tk, xc in x_pows[a]:
                    if not xc:
                        continue
                    for tp, z2, e2, w2, et2, yc in y_terms:
                        tt = tk + tp
                        if tt >= s_ord:
                            continue
                        key = (tt, z2, e2, w2, et2)
                        v = (eqs[key].get(ci, 0) + xc * yc) % P
                        if v:
                            eqs[key][ci] = v
                        elif ci in eqs[key]:
                            del eqs[key][ci]
        return list(eqs.values())

    pv = {}
    for a in range(b * Ks + 1):
        ci = col_idx[(0, 0, 0, 0, a)]
        pv[ci] = {ci: 1}
    for xv, wv in zip(sites, w_word):
        for row in site_rows(xv, wv, s_req):
            r = reduce_row(row, pv)
            if r:
                k_max = max(r)
                iv = pow(r[k_max], -1, P)
                pv[k_max] = {c: v * iv % P for c, v in r.items()}

    nullity = n_unk - len(pv)
    print(f"  Scaled model: b={b}, r={rc}, c={cc}, u={uc}, K_s={Ks}, N_s={Ns}, A_s={As}, s_req={s_req}")
    print(f"  n_unk = {n_unk}, rank = {len(pv)}, NULLITY = {nullity}")
    assert nullity > 0

    free_cols = [i for i in range(n_unk) if i not in pv]
    sol = [0] * n_unk
    for fc in free_cols:
        sol[fc] = rng.randrange(1, P)
    for k in sorted(pv.keys()):
        s_val = sum(v * sol[j] for j, v in pv[k].items() if j != k) % P
        sol[k] = (-s_val) % P

    R_dict = {cols[ci]: val for ci, val in enumerate(sol) if val}
    P_f0 = {a: val for (y, z, e, w, a), val in R_dict.items() if (y, z, e, w) == (0, 0, 0, 1)}

    s_list, p_list = [], []
    for xv, wv in zip(sites, w_word):
        R_by_t = defaultdict(int)
        P_by_t = defaultdict(int)
        for (y, z, e, w, a), val in R_dict.items():
            x_t = [(k, comb(a, k) * pow(xv, a - k, P) % P) for k in range(min(a, s_req) + 1)]
            fy = factorial(y)
            for d0 in range(y + 1):
                if wv == 0 and d0 > 0:
                    continue
                w0p = pow(wv, d0, P)
                rem1 = y - d0
                for da in range(rem1 + 1):
                    if da > s_req:
                        break
                    for db in range(rem1 - da + 1):
                        if da + 2 * db > s_req:
                            break
                        for dc in range(rem1 - da - db + 1):
                            if da + 2 * db + 3 * dc > s_req:
                                break
                            de = rem1 - da - db - dc
                            tp = da + 2 * db + 3 * dc + 4 * de
                            if tp > s_req:
                                continue
                            cf = fy // (factorial(d0) * factorial(da) * factorial(db) * factorial(dc) * factorial(de))
                            if db % 2 == 1:
                                cf = -cf
                            cf = (cf * w0p * val) % P
                            if not cf:
                                continue
                            for tk, xc in x_t:
                                tt = tk + tp
                                if tt <= s_req:
                                    kR = (tt, z + da, e + db, w + dc, de)
                                    R_by_t[kR] = (R_by_t[kR] + cf * xc) % P
                                    if w == 1:
                                        kP = (tt, z + da, e + db, dc, de)
                                        P_by_t[kP] = (P_by_t[kP] + cf * xc) % P
        sx = min((k[0] for k, v in R_by_t.items() if v != 0), default=s_req + 1)
        px = min((k[0] for k, v in P_by_t.items() if v != 0), default=s_req + 1)
        s_list.append(sx)
        p_list.append(px)

    # Exact irreducibility in F_p(X)[Y, Z, E, W] (R = V + (a0 + a1*Z)*W):
    x0 = 987654321
    def eval_Y(zf, ef, wf):
        poly = [0] * (b + 1)
        for (y, z, e, w, a), val in R_dict.items():
            if (z, e, w) == (zf, ef, wf):
                poly[y] = (poly[y] + val * pow(x0, a, P)) % P
        while len(poly) > 1 and poly[-1] == 0:
            poly.pop()
        return poly

    def pgcd(A_p, B_p):
        while len(B_p) > 1 or B_p[0] != 0:
            rem = A_p[:]
            inv_b = pow(B_p[-1], -1, P)
            while len(rem) >= len(B_p) and (len(rem) > 1 or rem[0] != 0):
                fac = rem[-1] * inv_b % P
                sh = len(rem) - len(B_p)
                for i in range(len(B_p)):
                    rem[sh + i] = (rem[sh + i] - fac * B_p[i]) % P
                while len(rem) > 1 and rem[-1] == 0:
                    rem.pop()
            A_p, B_p = B_p, rem
        return A_p

    a0_p, a1_p, e2_p = eval_Y(0, 0, 1), eval_Y(1, 0, 1), eval_Y(0, 2, 0)
    g_a = pgcd(a0_p, a1_p)
    irred = (len(g_a) == 1 and g_a[0] != 0 and (len(e2_p) > 1 or e2_p[0] != 0))
    m_eta = sum(1 for sx, px in zip(s_list, p_list) if px == sx - 1)
    print(f"  deg(a0)={len(a0_p)-1}, deg(a1)={len(a1_p)-1}, deg(gcd(a0,a1))={len(g_a)-1}, deg([E^2]V)={len(e2_p)-1} => IRREDUCIBLE={irred}")
    print(f"  P(f_0) nonzero={bool(P_f0)}, deg P(f_0)={max(P_f0)} <= (b-1)K_s+3={(b-1)*Ks+3}")
    print(f"  s_x = {s_list}")
    print(f"  p_x = {p_list}  (sum on S_f0 = {sum(p_list[:As])} <= deg P(f_0) = {max(P_f0)})")
    print(f"  M_eta = {m_eta}/{Ns} ({100.0*m_eta/Ns:.1f}% of ALL sites have p_x = s_x - 1!!)")
    assert irred and m_eta == Ns and all(sx == s_req for sx in s_list) and bool(P_f0)
    print("  >>> VERIFIED EXPLICIT IRREDUCIBLE M_eta = 100% EQUATION OVER F_p!! <<<")


def part3_sq13_exact_new_heights():
    print("\n==========================================================================")
    print("3. EXACT NEW CERTIFIED HEIGHTS FOR sq13 DOUBLE & SIMPLE (Nonlinear rank13 LP, D=4000, T=1660)")
    print("==========================================================================")
    b, R = 10, 5
    u, z = divmod(R, 2)
    D, T = 4000, 1660
    wp = safe_wider_cost(b, R, D, T)
    assert wp < LIMIT
    base = ranks(D, T)
    co = ranks(D - b, T - R)
    n = base[0][0] - co[0][0]
    d = base[0][1] - co[0][1] - b * co[0][0]

    def C_site(L, s):
        j = base[L][2]
        r_co = co[L - s][2] if L > s else 0
        full = sample(T, 0, 0, L - D - 1)
        dd = max(0, b - u + z - s)
        ex_c = full - sample(T, u, z, L - D - 1 + dd) + sample(T, u, z, L - T - b)
        return j - r_co + ex_c

    # Check ALL steps of SIMPLE and DOUBLE at each A in SCORES via binary search on h in [200, 3849]!
    for simple in (True, False):
        path = SIMPLE if simple else DOUBLE
        prev = [P8, U_polar, H_polar]
        if not simple:
            prev.append(((F_term, 7, 1),))
        step_data = []
        for idx, (pol, _) in enumerate(path):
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
            # Use exact bound (10 - l_g)*(k + 5) + 5 <= (10 - l_g)*k + 50 (keep conservative +50 to match sq13.py!)
            prices_base.extend([(1, N + 5), (10 - l_g, 50)])
            cols.append(order(t, pol))
            step_data.append((idx, cols, prices_base))
            prev.append(pol)

        # Precompute C_site at L0 = 3028 (optimal for 70.65) and 3032 (optimal for 71.00)
        L_choices = [3024, 3028, 3032, 3036]
        c_vecs = {}
        fees = {}
        for L0 in L_choices:
            c_vecs[L0] = [C_site(L0, s % 9) for s in range(18)]
            full_L0 = sample(T, 0, 0, L0 - D - 1)
            sig_L0 = co[L0][3]
            fees[L0] = 12 * full_L0 + 48 * b * sig_L0 + 5 * C_site(L0, 8)

        print(f"\n  Chain: sq13 {'SIMPLE' if simple else 'DOUBLE'} (D={D}, T={T}, price={wp/1e15:.2f}T << 269.65T)")
        for A_val, tag, old_h in [
            (178808, "70.65", 3849 if simple else 3639),
            (178779, "70.68", 3849 if simple else 3598),
            (178759, "70.70", 3826 if simple else 3570),
            (178740, "70.72", 3800 if simple else 3544),
            (178469, "71.00", 3421 if simple else 3166),
        ]:
            # Only bottleneck steps can fail (for SIMPLE: steps 5,6; for DOUBLE: step 5; verify all steps at final h!)
            def chain_passes(h_val):
                kv = 131071 + h_val
                for idx, cols, pbase in step_data:
                    V_vec = [nk * kv + jj - (A_val if i == len(pbase) - 2 else 0) for i, (nk, jj) in enumerate(pbase)]
                    step_ok = False
                    for L0 in L_choices:
                        lhs = n * A_val * L0 - d * kv - fees[L0]
                        rhs, _ = solve_lp_max_with_sol(c_vecs[L0], cols, V_vec, N)
                        if lhs > rhs:
                            step_ok = True
                            break
                    if not step_ok:
                        return False
                return True

            lo, hi = old_h, 3850
            while lo + 1 < hi:
                mid = (lo + hi) // 2
                if chain_passes(mid):
                    lo = mid
                else:
                    hi = mid
            assert chain_passes(lo)
            print(f"    {tag} (A={A_val}): koala_v13 h = {old_h:4d}  -->  NEW EXACT h = {lo:4d}  (GAIN = +{lo - old_h:3d} heights!)")


def part4_r4_H0_0_miss_order():
    print("\n==========================================================================")
    print("4. CHECK r=4, H_0=0 WITH EXACT MISS ORDER m_b = 1 ON P AT s = b (b=30)")
    print("==========================================================================")
    # From exp11: for r=4, H_0=0, P = dR/dW has exact miss order m_b = 1 at s = b (and m_s = 0 for s < b)!
    # Wait: j_P(s) = max(0, s - 1) for s < b, and at s = b, P_tilde has ord >= b - 1 AND miss order m_b = 1!
    # So L_s = L_0 - th * (max(0, s - 1) - (1 if s == b else 0)), and C_net(b) = C(L_b, b) - n * th * 1!
    # Does this change A_min or ratio at b=30, R=4?
    b, R = 30, 4
    D, T = 800, 380
    base = ranks(D, T)
    co = ranks(D - b, T - R)
    n = base[0][0] - co[0][0]
    d = base[0][1] - co[0][1] - b * co[0][0]
    u, z = divmod(R, 2)
    Bp = (b - 1) * K + 3
    for A_val, tag in [(A_7065, "70.65"), (A_7100, "71.00")]:
        best_nom = 0
        best_wm = 0
        for L0 in range(720, 840, 4):
            full_L0 = sample(T, 0, 0, L0 - D - 1)
            sig_L0 = co[L0][3]
            fee = 12 * full_L0 + 48 * b * sig_L0
            for th in range(6, 15):
                lhs = n * (A_val * L0 - th * Bp) - d * K - fee
                if lhs <= 0:
                    continue
                c_nom = 0
                c_wm = 0
                for s in range(0, b + 1):
                    # Without m_b=1
                    Ls = max(0, L0 - th * max(0, s - 1))
                    j = base[Ls][2]
                    rc = co[Ls - s][2] if Ls > s else 0
                    fs = sample(T, 0, 0, Ls - D - 1)
                    dd = max(0, b - u + z - s)
                    ex = fs - sample(T, u, z, Ls - D - 1 + dd) + sample(T, u, z, Ls - T - b)
                    c1 = j - rc + ex
                    if c1 > c_nom:
                        c_nom = c1
                    # With m_b=1 at s=b
                    ms = 1 if s == b else 0
                    Ls2 = max(0, L0 - th * (max(0, s - 1) - ms))
                    j2 = base[Ls2][2]
                    rc2 = co[Ls2 - s][2] if Ls2 > s else 0
                    fs2 = sample(T, 0, 0, Ls2 - D - 1)
                    ex2 = fs2 - sample(T, u, z, Ls2 - D - 1 + dd) + sample(T, u, z, Ls2 - T - b)
                    c2 = j2 - rc2 + ex2 - n * th * ms
                    if c2 > c_wm:
                        c_wm = c2
                best_nom = max(best_nom, lhs / (N * c_nom))
                best_wm = max(best_wm, lhs / (N * c_wm))
        print(f"  b=30, R=4, {tag}: without m_b=1 -> {best_nom:.6f} | with m_b=1 (H_0=0) -> {best_wm:.6f}")


if __name__ == "__main__":
    part1_pigeonhole_r12()
    part2_explicit_fp_counterexample()
    part3_sq13_exact_new_heights()
    part4_r4_H0_0_miss_order()
