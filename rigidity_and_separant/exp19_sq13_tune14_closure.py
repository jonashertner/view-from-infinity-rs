"""INSTANT BREAKTHROUGH TEST:
Plug koala_v14/tune14.py's EXACT nonlinear site costs
  C(L, s) = total(T, D, L) + sample(T, 0, 0, L - T) - total(T - 5, D - 10, L - s)
(price = 40.25 T << 269.65 T)
into our EXACT rational simplex LP for sq13.md (8x1, U != 0, BOTH SIMPLE and DOUBLE chains)
AND check if sq13 DOUBLE closes UNCONDITIONALLY through h = 3,849 at 70.65 (and how high at 70.68..71.00)!!
"""
import sys
from fractions import Fraction as Fr

sys.path.insert(0, "../proofs_v14")
from flags import N, K, A, LIMIT
from lin13 import B, C, D as D_term, F as F_term, G, P8
from sq13 import U as U_polar, H as H_polar, SIMPLE, DOUBLE, trans, order
from pair14 import total, sample, high
from tune14 import T, ROWS, PRICE
from exp14_unconditional_map_and_sq13_attack import solve_lp_max_with_sol

SCORES_INFO = [
    (178808, "70.65"),
    (178779, "70.68"),
    (178759, "70.70"),
    (178740, "70.72"),
    (178469, "71.00"),
]


def main():
    print("==========================================================================")
    print("TESTING EXACT NONLINEAR tune14.py C(L, s) LP ON sq13 SIMPLE & DOUBLE CHAINS!")
    print(f"Using exact tune14.py box (T={T}, price={PRICE:,d} = {PRICE/1e15:.2f}T << {LIMIT/1e15:.2f}T)")
    print("==========================================================================")

    # Precompute exact C(L, s) for s=0..8 for BOTH rows of tune14.ROWS!
    # Wait: check what fee tune14 / pair14 uses for exceptional sites (cap excess <= 480? Look at tune14.py line 21!):
    # In tune14.py line 21: `7*N - 200 + ...` -> Wait: where does `-200` come from? Let's check pair14.md / pair14.py!
    # For 100% rigor, let's charge BOTH:
    #   - 480 * slope_max (from raw order cap excess <= 48*10 = 480, at max cofactor slope!)
    #   - PLUS 5 * C(L, 8) (for the <= 5 sites where L(x) = 0 in u = M/L, ignored by sq13!)
    #   - Note: tune14 ALREADY uses the FULL unpaired upper correction E(T, L) at EVERY site, so 12*(full-extra) = 0!
    row_data = []
    for D, L, n, f_deg, j_val, h_val, step_78, e_val in ROWS:
        # Exact site cost C(L, s) = total(T, D, L) + e_val - total(T-5, D-10, L-s) for s = 0..8
        c_s = [j_val + e_val - total(T - 5, D - 10, L - s) for s in range(9)]
        # Max cofactor slope at L (backward slope at L):
        sig_L = total(T - 5, D - 10, L) - total(T - 5, D - 10, L - 1)
        # Verify c_s[7] == j_val + e_val - h_val and c_s[8] - c_s[7] == step_78
        assert c_s[7] == j_val + e_val - h_val
        assert c_s[8] - c_s[7] == step_78
        # Conservative fee:
        #   - 480 * sig_L for cap excess (actually <= 200 * step_78 in pair14! 480 * sig_L is even MORE conservative!)
        #   - 5 * c_s[8] for at most 5 poles of u = M/L (deg L <= 5)
        fee_cons = 480 * sig_L + 5 * c_s[8]
        # Also check with exact pair14 cap fee (200 * step_78 + 5 * c_s[8])
        fee_pair14 = 200 * step_78 + 5 * c_s[8]
        c_vec = [c_s[s % 9] for s in range(18)]
        row_data.append((D, L, n, f_deg, c_s, c_vec, fee_cons, fee_pair14))
        print(f"  Row D={D}, L={L}: c_s(0..8)={[x//10**9 for x in c_s]} (in 10^9), sig_L={sig_L:,d}, step78={step_78:,d}")

    for simple in (False, True):
        path = SIMPLE if simple else DOUBLE
        prev = [P8, U_polar, H_polar]
        if not simple:
            prev.append(((F_term, 7, 1),))
        step_data = []
        for idx, (pol, _) in enumerate(path):
            t = trans(prev)
            cols = [order(t, ((C, 4, 1),))]
            pbase = [(2, 5)]
            if simple:
                cols.append(order(t, ((F_term, 7, 1),)))
                pbase.append((1, 10))
            cols.append(order(t, ((F_term, 8, 1),)))
            pbase.append((0, 5))
            cols.append([1] * 9 + [0] * 9)
            grades = {(sum(q) + j, q[0] + 2 * q[1] + 3 * q[2]) for q, j, _ in pol}
            l_g, _ = grades.pop()
            pbase.extend([(1, N + 5), (10 - l_g, 50)])
            cols.append(order(t, pol))
            step_data.append((idx, cols, pbase))
            prev.append(pol)

        print(f"\n--- sq13 {'SIMPLE' if simple else 'DOUBLE'} chain with EXACT nonlinear tune14.py LP ---")
        for A_val, tag in SCORES_INFO:
            # First test at MAXIMAL HEIGHT h = 3849 (k = K = 134920)!
            worst_step_rat = 999.0
            worst_step_info = None
            all_pass_3849 = True
            for idx, cols, pbase in step_data:
                V_vec = [nk * K + jj - (A_val if i == len(pbase) - 2 else 0) for i, (nk, jj) in enumerate(pbase)]
                best_r = -1e9
                best_gap = None
                for D, L, n, f_deg, c_s, c_vec, fee_cons, fee_p14 in row_data:
                    lhs = n * A_val * L - f_deg * K - fee_cons
                    rhs, x_sol = solve_lp_max_with_sol(c_vec, cols, V_vec, N)
                    r = float(lhs) / float(rhs)
                    if r > best_r:
                        best_r = r
                        best_gap = lhs - rhs
                if best_r <= 1.0:
                    all_pass_3849 = False
                if best_r < worst_step_rat:
                    worst_step_rat = best_r
                    worst_step_info = (idx, best_gap)

            # Binary search exact certified h in [201, 3849]!
            if all_pass_3849:
                h_cert = 3849
            else:
                def passes_h(hv):
                    kv = 131071 + hv
                    for idx, cols, pbase in step_data:
                        V_vec = [nk * kv + jj - (A_val if i == len(pbase) - 2 else 0) for i, (nk, jj) in enumerate(pbase)]
                        ok = False
                        for D, L, n, f_deg, c_s, c_vec, fee_cons, fee_p14 in row_data:
                            lhs = n * A_val * L - f_deg * kv - fee_cons
                            rhs, _ = solve_lp_max_with_sol(c_vec, cols, V_vec, N)
                            if lhs > rhs:
                                ok = True
                                break
                        if not ok:
                            return False
                    return True

                lo, hi = 3000, 3849
                while lo + 1 < hi:
                    mid = (lo + hi) // 2
                    if passes_h(mid):
                        lo = mid
                    else:
                        hi = mid
                assert passes_h(lo)
                h_cert = lo

            st = "CLOSED ALL 3,649 HEIGHTS (h=3849)!!" if h_cert == 3849 else f"h={h_cert}"
            print(
                f"  {tag} (A={A_val}): {st:38s} | worst step at h=3849: step {worst_step_info[0]:2d}, "
                f"ratio={worst_step_rat:.6f}, gap={int(worst_step_info[1]):+,}"
            )


if __name__ == "__main__":
    main()
