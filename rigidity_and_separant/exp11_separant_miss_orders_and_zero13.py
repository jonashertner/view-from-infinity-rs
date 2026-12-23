"""EXACT FINITE-FIELD TESTS OF:
1. Miss orders m_s vs hit orders j_s of the separant P = dR/dW when:
   (a) H_0 = 0 (W absent from top jet layer b => deg(P) <= b - 2!),
   (b) b = 10, r = 5, u = 1, H_0 = 2 with zero13.md identities (P8, U=0, V=0)!
2. On zero13.md (the EXACT open 8x1 U=0 decic case at b=10!):
   Does imposing P8, U=0, V=0 force p_x >= s_x at s = 8, OR force a NEW polar identity,
   OR give a combined (s_x, p_x) bound that closes 8x1 U=0 at 70.65 / 71.00?!
3. Check the EXACT 4-cap (D=800, H, C, T) + universal separant bound at 70.65 / 71.00!
"""
import sys
from math import comb
from collections import defaultdict

sys.path.insert(0, "../proofs_v14")
from flags import P as P_MOD, N, K, A
from lin13 import B, C, D as D_term, F as F_term, G, residual, P8
from sq13 import U as U_polar
from zero13 import V as V_polar
from nonic import pivots, clean_eq


def check_zero13_p_x():
    print("=== 1. Exact check of p_x vs s_x on zero13.md (b=10, r=5, u=1, H_0=2, P8 + U=0 + V=0) ===")
    supp = residual(2)
    prev = [P8, U_polar, V_polar]
    # Also test WITH [B] deg<=4, [C] deg<=3 (already forced by U=0 + P8!)
    pv_all = pivots(supp, 8, prev)

    def exp_y(y, z, e, w, max_t):
        out = []
        for a in range(y + 1):
            for b in range(y - a + 1):
                for d in range(y - a - b + 1):
                    h = y - a - b - d
                    t = a + 2 * b + 3 * d + 4 * h
                    if t < max_t:
                        c = (comb(y, a) * comb(y - a, b) * comb(y - a - b, d) * ((-1) ** b)) % P_MOD
                        out.append((t, (z + a, e + b, w + d, h), c))
        return out

    def in_span(pivs, row):
        row = dict(row)
        while row:
            k = max(row)
            if k not in pivs:
                return False
            x = row[k]
            for j, c in pivs[k].items():
                nv = (row.get(j, 0) - x * c) % P_MOD
                if nv:
                    row[j] = nv
                else:
                    row.pop(j, None)
        return True

    # Check how nonic.pivots indexes columns! Let's inspect one key of pv_all[1].
    sample_key = next(iter(pv_all[1]))
    print("  nonic.pivots key format:", sample_key)

    # Check for s = 4..8: in pv_all[s], how many monomials of [t^{s-1}] P_tilde are NOT in span?
    for s in range(4, 9):
        pivs = pv_all[s]
        peqs = defaultdict(dict)
        for (z, e, w), dmax in supp.items():
            if w != 1:
                continue
            for y in range(dmax + 1):
                for t, q, c in exp_y(y, z, e, 0, s):
                    a = (s - 1) - t
                    if a >= 0:
                        # Check nonic.pivots column tuple format!
                        col = (a, y, (z, e, 1)) if len(sample_key) == 3 else (a, y, z, e, 1)
                        eq = peqs[q]
                        nv = (eq.get(col, 0) + c) % P_MOD
                        if nv:
                            eq[col] = nv
                        else:
                            eq.pop(col, None)
        # Verify [t^{s-2}] P_tilde IS 100% in span (sanity check on key format!)
        p_check = defaultdict(dict)
        for (z, e, w), dmax in supp.items():
            if w != 1:
                continue
            for y in range(dmax + 1):
                for t, q, c in exp_y(y, z, e, 0, s - 1):
                    a = (s - 2) - t
                    if a >= 0:
                        col = (a, y, (z, e, 1)) if len(sample_key) == 3 else (a, y, z, e, 1)
                        eq = p_check[q]
                        nv = (eq.get(col, 0) + c) % P_MOD
                        if nv:
                            eq[col] = nv
                        else:
                            eq.pop(col, None)
        bad_check = [q for q, eq in p_check.items() if not in_span(pivs, eq)]
        assert not bad_check, f"Key format mismatch! {len(bad_check)} failed at s-2"
        free_q = [q for q, eq in peqs.items() if not in_span(pivs, eq)]
        print(
            f"  zero13 s={s}: [t^{s-2}]P 100% zero OK | [t^{s-1}]P has {len(peqs)} monomials, "
            f"{len(free_q)} NOT forced zero (sample: {sorted(free_q)[:5]})"
        )


def check_separant_miss_order():
    """Test whether P = dR/dW has a NONZERO miss order m_s at s = b-1, b when H_0 = 0
    (i.e. W absent from top jet layer b => deg(P) <= b - 2)!
    Test for b = 6, r = 4, H_0 = 0 (and b = 10, r = 5, H_0 = 0)!
    A miss order m_s >= 1 means EVERY coefficient of t^a (Y-w)^y Z^z E^e in P with a < m_s
    lies in the row space of R_tilde mod t^s!
    """
    print("\n=== 2. Exact Miss-Order Check m_s of P = dR/dW when H_0 = 0 (W absent from top layer b) ===")

    def test_miss(b, r, H0):
        # Build support for (b, r, u=1, H0):
        supp = {}
        for w in (0, 1):
            for e in range((r - 3 * w) // 2 + 1):
                for z in range(r - 3 * w - 2 * e + 1):
                    h = z + e + w
                    d = b - h - int(h > H0)
                    if d >= 0:
                        supp[(z, e, w)] = d
        pv_all = pivots(supp, b, [])
        sample_key = next(iter(pv_all[1]))

        def in_span(pivs, row):
            row = dict(row)
            while row:
                k = max(row)
                if k not in pivs:
                    return False
                x = row[k]
                for j, c in pivs[k].items():
                    nv = (row.get(j, 0) - x * c) % P_MOD
                    if nv:
                        row[j] = nv
                    else:
                        row.pop(j, None)
            return True

        miss_orders = []
        for s in range(0, b + 1):
            pivs = pv_all[s]
            # Largest m such that for ALL a < m, ALL y, z, e in P (w=1): col (a, y, (z,e,1)) is in span!
            m = 0
            while m < s:
                all_zero = True
                for (z, e, w), dmax in supp.items():
                    if w != 1:
                        continue
                    for y in range(dmax + 1):
                        col = (m, y, (z, e, 1)) if len(sample_key) == 3 else (m, y, z, e, 1)
                        if not in_span(pivs, {col: 1}):
                            all_zero = False
                            break
                    if not all_zero:
                        break
                if all_zero:
                    m += 1
                else:
                    break
            miss_orders.append(m)
        print(f"  b={b:2d}, r={r}, H0={H0}: P miss orders m_s for s=0..{b}: {miss_orders}")

    test_miss(6, 4, 0)
    test_miss(8, 4, 0)
    test_miss(10, 4, 0)
    test_miss(10, 5, 0)
    test_miss(10, 5, 1)
    test_miss(10, 5, 2)


if __name__ == "__main__":
    check_zero13_p_x()
    check_separant_miss_order()
