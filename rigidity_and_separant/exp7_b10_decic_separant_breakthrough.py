"""EXACT TEST of TWO potential immediate breakthroughs beyond koala_v13:

Breakthrough Check A (b=10..30):
  Does combining our NEW Universal Separant Order Bound
      sum_{x in S_f} max(0, s_x - 1) <= (b - 1)*K + 3
  with adaptive site lengths L(s) = max(0, ceil(L_0 - theta * max(0, s - 1)))
  STRICTLY RAISE the sufficient sum_{x in S} s_x cutoff U_0(b, R) over koala_v13's
  rank13 / wider13 cutoff (e.g., 1,872,772 at b=10, R=5; 5,635,694 at b=30, R=12)?!

  Derivation:
  For ANY (L_0, theta >= 0) and ANY slope m >= 0:
  Put C_ad(s) = C(L(s), s), and q = max_{0 <= s <= b-H0} (C_ad(s) - m * s).
  Then sum_{x in S} C_ad(s_x) <= N * q + m * sum_{x in S} s_x!
  Meanwhile, for EVERY nonzero-separant f in the list:
  sum_{x in S_f} L(s_x) >= ceil(A * L_0 - theta * ((b - 1)*K + 3)) =: Z_min!
  Hence a sufficient sum_{x in S} s_x cutoff is:
      U_0 = floor( (n * Z_min - d * K - N * q - fee - 1) / m )!!
  Notice: at theta = 0, this reduces EXACTLY to koala_v13's rank13 / wider13!
  At theta > 0, does U_0 STRICTLY INCREASE -- and by how much?!

Breakthrough Check B (b=10, r=5, u=1, 8x1 and 7x1 open cases in koala_v13!):
  Directly check in exact finite-field linear algebra (using lin13 support!)
  whether s_x = 8 (at H_0 = 2, F = [EW]R of deg 8) forces p_x = ord_t(P_tilde) >= 8,
  OR what extra equations on R's coefficients are forced by p_x = s_x - 1!
"""
import sys
from fractions import Fraction as F
from math import ceil, comb

sys.path.insert(0, "../proofs_v14")
from rank13 import N, K, A, LIMIT, ranks, sample, diff, WIDEPRICE, WIDECUT
from wider13 import cost as wider_cost


def test_cutoff_boost():
    print("=== Breakthrough Check A: Does Universal Separant Adaptive L(s) BOOST U_0 = sum(s_x) cutoff?! ===")
    # Test at:
    #   1) b=10, R=5, D=2400, T=1032 (koala_v13's exact WIDEBOX, cutoff = 1,872,772, sq13 needs 1,896,735!)
    #   2) b=10, R=5, D=1500, T=635  (koala_v13's rank13 box, cutoff = 1,869,226)
    #   3) b=10, R=5, D=800,  T=344
    #   4) b=30, R=4, D=800,  T=380  (price = 20.54 T!)
    #   5) b=30, R=12, D=800, T=344  (wider13 cutoff = 5,635,694)
    for b, R, D, T, s_cap, v13_ref in [
        (10, 5, 800, 344, 8, 1866000),
        (10, 5, 1500, 635, 8, 1869226),
        (10, 5, 2400, 1032, 8, 1872772),
        (10, 6, 2400, 1032, 8, 1866162),
        (30, 4, 800, 380, 30, 5788000),
        (30, 12, 800, 344, 30, 5635694),
    ]:
        base = ranks(D, T)
        co = ranks(D - b, T - R)
        n = base[0][0] - co[0][0]
        d = base[0][1] - co[0][1] - b * co[0][0]
        u, z = divmod(R, 2)
        Bp = (b - 1) * K + 3

        def C_site(L, s):
            if L <= 0:
                return 0
            j = base[L][2]
            r_co = co[L - s][2] if L > s else 0
            full = sample(T, 0, 0, L - D - 1)
            dd = max(0, b - u + z - s)
            ex = full - sample(T, u, z, L - D - 1 + dd) + sample(T, u, z, L - T - b)
            return j - r_co + ex

        # Compare theta = 0 (koala_v13) vs optimal theta > 0 (OUR NEW SEPARANT-ADAPTIVE METHOD)!
        def best_U0(allow_theta):
            best_u = -1
            best_cfg = None
            L_lo = int(0.70 * D)
            L_hi = int(0.95 * D) if allow_theta else int(0.82 * D)
            L_step = max(2, D // 120)
            th_list = [F(0)] if not allow_theta else [F(t, 2) for t in range(0, int(D // 20), max(1, D // 400))]
            for L0 in range(L_lo, L_hi + 1, L_step):
                full_L0 = sample(T, 0, 0, L0 - D - 1)
                sig_L0 = co[L0][3]
                fee = 12 * full_L0 + 48 * b * sig_L0
                for th in th_list:
                    Zmin = ceil(A * L0 - th * Bp)
                    if Zmin <= 0:
                        continue
                    lhs = n * Zmin - d * K - fee
                    vals = [C_site(max(0, ceil(L0 - th * max(0, s - 1))), s) for s in range(s_cap + 1)]
                    # Check if ALREADY unconditional (max(vals) * N < lhs)!
                    if max(vals) * N < lhs:
                        return 10**9, (L0, float(th), 0)
                    # Try slopes m between consecutive points (upper convex hull of vals!)
                    # Actually, we want to maximize (lhs - N * q(m)) / m where q(m) = max_s (vals[s] - m*s)!
                    # The optimal m > 0 occurs at slopes between pairs (s1, s2) with vals[s2] > vals[s1]!
                    cand_ms = set()
                    for s1 in range(s_cap):
                        for s2 in range(s1 + 1, s_cap + 1):
                            if vals[s2] > vals[s1]:
                                cand_ms.add((vals[s2] - vals[s1]) // (s2 - s1))
                                cand_ms.add((vals[s2] - vals[s1] + s2 - s1 - 1) // (s2 - s1))
                    for m in cand_ms:
                        if m <= 0:
                            continue
                        q = max(v - m * s for s, v in enumerate(vals))
                        num = lhs - N * q - 1
                        if num <= 0:
                            continue
                        u0 = num // m
                        if u0 > best_u:
                            best_u = u0
                            best_cfg = (L0, float(th), m)
            return best_u, best_cfg

        u_v13, cfg0 = best_U0(False)
        u_new, cfg1 = best_U0(True)
        print(
            f"  b={b:2d}, R={R:2d} (D={D:4d},T={T:4d}, cap={s_cap:2d}): "
            f"theta=0: {u_v13:9d} (cfg={cfg0[:2]}) | "
            f"ADAPTIVE: {u_new:9d} (cfg={cfg1[:2]}) | GAIN = {u_new - u_v13:+9d}!!"
        )


def test_p_x_on_b10_ew_support():
    """Breakthrough Check B: On the EXACT b=10, r=5, u=1, H_0=2 support (with F = [EW]R of deg 8!),
    check in exact finite-field linear algebra:
    What is the MINIMUM possible value of p_x = ord_t(P_tilde) when s_x = 8, 7, 6, ...?
    AND if p_x = s_x - 1 occurs at s_x = 8 (i.e. p_x = 7), WHAT exact linear equations on the
    coefficients of R (in particular on F = [EW]R!) are forced?!
    """
    print("\n=== Breakthrough Check B: Exact Finite-Field Check of p_x vs s_x on b=10, r=5, u=1, H0=2 ===")
    P_MOD = 2130706433
    # Build the exact support of b=10, r=5, c=3, u=1, H0=2:
    # Monomials (z, e, w) with w <= 1, e + 2w <= 3, z + 2e + 3w <= 5:
    # Max Y degree for each (z, e, w): 10 - z - e - w - int(z+e+w > 2)!
    support = {}
    for w in (0, 1):
        for e in range(4 - 2 * w):
            for z in range(6 - 2 * e - 3 * w):
                h = z + e + w
                d = 10 - h - int(h > 2)
                support[(z, e, w)] = d
    print("  Allowed (z,e,w) -> max Y-deg:", sorted(support.items()))

    # Check: can a polynomial in this support have s_x = 8 and p_x = 7 at t = 0?
    # Build linear system: variables are coefficients c_{a, y, z, e, w} for a < 8 (t^a * (Y-w)^y * Z^z * E^e * W^w),
    # imposing R_tilde == 0 mod t^8!
    # Then check if P_tilde == 0 mod t^8 is AUTOMATICALLY implied (meaning p_x >= 8 ALWAYS!),
    # OR if there is a solution with [t^7] P_tilde != 0 (and check WHICH monomials of [t^7] P_tilde can be nonzero!)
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

    # Solve R_tilde == 0 mod t^s for s = 4, 5, 6, 7, 8 and check max rank of [t^{s-1}] P_tilde in the nullspace!
    # Wait: equivalently, test if EVERY coefficient of [t^{s-1}] P_tilde lies in the row space of R_tilde mod t^s!
    from collections import defaultdict

    def add_row(pivots, row):
        row = dict(row)
        while row:
            k = min(row)
            x = row[k]
            if k not in pivots:
                inv = pow(x, -1, P_MOD)
                pivots[k] = {j: (v * inv) % P_MOD for j, v in row.items()}
                return True
            for j, c in pivots[k].items():
                nv = (row.get(j, 0) - x * c) % P_MOD
                if nv:
                    row[j] = nv
                else:
                    row.pop(j, None)
        return False

    def in_span(pivots, row):
        row = dict(row)
        while row:
            k = min(row)
            if k not in pivots:
                return False
            x = row[k]
            for j, c in pivots[k].items():
                nv = (row.get(j, 0) - x * c) % P_MOD
                if nv:
                    row[j] = nv
                else:
                    row.pop(j, None)
        return True

    for s in range(4, 9):
        # Rows of R_tilde mod t^s
        eqs = defaultdict(dict)
        for (z, e, w), dmax in support.items():
            for y in range(dmax + 1):
                for t, q, c in exp_y(y, z, e, w, s):
                    for a in range(s - t):
                        col = (a, y, z, e, w)
                        eq = eqs[(a + t, q)]
                        nv = (eq.get(col, 0) + c) % P_MOD
                        if nv:
                            eq[col] = nv
                        else:
                            eq.pop(col, None)
        pivs = {}
        for eq in eqs.values():
            add_row(pivs, eq)

        # Now compute ALL equations of [t^{s-1}] P_tilde!
        # P has w = 1 terms of R (with w -> 0):
        peqs = defaultdict(dict)
        for (z, e, w), dmax in support.items():
            if w != 1:
                continue
            for y in range(dmax + 1):
                for t, q, c in exp_y(y, z, e, 0, s):
                    a = (s - 1) - t
                    if a >= 0:
                        col = (a, y, z, e, 1)
                        eq = peqs[q]
                        nv = (eq.get(col, 0) + c) % P_MOD
                        if nv:
                            eq[col] = nv
                        else:
                            eq.pop(col, None)
        free_q = [q for q, eq in peqs.items() if not in_span(pivs, eq)]
        print(
            f"  s={s}: R_tilde mod t^{s} has {len(pivs)} pivots | "
            f"[t^{s-1}] P_tilde has {len(peqs)} monomials, {len(free_q)} NOT forced zero "
            f"(sample free q=(Z,E,W,eta): {sorted(free_q)[:6]})"
        )
        # Also check [t^{s-2}] P_tilde (must be 0 free!)
        # And check if forcing [Y^8 E W] != 0 changes anything (it's at t^8, doesn't enter t < 8!)


if __name__ == "__main__":
    test_cutoff_boost()
    test_p_x_on_b10_ew_support()
