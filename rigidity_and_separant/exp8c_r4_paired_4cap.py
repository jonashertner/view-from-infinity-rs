"""Exact 4-cap paired correction test for b=30, R=4 (c=2, H=4) with H=T, C<T
using exact rank12.corr (multiplier E^2: z=0, e=2, w=0, charge=4, mixed=2, horiz=2)!
Tests if ACTUAL PAIRED 4-cap (including exact extra correction!) beats UNIVERSAL sA_univ = 22.9236 / 22.8820!
"""
import sys

sys.path.insert(0, "../proofs_v14")
from enhance import fast as fast4
from rank12 import corr as corr12, N, K, A, LIMIT

A_7065 = 178808
A_7100 = 178469


def check_paired_4cap_r4():
    print("=== Exact Paired 4-Cap Test for b=30, R=4 (c=2, H=4) with multiplier E^2 ===")
    # Note: rank12.corr(b, HR, CR, R, pt, pv, pb, nu, D, H, C, T, L)
    # For multiplier E^2 (z=0, e=2, w=0):
    #   pt = e + w = 2, pv = w = 0, pb = z + 2e + 3w = 4, nu = b - (z+e+w) = b - 2 = 28!
    # Wait: rank12.corr requires L >= 2*H + b? Let's check rank12.md line 58!
    # In rank12.md: a >= L - t + 1 >= B + b needs L >= 2*B + b! Wait: rank13 and rankplus relaxed B=T!
    # Let's test rank12.corr where valid AND also test rankplus-style relaxation (M = H = T)!
    # Wait: first check exact extra = corr12 for D=800, H=300..360, C=200..260, T=340..420, L=580..620!
    D = 800
    b, hR, cR, rR = 30, 4, 2, 4
    # First check on a small box against brute force!
    from enhance import brute
    box_sm = (10, 5, 4, 7, 13)
    # Verify multiplier E^2 (pt=2, pv=0, pb=4, nu=3-2=1 for b=3, HR=4, CR=2, R=4):
    ex_sm, full_sm = corr12(3, 4, 2, 4, 2, 0, 4, 1, *box_sm)
    j_b = brute(*box_sm)[2]
    f_b = fast4(*box_sm)[2]
    for s in range(4):
        co = (7, 1, 2, 3, 13 - s)
        assert j_b - brute(*co)[2] <= f_b + ex_sm - fast4(*co)[2], f"Failed pairing control at s={s}"
    print("  VERIFIED: E^2 pairing control passes exact brute-force check!")

    # Now test D=800 with valid H (L >= 2*H + b => H <= (L - 30)/2 ~ 285!) and ALSO larger D=1200, 1600!
    # Wait: for rankplus (H = T, no L >= 2*H+b needed because M = H is relaxed globally!),
    # check rankplus.py S() formula with E^2!
    from rankplus import S as S_rp

    def corr_rp_E2(b, cR, rR, D, T, C, L):
        """Exact rankplus-style correction for H = T, C < T, R=(b, rR, cR, rR) using E^2 (z=0,e=2,w=0).
        Check shifted cofactor indices:
          t' = t - 2, v' = v, r' = r, charge l' = l - 4.
          c_t = min(C, T - t), h = min(v, c_t - v), q = t - v, l_0 = c_t - v - h, d = D+1-L-T+2t+v-h.
          c' = min(C - cR, (T - rR) - (t - 2)) = min(C - 2, T - t - 2)!
          h' = min(v, c' - v).
          Cofactor upper bound on l': min(t' - v' + h' - r, c' - v' - h' + r) ? Wait:
          In rankplus.md:
            q_* = min(t - v, c_t - v - h + r)
            For cofactor (t', v', r) with T' = T - 4, C' = C - 2, shift l' = l - 4:
            e' = t' + l' - T' - j' = (t-2) + (l-4) - (T-4) - (h'-r) = t + l - T - h + r + (h - h' - 2) = e + (h - h' - 2).
            Wait: check u_c = (T-4) - v + min(c' - (t-2), h' - r) = T - 4 - v + min(c' - t + 2, h' - r).
            So l <= u_c + 4 = T - v + min(c' - t + 2, h' - r) <= T - v + min(c_t - t, h - r) since c' <= c_t - 2 and h' <= h!
            Substitute into e = t + l - T - (h - r):
              e <= t - v + min(c' - t + 2, h' - r) - (h - r)
                 = min(c' - v - h + 2 + r, t - v + h' - h)!!
          Check: q' = t - v + h' - h, l' = c' - v - h + 2!
          And paired a range: T + b <= a <= D - (b - 2) (since a - s - 2 <= D - b => a <= D - b + 2 + s; use s=0 -> D-b+2)!
        """
        diff_tot = full_tot = 0
        for t in range(T + 1):
            c = min(C, T - t)
            cc = min(C - cR, T - rR - t + 2)
            for v in range(1, min(t, c)):
                h = min(v, c - v)
                q = t - v
                l = c - v - h
                d = D + 1 - L - T + 2 * t + v - h
                plus = S_rp(h, q, l, d)
                if plus == 0:
                    continue
                full_tot += plus
                hh = min(v, cc - v)
                qc = q + hh - h
                lc = cc - v - h + 2
                minus = 0 if (q < 2 or hh <= 0) else S_rp(hh, qc, lc, d - (b - 2)) - S_rp(hh, qc, lc, d - D - 1 + T + b)
                assert 0 <= minus <= plus, (t, v, plus, minus)
                diff_tot += plus - minus
        return diff_tot, full_tot

    # Brute-force verify corr_rp_E2 on small boxes!
    for T_s in (8, 10):
        for C_s in (5, 6):
            D_s = T_s + 10
            for L_s in (D_s - 2, D_s, D_s + 2):
                ex, _ = corr_rp_E2(3, 2, 4, D_s, T_s, C_s, L_s)
                jb = brute(D_s, T_s, C_s, T_s, L_s)[2]
                fb = fast4(D_s, T_s, C_s, T_s, L_s)[2]
                for s in range(4):
                    co = (D_s - 3, T_s - 4, C_s - 2, T_s - 4, L_s - s)
                    assert jb - brute(*co)[2] <= fb + ex - fast4(*co)[2], (D_s, T_s, C_s, L_s, s)
    print("  VERIFIED: rankplus-style E^2 pairing passes ALL brute-force controls!")

    # Now test ACTUAL PAIRED s_const_max at D=800 for (T, C) near peak!
    for T, C in [
        (440, 280),
        (500, 320),
        (520, 330),
    ]:
        n0, d0, _, _ = fast4(D, T, C, T, 0)
        n1, d1, _, _ = fast4(D - b, T - rR, C - cR, T - rR, 0)
        n = n0 - n1
        d = d0 - d1 - b * n1
        res = []
        for A_val in (A_7100, A_7065):
            best_s, best_L = 0.0, 0
            for L in range(555, 595, 5):
                j0 = fast4(D, T, C, T, L)[2]
                ex, _ = corr_rp_E2(b, cR, rR, D, T, C, L)
                if n * A_val * L - d * K - N * (j0 + ex - fast4(D - b, T - rR, C - cR, T - rR, L)[2]) <= 0:
                    continue
                lo, hi = 0, b
                while lo < hi:
                    mid = (lo + hi + 1) // 2
                    if n * A_val * L - d * K - N * (j0 + ex - fast4(D - b, T - rR, C - cR, T - rR, L - mid)[2]) > 0:
                        lo = mid
                    else:
                        hi = mid - 1
                g0 = n * A_val * L - d * K - N * (j0 + ex - fast4(D - b, T - rR, C - cR, T - rR, L - lo)[2])
                g1 = n * A_val * L - d * K - N * (j0 + ex - fast4(D - b, T - rR, C - cR, T - rR, L - lo - 1)[2])
                sf = lo + g0 / (g0 - g1) if lo < b else float(b)
                if sf > best_s:
                    best_s, best_L = sf, L
            res.append((best_s, best_L))
        print(
            f"  PAIRED (D={D}, T={T:3d}, C={C:3d}): "
            f"71.00 = {res[0][0]:7.4f} (L={res[0][1]}) [vs univ 22.9236] | "
            f"70.65 = {res[1][0]:7.4f} (L={res[1][1]}) [vs univ 22.8820]"
        )


if __name__ == "__main__":
    check_paired_4cap_r4()
