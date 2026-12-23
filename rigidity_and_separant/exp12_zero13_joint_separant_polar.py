"""TEST JOINT SEPARANT P + POLARS (H, F^[i], B, C, D, ...) ADAPTIVE SITE LENGTHS
ON THE EXACT OPEN b=10 DECIC FRONTIER (zero13.md 8x1 U=0, sq13.md 8x1 U!=0, AND 7x1)
AT h = 3849, 70.65 (A=178808) AND 71.00 (A=178469)!!

Idea:
In koala_v13, lin13.md used ONE polar Q_2 with L_s = L_0 - theta_2 * (j_2 - m_2),
and rank13 used uniform L_0.
We now have OUR NEW UNIVERSAL SEPARANT BOUND:
  Q_1 = P = dR/dW: M_1 = 9*K + 3, j_1(s) = max(0, s - 1) [universal!], m_1(s) = 0!
AND for EVERY nonzero polar Q_2 (e.g. H = F^[6] + G^[5] - C^[4] of Y-deg 2 and M_2 = 2*K + 5,
or F^[7] of Y-deg 1 and M_2 = K + 5, or F itself of M_2 = 8*K + 5, or ANY grade-l polar!),
we can combine BOTH Q_1 = P AND Q_2 (and Q_3!) into ONE adaptive site-length schedule:
  L_s = max(0, ceil(L_0 - theta_1 * max(0, s - 1) - sum_r theta_r * (j_r(s) - m_r(s))))!
Then for EVERY nonzero-separant f not annulling Q_2, ..., Q_r (only O(1) excluded f!):
  Z_min = ceil(A * L_0 - theta_1 * M_1 - sum_r theta_r * M_r) + sum_{x in S} (sum_r theta_r * m_r(s_x))!
So the net site cost at order s is:
  C_net(s) := C(L_s, s) - n * sum_r theta_r * m_r(s)!!
AND we win UNCONDITIONALLY (for ALL site distributions s_1, ..., s_N!) if:
  n * ceil(A * L_0 - theta_1 * M_1 - sum_r theta_r * M_r) - d * K - fee > N * max_{0 <= s <= 8} C_net(s)!!

LET'S TEST THIS EXACT FORMULA ON:
  1. zero13.md (b=10, 8x1, U=0, P8=0, V=0)!
  2. 7x1 (b=10, r=5, deg_Y(F)=7, H_0=0,1,2)!
  3. Generic b=10, r=5, H_0=2 (before even assuming U=0)!
"""
import sys
from fractions import Fraction as F
from math import ceil

sys.path.insert(0, "../proofs_v14")
from flags import N, K, A, LIMIT
from lin13 import B, C, D as D_term, F as F_term, G, residual, P8
from gcd13 import polar
from nonic import pivots, clean_eq
from sq13 import U as U_polar
from zero13 import V as V_polar
from rank13 import ranks, sample
from wider13 import cost as wider_cost

A_7065 = 178808
A_7100 = 178469


def inspect_zero13_polars():
    print("=== 1. Inspecting ALL natural nonzero polars on zero13.md (8x1, P8=U=V=0) ===")
    supp = residual(2)
    prev = [P8, U_polar, V_polar]
    ex = clean_eq(supp, prev)
    pv = pivots(supp, 8, prev)

    # Known guaranteed nonzero polars when deg_Y(F) = 8 (so [Y^8]F != 0):
    # - F^[8] = [Y^8]F (grade 10, Y-deg 0, M = 5!)
    # - F^[7] (grade 9, Y-deg 1, M = K + 5)
    # - H = F^[6] + G^[5] - C^[4] (grade 8, Y-deg 2, M = 2*K + 5)
    # - F^[6] (grade 8, Y-deg 2, M = 2*K + 5)
    # - F^[5], F^[4], ..., F^[0] = F (grade 2..7, M = (10-l)*K + 5)
    # Also check ALL grade-l polars of (F, G, B, C, D) that have high (m_s, j_s)!
    H_pol = ((F_term, 6, 1), (G, 5, 1), (C, 4, -1))
    candidates = [
        ("F^[8] (M=5)", ((F_term, 8, 1),)),
        ("F^[7] (M=K+5)", ((F_term, 7, 1),)),
        ("H=F6+G5-C4 (M=2K+5)", H_pol),
        ("F^[6] (M=2K+5)", ((F_term, 6, 1),)),
        ("F^[5] (M=3K+5)", ((F_term, 5, 1),)),
        ("F^[4] (M=4K+5)", ((F_term, 4, 1),)),
        ("F^[3] (M=5K+5)", ((F_term, 3, 1),)),
        ("F^[2] (M=6K+5)", ((F_term, 2, 1),)),
        ("F^[1] (M=7K+5)", ((F_term, 1, 1),)),
        ("F^[0]=F (M=8K+5)", ((F_term, 0, 1),)),
    ]
    pol_data = []
    for name, pol in candidates:
        l, deg_y, raw_tbl = polar(supp, pv, ex, pol)
        M = (10 - l) * K + 5
        tbl = [(min(v), min(j + vj for j, vj in enumerate(v))) for v in raw_tbl]
        print(f"  {name:22s}: grade={l:2d}, deg_Y={deg_y}, M={M:7d}, (m_s, j_s)={tbl}")
        pol_data.append((name, M, tbl))

    # Also search for ANY linear combination of (F^[i], G^[i-1], B^[i-1], C^[i-2], D^[i-3])
    # at grades 7, 6, 5, 4 that has [Y^8]F != 0 leading term (guaranteed nonzero!) and HIGHER (m_s, j_s)!
    print("\n  Checking grade-7 polars F^[5] + cG*G^[4] + cB*B^[4] + cC*C^[3] (guaranteed nonzero since Y-deg=3!):")
    best_g7 = None
    for cG in range(-3, 4):
        for cB in range(-3, 4):
            for cC in range(-6, 7):
                pol = ((F_term, 5, 1), (G, 4, cG), (B, 4, cB), (C, 3, cC))
                pol = tuple(t for t in pol if t[2] != 0)
                l, dy, raw_tbl = polar(supp, pv, ex, pol)
                tbl = [(min(v), min(j + vj for j, vj in enumerate(v))) for v in raw_tbl]
                score = (tbl[8][1] - tbl[8][0], tbl[7][1] - tbl[7][0], sum(m for m, j in tbl), sum(j for m, j in tbl))
                if best_g7 is None or score > best_g7[0]:
                    best_g7 = (score, (cG, cB, cC), tbl)
    print(f"    Best grade-7 polar: coeffs(G4,B4,C3)={best_g7[1]}, (m_s, j_s)={best_g7[2]}")
    pol_data.append((f"BestG7{best_g7[1]}", 3 * K + 5, best_g7[2]))

    # Now test JOINT (P, Q_2) adaptive site lengths on rank13 (D=1500, T=675 AND D=2400, T=1032)!!
    print("\n=== 2. JOINT (Separant P + Polar Q_2) Adaptive Site-Length Test on zero13.md (b=10, R=5, s<=8) ===")
    b, R, s_cap = 10, 5, 8
    M1 = 9 * K + 3
    u, z = divmod(R, 2)
    for A_val, tag in [(A_7065, "70.65"), (A_7100, "71.00")]:
        D, T = 1500, 645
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
            ex = full - sample(T, u, z, L - D - 1 + dd) + sample(T, u, z, L - T - b)
            return j - r_co + ex

        print(f"\n--- Score {tag} (A={A_val}), D={D}, T={T}, price={wp/1e15:.2f}T ---")
        for name, M2, tbl in pol_data:
            # Test BOTH theta_1 = 0 (polar ONLY, like lin13.md!) and theta_1 > 0 (JOINT P + polar!)
            best_only = (-1e9, None)
            best_joint = (-1e9, None)
            for L0 in range(1140, 1520, 20):
                full_L0 = sample(T, 0, 0, L0 - D - 1)
                sig_L0 = co[L0][3]
                fee = 12 * full_L0 + 48 * b * sig_L0
                for th1 in range(0, 48, 3):
                    for th2 in range(0, 60, 4):
                        Zmin = ceil(A_val * L0 - th1 * M1 - th2 * M2)
                        if Zmin <= 0:
                            continue
                        lhs = n * Zmin - d * K - fee
                        worst_c = -10**30
                        for s in range(s_cap + 1):
                            ms, js = tbl[s]
                            Ls = max(0, ceil(L0 - th1 * max(0, s - 1) - th2 * (js - ms)))
                            c_net = C_site(Ls, s) - n * th2 * ms
                            if c_net > worst_c:
                                worst_c = c_net
                        ratio = lhs / (N * worst_c) if worst_c > 0 else 999.0
                        if th1 == 0 and ratio > best_only[0]:
                            best_only = (ratio, (L0, th1, th2, lhs - N * worst_c))
                        if ratio > best_joint[0]:
                            best_joint = (ratio, (L0, th1, th2, lhs - N * worst_c))
            p_o = "PASS!!" if best_only[0] > 1.0 else "fail  "
            p_j = "PASS!!" if best_joint[0] > 1.0 else "fail  "
            print(
                f"  {name:22s}: Polar-only {p_o} ({best_only[0]:.5f}, {best_only[1][:3]}) | "
                f"JOINT(P+Pol) {p_j} ({best_joint[0]:.5f}, {best_joint[1][:3]})"
            )


if __name__ == "__main__":
    inspect_zero13_polars()
