"""Check whether 4-cap (D=800, H, C, T) at b=30, R=4 (H=4, c=2, r=4) ACTUALLY crosses
UNIVERSAL sA_univ = 22.9236 (71.00) / 22.8820 (70.65), testing:
1. Larger (H, C, T) beyond (500, 320, 500) with extra=0 (absolute ceiling),
2. Exact zero-correction regime H + C <= T (where enhance.fast IS 100% exact!),
3. Exact paired correction using rankplus.py's exact formula (H = T, C < T)!
"""
import sys

sys.path.insert(0, "../proofs_v14")
from enhance import fast as fast4
from rank13 import N, K, A, LIMIT

A_7065 = 178808
A_7100 = 178469


def check_boundary():
    D = 800
    b, hR, cR, rR = 30, 4, 2, 4
    print("=== A. Push (H, C, T) higher at D=800, b=30, R=4 (extra = 0 lower rank ceiling) ===")
    for H, C, T in [
        (500, 320, 500),
        (560, 360, 560),
        (600, 380, 600),
        (640, 400, 640),
        (680, 440, 680),
        (720, 480, 720),
        (560, 320, 560),
        (600, 350, 600),
        (650, 380, 650),
        # Also test H + C <= T (ZERO extra correction, 100% exact!):
        (400, 200, 600),
        (350, 200, 550),
        (300, 200, 500),
        (450, 250, 700),
    ]:
        if T > D or H > T or C > 2 * H:
            continue
        n0, d0, _, _ = fast4(D, H, C, T, 0)
        n1, d1, _, _ = fast4(D - b, H - hR, C - cR, T - rR, 0)
        n = n0 - n1
        d = d0 - d1 - b * n1
        res = []
        for A_val in (A_7100, A_7065):
            best_s, best_L = 0.0, 0
            for L in range(480, 620, 6):
                j0 = fast4(D, H, C, T, L)[2]
                if n * A_val * L - d * K - N * (j0 - fast4(D - b, H - hR, C - cR, T - rR, L)[2]) <= 0:
                    continue
                lo, hi = 0, b
                while lo < hi:
                    mid = (lo + hi + 1) // 2
                    if n * A_val * L - d * K - N * (j0 - fast4(D - b, H - hR, C - cR, T - rR, L - mid)[2]) > 0:
                        lo = mid
                    else:
                        hi = mid - 1
                g0 = n * A_val * L - d * K - N * (j0 - fast4(D - b, H - hR, C - cR, T - rR, L - lo)[2])
                g1 = n * A_val * L - d * K - N * (j0 - fast4(D - b, H - hR, C - cR, T - rR, L - lo - 1)[2])
                sf = lo + g0 / (g0 - g1) if lo < b else float(b)
                if sf > best_s:
                    best_s, best_L = sf, L
            res.append((best_s, best_L))
        tag = "EXACT(extra=0)" if H + C <= T else "LB(needs pair)"
        print(
            f"  ({H:3d},{C:3d},{T:3d}) [{tag}]: "
            f"71.00={res[0][0]:7.4f} (L={res[0][1]}) [vs 22.9236] | "
            f"70.65={res[1][0]:7.4f} (L={res[1][1]}) [vs 22.8820]"
        )


if __name__ == "__main__":
    check_boundary()
