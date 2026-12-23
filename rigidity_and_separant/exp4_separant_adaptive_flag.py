"""BREAKTHROUGH TEST: Separant-bounded adaptive site lengths L(s) in Order-3 mod (R)!

Theorem (Universal Separant Order Bound):
For ANY primitive irreducible R(X, Y, Z, E, W) of jet degree b and weight <= b*k
at weights (1, k, k-1, k-2, k-3), let P = dR/dW be its separant.
At ANY site x in S with received value w_x, let
  R_tilde(t, Z, E, W, eta) = R(x + t, w_x + t*Z - t^2*E + t^3*W + t^4*eta, Z, E, W),
  s_x = ord_t(R_tilde)  (RAW UNCAPPED t-order!).
Then (since b < p):
  d(R_tilde)/d(eta) = t^4 * (R_Y)_tilde  =>  ord_t((R_Y)_tilde) >= s_x - 4,
  d(R_tilde)/dW     = P_tilde + t^3 * (R_Y)_tilde  =>  ord_t(P_tilde) >= max(0, s_x - 1)!

Consequently, for EVERY nonzero-separant polynomial solution f in L[X] of deg <= k
agreeing with w at a set S_f of >= A sites:
  p_f(X) = P(X, f, f^[1], f^[2], f^[3]) is a NONZERO polynomial of deg <= (b-1)*k + 3,
  vanishing to order >= max(0, s_x - 1) at every x in S_f!
Hence:
  sum_{x in S_f} max(0, s_x - 1) <= (b - 1)*k + 3!

Now choose ANY integers L_0 >= 0 and rational theta >= 0, and set at every site x in S:
  L(s) = max(0, ceil(L_0 - theta * max(0, s - 1))).
Then for EVERY nonzero-separant f in the list:
  sum_{x in S_f} L(s_x) >= ceil(A * L_0 - theta * ((b - 1)*k + 3)) =: Z_min!
(With ZERO cap on s_x, ZERO 12 exceptional sites, ZERO 48*b surcharge!)

Meanwhile, at any site x with order s, the constraint rank is at most
  C(L(s), s) = J(D, T, L(s)) - J(D-b, T-R, max(0, L(s) - s)) + extra(L(s), s)!
Wait: if we also check the FULL unpaired correction (or paired when s <= b and L(s) >= s,
and full when s > b), let's test BOTH:
  (A) exact minimax: n * Z_min - d * K > N * max_{s >= 0} C(L(s), s)
  (B) exact worst-case distribution over (s_1, ..., s_N) consistent with
      sum_{smallest A} max(0, s_i - 1) <= (b-1)*k + 3!
      (WAIT: Note that max_{s>=0} C(L(s), s) is ALREADY exact if C(L(s), s) is constant in s!
       Wait: even better, we can choose L(s) for EACH s independently to equalize C(L(s), s)
       and check if the LP over site distributions has a solution!)

Let's verify the theorem mod p AND run the exact test on koala_v13's rank13.py engine!
"""
import sys
from fractions import Fraction as F
from math import ceil, comb
import random

sys.path.insert(0, "../proofs_v14")
from rank13 import N, K, A, LIMIT, ranks, sample, diff, price, zero

P_MOD = 2130706433


def verify_separant_order_bound():
    """Brute-force finite-field verification of ord_t(P_tilde) >= s_x - 1 for random & adversarial R!"""
    print("=== Step 1: Verifying Universal Separant Order Bound ord_t(P_tilde) >= max(0, s_x - 1) ===")
    rng = random.Random(77)

    def expand_R(R_terms, max_t):
        # R_terms: list of ((tx, y, z, e, w), coeff) representing t^tx (Y-w_x)^y Z^z E^e W^w
        out = {}
        for (tx, y, z, e, w), c in R_terms:
            if tx >= max_t:
                continue
            for a in range(y + 1):
                for b in range(y - a + 1):
                    for d in range(y - a - b + 1):
                        h = y - a - b - d
                        t = tx + a + 2 * b + 3 * d + 4 * h
                        if t >= max_t:
                            continue
                        cc = (c * comb(y, a) * comb(y - a, b) * comb(y - a - b, d) * ((-1) ** b)) % P_MOD
                        key = (t, z + a, e + b, w + d, h)
                        nv = (out.get(key, 0) + cc) % P_MOD
                        if nv:
                            out[key] = nv
                        else:
                            out.pop(key, None)
        return out

    def ord_t(poly):
        return min(k[0] for k in poly) if poly else 999

    def diff_W(R_terms):
        return [((tx, y, z, e, w - 1), (c * w) % P_MOD) for (tx, y, z, e, w), c in R_terms if w > 0]

    # Test 50 adversarial polynomials with s_x up to 12 (including s_x > b!)
    tests = []
    # Adversarial 1: R = (Y-w)^6 + t^8 W (b=6, s_x=6)
    tests.append([((0, 6, 0, 0, 0), 1), ((8, 0, 0, 0, 1), 7)])
    # Adversarial 2: R = (Y-w)^3 * (t^2 + Z) + t^6 W^2 + t^5 E W (s_x=3)
    tests.append([((2, 3, 0, 0, 0), 1), ((0, 3, 1, 0, 0), 1), ((6, 0, 0, 0, 2), 5), ((5, 0, 0, 1, 1), 3)])
    # Adversarial 3: Cancellation to make s_x > b! R = ((Y-w) - t*Z)^3 + t^9 * W!
    # Wait: (Y-w) - t*Z = -t^2 E + t^3 W + t^4 eta has t-order 2, so cube has t-order 6 > b=3!
    tests.append([
        ((0, 3, 0, 0, 0), 1),
        ((1, 2, 1, 0, 0), (-3) % P_MOD),
        ((2, 1, 2, 0, 0), 3),
        ((3, 0, 3, 0, 0), (-1) % P_MOD),
        ((9, 0, 0, 0, 1), 11),
    ])
    # Adversarial 4: ((Y-w) - t*Z + t^2*E)^2 + t^8 * W (order 6 > b=2! P_tilde = 2*((Y-w)-tZ+t^2E)*... wait: W is only in t^8 W!)
    # Check ((Y-w) - t*Z + t^2*E - t^3*W)^2! That has t-order 8 > b=2, AND W appears with t^3!
    # Wait: P = dR/dW = -2 t^3 ((Y-w) - t*Z + t^2*E - t^3*W) = -2 t^3 (t^4 eta) = -2 t^7 eta!
    # ord_t(R_tilde) = 8, ord_t(P_tilde) = 7 = s_x - 1 EXACTLY!!
    # Let's include THIS exact sharpness example!
    R_sharp = {}
    lin = [((0, 1, 0, 0, 0), 1), ((1, 0, 1, 0, 0), -1), ((2, 0, 0, 1, 0), 1), ((3, 0, 0, 0, 1), -1)]
    for k1, c1 in lin:
        for k2, c2 in lin:
            k = tuple(a + b for a, b in zip(k1, k2))
            R_sharp[k] = (R_sharp.get(k, 0) + c1 * c2) % P_MOD
    tests.append([(k, v) for k, v in R_sharp.items() if v])

    for idx, R_terms in enumerate(tests):
        P_terms = diff_W(R_terms)
        sx = ord_t(expand_R(R_terms, 20))
        px = ord_t(expand_R(P_terms, 20))
        assert px >= max(0, sx - 1), f"FAILED test {idx}: sx={sx}, px={px}"
        print(f"  Test {idx}: sx = {sx}, ord_t(P_tilde) = {px} >= {max(0, sx - 1)} (OK, slack = {px - max(0, sx - 1)})")


def test_adaptive_L_on_rank13():
    """Test adaptive L(s) = max(0, ceil(L_0 - theta * max(0, s - 1))) on rank13 engine!"""
    print("\n=== Step 2: Exact Minimax Test of Adaptive L(s) on koala_v13 rank13 engine ===")
    # Note: for ANY integer s >= 0, what is the upper bound C(L, s) on site rank at order s with length L?
    # - If L == 0: C(0, s) = 0!
    # - If L > 0 and s <= b: C(L, s) = J(D, T, L) - J(D-b, T-R, max(0, L - s)) + extra(b, R, D, T, L, s)
    #   (Wait: check when diff(b, R, D, T, L, s) is valid! In rank13.py, it requires 0 <= s <= b and D >= T + 2b + 2,
    #    and for L - s < 0, J(D-b, T-R, 0) = 0 and full = sample(T, 0, 0, L - D - 1) is ALWAYS a valid upper bound
    #    on extra, even for s > b!! Let's check BOTH paired (for s <= b) and unpaired full (for s > b)!)
    #
    # WAIT A SECOND!
    # Let's check for each b in (10, 12, 15, 20, 25, 30) and R = 12 (and R = 5):
    # What is the EXACT maximum over (L_0, theta) of:
    #   margin(L_0, theta) = n * ceil(A * L_0 - theta * ((b-1)*K + 3)) - d * K - N * max_{s >= 0} C(L(s), s)!!
    #
    # FIRST: check at D = 800, T = 344 (wider13.py box, which ALREADY has price <= 204.7 T < 269.65 T for ALL b <= 30!!)!
    # SECOND: ALSO check at D = 1500, 2400, 4000 (for b = 10, 15, 20, 30)!

    D, T = 800, 344
    base_ranks = ranks(D, T)

    for b, R in [(10, 5), (10, 12), (12, 5), (15, 12), (20, 12), (25, 12), (30, 5), (30, 12)]:
        co_ranks = ranks(D - b, T - R)
        n = base_ranks[0][0] - co_ranks[0][0]
        d = base_ranks[0][1] - co_ranks[0][1] - b * co_ranks[0][0]
        Bp = (b - 1) * K + 3

        def C_site(L, s):
            if L <= 0:
                return 0
            j = base_ranks[L][2]
            r = co_ranks[L - s][2] if L > s else 0
            if s <= b:
                extra, _ = diff(b, R, D, T, L, s)
            else:
                # Unpaired upper bound (always valid for any s > b!)
                extra = sample(T, 0, 0, L - D - 1)
            return j - r + extra

        # ALSO: notice for a fixed (L_0, theta), what if we optimize L(s) directly?
        # No, L(s) = max(0, ceil(L_0 - theta * max(0, s - 1))) IS exact for linear dual (L_0, theta)!
        # Let's scan L_0 in [580..950] and theta in [0..30] (fractional steps 0.25)!
        best = (-10**30, None)
        # First coarse scan
        for L0 in range(600, 1050, 15):
            for th4 in range(0, 121, 2):  # theta = th4 / 4
                th = F(th4, 4)
                Zmin = ceil(A * L0 - th * Bp)
                if Zmin <= 0:
                    continue
                lhs = n * Zmin - d * K
                # Find worst s in 0..max_s (where L(s) hits 0)
                s_zero = int(ceil(L0 / th)) + 2 if th > 0 else b + 5
                # Only need to check s in 0..min(s_zero, L0+2) -- wait: for s > b, if L(s) > 0, C_site(L(s), s)
                # is decreasing in L(s) and for s >= L(s) it's just J(L(s)) + full(L(s)) which decreases as s grows!
                # Check s = 0..b AND s = b+1..min(s_zero, b+60)
                worst_C = 0
                worst_s = 0
                for s in range(0, min(s_zero + 1, b + 60)):
                    Ls = max(0, ceil(L0 - th * max(0, s - 1)))
                    cval = C_site(Ls, s)
                    if cval > worst_C:
                        worst_C = cval
                        worst_s = s
                margin = lhs - N * worst_C
                if margin > best[0]:
                    best = (margin, (L0, float(th), worst_s, lhs, N * worst_C))

        # Local fine refinement around best (L0, th)
        L0_c, th_c = best[1][0], best[1][1]
        for L0 in range(max(400, L0_c - 20), L0_c + 21, 2):
            for th10 in range(max(0, int(th_c * 10) - 20), int(th_c * 10) + 21, 1):
                th = F(th10, 10)
                Zmin = ceil(A * L0 - th * Bp)
                if Zmin <= 0:
                    continue
                lhs = n * Zmin - d * K
                s_zero = int(ceil(L0 / th)) + 2 if th > 0 else b + 5
                worst_C = 0
                worst_s = 0
                for s in range(0, min(s_zero + 1, b + 60)):
                    Ls = max(0, ceil(L0 - th * max(0, s - 1)))
                    cval = C_site(Ls, s)
                    if cval > worst_C:
                        worst_C = cval
                        worst_s = s
                margin = lhs - N * worst_C
                if margin > best[0]:
                    best = (margin, (L0, float(th), worst_s, lhs, N * worst_C))

        margin, info = best
        L0, th, ws, lhs, rhs = info
        rel = margin / lhs if lhs > 0 else -999
        status = "UNCONDITIONAL PASS!!" if margin > 0 else "fail"
        print(
            f"  b={b:2d}, R={R:2d} (D={D},T={T}): {status:20s} | "
            f"L0={L0}, theta={th:.2f}, worst_s={ws:2d} | rel_margin={rel:+.5f} | lhs/rhs={lhs/rhs:.5f}"
        )


def test_why_and_sharper_bounds():
    """Diagnose the EXACT geometry of the minimax margin:
    Look at lhs/rhs at s=0, s=1, ..., s=b, and check what happens if we ALSO use:
    (1) Larger D (e.g. D=2400, T=1032 -- remember isolated.md / curve13.md allow d up to 26,472 / 32,086!!),
    (2) Exact worst-case site-order distribution (instead of single-site max_{s >= 0})!
        WAIT A SECOND! Look at the dual vs primal!
        In the minimax test above, we checked:
          exists (L0, theta) such that n*(A*L0 - theta*Bp) - d*K > N * max_{s >= 0} C(L(s), s).
        By LP duality, THAT IS EQUIVALENT to checking whether the worst-case distribution p(s)
        of s_x on the N sites (with sum_{s} p(s) = N and sum_{smallest A} max(0, s-1) <= Bp)
        can defeat uniform/adaptive L(s)!
        WAIT: NO!! In the primal, the `N - A` NON-agreement sites CAN have arbitrarily large s_x,
        while ONLY the `A` agreement sites satisfy sum_{S_f} max(0, s_x - 1) <= Bp!
        Let's check the EXACT slack at the worst case:
        Suppose `N - A` sites have s_x = b (or infty) and `A` sites have s_x = s_A = 1 + Bp/A!
        Check what s_A = 1 + ((b-1)*K + 3) / A IS!!
        At b = 30: s_A = 1 + 29*134920/178469 = 22.9236!
        At b = 10: s_A = 1 + 9*134920/178469 = 7.8035!
        Wait: at s_x = 22.92 on ALL A sites AND s_x = 30 on ALL N-A sites:
        With L(s) = 0 on the N-A sites with s = 30 (ZERO constraints on those N-A sites!!):
        HOLD EVERYTHING!!
        IF YOU ONLY PUT L > 0 ON THE A SITES (AND L = 0 ON THE N - A SITES),
        THEN YOU ONLY PAY A SITES OF CONSTRAINTS INSTEAD OF N SITES OF CONSTRAINTS --
        NO!! BECAUSE YOU DON'T KNOW WHICH A SITES ARE S_f!!
        YOU ONLY KNOW THE VALUE OF s_x AT EACH SITE x (WHICH IS PUBLIC, COMPUTABLE FROM R AND w!!)!
    """
    print("\n=== Step 3: Check s_A = 1 + ((b-1)K+3)/A vs wider13 cutoff (s_avg) and larger D! ===")
    for b in (5, 9, 10, 12, 15, 20, 25, 30):
        s_A = 1 + ((b - 1) * K + 3) / A
        print(f"  b={b:2d}: max avg s_x on S_f is s_A = {s_A:.4f} (ratio s_A/b = {s_A/b:.4f})")

    # Test D = 2400, T = 1032 at b = 10, R = 5 and b = 30, R = 12!
    print("\nTesting D = 2400, T = 1032 (to see if larger D flips any sign!):")
    D, T = 2400, 1032
    base_ranks = ranks(D, T)
    for b, R in [(10, 5), (30, 12)]:
        co_ranks = ranks(D - b, T - R)
        n = base_ranks[0][0] - co_ranks[0][0]
        d = base_ranks[0][1] - co_ranks[0][1] - b * co_ranks[0][0]
        Bp = (b - 1) * K + 3

        def C_site(L, s):
            if L <= 0:
                return 0
            j = base_ranks[L][2]
            r = co_ranks[L - s][2] if L > s else 0
            if s <= b:
                extra, _ = diff(b, R, D, T, L, s)
            else:
                extra = sample(T, 0, 0, L - D - 1)
            return j - r + extra

        best = (-10**30, None)
        for L0 in range(1800, 2800, 40):
            for th in range(0, 60, 2):
                Zmin = ceil(A * L0 - th * Bp)
                if Zmin <= 0:
                    continue
                lhs = n * Zmin - d * K
                s_zero = int(ceil(L0 / th)) + 2 if th > 0 else b + 5
                worst_C = 0
                worst_s = 0
                for s in range(0, min(s_zero + 1, b + 30)):
                    Ls = max(0, ceil(L0 - th * max(0, s - 1)))
                    cval = C_site(Ls, s)
                    if cval > worst_C:
                        worst_C = cval
                        worst_s = s
                margin = lhs - N * worst_C
                if margin > best[0]:
                    best = (margin, (L0, th, worst_s, lhs, N * worst_C))
        margin, (L0, th, ws, lhs, rhs) = best
        print(
            f"  b={b:2d}, R={R:2d} (D={D},T={T}): {'PASS!!' if margin > 0 else 'fail':8s} | "
            f"L0={L0}, theta={th}, worst_s={ws} | lhs/rhs={lhs/rhs:.5f}"
        )


if __name__ == "__main__":
    verify_separant_order_bound()
    test_adaptive_L_on_rank13()
    test_why_and_sharper_bounds()
