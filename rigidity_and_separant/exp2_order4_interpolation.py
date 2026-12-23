"""Exact finite-field and asymptotic test of Order-4 (U = f^[4]) interpolation modulo (R, R').

Part 1: Exact brute-force rank mod p of Order-4 evaluation map
  Y = w_x + t Z - t^2 E + t^3 W - t^4 U + t^5 eta
  on a nested 5-cap box (D, H, C, T, U_cap) and on the ideal (R, R')!
  Tests both:
  (a) Generic R with s_x = 0,
  (b) R with s_x = 1, 2, 3 (checking whether M_1 cap M_2 exceeds R*R'*V_{C3}!).

Part 2: Exact continuous / asymptotic LP & simplex integral comparison of:
  - Order-3 mod (R) vs Order-4 mod (R, R') at KoalaBear (N=262144, K=134920, A=178469)
  - What is the EXACT maximum agreement-rate threshold alpha_min(m) for order m=0,1,2,3,4
    with weighted caps, AND what is the exact s_x-sum cutoff T(b) in Order-4 mod (R, R')?!
"""
from math import comb
from collections import defaultdict

P = 1000003


def poly_mul_sparse(A, B, max_t, mod=P):
    """Multiply two sparse polynomials in (t, Z, E, W, U, eta) truncated to t < max_t."""
    out = {}
    for (t1, z1, e1, w1, u1, h1), v1 in A.items():
        for (t2, z2, e2, w2, u2, h2), v2 in B.items():
            t = t1 + t2
            if t >= max_t:
                continue
            key = (t, z1 + z2, e1 + e2, w1 + w2, u1 + u2, h1 + h2)
            nv = (out.get(key, 0) + v1 * v2) % mod
            if nv:
                out[key] = nv
            else:
                out.pop(key, None)
    return out


def expand_monomial_ord4(y, z, e, w, u, L, mod=P):
    """Expand (t Z - t^2 E + t^3 W - t^4 U + t^5 eta)^y * Z^z E^e W^w U^u mod t^L.
    Returns dict {(t, Z, E, W, U, eta): coeff}.
    """
    out = {}
    for a in range(y + 1):
        # a = Z, b = E, c = W, d = U, h = eta
        if a >= L:
            continue
        for b in range(y - a + 1):
            if a + 2 * b >= L:
                break
            for c in range(y - a - b + 1):
                if a + 2 * b + 3 * c >= L:
                    break
                for d in range(y - a - b - c + 1):
                    h = y - a - b - c - d
                    t = a + 2 * b + 3 * c + 4 * d + 5 * h
                    if t >= L:
                        continue
                    coeff = (
                        comb(y, a)
                        * comb(y - a, b)
                        * comb(y - a - b, c)
                        * comb(y - a - b - c, d)
                        * ((-1) ** (b + d))
                    ) % mod
                    key = (t, z + a, e + b, w + c, u + d, h)
                    out[key] = (out.get(key, 0) + coeff) % mod
                    if out[key] == 0:
                        del out[key]
    return out


def add_to_basis(pivots, row, mod=P):
    row = dict(row)
    while row:
        key = min(row)
        x = row[key]
        if key not in pivots:
            inv = pow(x, -1, mod)
            pivots[key] = {k: (v * inv) % mod for k, v in row.items()}
            return True
        piv = pivots[key]
        for k, c in piv.items():
            nv = (row.get(k, 0) - x * c) % mod
            if nv:
                row[k] = nv
            else:
                row.pop(k, None)
    return False


def box4_monomials(D, H, C, T, Ucap):
    """Monomials (y, z, e, w, u) with:
    y + z + e + w + u <= D,
    z + e + w + u <= H,
    e + 2w + 3u <= C,
    z + 2e + 3w + 4u <= T,
    u <= Ucap.
    """
    res = []
    for u in range(min(Ucap, H, C // 3, T // 4) + 1):
        for w in range(min(H - u, (C - 3 * u) // 2, (T - 4 * u) // 3) + 1):
            for e in range(min(H - u - w, C - 3 * u - 2 * w, (T - 4 * u - 3 * w) // 2) + 1):
                for z in range(min(H - u - w - e, T - 4 * u - 3 * w - 2 * e) + 1):
                    for y in range(D - z - e - w - u + 1):
                        res.append((y, z, e, w, u))
    return res


def brute_rank_box4(box, L):
    """Exact rank of t-shifts of box4_monomials mod t^L."""
    pivots = {}
    monos = box4_monomials(*box)
    for m in monos:
        base = expand_monomial_ord4(*m, L)
        if not base:
            continue
        min_t = min(k[0] for k in base)
        for sh in range(L - min_t):
            row = {(k[0] + sh, *k[1:]): v for k, v in base.items() if k[0] + sh < L}
            add_to_basis(pivots, row)
    return len(monos), sum(sum(m) for m in monos), len(pivots)


def eval_poly_ord4(poly, L, mod=P):
    """poly is dict {(t_x, y, z, e, w, u): coeff} representing sum c * t^{t_x} (Y-w_x)^y Z^z E^e W^w U^u.
    Returns expansion in (t, Z, E, W, U, eta) mod t^L.
    """
    out = {}
    for (tx, y, z, e, w, u), c in poly.items():
        if tx >= L:
            continue
        exp = expand_monomial_ord4(y, z, e, w, u, L - tx, mod)
        for (t, Z, E, W, U, h), v in exp.items():
            key = (t + tx, Z, E, W, U, h)
            nv = (out.get(key, 0) + c * v) % mod
            if nv:
                out[key] = nv
            else:
                out.pop(key, None)
    return out


def diff_R(R_poly, mod=P):
    """Compute R' = d_t R + Z d_Y R + 2 E d_Z R + 3 W d_E R + 4 U d_W R.
    R_poly is dict {(tx, y, z, e, w, u): coeff}.
    """
    out = {}

    def add(k, v):
        v %= mod
        if not v:
            return
        nv = (out.get(k, 0) + v) % mod
        if nv:
            out[k] = nv
        else:
            out.pop(k, None)

    for (tx, y, z, e, w, u), c in R_poly.items():
        if tx > 0:
            add((tx - 1, y, z, e, w, u), c * tx)
        if y > 0:
            add((tx, y - 1, z + 1, e, w, u), c * y)
        if z > 0:
            add((tx, y, z - 1, e + 1, w, u), c * 2 * z)
        if e > 0:
            add((tx, y, z, e - 1, w + 1, u), c * 3 * e)
        if w > 0:
            add((tx, y, z, e, w - 1, u + 1), c * 4 * w)
    return out


def test_syzygy_ranks():
    print("=== Part 1: Exact rank of (R*V_{C1} + R'*V_{C2}) mod t^L ===")
    # Take b=3, H=2, C=2, T=3, U=0 for R, so R' has b=3, H=3, C=3, T=4, U=1!
    # Wait: test a small box B4 = (6, 5, 5, 7, 2) with L = 8!
    box = (6, 5, 5, 7, 2)
    sR = (3, 2, 2, 3, 0)
    sRp = (3, 3, 3, 4, 1)
    c1_box = tuple(a - b for a, b in zip(box, sR))
    c2_box = tuple(a - b for a, b in zip(box, sRp))
    c3_box = tuple(a - b - c for a, b, c in zip(box, sR, sRp))
    L = 8

    # Construct 4 concrete R polynomials with s_x = 0, 1, 2, 3!
    # Case 0 (s_x = 0): R = 1 + 2*(Y-w) + 3*Z + 5*E + 7*W + 11*(Y-w)^2*W
    R_s0 = {
        (0, 0, 0, 0, 0, 0): 1,
        (0, 1, 0, 0, 0, 0): 2,
        (0, 0, 1, 0, 0, 0): 3,
        (0, 0, 0, 1, 0, 0): 5,
        (0, 0, 0, 0, 1, 0): 7,
        (0, 2, 0, 0, 1, 0): 11,
        (1, 1, 1, 0, 0, 0): 13,
    }
    # Case 1 (s_x = 1): R vanishes at t=0 (no constant term, no pure Z, E, W)
    # R = (Y-w) * (2 + 3*Z + 5*E + 7*W) + t * (11 + 13*W) + (Y-w)^3 * 17
    R_s1 = {
        (0, 1, 0, 0, 0, 0): 2,
        (0, 1, 1, 0, 0, 0): 3,
        (0, 1, 0, 1, 0, 0): 5,
        (0, 1, 0, 0, 1, 0): 7,
        (1, 0, 0, 0, 0, 0): 11,
        (1, 0, 0, 0, 1, 0): 13,
        (0, 3, 0, 0, 0, 0): 17,
    }
    # Case 2 (s_x = 2): R = (Y-w)^2 * (2 + 7*W) + t*(Y-w)*(3 + 5*E) + t^2*(11 + 13*W)
    R_s2 = {
        (0, 2, 0, 0, 0, 0): 2,
        (0, 2, 0, 0, 1, 0): 7,
        (1, 1, 0, 0, 0, 0): 3,
        (1, 1, 0, 1, 0, 0): 5,
        (2, 0, 0, 0, 0, 0): 11,
        (2, 0, 0, 0, 1, 0): 13,
        (0, 3, 0, 0, 0, 0): 19,
    }
    # Case 3 (s_x = 3): R = (Y-w)^3 + t*(Y-w)^2*3 + t^2*(Y-w)*5 + t^3*(7 + 11*W)
    R_s3 = {
        (0, 3, 0, 0, 0, 0): 1,
        (1, 2, 0, 0, 0, 0): 3,
        (2, 1, 0, 0, 0, 0): 5,
        (3, 0, 0, 0, 0, 0): 7,
        (3, 0, 0, 0, 1, 0): 11,
    }
    # Case 3b (s_x = 3 PURE Y^3 + t^4 W): R = (Y-w)^3 + t^4*W (extreme shared factor!)
    R_s3_pure = {
        (0, 3, 0, 0, 0, 0): 1,
        (4, 0, 0, 0, 1, 0): 11,
    }

    nB, dB, rB = brute_rank_box4(box, L)
    print(f"Box B4={box}, L={L}: nB={nB}, rB={rB}")
    print(f"  C1={c1_box}, C2={c2_box}, C3={c3_box}")

    for name, R_poly in [
        ("s=0 generic", R_s0),
        ("s=1 generic", R_s1),
        ("s=2 generic", R_s2),
        ("s=3 generic", R_s3),
        ("s=3 pure Y^3+t^4 W", R_s3_pure),
    ]:
        Rp_poly = diff_R(R_poly)
        R_exp = eval_poly_ord4(R_poly, L)
        Rp_exp = eval_poly_ord4(Rp_poly, L)
        sx = min(k[0] for k in R_exp) if R_exp else L
        spx = min(k[0] for k in Rp_exp) if Rp_exp else L

        # Exact rank of M1, M2, M1+M2, and M12 = R*R'*V_{C3}
        piv1 = {}
        for m in box4_monomials(*c1_box):
            base = poly_mul_sparse(R_exp, expand_monomial_ord4(*m, L - sx), L)
            if not base:
                continue
            mt = min(k[0] for k in base)
            for sh in range(L - mt):
                add_to_basis(piv1, {(k[0] + sh, *k[1:]): v for k, v in base.items() if k[0] + sh < L})

        piv2 = {}
        for m in box4_monomials(*c2_box):
            base = poly_mul_sparse(Rp_exp, expand_monomial_ord4(*m, L - spx), L)
            if not base:
                continue
            mt = min(k[0] for k in base)
            for sh in range(L - mt):
                add_to_basis(piv2, {(k[0] + sh, *k[1:]): v for k, v in base.items() if k[0] + sh < L})

        piv12_sum = {k: dict(v) for k, v in piv1.items()}
        for row in piv2.values():
            add_to_basis(piv12_sum, row)

        RRp_exp = poly_mul_sparse(R_exp, Rp_exp, L)
        piv_syz = {}
        if RRp_exp and all(x >= 0 for x in c3_box):
            ms = min(k[0] for k in RRp_exp)
            for m in box4_monomials(*c3_box):
                base = poly_mul_sparse(RRp_exp, expand_monomial_ord4(*m, L - ms), L)
                if not base:
                    continue
                mt = min(k[0] for k in base)
                for sh in range(L - mt):
                    add_to_basis(
                        piv_syz, {(k[0] + sh, *k[1:]): v for k, v in base.items() if k[0] + sh < L}
                    )

        _, _, rC1 = brute_rank_box4(c1_box, L - sx)
        _, _, rC2 = brute_rank_box4(c2_box, L - spx)
        _, _, rC3 = brute_rank_box4(c3_box, max(0, L - sx - spx))
        r_sum = len(piv12_sum)
        r_inter = len(piv1) + len(piv2) - r_sum
        r_syz = len(piv_syz)
        print(
            f"  {name:18s}: sx={sx}, s'x={spx} | "
            f"rk(M1)={len(piv1)} (pred {rC1}), rk(M2)={len(piv2)} (pred {rC2}), "
            f"rk(M1+M2)={r_sum}, rk(M1 cap M2)={r_inter} vs rk(R*R'*C3)={r_syz} (pred {rC3}) "
            f"=> EXTRA COLLISION = {r_inter - r_syz}!"
        )


def test_asymptotic_order_m():
    """Compare asymptotic continuous-volume threshold for Order-3 mod (R) vs Order-4 mod (R, R')!
    Use exact continuous Monte Carlo / Riemann integration on 4D and 5D simplices/boxes
    OR exact lattice sums for moderate D (D=40..80) to see the EXACT scaling!
    """
    print("\n=== Part 2: Exact Lattice-Sum Scaling of Order-3 mod (R) vs Order-4 mod (R, R') ===")
    # First check: in Order-3, what is the leading-term formula for rank of a nested box (D, H, C, T, L)?
    # Even simpler: use the EXACT head-monomial formula for Order-m nested box!
    # Recall flags.py (Order-3 nested box (D, B, E, W)):
    #   monomials: y+z+e+w <= D, z+e+w <= B, e+w <= E, w <= W.
    #   head(y, z, e, w) shifts Y into Z up to B, then into E up to E, then into W up to W, then into eta!
    #   Let's verify the EXACT same greedy head map works for Order-4 nested box (D, B, E, W, U)!
    #   monomials: y+z+e+w+u <= D, z+e+w+u <= B, e+w+u <= E, w+u <= W, u <= U.
    #   Check head map against brute_rank_box4_nested for small boxes!
    def nested_monos(box):
        D, B, E, W, U = box
        for h in range(min(B, D) + 1):
            for g in range(min(E, h) + 1):
                for s in range(min(W, g) + 1):
                    for u in range(min(U, s) + 1):
                        for y in range(D - h + 1):
                            yield y, h - g, g - s, s - u, u

    def head5(box, m):
        D, B, E, W, U = box
        y, z, e, w, u = m
        b1 = min(y, B - (z + e + w + u))
        b2 = min(b1, E - (e + w + u))
        b3 = min(b2, W - (w + u))
        b4 = min(b3, U - u)
        # shifted exponents: Z += (y-b1), E += (b1-b2), W += (b2-b3), U += (b3-b4), eta += b4
        # t-weight = 1*(y-b1) + 2*(b1-b2) + 3*(b2-b3) + 4*(b3-b4) + 5*b4 = y + b1 + b2 + b3 + b4!
        return (z + y - b1, e + b1 - b2, w + b2 - b3, u + b3 - b4, b4), y + b1 + b2 + b3 + b4

    def nested_data5(box, L):
        monos = list(nested_monos(box))
        heads = [head5(box, m) for m in monos]
        assert len(heads) == len(set(x for x, _ in heads)), "Non-distinct heads!"
        return len(monos), sum(sum(m) for m in monos), sum(max(L - t, 0) for _, t in heads)

    # Verify nested_data5 == exact brute rank mod p for small boxes!
    for box in [(3, 2, 2, 1, 1), (4, 3, 2, 2, 1), (4, 2, 2, 1, 1)]:
        for L in (4, 7, 10):
            n, d, r_pred = nested_data5(box, L)
            piv = {}
            for m in nested_monos(box):
                base = expand_monomial_ord4(*m, L)
                if not base:
                    continue
                mt = min(k[0] for k in base)
                for sh in range(L - mt):
                    add_to_basis(piv, {(k[0] + sh, *k[1:]): v for k, v in base.items() if k[0] + sh < L})
            assert r_pred == len(piv), f"Mismatch {box} L={L}: {r_pred} vs {len(piv)}"
    print("  VERIFIED: Order-4 nested-box exact head formula matches brute-force rank mod p!")

    # Now compute fast exact 5D nested-box data(D, B, E, W, U, L) and compare:
    # (A) Order-3 nested box (flags.py) vs Order-4 nested box (with NO cofactor, i.e., pure interpolation)
    # (B) Order-3 mod (R) vs Order-4 mod (R, R') using exact continuous/scaled box!
    # Wait: compute the EXACT continuous 5D integral (scaling D -> infty)!
    # Let (b, e, w, u, ell) = (B/D, E/D, W/D, U/D, L/D) with 0 <= u <= w <= e <= b <= 1.
    # For a point (y, z, ee, ww, uu) in the 5D nested polytope:
    #   h = z+ee+ww+uu <= b, g = ee+ww+uu <= e, s = ww+uu <= w, uu <= u, y <= 1-h.
    #   Let b1 = min(y, b-h), b2 = min(b1, e-g), b3 = min(b2, w-s), b4 = min(b3, u-uu).
    #   t_wt = y + b1 + b2 + b3 + b4.
    # Check at KoalaBear: N=262144, K=134920, A=178469 => alpha=A/N=0.680805, rho=K/N=0.514679.
    N, K, A = 262144, 134920, 178469

    def fast_nested5(box, L):
        D, B, E, W, U = box
        cnt = deg = rk = 0
        for h in range(min(B, D) + 1):
            v1 = B - h
            ymax = D - h
            for g in range(min(E, h) + 1):
                v2 = min(v1, E - g)
                for s in range(min(W, g) + 1):
                    v3 = min(v2, W - s)
                    for uu in range(min(U, s) + 1):
                        v4 = min(v3, U - uu)
                        # y runs 0..ymax
                        cnt += ymax + 1
                        deg += (ymax + 1) * (2 * h + ymax) // 2
                        # t(y) = y + min(y,v1) + min(y,v2) + min(y,v3) + min(y,v4)
                        # Note v4 <= v3 <= v2 <= v1!
                        # Split y in [0, ymax] at v4, v3, v2, v1:
                        pts = [0, min(v4, ymax + 1), min(v3, ymax + 1), min(v2, ymax + 1), min(v1, ymax + 1), ymax + 1]
                        slopes = [5, 4, 3, 2, 1]
                        offs = [0, v4, v4 + v3, v4 + v3 + v2, v4 + v3 + v2 + v1]
                        for lo, hi, sl, off in zip(pts, pts[1:], slopes, offs):
                            if hi <= lo:
                                continue
                            # sum_{y=lo}^{hi-1} max(L - (sl*y + off), 0)
                            # sl*y + off < L <=> y <= (L - 1 - off) // sl
                            if L - 1 - off < sl * lo:
                                continue
                            y_end = min(hi - 1, (L - 1 - off) // sl)
                            m = y_end - lo + 1
                            first = L - (sl * lo + off)
                            last = L - (sl * y_end + off)
                            rk += m * (first + last) // 2
        return cnt, deg, rk

    # Quick sanity check fast_nested5 vs nested_data5
    for box in [(4, 3, 2, 2, 1), (5, 3, 3, 2, 1)]:
        for L in (5, 9):
            assert fast_nested5(box, L) == nested_data5(box, L)

    # Now optimize (B, E, W, U, L) at D=40 to find the BEST PURE Order-4 margin (and compare to Order-3 at D=40)!
    # Wait: first check Order-3 nested box at D=40 (scaling flags.py BOX=(800,213,112,74), L=607 -> D=40: (40,11,6,4), L=30)
    def fast_nested4(box4, L):
        D, B, E, W = box4
        return fast_nested5((D, B, E, W, 0), L)

    print("  Testing pure interpolation margin (n*A*L - d*K - N*J) / (n*A*L) at D=40:")
    D = 40
    # Order 3 best (scaled from flags.py)
    b3 = (40, 11, 6, 4)
    L3 = 30
    n3, d3, j3 = fast_nested4(b3, L3)
    gap3 = n3 * A * L3 - d3 * K - N * j3
    print(f"    Order-3 pure box={b3} L={L3}: n={n3}, gap={gap3} ({gap3/(n3*A*L3):.6f})")

    # Order 4 search over U in 0..4, B in 8..16, E in 4..10, W in 2..6, L in 25..36
    best_pure = (-1e18, None)
    for B in range(9, 15):
        for E in range(4, min(B, 9) + 1):
            for W in range(2, min(E, 6) + 1):
                for U in range(1, min(W, 4) + 1):
                    for L in range(28, 35):
                        n, d, j = fast_nested5((D, B, E, W, U), L)
                        gap = n * A * L - d * K - N * j
                        rel = gap / (n * A * L)
                        if rel > best_pure[0]:
                            best_pure = (rel, (D, B, E, W, U, L, n, d, j, gap))
    print(f"    Order-4 pure BEST at D=40: rel={best_pure[0]:.6f}, params={best_pure[1]}")

    # NOW THE KEY TEST: Order-3 mod (R) vs Order-4 mod (R, R') at D=50, b=9 (and b=15, b=30 scaled)!
    # Take R with nested caps (b, H, g, u, 0) = (9, 5, 3, 1, 0) [the HARDEST nonic in v12!]
    # Then R' has nested caps (b, H+1, g+1, u+1, 1) = (9, 6, 4, 2, 1)!
    # Check BOTH:
    #   (i) Order-3 mod (R) at D=60 (scaled down from 800, or exact ratio):
    #   (ii) Order-4 mod (R, R') with OPTIMISTIC inclusion-exclusion (rk(M1 cap M2) = rk(R*R'*C3))!
    # Wait: even at D=60, let's compute the EXACT cutoff sum(s_x)/N for:
    #   - Order-3 mod (R) with s_R = (9, 5, 3, 1)
    #   - Order-4 mod (R, R') with s_R = (9, 5, 3, 1, 0), s_Rp = (9, 6, 4, 2, 1)!
    print("\n  Testing EXACT cutoff sum(s_x)/N for hardest nonic (b=9, H=5, g=3, u=1) at D=80:")
    D = 80
    # Order-3 mod (R) at D=80 (scaled from flags.py: B=21, E=11, W=7, L=61)
    best_o3 = (-1e9, None)
    for B in range(20, 32, 2):
        for E in range(10, min(B, 20) + 1, 2):
            for W in range(5, min(E, 14) + 1, 2):
                for L in range(55, 68, 2):
                    n0, d0, j0 = fast_nested4((D, B, E, W), L)
                    cbox = (D - 9, B - 5, E - 3, W - 1)
                    if min(cbox) < 0:
                        continue
                    n1, d1, j1 = fast_nested4(cbox, L)
                    _, _, j1m = fast_nested4(cbox, L - 1)
                    n = n0 - n1
                    d = d0 - d1 - 9 * n1
                    sl = j1 - j1m
                    if n <= 0 or sl <= 0:
                        continue
                    # Compute exact s_max where gap(s) > 0:
                    # gap(s) = n*A*L - d*K - N*(j0 - j(cbox, L-s))
                    # Approximate s_avg = gap(0) / (N * sl), or exact binary search on constant s!
                    gap0 = n * A * L - d * K - N * (j0 - j1)
                    s_est = gap0 / (N * sl)
                    if s_est > best_o3[0]:
                        best_o3 = (s_est, (D, B, E, W, L, n, gap0, sl))
    print(f"    Order-3 mod (R) BEST at D=80: s_avg_cutoff = {best_o3[0]:.4f}, params={best_o3[1][:5]}")

    # Order-4 mod (R, R') at D=80!
    # Wait: check BOTH s=0 gap AND exact s_max (for constant s at all N sites, using OPTIMISTIC M1 cap M2 = M12)!
    # Remember: n_eff = n(B) - n(B-sR) - n(B-sRp) + n(B-sR-sRp)
    #           d_eff = d(B) - (d(B-sR)+9*n1) - (d(B-sRp)+9*n2) + (d(B-sR-sRp)+18*n3)
    #           J_quot(s) = J(B, L) - J(B-sR, L-s) - J(B-sRp, L-max(0,s-1)) + J(B-sR-sRp, L-s-max(0,s-1))
    # (Wait: note that at s=0, s'=0, so J_quot(0) = J(B,L) - J(B-sR,L) - J(B-sRp,L) + J(B-sR-sRp,L)!)
    # AND ALSO check if gap(s=0) is even POSITIVE!
    sR = (9, 5, 3, 1, 0)
    sRp = (9, 6, 4, 2, 1)
    best_o4_s0 = (-1e18, None)
    best_o4_smax = (-1, None)
    for B in range(20, 34, 3):
        for E in range(12, min(B, 22) + 1, 3):
            for W in range(6, min(E, 14) + 1, 2):
                for U in range(2, min(W, 9) + 1, 2):
                    c1 = tuple(a - b for a, b in zip((D, B, E, W, U), sR))
                    c2 = tuple(a - b for a, b in zip((D, B, E, W, U), sRp))
                    c3 = tuple(a - b - c for a, b, c in zip((D, B, E, W, U), sR, sRp))
                    if min(c1) < 0 or min(c2) < 0 or min(c3) < 0:
                        continue
                    for L in range(56, 70, 3):
                        n0, d0, j0 = fast_nested5((D, B, E, W, U), L)
                        n1, d1, j1 = fast_nested5(c1, L)
                        n2, d2, j2 = fast_nested5(c2, L)
                        n3, d3, j3 = fast_nested5(c3, L)
                        n_eff = n0 - n1 - n2 + n3
                        d_eff = d0 - (d1 + 9 * n1) - (d2 + 9 * n2) + (d3 + 18 * n3)
                        j_eff0 = j0 - j1 - j2 + j3
                        gap0 = n_eff * A * L - d_eff * K - N * j_eff0
                        rel0 = gap0 / (n_eff * A * L) if n_eff > 0 else -1e18
                        if rel0 > best_o4_s0[0]:
                            best_o4_s0 = (rel0, (D, B, E, W, U, L, n_eff, gap0))
                        # Also find exact largest integer s with optimistic gap(s) > 0:
                        if gap0 > 0:
                            s_hi = 0
                            for s in range(1, 15):
                                sp = s - 1
                                _, _, j1s = fast_nested5(c1, L - s)
                                _, _, j2s = fast_nested5(c2, L - sp)
                                _, _, j3s = fast_nested5(c3, max(0, L - s - sp))
                                j_effs = j0 - j1s - j2s + j3s
                                gaps = n_eff * A * L - d_eff * K - N * j_effs
                                if gaps > 0:
                                    s_hi = s
                                else:
                                    # fractional interpolation between s-1 and s
                                    if s > 1:
                                        _, _, j1p = fast_nested5(c1, L - (s - 1))
                                        _, _, j2p = fast_nested5(c2, L - (s - 2))
                                        _, _, j3p = fast_nested5(c3, max(0, L - (s - 1) - (s - 2)))
                                        gapp = n_eff * A * L - d_eff * K - N * (j0 - j1p - j2p + j3p)
                                    else:
                                        gapp = gap0
                                    s_frac = (s - 1) + gapp / (gapp - gaps)
                                    if s_frac > best_o4_smax[0]:
                                        best_o4_smax = (s_frac, (D, B, E, W, U, L, n_eff, gap0))
                                    break
                            else:
                                if 14 > best_o4_smax[0]:
                                    best_o4_smax = (14.0, (D, B, E, W, U, L, n_eff, gap0))
    print(f"    Order-4 mod (R,R') BEST s=0 rel margin: {best_o4_s0[0]:.6f}, params={best_o4_s0[1]}")
    print(f"    Order-4 mod (R,R') BEST optimistic s_max: {best_o4_smax[0]:.4f}, params={best_o4_smax[1]}")


if __name__ == "__main__":
    test_syzygy_ranks()
    test_asymptotic_order_m()
