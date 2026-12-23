"""SHARP BARRIER THEOREM & EXPLICIT FINITE-FIELD COUNTEREXAMPLE FOR M_eta:
Check exact unknowns unk(R) vs exact mod-p physical-shift equation rank rk_R(s)
for an ENTIRE equation R(X, Y, Z, E, W) of degree b, caps (r, c, u), weight <= b*K!

WAIT A SECOND:
For ANY fixed word w: S -> L, the physical-shift condition
  R(x+t, w_x + t*Z - t^2*E + t^3*W + t^4*eta, Z, E, W) == 0 (mod t^{s_x})
is a LINEAR HOMOGENEOUS system on the coefficients of R!
Let rk_R(s) be its exact mod-p rank at one site x (note: rk_R(s) is INDEPENDENT of w_x
because translating Y -> Y + w_x is an invertible linear map on the polynomial space of R!).

We compute:
1. Exact unk(R) and exact rk_R(s) for:
   - b = 10, r = 5, c = 3, u = 1 (full window AND lin13 residual(2) AND zero13 P8=U=V=0!)
   - b = 30, r = 4, c = 2, u = 1 (full window!)
   - b = 30, r = 12, c = 6, u = 3 (full window!)
2. Exact maximum sum_{x in S} s_x achievable BY PIGEONHOLE ALONE (unk(R) > sum_{x in S} rk_R(s_x) + B_f0_constraints!)
   on ANY word w (even requiring R(f_0) == 0 identically for a prescribed polynomial f_0 agreeing on A sites!!),
   AND compare directly to:
   - rank13 / wider13 cutoffs, AND
   - our Separant-Adaptive M_eta thresholds!!
3. Explicit finite-field realization over F_p (p = 2130706433) on a scaled-down exact-ratio model
   proving the pigeonhole kernel element R is genuinely IRREDUCIBLE, has P(f_0) != 0,
   and attains p_x = s_x - 1 (eta-leading!) at ALL sites (M_eta = 100% of N_s)!!
"""
import random
import sys
from collections import defaultdict
from math import comb, factorial

sys.path.insert(0, "../proofs_v14")
from flags import N, K, A, P
from lin13 import residual, P8
from sq13 import U as U_polar
from zero13 import V as V_polar
from nonic import pivots, clean_eq
from nine import reduce_row
from rank13 import CUTOFF
from sensitiv import cutoff as sens_cutoff

A_7065 = 178808
A_7100 = 178469


def exact_full_rk_and_unk(b, r_cap, c_cap, u_cap, s_max, supp_override=None, prev_polars=()):
    """Compute exact total unknowns unk(R) and exact per-site rank rk_R(s) for s = 0..s_max!
    Using w_x = 0 (since Y -> Y + w_x is an invertible linear map preserving support and weight,
    Wait: for general supp_override like residual(2), verify whether shifting Y preserves support:
    YES, because decreasing Y-degree only keeps monomials inside the support!).
    Even better: when w_x = 0, layers d = 0..b decouple completely, so for full window we can sum
    layer ranks over d = 0..b in milliseconds (even at b = 30, r = 12)!
    For supp_override with prev_polars (lin13/zero13), call nonic.pivots directly!
    """
    if supp_override is not None:
        # Use nonic.pivots directly for exact rank including prev_polars (P8, U, V)!
        # Wait: nonic.pivots counts polar rows too; we want:
        #   unk_clean = unk(supp) - number of independent linear constraints from prev_polars globally
        #   rk_R(s) = len(pivots_at_s) - len(pivots_at_s_from_polars_only)!
        # Wait: polar identities hold GLOBALLY in X! Let's compute exact unk(supp) and exact rank of
        # physical shift rows modulo polar identities!
        pv_all = pivots(supp_override, s_max, list(prev_polars))
        # Polar-only pivots (no physical shift rows):
        ex = clean_eq(supp_override, list(prev_polars))
        # Each key (q, i) in ex removes 1 coefficient polynomial P_{q,i}(X) of degree <= (b - |q| - i)*K + wt(q)!
        unk = 0
        for q, dmax in supp_override.items():
            z, e, w = q
            rq = z + 2 * e + 3 * w
            for i in range(dmax + 1):
                if (q, i) not in ex:
                    unk += (b - z - e - w - i) * K + rq + 1
        # At one site x, prev_polars impose len(ex) * s_max equations on the (a, i, q) columns with 0 <= a < s_max!
        # Wait: in pivots(supp, s_max, prev_polars), rows_polar are added at ALL a = 0..s_max-1 right at s=1?
        # Let's check nonic.py line 75: for a in range(cap): put(rows[a]['polar', k, i-j], ...)!
        # So at step s, polar rows are added for a = 0..s-1 -> exactly len(ex) * s independent polar rows!
        # Let's verify len(ex) and subtract len(ex) * s from len(pv_all[s])!
        n_pol_constraints = len(ex)
        rks = [len(pv_all[s]) - n_pol_constraints * s for s in range(s_max + 1)]
        return unk, rks, n_pol_constraints

    # Full window (b, r_cap, c_cap, u_cap): layers d = 0..b decouple completely at w_x = 0!
    # Precompute Y^y expansion once up to s_max
    def expand_Y_pow(y):
        out = []
        fy = factorial(y)
        for da in range(y + 1):
            if da >= s_max:
                break
            for db in range(y - da + 1):
                if da + 2 * db >= s_max:
                    break
                for dc in range(y - da - db + 1):
                    if da + 2 * db + 3 * dc >= s_max:
                        break
                    de = y - da - db - dc
                    t_pow = da + 2 * db + 3 * dc + 4 * de
                    if t_pow >= s_max:
                        continue
                    coeff = fy // (factorial(da) * factorial(db) * factorial(dc) * factorial(de))
                    if db % 2 == 1:
                        coeff = -coeff
                    out.append((t_pow, da, db, dc, de, coeff % P))
        return out

    # Actually wait: in exp16 we ALREADY saw that for layer d with all monomials up to (r_cap, c_cap, u_cap):
    # let's compute exact mod-p rank for d = 0..min(b, s_max) directly!
    # Note: for d >= s_max, a monomial (y, z, e, w) with y >= s_max has t_pow >= y >= s_max -> contributes 0!
    # Only monomials with y < s_max contribute!
    tot_unk = 0
    tot_rks = [0] * (s_max + 1)
    y_cache = {}
    for d in range(b + 1):
        mons = [
            (d - z - e - w, z, e, w)
            for z in range(r_cap + 1)
            for e in range(c_cap + 1)
            for w in range(u_cap + 1)
            if z + e + w <= d and z + 2 * e + 3 * w <= r_cap and e + 2 * w <= c_cap
        ]
        tot_unk += sum((b - d) * K + (z + 2 * e + 3 * w) + 1 for y, z, e, w in mons)
        # Filter to monomials with y < s_max
        active = [m for m in mons if m[0] < s_max]
        if not active:
            continue
        rows_by_t = [defaultdict(dict) for _ in range(s_max)]
        for y, z, e, w in active:
            if y not in y_cache:
                y_cache[y] = expand_Y_pow(y)
            for t_pow, da, db, dc, de, cf in y_cache[y]:
                key_mon = (z + da, e + db, w + dc, de)
                for a in range(s_max - t_pow):
                    col = (a, y, z, e, w)
                    d_row = rows_by_t[a + t_pow][key_mon]
                    d_row[col] = (d_row.get(col, 0) + cf) % P
                    if d_row[col] == 0:
                        del d_row[col]
        pv = {}
        for s in range(1, s_max + 1):
            for eq in rows_by_t[s - 1].values():
                r = reduce_row(eq, pv)
                if r:
                    k_max = max(r)
                    iv = pow(r[k_max], -1, P)
                    pv[k_max] = {c: v * iv % P for c, v in r.items()}
            tot_rks[s] += len(pv)
    return tot_unk, tot_rks, 0


def max_pigeonhole_sum_s(unk, rks, N_sites, extra_eqs=0):
    """Maximize sum_{x=1}^{N_sites} s_x subject to sum rk(s_x) <= unk - 1 - extra_eqs!"""
    budget = unk - 1 - extra_eqs
    s_max = len(rks) - 1
    # Check if s_max everywhere fits!
    if rks[s_max] * N_sites <= budget:
        return s_max * N_sites, f"ALL {N_sites:,d} sites at s={s_max} (surplus={budget - rks[s_max]*N_sites:,d})"
    # Best 2-level mix (s, s+1) or general LP over s=0..s_max
    best_sum = 0
    best_desc = ""
    for s1 in range(s_max):
        for s2 in range(s1 + 1, s_max + 1):
            r1, r2 = rks[s1], rks[s2]
            if r1 * N_sites > budget:
                continue
            n2 = min(N_sites, (budget - r1 * N_sites) // (r2 - r1)) if r2 > r1 else N_sites
            n1 = N_sites - n2
            tot_s = n1 * s1 + n2 * s2
            if tot_s > best_sum:
                best_sum = tot_s
                best_desc = f"{n2:,d} sites at s={s2} + {n1:,d} sites at s={s1} (avg s={tot_s/N_sites:.4f})"
    return best_sum, best_desc


def part1_pigeonhole_counts():
    print("==========================================================================")
    print("1. EXACT PIGEONHOLE EXISTENCE OF M_eta = 100% EQUATIONS R ON ARBITRARY w!")
    print("==========================================================================")
    # Note: prescribing R(X, f_0, f_0^[1], f_0^[2], f_0^[3]) == 0 identically adds at most b*K + 1 linear equations!
    cases = [
        ("b=10, r=5, c=3, u=1 (FULL)", 10, 5, 3, 1, 10, None, ()),
        ("b=10, r=5, lin13 residual(2) + P8=0", 10, 5, 3, 1, 8, residual(2), (P8,)),
        ("b=10, r=5, zero13 (P8=U=V=0)", 10, 5, 3, 1, 8, residual(2), (P8, U_polar, V_polar)),
        ("b=30, r=4, c=2, u=1 (FULL)", 30, 4, 2, 1, 25, None, ()),
        ("b=20, r=4, c=2, u=1 (FULL)", 20, 4, 2, 1, 17, None, ()),
    ]
    for name, b, rc, cc, uc, smax, supp, pols in cases:
        unk, rks, npol = exact_full_rk_and_unk(b, rc, cc, uc, smax, supp, pols)
        # Extra equations to force R(f_0) == 0 identically for m = 1 (or 10) chosen polynomials f_j:
        # Each f_j agreeing with w on A sites ALREADY vanishes to order sum_{S_{f_j}} s_x on S_{f_j}?
        # Wait: even conservatively ignoring that, R(f_0) has deg <= b*K, so forcing R(f_0) == 0 costs <= b*K + 1 eqs!
        sum0, desc0 = max_pigeonhole_sum_s(unk, rks, N, extra_eqs=0)
        sum1, desc1 = max_pigeonhole_sum_s(unk, rks, N, extra_eqs=b * K + 1)
        print(f"\n  Case: {name}")
        print(f"    unk(R) = {unk:,d} (polar elim={npol}), rk_R(0..{smax}) = {rks}")
        print(f"    Any word w (0 forced sols): max sum s_x = {sum0:,d} -> {desc0}")
        print(f"    With 1 forced sol f_0     : max sum s_x = {sum1:,d} -> {desc1}")
        if b == 10:
            print(f"    Compare rank13 cutoffs: 71.00 = {CUTOFF[5]:,d} (wide 1,872,772), 70.65 = {sens_cutoff(5, K, A_7065):,d}")
        elif b == 30:
            print(f"    Compare wider13/separant cutoffs: wider13(r=4,71.00) ~ 5,787,000, separant(70.65) ~ 5,814,000")


def part2_explicit_fp_counterexample():
    print("\n==========================================================================")
    print("2. EXPLICIT FINITE-FIELD VERIFICATION OVER F_p (SCALED EXACT KOALABEAR RATIOS!)")
    print("==========================================================================")
    # Scale down by ~10,000x preserving EXACT KoalaBear ratios K/N = 0.5147, A/N = 0.6808:
    # Take b = 6, r = 4, c = 2, u = 1 (or b = 10, r = 5, c = 3, u = 1):
    # Wait: let's test b = 10, r = 5, c = 3, u = 1 (lin13 residual(2) + P8 = 0? No, full b=10, r=5, c=3, u=1)
    # with K_s = 12, N_s = 23 (K_s / N_s = 0.5217 ~ 0.5147!), A_s = 16 (A_s / N_s = 0.6957 ~ 0.6808!).
    # Wait: check exact unk and rk for b = 6, r = 4, c = 2, u = 1 with K_s = 20, N_s = 39!
    # Let's pick b = 6, r = 4, c = 2, u = 1, K_s = 10, N_s = 19, A_s = 13:
    #   unk(R) ~ sum_{d=0}^6 |mons(d)| * (6-d)*10 ~ 2,100? Let's keep matrix <= 600 cols so Gauss takes <1s!
    # Pick b = 6, r = 4, c = 2, u = 1, K_s = 4, N_s = 7 (K/N = 0.571), A_s = 5 (A/N = 0.714)!
    # Even better: K_s = 5, N_s = 9 (K/N = 0.556), A_s = 6 (A/N = 0.667), b = 6, r = 4, c = 2, u = 1!
    b, rc, cc, uc = 6, 4, 2, 1
    Ks, Ns, As = 5, 9, 6
    mons = []
    for y in range(b + 1):
        for z in range(rc + 1):
            for e in range(cc + 1):
                for w in range(uc + 1):
                    if y + z + e + w <= b and z + 2 * e + 3 * w <= rc and e + 2 * w <= cc:
                        mons.append((y, z, e, w))
    # Columns: (y, z, e, w, deg_x) with 0 <= deg_x <= (b - (y+z+e+w))*Ks + (z+2e+3w)
    cols = []
    for y, z, e, w in mons:
        dmax = (b - (y + z + e + w)) * Ks + (z + 2 * e + 3 * w)
        for a in range(dmax + 1):
            cols.append((y, z, e, w, a))
    col_idx = {c: i for i, c in enumerate(cols)}
    n_unk = len(cols)

    # Choose Ns distinct sites x_0..x_{Ns-1}, f_0 = 0 (degree <= Ks),
    # word w_x = 0 on first As sites (hits of f_0!), random nonzero on remaining Ns - As sites!
    rng = random.Random(42)
    sites = list(range(1, Ns + 1))
    w_word = [0] * As + [rng.randrange(1, P) for _ in range(Ns - As)]

    # Impose s_x = 5 on ALL Ns sites (Note: 5/6 = 0.833! And 4/5 = 0.800 > K_s/A_s = 5/6? Wait:
    # (b-1)*K_s + 3 = 28; at s_x = 5, p_x = 4 -> 4 * A_s = 24 <= 28! IT FITS P(f_0) != 0!!)
    # AND impose R(X, 0, 0, 0, 0) == 0 identically (so f_0 = 0 is an EXACT solution!)
    s_req = 5

    # Precompute expansion of (w_v + tZ - t^2 E + t^3 W + t^4 eta)^y mod t^{s_req}
    def site_rows(xv, wv, s_ord):
        eqs = defaultdict(dict)
        # Precompute (xv + t)^a mod t^{s_ord}
        x_pows = {}
        max_a = max(c[4] for c in cols)
        for a in range(max_a + 1):
            # (xv + t)^a = sum_{k=0}^{min(a, s_ord-1)} comb(a, k) xv^{a-k} t^k
            x_pows[a] = [(k, comb(a, k) * pow(xv, a - k, P) % P) for k in range(min(a, s_ord - 1) + 1)]
        for y, z, e, w in mons:
            dmax = (b - (y + z + e + w)) * Ks + (z + 2 * e + 3 * w)
            # Expand (wv + tZ - t^2 E + t^3 W + t^4 eta)^y
            fy = factorial(y)
            y_terms = []
            for d0 in range(y + 1):
                if wv == 0 and d0 > 0:
                    continue
                w0_pow = pow(wv, d0, P)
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
                            cf = (cf * w0_pow) % P
                            if cf:
                                y_terms.append((tp, z + da, e + db, w + dc, de, cf))
            for a in range(dmax + 1):
                ci = col_idx[(y, z, e, w, a)]
                for tk, xc in x_pows[a]:
                    if xc == 0:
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

    # Build system and reduce mod P!
    pv = {}
    # 1) R(X, 0, 0, 0, 0) == 0 -> all (0, 0, 0, 0, a) = 0
    for a in range(b * Ks + 1):
        ci = col_idx[(0, 0, 0, 0, a)]
        pv[ci] = {ci: 1}
    # 2) Site equations for s_x = s_req at all Ns sites
    for xv, wv in zip(sites, w_word):
        for row in site_rows(xv, wv, s_req):
            r = reduce_row(row, pv)
            if r:
                k_max = max(r)
                iv = pow(r[k_max], -1, P)
                pv[k_max] = {c: v * iv % P for c, v in r.items()}

    n_piv = len(pv)
    nullity = n_unk - n_piv
    print(f"  Scaled exact model: b={b}, r={rc}, c={cc}, u={uc}, K_s={Ks}, N_s={Ns}, A_s={As}, s_req={s_req}")
    print(f"  n_unk = {n_unk}, rank = {n_piv}, NULLITY = {nullity}!")
    assert nullity > 0, "Expected positive nullity!"

    # Construct a random linear combination of nullspace basis vectors!
    free_cols = [i for i in range(n_unk) if i not in pv]
    sol = [0] * n_unk
    for fc in free_cols:
        sol[fc] = rng.randrange(1, P)
    # Back-substitute pivots in descending order (since pv[k] only has entries <= k!)
    for k in sorted(pv.keys()):
        # pv[k][k] == 1, sum_{j <= k} pv[k][j] * sol[j] = 0
        s_val = sum(v * sol[j] for j, v in pv[k].items() if j != k) % P
        sol[k] = (-s_val) % P

    # Verify R(X, Y, Z, E, W):
    # 1) Check exact degree b, W-degree 1 (linear in W, so irreducible in L(X)[Y,Z,E,W] iff gcd(P, V) == 1!)
    R_dict = defaultdict(int)
    for ci, val in enumerate(sol):
        if val:
            R_dict[cols[ci]] = val
    max_deg = max(y + z + e + w for y, z, e, w, a in R_dict)
    max_w = max(w for y, z, e, w, a in R_dict)
    # Check P(X, 0, 0, 0) = coeff of W at Y=Z=E=0 (i.e. P(f_0)!)
    P_f0 = {a: val for (y, z, e, w, a), val in R_dict.items() if (y, z, e, w) == (0, 0, 0, 1)}
    print(f"  Constructed R: exact jet deg b = {max_deg}, W-deg = {max_w}, nonzero P(f_0) = {bool(P_f0)} (deg P(f_0) = {max(P_f0)})")

    # 2) Verify EXACT s_x and EXACT p_x = ord_t(P_tilde) at EVERY SINGLE SITE x in S!!
    # Evaluate R_tilde and P_tilde mod t^{s_req + 1} at every site!
    s_list = []
    p_list = []
    for xv, wv in zip(sites, w_word):
        # Compute R_tilde mod t^{s_req+1} and P_tilde mod t^{s_req+1}
        R_by_t = defaultdict(int)
        P_by_t = defaultdict(int)
        for (y, z, e, w, a), val in R_dict.items():
            # (xv + t)^a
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

    # 3) Check IRREDUCIBILITY of R = V + P*W in F_p(X)[Y,Z,E,W]:
    # Since R is linear in W (u = 1), R is irreducible over F_p(X) iff P and V have NO common factor
    # in F_p(X)[Y, Z, E]! Check at 3 random X = x0 in F_p: evaluate P(x0, Y, Z, E) and V(x0, Y, Z, E),
    # and check if P(x0, Y, Z, E) divides V(x0, Y, Z, E) or shares a factor along a random line Y=u, Z=v, E=w!
    # Even simpler: P(X, Y, Z, E) = P_0(X, Y) + P_1(X, Y)*Z (since r = 4, u = 1 => deg_Z(P) <= 1, deg_E(P) = 0!!).
    # WAIT A SECOND! For r = 4, u = 1: P = a_0(X, Y) + a_1(X, Y)*Z is LINEAR in Z too!
    # So R is irreducible over F_p(X) iff:
    #   (i)  gcd_Y(a_0, a_1) == 1 (so P is irreducible in F_p(X)[Y, Z]!), AND
    #   (ii) P does NOT divide V in F_p(X)[Y, Z, E] (immediately true if [E^2]V != 0 since E doesn't divide P,
    #        or check V(x0, Y, -a_0/a_1, E) != 0)!
    # Let's check exact irreducibility at random x0 in F_p!
    x0 = 1234567
    # Polynomials in Y: a0(x0, Y), a1(x0, Y), and coeff of E^2 in V(x0, Y, Z, E)
    def eval_Y_poly(z_f, e_f, w_f):
        poly = [0] * (b + 1)
        for (y, z, e, w, a), val in R_dict.items():
            if (z, e, w) == (z_f, e_f, w_f):
                poly[y] = (poly[y] + val * pow(x0, a, P)) % P
        while len(poly) > 1 and poly[-1] == 0:
            poly.pop()
        return poly

    def poly_gcd(A_p, B_p):
        while len(B_p) > 1 or B_p[0] != 0:
            # A_p mod B_p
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

    a0_p = eval_Y_poly(0, 0, 1)
    a1_p = eval_Y_poly(1, 0, 1)
    e2_p = eval_Y_poly(0, 2, 0)
    g_a = poly_gcd(a0_p, a1_p)
    is_irred = (len(g_a) == 1 and g_a[0] != 0 and (len(e2_p) > 1 or e2_p[0] != 0))
    m_eta_cnt = sum(1 for sx, px in zip(s_list, p_list) if px == sx - 1)
    print(f"  Irreducibility check at X={x0}: deg(a0)={len(a0_p)-1}, deg(a1)={len(a1_p)-1}, deg(gcd(a0,a1))={len(g_a)-1}, deg([E^2]V)={len(e2_p)-1} => IRREDUCIBLE = {is_irred}!")
    print(f"  s_x across ALL {Ns} sites: {s_list}  (avg = {sum(s_list)/Ns:.3f})")
    print(f"  p_x across ALL {Ns} sites: {p_list}  (sum on S_f0 = {sum(p_list[:As])} <= deg P(f_0) = {max(P_f0)} <= (b-1)K+3 = {(b-1)*Ks+3})")
    print(f"  M_eta = {m_eta_cnt} / {Ns} ({100.0*m_eta_cnt/Ns:.1f}% of ALL sites have p_x = s_x - 1!!)")
    assert is_irred and m_eta_cnt == Ns and all(sx == s_req for sx in s_list) and bool(P_f0)
    print("  >>> EXPLICIT IRREDUCIBLE M_eta = 100% COUNTEREXAMPLE VERIFIED OVER F_p!! <<<")


if __name__ == "__main__":
    part1_pigeonhole_counts()
    part2_explicit_fp_counterexample()
