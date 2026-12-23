"""CRITICAL TEST: Exact mod-p rank per site of homogeneous jet layer R_{hat, d}
under the zero-received-value physical shift Y = t*Z - t^2*E + t^3*W + t^4*eta (mod t^s)!

WAIT A SECOND:
For ANY list member f_0 (|S_{f_0}| >= A), shifting (Y,Z,E,W) -> (Y+f_0, Z+f_0^[1], E+f_0^[2], W+f_0^[3])
preserves (b, r, c, u) and true weight <= b*K, and sets w_x = 0 at EVERY hit x in S_{f_0}!
Because Y_tilde = t*Z - t^2*E + t^3*W + t^4*eta is HOMOGENEOUS OF DEGREE 1 in (Z, E, W, eta),
EVERY homogeneous jet layer R_{hat, d} (d = 1, 2, ..., b) DECOUPLES COMPLETELY at every hit x in S_{f_0}!!

Let's compute the EXACT mod-p rank rk(d, s) of the linear conditions imposed by
  R_{hat, d}(x+t, t*Z - t^2*E + t^3*W + t^4*eta, Z, E, W) == 0 (mod t^s)
on the Taylor coefficients (a, y, z, e, w) of R_{hat, d} at a single site x!
AND let's check whether the global matrix across |S_{f_0}| = A sites has FULL RANK (or check exact forced ord_x
on individual coefficients / linear combinations of R_{hat, d})!

Compare rk(d, s) / (|mons(d)| * (b - d)) against K / A (~0.756) AND against (s - 1) / (b - 1)!!
"""
import sys
from collections import defaultdict
from math import factorial

sys.path.insert(0, "../proofs_v14")
from flags import N, K, A, P
from nine import reduce_row

A_7065 = 178808
A_7100 = 178469


def layer_exact_rank(b, r_cap, c_cap, u_cap, d, s_max):
    """Exact mod-p rank per site of R_{hat, d}(x+t, tZ - t^2 E + t^3 W + t^4 eta, Z, E, W) == 0 (mod t^s)
    for s = 0, 1, ..., s_max!
    Columns are (a, y, z, e, w) where a = power of t in c_{y,z,e,w}(x+t), 0 <= a < s_max.
    Wait: CAREFUL! Globally, at M distinct sites x_1, ..., x_M, the Taylor coefficients of c_q(X) at x_1, ..., x_M
    are INDEPENDENT up to deg(c_q) + 1 total conditions ONLY IF each c_q is constrained up to order < deg(c_q)/M,
    OR via Birkhoff/Hermite interpolation!
    Here let's FIRST compute the exact local rank rk(d, s) at ONE site x, AND ALSO check the exact forced
    vanishing order ord_x(c_q) for each individual monomial q = (y, z, e, w) in layer d!
    """
    mons = [
        (d - z - e - w, z, e, w)
        for z in range(r_cap + 1)
        for e in range(c_cap + 1)
        for w in range(u_cap + 1)
        if z + e + w <= d and z + 2 * e + 3 * w <= r_cap and e + 2 * w <= c_cap
    ]
    if not mons:
        return [], [], []

    # Precompute multinomial expansion of (tZ - t^2 E + t^3 W + t^4 eta)^y
    def expand_Y_pow(y):
        out = []
        fy = factorial(y)
        for da in range(y + 1):
            for db in range(y - da + 1):
                for dc in range(y - da - db + 1):
                    de = y - da - db - dc
                    t_pow = da + 2 * db + 3 * dc + 4 * de
                    if t_pow >= s_max:
                        continue
                    coeff = fy // (factorial(da) * factorial(db) * factorial(dc) * factorial(de))
                    if db % 2 == 1:
                        coeff = -coeff
                    out.append((t_pow, da, db, dc, de, coeff % P))
        return out

    y_exp = {y: expand_Y_pow(y) for y in {m[0] for m in mons}}

    # Build rows grouped by t_tot = 0 .. s_max - 1
    rows_by_t = [defaultdict(dict) for _ in range(s_max)]
    for y, z, e, w in mons:
        for t_pow, da, db, dc, de, cf in y_exp[y]:
            key_mon = (z + da, e + db, w + dc, de)
            for a in range(s_max - t_pow):
                t_tot = a + t_pow
                col = (a, y, z, e, w)
                d_row = rows_by_t[t_tot][key_mon]
                d_row[col] = (d_row.get(col, 0) + cf) % P
                if d_row[col] == 0:
                    del d_row[col]

    pv = {}
    ranks = [0]
    for s in range(1, s_max + 1):
        for eq in rows_by_t[s - 1].values():
            r = reduce_row(eq, pv)
            if r:
                k_max = max(r)
                iv = pow(r[k_max], -1, P)
                pv[k_max] = {c: v * iv % P for c, v in r.items()}
        ranks.append(len(pv))

    # Also compute exact forced ord_x(c_q) at s = s_max for every monomial q in mons!
    forced_ord = {}
    for q in mons:
        o = 0
        for a in range(s_max):
            if reduce_row({(a, *q): 1}, pv):
                break
            o = a + 1
        forced_ord[q] = o

    return mons, ranks, forced_ord


def main():
    for label, b, r_cap, c_cap, u_cap, s_test in [
        ("b=30, r=4, c=2, u=1 (s=23)", 30, 4, 2, 1, 23),
        ("b=30, r=12, c=6, u=3 (s=23)", 30, 12, 6, 3, 23),
        ("b=10, r=5, c=3, u=1 (s=8)", 10, 5, 3, 1, 8),
        ("b=10, r=5, c=3, u=1 (s=7)", 10, 5, 3, 1, 7),
    ]:
        print("==========================================================================")
        print(f"CASE: {label}")
        print("==========================================================================")
        d_lim = 6 if b == 30 and r_cap == 12 else min(b, 10)
        for d in range(1, d_lim + 1):
            mons, rks, ford = layer_exact_rank(b, r_cap, c_cap, u_cap, d, s_test)
            rk_s = rks[s_test]
            unk = sum((b - d) * K + (z + 2 * e + 3 * w) + 1 for y, z, e, w in mons)
            # Effective rank ratio per unknown (at A_7065 and A_7100):
            # rk_s * A vs unk!
            rat_7065 = (rk_s * A_7065) / unk if unk > 0 else 0
            rat_7100 = (rk_s * A_7100) / unk if unk > 0 else 0
            max_ord_ratio = max((o * A_7100) / ((b - d) * K + z + 2 * e + 3 * w + 1) for (y, z, e, w), o in ford.items())
            best_q = max(ford.items(), key=lambda kv: kv[1])
            flag = "<<< OVERDETERMINED ON S_f0!! >>>" if rat_7100 > 1.0 else ""
            print(
                f"  d={d:2d}: |mons|={len(mons):2d}, TRUE_rk(s={s_test})={rk_s:3d}/site, "
                f"rk*A71/unk={rat_7100:.4f}, rk*A70/unk={rat_7065:.4f}, "
                f"max_ord={best_q[1]} at {best_q[0]} (ord*A71/deg={max_ord_ratio:.4f}) {flag}"
            )
            if d <= 3 and r_cap <= 5:
                print(f"       rk(0..{s_test}) = {rks}")
                print(f"       forced ord_x per mon = {sorted(ford.items(), key=lambda x: -x[1])[:6]}")


if __name__ == "__main__":
    main()
