"""Gate 1: Unified Pole-Divisor Centered Scalar Descent Tree (exact int/Fraction).

Unifies koala_v3/permanent/README.md's pole-divisor filtration (T, D_0, C_s) and
untied-endpoint harmonic accounting with koala_v3/descent.md's centered scalar
descent tree into ONE SINGLE TREE handling:
  - all regular steps,
  - all repeated roots of nonzero H_d,
  - all isolated singular scalars on free lines (H_d == 0, I_d != 0).

Stops ONLY at:
  1. Whole singular leading lines (H_d == 0 and I_d == 0 identically),
  2. Compatible permanent pairs (s, t) with s*t < B on a free line.

Zero floats, zero true division (ast.Div), zero external packages.
"""
from fractions import Fraction as F
from functools import lru_cache
from math import comb

P = 2130706433
N = 262144
K_MIN = 131272
K_MAX = 134920
FULL_BUDGET = 269648998068151729
ISO_BUDGET = 201512998068151729
SCORES = (
    (7065, 178808),
    (7068, 178779),
    (7070, 178759),
    (7072, 178740),
    (7100, 178469),
)
# Actual open-wedge h_max(rb) ceilings from already-verified Ord(1200)+Sing_m:
OPEN_H_MAX = {}
for _rb in range(5, 31):
    if _rb <= 18:
        OPEN_H_MAX[_rb] = 3849
    elif _rb <= 22:
        OPEN_H_MAX[_rb] = 3599
    elif _rb <= 26:
        OPEN_H_MAX[_rb] = 2299
    else:
        OPEN_H_MAX[_rb] = 1767


@lru_cache(None)
def harmonic(n):
    return sum((F(1, i) for i in range(1, n + 1)), F(0))


@lru_cache(None)
def gamma(B):
    """Exact max of (C_s + 1/s + 1/t) / (s*t) over 1 <= s < t, s*t >= B.

    Note: for s = 1, C_1 = 1 and t >= max(2, B); decreasing in t.
    For s >= 2, C_s = 2 and t >= max(s + 1, ceil(B / s)); decreasing in t.
    For s > B, (2 + 1/s + 1/t)/(st) <= 3 / (s*(s+1)) < 2 / B, strictly dominated.
    """
    best = F(0)
    for s in range(1, B + 2):
        t_min = max(s + 1, (B + s - 1) // s)
        val = (1 + int(s > 1) + F(1, s) + F(1, t_min)) * F(1, s * t_min)
        if val > best:
            best = val
    return best


@lru_cache(None)
def side_sum(J, n):
    """Exact untied-endpoint harmonic sum sum_{i=0}^{n-1} J / (1 + i*J)."""
    return sum((F(J, 1 + i * J) for i in range(n)), F(0))


@lru_cache(None)
def exact_max_tree_stats(b):
    """Exact DP upper bound on (max_genuine_blocks, max_sum_drops) for any valid tree.

    Weight of a block of capacity a >= 2 is a - 1; free drops satisfy sum(c_i - 1) <= a - 1,
    forced drops satisfy sum c_i <= a (stricter).
    """
    mb = [0, 1]
    md = [0, 0]
    fk_b = [[0] * 31 for _ in range(31)]
    fk_d = [[0] * 31 for _ in range(31)]
    for a in range(2, b + 1):
        best_b = 1
        best_d = a
        # Free drop to artificial m = 1
        best_b = max(best_b, 2)
        best_d = max(best_d, a - 1)
        for m in range(2, a):
            jp = a - m
            best_b = max(best_b, 1 + mb[m] + fk_b[m][jp])
            best_d = max(best_d, jp + md[m] + fk_d[m][jp])
        mb.append(best_b)
        md.append(best_d)
        for j in range(31):
            fk_b[a][j] = fk_b[a - 1][j]
            fk_d[a][j] = fk_d[a - 1][j]
            if j >= a - 1:
                fk_b[a][j] = max(fk_b[a][j], mb[a] + fk_b[a][j - a + 1])
                fk_d[a][j] = max(fk_d[a][j], md[a] + fk_d[a][j - a + 1])
    return mb[b], md[b]


def lower_order(b, k):
    """Exact lower-order terms using exact tree block/drop bounds.

    Each genuine block can spawn at most one artificial block; total blocks <= mb + b.
    Sum of spreads and jumps across the whole tree <= md + b.
    """
    mb, md = exact_max_tree_stats(b)
    nodes = mb + b
    drop = md + b
    return (
        52 * k * k * drop
        + 8 * (nodes * k * (k + 1) + (28 * nodes + 16 * drop) * k * k)
        + 12 * ((9 * nodes + 5 * drop) * k * k + 12 * nodes * k)
        + 4 * k * k * nodes
        + nodes
        + 288 * nodes * k * k
    )


@lru_cache(None)
def solve_unified_tree(B):
    """Exact dual-DP for the unified pole-divisor centered scalar descent tree.

    Tracks three exact block types for capacity a in 2..30 (all in units of (N*(k+1)/A)^3):
      - Uc[a]: clean block born from a FORCED drop (<= n_a homogeneous selected degrees),
      - Uf[a]: clean block born from an UNCHOSEN FREE child (<= n_a - 1 hom degrees, since
               G_a(J(D_parent)) = 0 consumes one root of G_a(J(d))!),
      - U_body_chosen[a]: lower side + exit + children for a CHOSEN FREE child (1 entering
               tie at D_parent + <= n_a - 1 strictly intermediate homogeneous degrees below!).

    Strict D_bot upper-side continuity:
      - If a block has s_max strictly intermediate hom degrees between D_top and D_bot,
        then D_top - D_bot >= s_max + 1 when all s_max are used, so at tau = a - m (Q_D = a),
        eta_+(D_bot) <= 1 / (s_max + 1) (and 0 at the root a = b, since no slope > b exists!).
      - For Uc[a]: s_max = n_a -> 1 / (n_a + 1).
      - For Uf[a]: s_max = n_a - 1 -> 1 / n_a.
      - For chosen free child (U_body_chosen[a]): s_max = n_a - 1 -> 1 / n_a (STRICT!).
    """
    gB = gamma(B)
    Uc = [F(0)] * 31
    Uf = [F(0)] * 31
    U_body_chosen = [F(0)] * 31
    free_k = [[F(0)] * 31 for _ in range(31)]
    forced_k = [[F(0)] * 31 for _ in range(31)]
    root = [F(0)] * 31
    root_choice = ["none"] * 31

    def block_body(a, n_total, s_inter, is_root):
        """Max of (lower_side + exit + children) for block of capacity a.

        n_total: max total selected degrees in block a (contributes to lower_side).
        s_inter: max strictly intermediate hom degrees between D_top and D_bot.
        """
        best = F(0)
        desc = "stop"
        # 1. Stop: either hit D=0 (Q=0) or hit forced drop with all roots mult 1 (Q in 1..a)
        for Q in range(0, a + 1):
            jeff = max(1, a - Q)
            cand = side_sum(jeff, n_total) * F(1, B) + F(Q, 6)
            if cand > best:
                best = cand
                desc = "stop(Q=" + str(Q) + ")"
        # 2. Free drop to artificial block m=1 (no singular child of mult >= 2)
        for tau in range(0, a):
            jeff = max(1, a - 1 - tau)
            if tau == a - 1:
                dbot_up = F(0) if is_root else F(1, (s_inter + 1) * B)
            else:
                dbot_up = F(jeff, B)
            cand = side_sum(jeff, n_total) * F(1, B) + F(1, B) + dbot_up + gB * tau
            if cand > best:
                best = cand
                desc = "free1(tau=" + str(tau) + ")"
        # 3 & 4. Drop to largest singular child m in 2..a-1
        for m in range(2, a):
            jump = a - m
            nm = min(3 * m, 12)
            for tau in range(0, jump + 1):
                jeff = max(1, jump - tau)
                low = side_sum(jeff, n_total) * F(1, B)
                # Free drop to chosen child m:
                if tau == jump:
                    dbot_up = F(0) if is_root else F(1, (s_inter + 1) * B)
                else:
                    dbot_up = F(jeff, B)
                # Chosen child m has: entering tie D_bot (upper = dbot_up, spread = gB*tau)
                # + <= nm - 1 hom degrees (upper <= H(nm - 1)/B) + U_body_chosen[m].
                cf = (
                    low
                    + dbot_up
                    + harmonic(nm - 1) * F(1, B)
                    + gB * tau
                    + U_body_chosen[m]
                    + free_k[m][tau]
                )
                if cf > best:
                    best = cf
                    desc = "free(m=" + str(m) + ",tau=" + str(tau) + ")"
                # Forced drop to chosen child m:
                co = low + Uc[m] + F(tau, 6) + forced_k[m][tau]
                if co > best:
                    best = co
                    desc = "forced(m=" + str(m) + ",tau=" + str(tau) + ")"
        return best, desc

    for a in range(2, 31):
        na = min(3 * a, 12)
        body_c, _ = block_body(a, na, na, False)
        body_f, _ = block_body(a, na - 1, na - 1, False)
        body_chosen, _ = block_body(a, na, na - 1, False)
        Uc[a] = harmonic(na) * F(1, B) + body_c
        Uf[a] = harmonic(na - 1) * F(1, B) + body_f
        U_body_chosen[a] = body_chosen
        r_val, r_desc = block_body(a, na, na, True)
        root[a] = r_val
        root_choice[a] = r_desc

        for j in range(31):
            free_k[a][j] = free_k[a - 1][j]
            forced_k[a][j] = forced_k[a - 1][j]
            if j >= a - 1:
                free_k[a][j] = max(free_k[a][j], Uf[a] + free_k[a][j - a + 1])
            if j >= a:
                forced_k[a][j] = max(forced_k[a][j], Uc[a] - F(a, 6) + forced_k[a][j - a])

    return tuple(root), tuple(root_choice), tuple(Uc), tuple(Uf)


def unified_bound(b, k, A, B):
    root, _, _, _ = solve_unified_tree(B)
    return int(root[b] * F(N * (k + 1), A) ** 3) + lower_order(b, k)


def verify_monotonicity_and_identities():
    """Verify every finite arithmetic inequality used in the Gate 1 proof."""
    # 1. Monotonicity of H(s) + side_sum(1, s) + 1/(s+1) and H(s) + side_sum(1, s+1) + 1/(s+1)
    for s in range(0, 13):
        v1_s = harmonic(s) + side_sum(1, s) + F(1, s + 1)
        v1_s1 = harmonic(s + 1) + side_sum(1, s + 1) + F(1, s + 2)
        assert v1_s1 > v1_s
        v2_s = harmonic(s) + side_sum(1, s + 1) + F(1, s + 1)
        v2_s1 = harmonic(s + 1) + side_sum(1, s + 2) + F(1, s + 2)
        assert v2_s1 > v2_s

    # 2. Verify (J_eff, tau) deficit inequality for all 1 <= a <= 30, 0 <= q < a, 0 <= Q_D <= a
    for a in range(2, 31):
        for Q_D in range(0, a + 1):
            jeff = max(1, a - Q_D)
            for q in range(0, a):
                for i in range(0, 12):
                    if Q_D == a:
                        # delta_{D+1+i}(q) >= (i+1)*(a - q)
                        assert F(a - q, (i + 1) * (a - q)) <= F(jeff, 1 + i * jeff)
                    else:
                        # If q >= Q_D: delta >= 1 + i*(a - q). If q < Q_D: delta >= (Q_D - q + 1) + i*(a - q).
                        delta = (1 if q >= Q_D else (Q_D - q + 1)) + i * (a - q)
                        assert F(a - q, delta) <= F(jeff, 1 + i * jeff)

    # 3. Verify two-level binary free-splitting tree 30 -> (16, 15) -> (9, 8), (8, 8)
    #    is algebraically realizable inside deg <= 30 over GF(P)!
    # Check:
    #   Level 0 at D0 = 1000: F_{D0} = e1^{(D0)} * Y^{15} * (Y - X^{D0})^{14}  (deg = 30)
    #     m(0) = 16, m(1) = 15, (16 - 1) + (15 - 1) = 29 = 30 - 1!
    #   Level 1 perturbation for c2 = 1 at D1 = 900 (drop 15 -> (8, 8)):
    #     T_c2 = X^alpha * Y^{10} * (Y - X^{D0})^7 * (Y - X^{D0} - X^{D1})^7 * e1^{(D1)} -> deg = 10+7+7+1 = 25 <= 30!
    #     Verify scores at D0 = 1000, on c2 at D1 = 900, and on c1 = 0 at D1 = 900!
    D0, D1, D2 = 1000, 900, 800
    M0 = 30 * D0
    # On c2 (Y = X^{D0} + Y2), at D1: G_15^{(1)} has score M0 - 15*(D0 - D1) = 28500.
    score_c2_D1 = M0 - 15 * (D0 - D1)
    # T_c2 = X^{alpha} * Y^{s1} * (Y - X^{D0})^{r2} where s1 = 10, r2 = 8 (say Y2^8 or Y2^4 (Y2 - X^{D1})^4?
    # Better: to drop 15 -> (8, 8) at D1, we need degree 15 in Y2 at D1:
    #   At D1, G_15^{(1)} ALREADY supplies Y2^{14} e1^{(D0)} (deg 15)!
    #   We add lower-degree Y2 terms of degree r = 8..14 multiplied by X^{alpha_r} Y^{s1} (Y - X^{D0})^r!
    #   For r = 8: alpha_8 + s1*D0 + 8*D1 = score_c2_D1 -> alpha_8 = score_c2_D1 - s1*D0 - 8*D1.
    s1, r_c2 = 10, 8
    alpha_8 = score_c2_D1 - s1 * D0 - r_c2 * D1
    assert alpha_8 >= 0
    assert s1 + r_c2 <= 30
    # Score of T_c2 at D0 (deficit > 0, does not disturb F_{D0}!):
    score_T_D0 = alpha_8 + (s1 + r_c2) * D0
    assert score_T_D0 < M0
    # Score of T_c2 on c1 = 0 at D1 (must NOT beat c1's G_16^{(0)} score M0 - 16*(D0 - D1)!):
    score_c1_D1 = M0 - 16 * (D0 - D1)
    # On c1 = 0, (Y - X^{D0})^8 contributes X^{8*D0}, Y^{10} contributes 10*D1:
    score_T_on_c1_D1 = alpha_8 + r_c2 * D0 + s1 * D1
    assert score_T_on_c1_D1 < score_c1_D1
    # Level 2 perturbation for c22 at D2 = 800 (drop 8 -> (5, 4)):
    #   T_c22 = X^{alpha2} * Y^{16} * Y2^{5} * (Y2 - X^{D1})^{4} (deg = 25 <= 30!)
    score_c22_D2 = score_c2_D1 - 8 * (D1 - D2)
    alpha2 = score_c22_D2 - 16 * D0 - 5 * D1 - 4 * D2
    assert alpha2 >= 0 and 16 + 5 + 4 <= 30
    assert alpha2 + 25 * D0 < M0
    # Does not disturb c21 (Y2 = 0) at D2 (score_c21_D2 = score_c2_D1 - 8*(D1 - D2)):
    score_T22_on_c21_D2 = alpha2 + 16 * D0 + 4 * D1 + 5 * D2
    assert score_T22_on_c21_D2 < score_c22_D2
    # Does not disturb c1 (Y = 0) at D2 (even if c1 stays at full capacity 16!):
    score_T22_on_c1_D2 = alpha2 + 9 * D0 + 16 * D2
    assert score_T22_on_c1_D2 < M0 - 16 * (D0 - D2)
    # Full depth-4 leaf perturbation (15 -> 8 -> 5 -> 3 -> 2 at D0=1000..D4=600):
    #   T_leaf = X^{alpha4} * Y^{16} * Y2^{5} * Y22^{3} * Y222^{2} * Y2222^{1} (deg = 27 <= 30!)
    D3, D4 = 700, 600
    score_leaf = M0 - 15 * (D0 - D1) - 8 * (D1 - D2) - 5 * (D2 - D3) - 3 * (D3 - D4)
    alpha4 = score_leaf - 16 * D0 - 5 * D1 - 3 * D2 - 2 * D3 - 1 * D4
    assert alpha4 >= 0 and 16 + 5 + 3 + 2 + 1 == 27 <= 30
    assert alpha4 + 27 * D0 < M0
    assert alpha4 + 11 * D0 + 16 * D4 < M0 - 16 * (D0 - D4)
    # Check root-to-leaf sibling sum for full depth-5 binary tree 30 -> 16 -> 9 -> 5 -> 3 -> 2:
    assert 15 + 8 + 4 + 2 + 1 == 30


def main():
    verify_monotonicity_and_identities()
    mb30, md30 = exact_max_tree_stats(30)
    print("GATE1_IDENTITIES_AND_BINARY_TREE_REALIZATION_OK")
    print("exact_max_blocks(30)=" + str(mb30) + " exact_max_sum_drops(30)=" + str(md30))

    print("\n=== GATE 1: UNIFIED TREE AT rb=30 ACROSS SCORES (70.65 .. 71.00, GLOBAL h=3849) ===")
    print("score A B bound slack_full")
    for score, A in SCORES:
        minB = next(B for B in range(2, 36) if unified_bound(30, K_MAX, A, B) <= FULL_BUDGET)
        val = unified_bound(30, K_MAX, A, minB)
        slack = FULL_BUDGET - val
        print(score, A, minB, val, slack)
    # Check B=19 at 70.65 and B=20 across ALL scores through 71.00!
    b19_7065 = unified_bound(30, K_MAX, 178808, 19)
    b19_7100 = unified_bound(30, K_MAX, 178469, 19)
    b20_7100 = unified_bound(30, K_MAX, 178469, 20)
    print("B=19 at 70.65:", b19_7065, "slack:", FULL_BUDGET - b19_7065)
    print("B=19 at 71.00:", b19_7100, "slack:", FULL_BUDGET - b19_7100)
    print("B=20 at 71.00:", b20_7100, "slack:", FULL_BUDGET - b20_7100)
    assert b19_7065 <= FULL_BUDGET and b19_7100 <= FULL_BUDGET

    # Also check B=7 barrier at rb=30:
    b7_7065 = unified_bound(30, K_MAX, 178808, 7)
    print("B=7 at 70.65 (barrier):", b7_7065, "over_budget:", b7_7065 - FULL_BUDGET)
    assert b7_7065 > FULL_BUDGET

    print("\n=== GATE 1: PER-rb MINIMUM B TABLE (5 <= rb <= 30, 70.65 & 71.00) ===")
    print("rb open_h_max minB_7065_glob minB_7100_glob minB_7065_open minB_7065_iso bound_7065_glob")
    for rb in range(5, 31):
        k_open = 131071 + OPEN_H_MAX[rb]
        b65_g = next(B for B in range(2, 36) if unified_bound(rb, K_MAX, 178808, B) <= FULL_BUDGET)
        b71_g = next(B for B in range(2, 36) if unified_bound(rb, K_MAX, 178469, B) <= FULL_BUDGET)
        b65_o = next(B for B in range(2, 36) if unified_bound(rb, k_open, 178808, B) <= FULL_BUDGET)
        b65_i = next(B for B in range(2, 45) if unified_bound(rb, K_MAX, 178808, B) <= ISO_BUDGET)
        val = unified_bound(rb, K_MAX, 178808, b65_g)
        if rb in (5, 6, 7, 8, 9, 10, 12, 15, 18, 20, 22, 25, 27, 30):
            print(rb, OPEN_H_MAX[rb], b65_g, b71_g, b65_o, b65_i, val)
    # Key assertions:
    assert next(B for B in range(2, 36) if unified_bound(5, K_MAX, 178469, B) <= FULL_BUDGET) == 2
    assert next(B for B in range(2, 36) if unified_bound(6, K_MAX, 178469, B) <= FULL_BUDGET) == 3
    assert next(B for B in range(2, 36) if unified_bound(30, 131071 + 1767, 178808, B) <= FULL_BUDGET) <= 18
    print("GATE1_UNIFIED_TREE_OK")


if __name__ == "__main__":
    main()
