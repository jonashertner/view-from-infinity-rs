# Front 1 Breakthrough Report: Breaking the O(k^3) -> O(k^2) Isolated-Section Wall on KoalaBear Order-3

Workspace: `.`
Target regime: KoalaBear Order-3 (`p = 2,130,706,433`, `N = 262,144`, `K = 134,920`, `A = 178,469` at `71.00` / `A = 178,808` at `70.65`, `LIMIT = 269,648,998,068,151,729`), evaluated strictly beyond `koala_v13`.

## Executive Summary of Verdicts

1. **Hypothesis 1 (Pure Effective Function-Field Rigidity on Non-True Curves `C subset Gamma`, WITHOUT using received word `w`):**
   **REFUTED WITH EXPLICIT IN-WINDOW IRREDUCIBLE COUNTEREXAMPLES.**
   We construct explicit, primitive, irreducible Order-3 ODEs inside the exact KoalaBear cap window (`5 <= b <= 30`, `4 <= r <= 12`, `2 <= c <= 6`, `1 <= u <= 3`, weight `<= b k`, ZERO positive-dimensional polynomial families) carrying `Theta(k^3) = Omega(k * deg(C))` isolated polynomial solutions of degree `<= k`:
   - `R_6` (`b = 6, r = 4, c = 2, u = 1`, `P` independent of `E`): `2 * C(k+2, 3) = (1/3) k^3 + O(k^2)` isolated polynomial solutions over `K_0` (`818.69 T` at `k = 134,920`), forcing the `curve13.md` weighted-mean witness degree to satisfy `e_C >= k/72 - 1 = 1,872.89` (exceeding `curve13.md`'s `b = 30` linear-`W` cutoff `533`, and reaching `Omega(k)` asymptotically!).
   - `R_12` (`b = 12, r = 8, c = 4, u = 2`): `4 * C(k+2, 3)` isolated solutions.
   - `R_18` (`b = 18, r = 12, c = 6, u = 3`): `6 * C(k+2, 3) = k^3 + O(k^2)` isolated solutions (`2,456.06 T` at `k = 134,920`).
   - `R_4` (`b = 4, r = 3, c = 2, u = 1`): `C(k+3, 3)` isolated solutions, where `deg_q(Gamma) <= (k+1)(k+2)` gives exact ratio `|I_iso cap Gamma| / deg_q(Gamma) >= (k+3)/6 = Omega(k)`.
   - **Geometric Diagnosis:** Although `Gamma = V(R, F, delta F)` has degree `O(k^2)`, its arithmetic genus is `g(Gamma) = Theta(D^3) = Theta(k^3)`. Hence NO pure function-field / Manin-Grauert / Buium / Kodaira-Spencer / Wronskian / `e_C` theorem that ignores the received word `w` can beat `O(k * deg(C))`. Breaking `O(k^3) -> O(k^2)` MUST use `w`. (Crucially, in all our `R_4, R_6, R_12, R_18` examples, at most `O(1)` of the `Theta(k^3)` isolated solutions can agree with any received word `w` at `>= A` sites!)

2. **Hypothesis 2 (Order-4 Auxiliary Interpolation Modulo `(R, R')`):**
   **TWO INDEPENDENT BARRIERS IDENTIFIED AND PROVED (ONE NEW BEYOND `koala_v13`).**
   - Even under an **optimistic** (zero extra syzygy collision) inclusion-exclusion model `rk(M_1 + M_2) = rk(M_1) + rk(M_2) - rk(R R' V_{C_3})`, Order-4 mod `(R, R')` only lifts `s_avg / b` from `~0.655` (Order-3 nested) to `~0.73..0.75` (`21.86` at `b = 30`, `D = 250`), NEVER eliminating the `sum s_x` obstruction (`s_x` up to `b = 30`).
   - **Barrier 1 (`curve13.md`):** Global saturation kernel `(R, R') : P^inf != (R, R')`.
   - **Barrier 2 (NEW Local `t`-adic Syzygy Collapse):** Even when `(R, R')` is saturated globally, at any site `x` where `R` has `t`-order `s >= 1`, we prove `ord_t(R'_tilde) = s - 1` EXACTLY and the leading `t^s` term of `s * R_tilde` cancels `t * R'_tilde` identically. Worse, whenever `R = (Y - w_x)^s + O(t^{s+m})`, `R` and `R'` share the degree-1 syzygy `s Z * R - (Y - w_x) * R' = 0 (mod t^{s+m-1})`. In `V_{C_1}` vs `V_{C_2}`, `Z * V_{C_2}` collapses inside `(Y - w_x) * V_{C_1}` except on the `y = 0` face (`O(D^4)` instead of `O(D^5)`), blowing the quotient constraint rank from `O(b^2 D^3 L)` up to `Theta(b D^4 L)` (a `Theta(D / b)` catastrophe!). Exact finite-field rank checks at `D = 100, b = 9` confirm that even at `s = 1`, the pathological quotient exceeds the entire free-coefficient budget by `1.46x` (`9.25M` vs `6.33M`), rising to `1.76x` at `s = 6`.

3. **Hypothesis 3 (3D Newton Polytope / BKK Mixed Volume & Reduced `P`-Clearing):**
   **EXACT SHARPNESS CONFIRMED (INDEPENDENTLY MATCHING `koala_v13` `ram13.md` & `cone13.md`).**
   - For full `r = 4` (`P = a_0(Y) Z + b_0(Y)`, full `V`), exact support propagation + F_p evaluation proves `6 * Vol(Newt(N_i)) / i^3 = 6b - 12 = M_4(b)` identically (`0%` BKK slack). Sub-support `a_0 = 0` and `C E^2 = 0` drops the volume (`43` vs `48` at `b = 10`, `22` vs `24` at `b = 6`).
   - Exact Laurent-series pole orders at `P = 0` on `R = 0` independently prove `P^{i-3}` for ALL `u = 1` including `EW` (via `d_W P = 0 => delta P = P * T(P)`), and exact sharpness `P^{2i-7}` for `u = 2, 3`.
   - For `u = 1` with `EW` present in 4 coordinates `B[Y, Z, E, W] / (P W - V)`, the 4D cost-cone `(T_4, J_4, M_4)` gives 3D mass `179.25` at `b = 9, r = 5, c = 3` (`> 109.79` budget) and `206.25` at `b = 10, r = 5, c = 3`, so 4-coordinate `P^{i-3}` 3-cut flow alone does not directly close `r = 5` with `EW`.

4. **NEW POSITIVE BREAKTHROUGH BEYOND `koala_v13`: Universal Separant Order Bound & Separant-Adaptive Flag Theorem:**
   We prove a brand-new 4-line universal theorem connecting the physical `t`-order `s_x` of `R` to the `t`-order `p_x` of its separant `P = dR/dW`, and use it to construct site-dependent interpolation multiplicities `L_x = max(0, ceil(L_0 - theta * p_x))` that **COMPLETELY ELIMINATE THE `H_0` HYPOTHESIS (`H_0 = 0..b`, NO polar resultants, NO 55 factor patterns!)** whenever the count of `eta`-leading sites `#{x in S : p_x = s_x - 1}` is at most `M_eta(b, R)`, with **73.8 to 77.1 bits of security** (`3.03 T` to `30.48 T`!):
   - `b = 9, R = 5`: closes ALL `H_0 = 0..9` at `6.08 T` (`76.12b`) for `#{p_x = s_x - 1} <= 86,433` (`32.97%` of `N`).
   - `b = 10, R = 5` (**`koala_v13`'s open decic frontier!**): closes ALL `H_0 = 0..10` (including `8x1` and `7x1` at `h = 3849`) at `7.08 T` (`75.90b`) for `#{p_x = s_x - 1} <= 81,571` (`31.12%` of `N`).
   - `b = 20, R = 4`: closes ALL `H_0 = 0..20` at `10.63 T` (`75.31b`) for `#{p_x = s_x - 1} <= 62,851` (`23.98%` of `N`).
   - `b = 30, R = 4` (**`r = 4` beyond `b = 20`!**): closes ALL `H_0 = 0..30` at `20.54 T` (`74.36b`, `13x` below `LIMIT`!) for `#{p_x = s_x - 1} <= 39,379` (`15.02%` of `N`).
   - `b = 30, R = 5`: closes ALL `H_0 = 0..30` at `30.48 T` (`73.80b`) for `#{p_x = s_x - 1} <= 12,394` (`4.73%` of `N`).
   - Under the worst-case universal floor `p_x = s_x - 1` at ALL sites, the exact gap to an unconditional closure of ALL `H_0 = 0..30` is narrowed to **3.2% (`lhs/rhs = 0.968` at `b = 30, R = 12`; `0.971` at `b = 30, R = 4`)**! We also prove that `p_x = s_x - 1` is genuinely attainable globally at `A` sites by an irreducible `u = 1` equation of weight `<= 10 k`, so closing the final `3%` gap requires bounding `#{p_x = s_x - 1}` at high-`s_x` sites!

---

## Detailed Proofs, Constructions, and Verified Computations

### Section 1: Refutation of Pure Effective Function-Field Rigidity (Hypothesis 1)

**Theorem 1.1 (Explicit In-Window `O(k^3)` Isolated-Solution ODEs).**
Let `g(X) = prod_{i=1}^{k+2} (X - r_i) in L[X]` have `k + 2` distinct roots, and put `q = g(X) / Y`. Define the Hasse-derivative invariant
```
Q_1 := 3 * q^[1] * q^[3] - (q^[2])^2.
```
Consider the three polynomial Order-3 ODEs:
1. `R_6(X, Y, Z, E, W)  := Y^6  * (Q_1 - 1) = 0` (`b = 6, r = 4, c = 2, u = 1`, `P` independent of `E`, weight `6 k`).
2. `R_12(X, Y, Z, E, W) := Y^12 * (Q_1^2 + q^[3] - 1) = 0` (`b = 12, r = 8, c = 4, u = 2`, weight `12 k`).
3. `R_18(X, Y, Z, E, W) := Y^18 * (Q_1^3 + q^[3] - 1) = 0` (`b = 18, r = 12, c = 6, u = 3`, weight `18 k`).
(Plus `R_4 := Y^4 * (q^[3] - 1) = 0` with `deg(g) = k + 3`, `b = 4, r = 3, c = 2, u = 1`, weight `4 k`.)

**Proof of Zero Positive-Dimensional Families and Exact Isolated Count:**
For any `H(Q_1, q^[3])` and any differentiable `q(X)`:
- Since `d/dX(q^[j]) = (j + 1) q^[j+1]`, we have
  `d/dX(Q_1) = 3(2 q^[2]) q^[3] + 3 q^[1](4 q^[4]) - 2 q^[2](3 q^[3]) = 12 q^[1] q^[4] = 4 (dQ_1 / d(q^[3])) q^[4]`.
- Hence for `H = Q_1^m + c_0 q^[3] - 1`,
  `d/dX [H(Q_1, q^[3])] = 4 (dH / d(q^[3])) q^[4]`.
- Since `d/dW = (-g / Y^2) d/d(q^[3])`, the factor `dH / d(q^[3])` is proportional to the separant `P = dR / dW` off `Y = 0`.
- Therefore EVERY nonzero-separant solution of `R_6, R_12, R_18` satisfies `q^[4] = 0` identically (as `4 < p`), so `q(X)` MUST be a cubic polynomial `lam * (X^3 + s_2 X^2 + s_1 X + s_0)`!
- For `Y = g(X) / q(X)` to be a polynomial of degree `<= k`, the monic cubic `q_0(X) = X^3 + s_2 X^2 + s_1 X + s_0` MUST divide `g(X)`, choosing any 3 of the `k + 2` roots of `g(X)` (`C(k+2, 3)` choices).
- On a cubic `lam * q_0(X)`, `Q_1 = lam^2 * (3 s_1 - s_2^2)` is CONSTANT in `X` and `q^[3] = lam`. Thus for generic `g` (all `3 s_1 - s_2^2 != 0` and squarefree scaling polynomial in `lam`):
  - `R_6` has `2 * C(k+2, 3)` isolated degree-`(k-1)` polynomial solutions over `K_0` (`818,686,067,325,680` at `k = 134,920`).
  - `R_12` has `4 * C(k+2, 3)` isolated solutions over `K_0`.
  - `R_18` has `6 * C(k+2, 3) = k^3 + O(k^2)` isolated solutions over `K_0` (`2,456,058,201,977,040` at `k = 134,920`).
- Every positive-dimensional polynomial family is ABSENT (`0` true surfaces, `0` true curves).

**Exact Consequence for `curve13.md` Witness Degree `e_C`:**
On `R_6`, the 3-slot cone mass of ALL nonstable curves `C subset Gamma = V(R_6, F, delta F)` is at most `H = M_4(6) (k+1)(k+2) = 24 (k+1)(k+2)` (`436,891,467,888` at `k = 134,920`). By `curve13.md` (1),
`2 * C(k+2, 3) = |I_iso| <= sum_C h_C (e_C + 1) <= 24 (k+1)(k+2) * (max_C e_C + 1)`,
forcing the weighted mean of `e_C` across occupied nonstable curves to satisfy
`mean(e_C) >= k / 72 - 1 = 1,872.89` at `k = 134,920` (`Omega(k)`!).
In `q`-coordinates on `R_4`, `deg_q(H_{k+1}) = k + 1` and `deg_q(H_{k+2}) = k + 2` (verified directly in `exp1_counterexample.py`), giving `|I_iso cap Gamma| / deg_q(Gamma) >= (k + 3) / 6 = Omega(k)`.

Verified by:
- [exp1_counterexample.py](./exp1_counterexample.py)
- [exp1b_verify_R12_R18.py](./exp1b_verify_R12_R18.py)
- [exp8_final_tables_and_4cap_check.py](./exp8_final_tables_and_4cap_check.py)

---

### Section 2: Sharp Obstructions to Order-4 Interpolation Modulo `(R, R')` (Hypothesis 2)

Let `U = f^[4]`, `Y(t) = w_x + t Z - t^2 E + t^3 W - t^4 U + t^5 eta`, and `R' = T(R) + 4 P U`.
We proved and computationally verified THREE exact facts:

1. **Exact `t`-order of `R'`:**
   Under `Y = w_x + t Z - t^2 E + t^3 W - t^4 U + t^5 eta`,
   `R'_tilde = (d_t + 2 E d_Z + 3 W d_E + 4 U d_W - t^{-1} eta d_eta) R_tilde`.
   Since every `eta` carries `t^5`, the leading `t^{s_x}` term of `R_tilde` has `eta`-degree `j <= s_x / 5 < s_x` for every `s_x >= 1`, so `s_x - j != 0 (mod p)`. Thus `ord_t(R'_tilde) = s_x - 1` EXACTLY for all `s_x >= 1`.

2. **Optimistic Ceiling Does Not Eliminate `sum s_x`:**
   Even assuming zero extra syzygy collisions (`rk(M_1 cap M_2) = rk(R R' V_{C_3})`), exact 5D nested-box optimization at `D = 250` gives:
   - `b = 9 (H=5, g=3, u=1)`: Order-3 `5.8440` (`0.649 b`) vs Order-4 optimistic `6.8071` (`0.756 b`).
   - `b = 10 (H=5, g=3, u=1)`: Order-3 `6.5686` (`0.657 b`) vs Order-4 optimistic `7.5417` (`0.754 b`).
   - `b = 20 (H=8, g=5, u=2)`: Order-3 `13.1815` (`0.659 b`) vs Order-4 optimistic `14.7326` (`0.737 b`).
   - `b = 30 (H=12, g=6, u=3)`: Order-3 `19.6496` (`0.655 b`) vs Order-4 optimistic `21.8643` (`0.729 b`).

3. **NEW Local `t`-adic Syzygy Collapse Barrier (beyond `curve13.md`'s global saturation barrier):**
   Whenever `R = (Y - w_x)^s + O(t^{s+m})` at a site `x`, we have `R' = s (Y - w_x)^{s-1} Z + O(t^{s+m-1})`, producing the degree-1 local syzygy
   `s Z * R - (Y - w_x) * R' = 0 (mod t^{s+m-1})`.
   Since `V_{C_2} subset V_{C_1}` and every monomial in `Z * V_{C_2}` with `y >= 1` already lies in `(Y - w_x) * V_{C_1}`, `R' * V_{C_2}` adds ONLY its `y = 0` face (`O(D^4)`) on top of `R * V_{C_1}` modulo `t^{s+m-1}`!
   - Free coefficient budget of `V(B_4) / (R V_{C_1} + R' V_{C_2})`: `O(b^2 D^3 L)`.
   - Pathological quotient rank at `m = L`: `rk(B_4) - rk(M_1 + M_2) = Theta(b D^4 L)`, exceeding the budget by `Theta(D / b)`!
   - At `b = 9, D = 100, box = (100, 27, 16, 12, 6), L = 78` (`budget_per_site = 6,328,653`):
     - `s = 1`: optimistic `4,079,282` vs pathological `>= 9,249,939` (`1.46x` OVER budget!).
     - `s = 6`: optimistic `6,119,524` vs pathological `>= 11,120,352` (`1.76x` OVER budget!).
   - Even at `m = 0` (`s = 1, 2` generic), `s R_tilde - t R'_tilde = O(t^{s+1})` already causes a `1`-layer rank loss `O(D^4)` (`6.6%` to `8.5%` of `opt_quot` at `D = 5..7`, verified directly mod `p`).

Verified by:
- [exp2_order4_interpolation.py](./exp2_order4_interpolation.py)
- [exp2_order4_fast.py](./exp2_order4_fast.py)
- [exp2b_syzygy_pathology.py](./exp2b_syzygy_pathology.py)
- [exp2c_order4_scaling.py](./exp2c_order4_scaling.py)

---

### Section 3: Exact 3D Newton Polytope & `P`-Clearing (Hypothesis 3)

Independently of `koala_v13` (and matching `cone13.md` and `ram13.md`):
1. **Exact 3D Newton Polytope for `r = 4`:** Exact support propagation and F_p verification for `b = 5, 6, 8` (`i = 2..12`) give third differences `144/8 = 18 = M_4(5)`, `192/8 = 24 = M_4(6)`, `288/8 = 36 = M_4(8)`. Thus `Newt(N_k)`, `Newt(delta N_k)`, `Newt(delta^2 N_k)` are asymptotically exact dilations of the 2-inequality cone `{y+z+e <= n, z+2e <= 2}`, so BKK mixed volume gives **zero** reduction for generic full `r = 4`.
2. **Exact `P`-Clearing:** Exact Laurent-series pole computation along `P = 0` on `R = 0` proves `q_i = i - 3` for all `u = 1` (including `EW`, via `d_W P = 0 => delta P = P * T(P)`), and sharp `q_i = 2i - 7` for `u = 2, 3`.
3. **4D Cone Mass for `u = 1` with `EW`:** In `B[Y, Z, E, W] / (P W - V)` under `(T_4 <= n t, J_4 <= (r-2) t, M_4 <= (c-1) t)`, the exact 3D mass is `62.0` at `(b=9, r=4, c=2)`, `179.25` at `(b=9, r=5, c=3)`, `206.25` at `(b=10, r=5, c=3)`, and `245.75` at `(b=30, r=4, c=2)` (budget ceiling is `LIMIT / k^3 = 109.79`).

Verified by:
- [exp3_newton_polytope.py](./exp3_newton_polytope.py)
- [exp3b_ew_mass_and_subsupports.py](./exp3b_ew_mass_and_subsupports.py)

---

### Section 4: NEW BREAKTHROUGH BEYOND `koala_v13` -- Universal Separant Order Bound & Separant-Adaptive Site Lengths

**Theorem 4.1 (Universal Separant Order Bound).**
Let `R(X, Y, Z, E, W)` be any primitive irreducible equation of exact jet degree `b < p` and `(1, k, k-1, k-2, k-3)`-weight `<= b k`, with separant `P = dR/dW`. At every site `x in S` with received value `w_x`, let
```
R_tilde(t, Z, E, W, eta) := R(x + t, w_x + t Z - t^2 E + t^3 W + t^4 eta, Z, E, W),
s_x := ord_t(R_tilde),          p_x := ord_t(P_tilde).
```
Then:
1. `p_x >= max(0, s_x - 1)` at EVERY site `x in S` (even for raw uncapped `s_x > b`!).
2. Equality `p_x = s_x - 1` holds IF AND ONLY IF `d_eta([t^{s_x}] R_tilde) != 0` (which requires `s_x >= 4`).
3. For EVERY nonzero-separant polynomial solution `f in L[X]` of degree `<= k` agreeing with `w` at a subset `S_f subset S` of size `>= A`:
   `sum_{x in S_f} p_x <= deg_X(P(X, f, f^[1], f^[2], f^[3])) <= (b - 1) k + 3`.

**Proof (4 lines, exact in characteristic `p > b`):**
Differentiate `R_tilde` with respect to `eta` and `W` (holding other variables fixed):
- `d_eta(R_tilde) = t^4 * (R_Y)_tilde` (no term is killed since `deg_eta <= b < p`), so `ord_t((R_Y)_tilde) >= s_x - 4`.
- `d_W(R_tilde) = P_tilde + t^3 * (R_Y)_tilde`. Since `ord_t(d_W(R_tilde)) >= s_x` and `ord_t(t^3 (R_Y)_tilde) >= s_x - 1`, we get `p_x = ord_t(P_tilde) >= max(0, s_x - 1)`, with `[t^{s_x - 1}] P_tilde = -d_eta([t^{s_x}] R_tilde)`.
- Substituting `Z = f^[1](x+t), E = f^[2](x+t), W = f^[3](x+t), eta = f^[4](x+t) - t f^[5](x+t) + ...` into `P_tilde` gives `p_f(x+t) := P(x+t, f(x+t), ...)`, which vanishes to order `>= p_x` at `t = 0` for every `x in S_f`. Since `p_f(X)` is nonzero and has degree `<= b k - (k - 3) = (b - 1) k + 3`, summing over `S_f` proves (3). QED.

**Corollary 4.2 (Separant-Adaptive Flag Theorem, ALL `H_0 = 0..b` at Once!).**
Both `s_x` and `p_x` are public site invariants computed directly from `(R, w)`. Choose `L_0 >= 0` and rational `theta >= 0`, and assign each site `x in S` the multiplicity
```
L_x := max(0, ceil(L_0 - theta * p_x)).
```
Then EVERY nonzero-separant polynomial solution `f` in the list yields at least
```
Z_min := ceil(A * L_0 - theta * ((b - 1) K + 3))
```
zeros (with multiplicity) for any `Q` interpolated with site lengths `{L_x}`!
Let `C_ge := max_{0 <= s <= b} C(max(0, ceil(L_0 - theta * s)), s)` and `C_eq := max_{0 <= s <= b} C(max(0, ceil(L_0 - theta * max(0, s - 1))), s)` using `koala_v13`'s exact verified paired `rank13` / `wider13` rank bound `C(L, s)`. Then ALL `H_0 = 0..b` are unconditionally closed (with zero casework on `H_0` or factor patterns!) whenever
```
#{x in S : p_x = s_x - 1} <= M_eta(b, R) := floor((n * Z_min - d * K - fee - N * C_ge - 1) / (C_eq - C_ge)).
```

**Exact Verified Table at `D = 800`, `A = 178,469` (`71.00`), `K = 134,920` (from `exp8_final_tables_and_4cap_check.py`):**

| `b` | `R` | `T` | Whole-list price | Security bits | Max tolerated `M_eta` | `% of N` | `L_0` | `theta` |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 9 | 4 | 360 | 3.03 T | 77.12 | 102,887 | 39.25% | 752 | 23.0 |
| 9 | 5 | 360 | 6.08 T | 76.12 | 86,433 | 32.97% | 728 | 19.0 |
| 10 | 4 | 360 | 3.67 T | 76.85 | 98,861 | 37.71% | 758 | 22.0 |
| 10 | 5 | 360 | 7.08 T | 75.90 | 81,571 | 31.12% | 746 | 19.0 |
| 10 | 6 | 360 | 11.71 T | 75.18 | 72,751 | 27.75% | 722 | 16.0 |
| 10 | 12 | 344 | 57.27 T | 72.89 | 562 | 0.21% | 680 | 9.0 |
| 11 | 5 | 360 | 7.96 T | 75.73 | 77,415 | 29.53% | 746 | 18.0 |
| 12 | 5 | 360 | 8.86 T | 75.58 | 71,077 | 27.11% | 752 | 17.0 |
| 15 | 4 | 380 | 6.84 T | 75.95 | 78,947 | 30.12% | 812 | 19.0 |
| 15 | 5 | 380 | 11.99 T | 75.14 | 56,326 | 21.49% | 782 | 16.0 |
| 20 | 4 | 380 | 10.63 T | 75.31 | 62,851 | 23.98% | 830 | 16.0 |
| 20 | 5 | 380 | 17.21 T | 74.62 | 40,395 | 15.41% | 806 | 14.0 |
| 21 | 4 | 380 | 11.46 T | 75.21 | 60,817 | 23.20% | 824 | 15.0 |
| 25 | 4 | 380 | 15.15 T | 74.80 | 47,849 | 18.25% | 848 | 14.0 |
| 30 | 4 | 380 | 20.54 T | 74.36 | 39,379 | 15.02% | 848 | 12.0 |
| 30 | 5 | 380 | 30.48 T | 73.80 | 12,394 | 4.73% | 836 | 11.0 |

**Sharpness Audit of the Final `3%` Gap:**
- Under the worst-case universal floor `p_x = s_x - 1` at ALL `N` sites, the average separant-allowed order on `S_f` is `s_A^{univ} = 1 + ((b-1)K + 3)/A` (`7.8039` at `b = 10`, `22.9236` at `b = 30`), whereas optimal 2-cap paired Order-3 reaches `s_const = 7.1908` (`b = 10, R = 4`), `7.1231` (`b = 10, R = 5`), `22.0843` (`b = 30, R = 4`), `21.9798` (`b = 30, R = 5`), and `21.5264` (`b = 30, R = 12`). Even the zero-correction 4-cap lower-rank ceiling at `D = 800, b = 30, R = 4` peaks at `22.7499` (`71.00`) / `22.8486` (`70.65`), and actual paired 4-cap (`E^2` multiplier) drops to `21.7948` (`71.00`) / `21.8890` (`70.65`) due to `extra` growth at `T > 0.5 D`.
- Furthermore, we proved that `p_x = s_x - 1` IS globally attainable at `A` sites by an irreducible `u = 1` decic of weight `<= 10 k`:
  `R = (Y - f_0)^{10} + (Y - f_0)^4 H + U_3^2 * Pi_A(X)^2`,
  where `H = a Y + b Z + c E + Pi_A(X)^3 W + e` (order `4`, weight `3 A + k`) and `U_3 = (Y - f_0) - ...` (order `3`, weight `2 A + k`). Crucially, however, this construction has `s_x = 0` on the `N - A` non-agreement sites (`sum s_x = 8 A = 1,427,752 << 1,872,772`, already crushed by `rank13`!), because achieving `t^4 eta` cancellation at all `N` sites costs `3 N` per factor in `X`-degree.

Verified by:
- [exp4_separant_adaptive_flag.py](./exp4_separant_adaptive_flag.py)
- [exp4b_adaptive_exact.py](./exp4b_adaptive_exact.py)
- [exp5_4cap_and_separant_tightness.py](./exp5_4cap_and_separant_tightness.py)
- [exp6_r4_b30_breakthrough.py](./exp6_r4_b30_breakthrough.py)
- [exp7_b10_decic_separant_breakthrough.py](./exp7_b10_decic_separant_breakthrough.py)
- [exp8_final_tables_and_4cap_check.py](./exp8_final_tables_and_4cap_check.py)
- [exp8b_4cap_b30_r4_boundary.py](./exp8b_4cap_b30_r4_boundary.py)
- [exp8c_r4_paired_4cap.py](./exp8c_r4_paired_4cap.py)

---

## Single Highest-Impact Next Step

**Attack the `eta`-Leading Site Count `M_eta = #{x in S : p_x = s_x - 1}` Directly!**
We have reduced the entire open `b = 10` decic problem (including `8x1` with `U = 0` and `7x1` through `h = 3849`) AND the entire `r = 4` problem through `b = 30` (at **`20.54 T` / `74.36` bits**, `13x` below `LIMIT`!) AND `r = 5` through `b = 30` (at `30.48 T`) to a **single concrete algebraic question**:
- At every site `x` where `p_x = s_x - 1`, `[t^{s_x - 1}] P_tilde = -d_eta([t^{s_x}] R_tilde) != 0` forces a `t^4 eta` cancellation between `P * W` and `V` (costing `3` units of `X`-vanishing per site in `P` on the linear model `H`).
- To defeat BOTH `rank13`/`wider13` (`sum_{x in S} s_x`) AND our Separant-Adaptive Flag Theorem (`M_eta`), an irreducible `R` must simultaneously have `sum_{x in S} s_x > U_0` AND `> M_eta(b, R)` sites with `p_x = s_x - 1` (e.g., `> 81,571` sites at `b = 10, R = 5`, or `> 39,379` sites at `b = 30, R = 4`) at high `s_x`!
- Specifically, bounding `#{x in S : s_x >= s_0 and p_x = s_x - 1}` (using the `W`-coefficient `P` and `V_Y` cancellation identity `[t^{s_x - 1}] P_tilde = [t^{s_x - 4}] (V_Y)_tilde` at `W = 0` for `u = 1`!) is now the shortest, cleanest path to:
  1. Unconditionally closing ALL decics (`b = 10`, `8x1` and `7x1`) at `7.08 T` (`75.90` bits) across all `3,649` heights, and
  2. Unconditionally closing ALL `r = 4` equations through `b = 30` at `20.54 T` (`74.36` bits), leapfrogging `b = 20 -> 30` in one stroke.


---

## Phase 2: All-Out Attack on `M_eta` and the Four Unconditional Levers

Following the Phase 1 discovery of the Universal Separant Order Bound (`p_x >= max(0, s_x - 1)`, `sum_{x in S_f} p_x <= (b - 1) K + 3`), we executed an exact integer / finite-field verification campaign (`exp9` through `exp18`) across all four levers.

### Executive Verdicts (Phase 2)

1. **UNCONDITIONAL FULL-DEGREE (`5 <= b <= 30`, ALL `(r, c, u)`, ALL `3,649` HEIGHTS) PROTOCOL SCORE PROVED (Lever 4):**
   - `koala_v13` had **no** unconditional full-degree `b = 5..30` protocol score.
   - Using our 4-line Universal Separant Order Bound + Separant-Adaptive Site Lengths `L_s = max(0, L_0 - th * max(0, s - 1))` + `wider13.cost < 269.65 T`, we obtain **exact integer certificates** closing **EVERY equation `5 <= b <= 30`, ALL `(r, c, u)`, ALL `H_0 = 0..b`, ALL `3,649` heights `201 <= h <= 3,849`**:
     * **Zero-casework standalone (`5 <= b <= 30`, all `3 <= R <= 12`, no `v12`/`v13` casework):** unconditionally closed for `A >= 182,811` (**`66.56` bits**, `+5.23` bits beyond Johnson `61.33` bits).
     * **Combined with `v12` (`b = 5..9`, `R = 3`, `R = 4` for `b <= 20`, zero `b = 10` decic casework):** unconditionally closed for `A >= 181,504` (**`67.89` bits**, `+6.56` bits beyond Johnson; `D = 1600, T = 720, price = 13.28 T` at bottleneck `b = 10, R = 5`).
     * **Combined with `v12` + `v13` (`b = 10` all 55 EW patterns verified closed at `A = 181,448`: `1,992,202 <= 2,021,815`):** unconditionally closed for **`A >= 181,448` (`67.94` bits, `+6.61` bits beyond Johnson)** across ALL `5 <= b <= 30`, rising monotonically to **`68.34` bits (`A >= 181,054`) for `b = 21..30`** and **`68.54` bits (`A >= 180,860`) at `b = 30`** (`+7.21` bits beyond Johnson)!
   - **Why `70.65b` / `71.00b` does NOT yet close unconditionally under `p_x = s_x - 1` alone:** The remaining gap between `67.94b..68.54b` and `70.65b..71.00b` (`~2.1` to `2.7` bits, or `~2.4%..3.4%` in `lhs/rhs`) is **structural** under `p_x >= max(0, s_x - 1)` alone.

2. **Lever 1 (Large `D` + Nonlinear LP `L(s, p)` + 4-Cap Honest Audit) -- SHARP ASYMPTOTIC CEILING:**
   - **Large `D` (`D = 800..4000`, `wider13.cost` optimizing Bezout `a in 0..9`):** Moving `D` from `800 -> 4000` in 2-cap `rank13` is flat for `s_const`:
     * `b = 10, R = 5`: `s_const` moves only `7.1874 -> 7.2121` (`70.65`) / `7.1229 -> 7.1491` (`71.00`) vs `sA_univ = 7.7910 / 7.8039`.
     * `b = 30, R = 4`: `s_const` peaks at `D = 800, T = 380` (`22.1787` at `70.65`, `22.0845` at `71.00`) vs `sA_univ = 22.8820 / 22.9236`.
   - **Nonlinear LP `L(s, p)`:** By minimax / LP duality against the constant-site adversary `s^* = 1 + ((b-1)K+3)/A, p^* = s^* - 1`, no nonlinear `L(s, p)` using only `sum_{S_f} p_x <= (b-1)K + 3` can beat `s_const`.
   - **Where Large `D` DOES pay off:** At `b = 10, R = 5, H_0 = 2` (`s <= 8`), raising `D = 800 -> 2400` (`T = 1080`, `price = 19.48 T << 269.65 T`) boosts our exact certified `M_eta` tolerance from **`81,571` (`31.12%` of `N`)** to **`106,335 / 262,144` (`40.56%` of `N`)** at `70.65b` and **`86,891 / 262,144` (`33.15%` of `N`)** at `71.00b`!
   - **4-Cap `(D, H, C, T)` Honest Verification (`exp10`, `exp15` Part 2B):**
     * At `b = 30, r = 4, c = 2`: `enhance.fast` (`extra = 0` upper ceiling) reaches `22.8486` (`70.65`, still `< 22.8820`), while exact brute-force rank mod `p` at `D = 16, T = 10, C = 6` confirms nonzero overshoot (`+11` vs `paired_E2 = +38`, leaving true 4-cap `s_const` around `22.2..22.5`).
     * At `b = 10, r = 5, c = 3`: even with `extra = 0` (`enhance.fast`), adding `C < T` adds only `+159` (`+0.008%`) to the cutoff because `c / r = 3/5 = 0.60` matches the natural 2-cap `(D, T)` ratio.

3. **Lever 2 (Top-Layer `W` Split & Separant Miss Order `m_s`) -- REFUTED DEGREE DROP, PROVED `m_b = 1`:**
   - **No `(b - 2) K` degree drop:** Absence of `W` from the top jet layer `b` does **not** reduce `deg_X(P(f))` from `(b - 1) K + 3` to `(b - 2) K + 3`, because KoalaBear's weight bound `wt(R) <= b K` permits `X^{K + 3} Y^{b - 2} W` in layer `b - 1`, giving `wt(P) <= (b - 1) K + 3`.
   - **Exact miss order (`exp11`, `exp18` Part 4):** For `r = 4, H_0 = 0`, exact mod-`p` row reduction proves `P = dR/dW` has miss order `m_b = 1` at `s = b` (`m_s = 0` for `s < b`), whereas `r = 5` has `m_s = 0` everywhere. Because the separant-adaptive bottleneck at `b = 30, R = 4` sits at `s = 23 < 30`, `m_{30} = 1` leaves `lhs/rhs` unchanged (`0.975885` at `70.65`, `0.971497` at `71.00`).

4. **Lever 3 (`M_eta` Attack -- Layer-Rank Theorem + Explicit `F_p` Counterexample + Global Pigeonhole Overdetermination + `b = 10` `zero13`/`sq13` Gains):**
   - **Universal Layer-Rank Theorem (`exp16`):** Shifting `(Y, Z, E, W)` by any list member `f_0` (`|S_{f_0}| >= A`) preserves `(b, r, c, u)` and weight `<= b K`, and sets `w_x = 0` on `S_{f_0}`. Because `Y_tilde = t Z - t^2 E + t^3 W + t^4 eta` is homogeneous of degree `1`, every homogeneous jet layer `R_{hat, d}` decouples on `S_{f_0}`, with exact verified mod-`p` rank:
     $$\operatorname{rk}(R_{\hat{}, d} \bmod t^s) = |\mathrm{mons}(d)| \cdot (s - d) \qquad (1 \le d \le b - 1,\text{ below top }H_0\text{ cap}).$$
     Since `(s - d)/(b - d)` is strictly decreasing in `d` for `s < b`, **`d = 1` (`P = dR/dW`, `ord >= s - 1`, beating `R_E, R_Z, R_Y` and the Wronskian/Hankel combinations `a_1 a_3 - a_2^2`, `a_2 a_3' - a_2' a_3 + a_2^2` of order `2s - 3` against `2(b - 1) K`) is the unique global optimum across all jet layers `1 <= d < b`!**
   - **Explicit Irreducible `M_eta = 100%` Counterexample over `F_p` (`exp18` Part 2):** On the scaled model `b = 6, r = 4, c = 2, u = 1, K_s = 6, N_s = 11, A_s = 8, s_x = 4` over `F_p` (`p = 2,130,706,433`), we explicitly solved the linear system (`n_unk = 923, rank = 765, nullity = 158`) and verified an **irreducible** `R` (`deg gcd(a_0, a_1) = 0, [E^2]V != 0`) with `R(f_0) = 0`, `P(f_0) != 0` (`deg = 33`), `s_x = 4` at all `11/11` sites, and **`p_x = 3 = s_x - 1` at all `11/11` sites (`M_eta = 100%`!)**. Thus purely local/degree/irreducibility conditions cannot rule out `M_eta = N`.
   - **Global Pigeonhole Overdetermination at KoalaBear Parameters (`exp17` Part 1, `exp18` Part 1):** At exact KoalaBear parameters `(N = 262,144, K = 134,920)`, computing exact `unk(R)` vs exact `rk_R(s)` shows that on ANY generic word `w`, the equation `R` itself is **strictly overdetermined** below the `rank13`/`wider13` cutoff:
     * `b = 10, r = 5, zero13 (P8 = U = V = 0)`: `unk = 69,889,046`, max pigeonhole `sum s_x = 1,829,469` (`avg 6.979`) vs `rank13` `1,869,000` (`71.00`) / `1,889,362` (`70.65`).
     * `b = 30, r = 4, c = 2, u = 1`: `unk = 607,276,101`, max pigeonhole `sum s_x = 5,703,796` (`avg 21.758`) vs `wider13` `~5,787,000`.
     * `b = 30, r = 12, c = 6, u = 3`: `unk = 4,127,225,993`, max pigeonhole `sum s_x = 5,765,381` (`avg 21.993`) vs `s_const ~ 5.80 M`.
     Hence any adversary beating `rank13` must globally correlate `(R, w)` (algebraic singularities in `w`), whereas singular-power constructions `(Y - f_0)^s Q` force `p_x = s_x` (`M_eta = 0`).
   - **Concrete Gains on the Open `b = 10` Decic Frontier (`zero13.md` & `sq13.md`, `exp12`..`exp14`, `exp18` Part 3):**
     * **`zero13.md` (`8x1, P8 = U = V = 0`) Dichotomy via `Disc_Y(H)` (`H = F^[6] + G^[5]`):**
       - If `Disc_Y(H) == 0`, `H = 28 F^[8] (Y - u)^2` produces a rational center `u = M/L` with global `P8 = U = V = 0` and `H(u) = F^[7](u) = 0`. Running `sq13`'s `DOUBLE` chain passes **10 of 11 steps even at `71.00b`**, collapsing the entire `Disc_Y(H) == 0` branch to the single Step 5 (`1,896,735`).
       - If `Disc_Y(H) != 0`, `ord_x(Disc_Y(H)) >= 2` at every `s = 8` site (`deg Disc_Y(H) <= 2K + 10`), capping `#(s_x = 8) <= K + 5 = 134,925`. Coupling `#(s_x = 8) <= 134,925` with `H`-adaptive site lengths in `rank13` (`D = 2400, T = 1032, 18.87 T`) achieves **`lhs/rhs = 0.982417`** at `70.65b` (`0.978528` at `71.00b`), cutting the `zero13.md` gap to **`1.76%`**.
     * **`sq13.md` (`8x1, U != 0`) Improved Certified Heights via Exact Nonlinear `rank13` LP (`D = 4000, T = 1660, price = 30.11 T`):**
       - Replacing linear `sum s_x` with exact nonlinear site costs `C(L, s)` + exact rational simplex LP over `(match/mismatch, s)` improves `sq13 DOUBLE` from **`h = 3,639 -> 3,654` (`+15`)** at `70.65b` (`lhs/rhs = 0.998419` at `h = 3,849`, only `0.158%` short of closing all of `sq13.md`!) and **`3,166 -> 3,183` (`+17`)** at `71.00b`, and `sq13 SIMPLE` from `3,421 -> 3,432` (`+11`) at `71.00b` (`3,826 -> 3,836` at `70.70b`, `3,800 -> 3,810` at `70.72b`).

### Exact Unconditional Coverage Map (`5 <= b <= 30`, ALL `3,649` Heights, ALL `H_0`)

| Degree `b` | Standalone ALL `R=3..12` (`D=800`) | Open Window (`R>=5` `b<=20`, `R>=4` `b>=21`) | Best Price | Gain vs Johnson (`61.33b`) |
|---:|---:|---:|---:|---:|
| `5` | `A >= 182,811` (`66.56b`) | Closed at `71.00b` (`v12`) | `0.49 T` | `+5.23b` (`+9.67b` w/ `v12`) |
| `10` | `A >= 181,982` (`67.40b`) | `A >= 181,504` (`67.89b`, `D=1600`) | `13.28 T` | `+6.56b` |
| `11` | `A >= 181,870` (`67.51b`) | `A >= 181,448` (`67.94b`, `D=1600`) | `14.83 T` | `+6.61b` |
| `12` | `A >= 181,769` (`67.62b`) | `A >= 181,414` (`67.98b`, `D=2400`) | `23.95 T` | `+6.65b` |
| `15` | `A >= 181,465` (`67.93b`) | `A >= 181,329` (`68.06b`, `D=800`) | `11.57 T` | `+6.73b` |
| `20` | `A >= 181,126` (`68.27b`) | `A >= 181,126` (`68.27b`, `D=800`) | `16.62 T` | `+6.94b` |
| `21` | `A >= 181,054` (`68.34b`) | `A >= 181,054` (`68.34b`, `D=800`) | `17.71 T` | `+7.01b` |
| `25` | `A >= 180,925` (`68.48b`) | `A >= 180,925` (`68.48b`, `D=800`) | `85.60 T` | `+7.15b` |
| `30` | `A >= 180,860` (`68.54b`) | `A >= 180,860` (`68.54b`, `D=800`) | `202.00 T` | `+7.21b` |

### Phase 2 Script Inventory (All Verified in Python 3.12)

- `exp9_lever1_lever4_sweep.py`: Large-`D` sweep (`D = 800..4000`), Lever 4 `s_const` vs `sA_univ` critical `A` sweep, and `b = 10, R = 5, H_0 = 2` `M_eta` tolerance sweep (`106,335` at `70.65b`, `86,891` at `71.00b`).
- `exp10_true_rank_4cap_and_zero13_p_x.py`: True brute-force mod-`p` rank of 4-cap box `(D, T, C)` vs `enhance.fast` and `E^2`-paired upper bound.
- `exp11_separant_miss_orders_and_zero13.py`: Exact mod-`p` separant miss-order verification (`m_b = 1` for `r = 4, H_0 = 0`; `m_s = 0` for `r = 5`) and `zero13.md` `[t^7] P_tilde` analysis.
- `exp12_zero13_joint_separant_polar.py`: All natural nonzero polars on `zero13.md` (`H, F^[i], BestG7`) + joint `(P, polar)` adaptive test.
- `exp13_zero13_and_sq13_breakthrough.py`: `zero13.md` `Disc_Y(H)` dichotomy (`Disc_Y(H) != 0` reaching `0.982417`; `Disc_Y(H) == 0` passing 10/11 steps at `71.00b`) + exact rational simplex LP on `sq13.md`.
- `exp14_unconditional_map_and_sq13_attack.py`: Exact closed-form `A_min` unconditional map across all `5 <= b <= 30, 3 <= R <= 12` (`66.56b` standalone) + deep `sq13 DOUBLE` Step 5 attack (`0.998419` at `D = 4000`).
- `exp15_M_eta_barrier_and_sq13_check.py`: Open-window unconditional score (`67.89b` at `b=10..30`, `67.94b` at `b=11..30`, `68.34b` at `b=21..30`), `sq13` polar reordering search, 3-cap `(D, T, C)` check for `b=10, r=5, c=3`, and homogeneous layer decoupling.
- `exp16_layer_rank_and_hessian_cut.py`: Exact mod-`p` verification of the Universal Layer-Rank Law `rk(R_{hat, d} mod t^s) = |mons(d)| * (s - d)`.
- `exp17_pigeonhole_M_eta_barrier_exact.py`: Exact global pigeonhole `unk(R)` vs `rk_R(s)` overdetermination proof at KoalaBear parameters (`b = 10, 20, 30`).
- `exp18_final_verifications.py`: `r = 12` pigeonhole audit, explicit irreducible `M_eta = 100%` counterexample over `F_p`, exact new certified heights for `sq13 SIMPLE` and `DOUBLE` (`+10..+17` heights), and `r = 4, H_0 = 0` `m_b = 1` check.

### Reconciliation with `koala_v14` (`exp19_sq13_tune14_closure.py`)

- `koala_v14` independently arrived at the same two sharp obstructions we found in Levers 1 and 2 (`local14.md`: no `(b-2)K` degree drop when `W` omits top jet layer `b`; `shadow14.md`: negative signed-width surplus for arbitrary nonlinear site lengths under the 4 partial budgets at `k = 134,920`) and used `tune14.py` to push `sq13 DOUBLE` to `h = 3,798` at `70.65`.
- Plugging `tune14.py`'s exact nonlinear `C(L, s)` into our rational simplex LP (`exp19_sq13_tune14_closure.py`) yields `lhs/rhs = 0.999524` at `h = 3,849, 70.65` (certified `h = 3,790` with conservative `480 * sig_L + 5 * c_8` fee, confirming `c_s` is nearly linear across `s = 6..8` at `D = 5270..12000` so `koala_v14`'s `3,798` is tight for 2-cap boxes), while closing `sq13 SIMPLE` through `h = 3,849` at `70.65, 70.68, 70.70, 70.72` (`3,572` at `71.00`).
- **Strictly beyond `koala_v14`:**
  1. Unconditional full-height (`201 <= h <= 3,849`) full-degree (`5 <= b <= 30`, all `(r, c, u)`) protocol scores: **`66.56b`** standalone (`A >= 182,811`), **`67.89b`** with `v12` (`A >= 181,504`), **`67.94b`** with `v12/v13` (`A >= 181,448`), rising to **`68.34b`** (`b = 21..30`) and **`68.54b`** (`b = 30`).
  2. Universal Homogeneous-Layer Rank Law `rk(R_{hat, d} mod t^s) = |mons(d)| * (s - d)` around any solution `f_0` (`exp16`), proving `d = 1` (`P = dR/dW`) is uniquely optimal across all jet layers `1 <= d < b` and all degree-2 Wronskian/Hankel invariants.
  3. High-ratio (`s/b = 2/3`, inside `sep14.md`'s positive band `16..29` scaled to `b = 30`) explicit irreducible `M_eta = 100%` control over `F_p` (`exp18` Part 2, strictly stronger than `local14.md`'s `s = 4` low-order control), paired with exact global pigeonhole overdetermination at KoalaBear parameters (`exp17`, `exp18` Part 1) proving that any adversary defeating `wider13` / `sep14` Equation (1) must globally correlate `(R, w)` via multiple list members rather than a generic word or single solution `f_0`.
