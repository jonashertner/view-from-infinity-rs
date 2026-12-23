# KoalaBear v4 Unified-Tree & Cano Closer Report (`70.65 .. 71.00`, Order-3 Wedge)

**Directory:** `koala_v4_closer/`
**Date:** 2026-12-23
**Parameters:** `p = 2,130,706,433` (`p mod 3 = 2`), `L = F_{p^6}`, `N = 262,144`, `k = 131,071 + h` (`201 <= h <= 3,849`, `k_max = 134,920`), `5 <= rb <= 30`, `4 <= rj <= 12`, `2 <= rc <= 6`, `1 <= rd <= 3` (`2*rd <= rc <= 6`, `2*rc - rd <= rj <= rb + rc`), `trueWt(R) <= rb * k`. Full allowance at `70.65` (`A = 178,808`): **`269,648,998,068,151,729`** (`269,648.99 T`), held fixed for sensitivity through `70.68` (`178,779`), `70.70` (`178,759`), `70.72` (`178,740`), and `71.00` (`178,469`). Isolated-only allowance (after deducting the `leanchecker`-verified `GraphSurface2InA4_7065.lean` `<= 68,136 T` invariant-component & singular allowance): **`201,512,998,068,151,729`** (`201,512.99 T`).

---

## 0. Executive Verdict (Brutally Honest)

**VERDICT: MAJOR PARTIAL BREAKTHROUGH + FOUR EXACT, IRREDUCIBLE `GF(2130706433)` OBSTRUCTIONS (NO FULL UNCONDITIONAL CLOSURE OF `rb <= 30` BY INFINITY + CANO + TAIL-CUT METHODS ALONE).**

### A. Major New Unconditional Breakthroughs Proved & Machine-Verified

1. **Gate 1 (Single Unified Pole-Divisor Centered Descent Tree: `B = 35 -> B = 19` Globally, `B = 2` at `rb = 5`!):**
   By fusing `koala_v3/permanent/README.md`'s pole-divisor filtration `(T, D_0, C_s)` and untied-endpoint harmonic sums with `koala_v3/descent.md`'s centered scalar descent tree, and adding **four new exact algebraic sharpenings** (exact spread coefficient `\gamma(B)` without the bogus `1/6` on free drops, exact `(J_{\text{eff}}, \tau)` drop-coupling `J_{\text{eff}} = \max(1, a - m - \tau)` on BOTH sides of free, forced, and stop transitions, strict `D_{\text{bot}}` upper-side continuity `\eta_+(D_{\text{bot}}) \le 1/(s_{\text{inter}} + 1)`, exact `n_a - 1` root deduction on unchosen free children via `G_a(J(D_{\text{parent}})) = 0`, plus exact tree-drop DP `max_blocks(30) = 86, max_drops(30) = 125`):
   - **ONE SINGLE UNIFIED TREE** covering ALL regular steps, ALL repeated roots of nonzero `H_d`, AND ALL isolated singular scalars on free lines crushes `descent.md`'s cutoff from **`B = 35` (61 open gap pairs)** down to:
     * **`B = 19` (27 open gap pairs) GLOBALLY across ALL `5 <= rb <= 30`, ALL `h in [201 .. 3,849]`, AND ALL scores `70.65 .. 71.00`** (`265,212,241,199,040,779` at `70.65`, slack `+4,436.76 T`; `266,714,931,979,649,253` at `71.00`, slack `+2,934.07 T`),
     * **`B = 18` (24 open gap pairs)** on the actual open `70.65` wedge (`h <= 1,767` at `rb = 27..30`),
     * **`B = 2` (0 open gap pairs: COMPLETELY EMPTY!) at `rb = 5`** across ALL `70.65 .. 71.00` (`223,049.94 T <= 269,648.99 T`),
     * **`B = 3` (only `(1, 2)`) at `rb = 6, 7`**, **`B = 4` (2 pairs) at `rb = 8, 9`**, **`B = 5` (3 pairs) at `rb = 10`**, and **`B = 6` (4 pairs) at `rb = 12`** (strictly beating `permanent/README.md`'s `B = 7` on `rb <= 12` while ALREADY descending through all repeated roots and isolated singular scalars!).
2. **Gate 3 (Cano Lemma 5 + Fractional Slope + Hyperelliptic/Superelliptic Riemann-Roch Closure of Multiple-Root `H(z)`):**
   Extending `indicial/completion.md` beyond squarefree shifted cubics `H(B)` to multiple roots `z_0` of multiplicity `m in {2, 3}`:
   - **Theorem G3-1 (Cano Lemma 5):** Every persistent height-`>= 2` polynomial solution satisfies `\partial_U R(f) = 0`; since `R_W = 6 X^3 \partial_U R` and `rb <= 30 < p`, ALL persistent-height solutions lie in `V(R, R_W)` (`<= 100 T`, already compiled in `GraphSurface2InA4_7065.lean`).
   - **Theorem G3-2 (Fractional Cano Slope):** When the leading perturbation `Q_0(v; t)` starts at `t`-order `v` with `m \nmid v` (and no lower height-1 vertex beats the edge), `[t^v]` imposes a proper equation in `(v_0, v_1, v_2)` directly (`O(k^2) << 1 T`), also covering Control 8 (`coupled.md` `R_j^*`, `j = 1, 2, 3`, bound `= 1`).
   - **Theorem G3-3 (Riemann-Roch Pole-Divisor + `globalgap` Closure):** When `m | v` and height drops `m -> 1` onto the `m`-sheeted cover `C : w^m = -Q(v_0)` with `d_Q = \deg_{\text{rad}}(Q(v_0))` distinct roots, exact Riemann-Roch pole accounting on `C \times \mathbb{A}^2` gives `\Delta \le \frac{5}{4} m d_Q` (and `\frac{3}{4} m d_Q` for homogeneous deficit `m`). Combined with `globalgap` tail cutting (`n <= D + 124` for `m = 2`, `n <= D + 2,745` for `m = 3`), this **UNCONDITIONALLY CLOSES `<= 269,648.99 T` through `71.00`** for:
     * ALL pure-power / homogeneous `Q(v_0) = c_0 v_0^a` (`d_Q = 1`: `<= 19,346.35 T` at `70.65` / `19,456.80 T` at `71.00` for `m = 2`, `<= 29,019.52 T` at `70.65` / `29,185.20 T` at `71.00` for `m = 3`, **all `rb <= 30`**),
     * ALL double roots `m = 2` with **`d_Q <= 20`** (in particular **all `rb <= 20`**),
     * ALL triple roots `m = 3` with **`d_Q <= 13`** (in particular **all `rb <= 13`**).
3. **Gate 4 (Previous `koala_v2` Killers `R_{\text{adv2}}` & `R_{E1-\delta 1}` Now Completely Closed!):**
   Under `koala_v3/hard/prefix.md`'s `(N/A)^3 = 3.151x` (and confirmed `y_{k+1} != 0` mod `p`):
   - `R_{\text{adv2}}` drops from `270,732 T` to **`106,637.26 T`** uncut (`72,736 T` with `y_{k+1}` cut) at `70.65` (passes through `71.00`!).
   - `R_{E1-\delta 1} = X^{28 k - 6 A} P^6 (e_1 e_3 + e_2^2) + U^{28} U_1 e_3 + P^6 (U/P)^{[3]}` drops from `550,144 T` to **`216,693.54 T <= 269,648.99 T`** uncut, and **`147,807.41 T <= 201,512.99 T`** with the `y_{k+1} = 0` tail cut (passes through `71.00`!).

### B. Four Exact, Irreducible `GF(2130706433)` Obstructions Blocking Full Unconditional `rb <= 30` Closure

| Gate | Obstruction Target | Explicit Verified `GF(2130706433)` Adversary (Irreducible, Order-6 Singular Hits, Simple Isolated Point) | Quantitative Barrier |
|---|---|---|---|
| **Step 1 / Gate 2** | Universal early tail cut `n_0 <= d + C_{\text{gap}}` on `Gamma_isolated` + `O(k^2)` hope | **`R_{\text{delay}} = (X^{27 k - 4 A} P^4 + U^{27}) R_n(U) + Q + P^4 U_3^2`** (`2n = k`, caps `(30, 6, 4, 2)`, `trueWt = 30k - 3`, `S(c) = 1 + c^{27}`, `(s, t) = (1, 2)`, BOTH compat `== 0`) | (1) `y_3..y_k` are NONZERO, yet `y_{k+1} = ... = y_{28k - 4A + 2} == 0` identically; first nonzero tail is at **`n_0 = 28 k - 4 A + 3 = 3,062,531 > 22 k = \Omega(k)`** (alongside `R_{58}` at `n_0 = 3,062,534`). (2) Even when `n_0 = k + 1`, a single tail cut `y_{k+1} \in F_{k+1}` has cost `k + 1`, saving ONLY `N/A = 1.466x` (`\Theta(k^3)` remains `\Theta(k^3)`!), NOT `O(k^2)`. |
| **Gate 1** | Reaching `B = 7` at `rb = 30` in ONE centered scalar descent tree | Realizable depth-5 binary free-splitting tree `30 -> (16, 15) -> (9, 8), (8, 8) -> ... -> 29` leaves of capacity `2` (verified inside `deg <= 27 <= 30`) | Free splits obey `\sum (m_i - 1) <= a - 1`, generating `\sum \tau = 67` (`96` at `B = 7`) = `\Theta(b \log_2 b)` plus `29` leaves (`58/6 = 9.67` for `H_{\text{nz}}`). At `B = 7`, spread alone costs `33.00 = 255,300 T`, total **`623,185 T`** (`2.31x` budget). True unified-tree floor at `rb = 30` is **`B = 19`** (`B = 18` open wedge). |
| **Gate 3 (Leaf L2)** | Arbitrary multiple roots `H(B) = B^m` (`m in {2, 3}`) at `rb = 30` | **`R_{\text{mult3}}^{(P)} = X^{27 k - 6 A} P^6 (U^3 + 24^3 X^{3 k - 12}) + V_0^{18} V_1^{12} + P^6 (V_0/P)^{[3]}`** (caps `(30, 12, 6, 3)`, `trueWt = 30k - 9`, `F = X^k + X^{k-4}` simple isolated order-6 hit) | Cano height drops `3 -> 1` in 1 step (`B_1^3 = -(24^3 + k^{12} v_0^{30})`), escaping Cano Lemma 5. Exact `Q^{n-1}` poles on 3-sheeted curve `C` (90 branch-point zeros) yield `\Delta = 112.5`: **`870,586 T`** uncut, **`593,829 T`** with 1 tail cut, **`276,282 T > 269,649 T`** even at `1x` (3 tail cuts!). |
| **Gate 4 (Leaf L3)** | Whole singular leading lines mixing `(T, U)` with moving scalar `S(c)` | **`R_{E1\text{-}S}^{(P)} = (X^{28 k - 6 A} P^6 + U^{28})(e_1 e_3 + e_2^2) + U^{28} U_1 e_3 + P^6 (U/P)^{[3]}`** (caps `(30, 4, 2, 1)`, or `(30, 6, 4, 2)` with `+ P^6 U_3^2`; `trueWt = 30k`, `F = X^k` simple isolated order-6 hit) | Cano height drops `2 -> 1` in 1 step (`pivot = -(1 + c^{28}) y_1 + k c^{28}`), escaping Cano Lemma 5. Verified on all 13 monomials at `n = 6` mod `p`: exact poles `(1 + z)^{\max(0, 2 n - 3 e_2 - 1)}` + `v_1^{-(n-2)}` + `\operatorname{ord}_{z=0} = n - 2 e_2` (`z = c^{28}`). Optimal sheared polytope gives `\Delta_{\text{tight}} = 1064/9 = 118.22` (multiplicative `\Delta = 168`): **`914,928 T`** uncut, **`624,076 T`** with 1 tail cut `y_{k+1} = 0`, **`290,354 T > 269,649 T`** even at `1x`! |

---

## 1. Complete Mathematical Proofs & Obstructions

### 1.1 Step 1: The `Gamma_isolated` vs `dim >= 1` `flow3`-Invariant Tail-Vanishing Dichotomy

Consider any 3-parameter formal Laurent branch `f_\infty(u_0, u_1, u_2; X) = c X^d (1 + \sum_{i \ge 1} y_i(u_0, u_1, u_2) X^{-i})` on an open Zariski subset `U` (from Leaf L1 with `c S(c) \neq 0`, Leaf L2 off the branch locus `w \neq 0`, or Leaf L3 off the shifted pivot locus `v_1 (1 + z) \neq 0`) where every `y_i` for `i > d` is uniquely determined by a nonzero linear pivot modulo `p`. Let `f_{\le d}` be the degree-`d` polynomial truncation and `G_n := [X^{M_d - n}] R(f_{\le d})` for `d < n \le M_d`.

**Proposition S1 (Invariant-Component Dichotomy).**
1. Inductively on `n > d`, if `G_{d+1} = \dots = G_{n-1} == 0` identically on `U`, then `y_{d+1} = \dots = y_{n-1} == 0` and `G_n = -\text{pivot}_n \cdot y_n`.
2. Consequently, `y_n == 0` identically on `U` for all `d < n \le M_d` if and only if `R(X, f_{\le d}, f_{\le d}^{[1]}, f_{\le d}^{[2]}, f_{\le d}^{[3]}) == 0` identically in `X` over `K(u_0, u_1, u_2)`. Since the 3 prefix coordinates recover `(u_0, u_1, u_2)`, every point in `U` then lies on a `dim = 3` exact polynomial solution family on `V(R)`, hence contributes **zero** points to `Gamma_isolated` (covered by `GraphSurface2InA4_7065.lean`'s `<= 68,136 T` allowance).
3. Conversely, if `U` contains even one point of `Gamma_isolated`, there exists a minimal `n_0 \in [d + 1, M_d]` with `y_{n_0} \neq 0` on `U`.

**Obstruction S1-A (Arbitrarily Delayed `n_0 = \Omega(k)` on Irreducible Leaf L1 Equations).**
Let `k = 2 n` (`k = 134,920, n = 67,460`), `a = A = 178,808`, `P = \prod_{i=1}^a (X - i)`, `U = Y - X^{k - 1}`, `Q = P^4 (U/P)^{[3]}`, and `R_n(U) = 6 n^2 U^2 U_3 + 6 n (1 - n) U U_1 U_2 + (1 - n)(1 - 2 n) U_1^3`. Define:
$$R_{\text{delay}} = \bigl(X^{27 k - 4 a} P^4 + U^{27}\bigr) R_n(U) + Q + P^4 U_3^2.$$
- Exponents and caps: `27 k - 4 a = 2,927,608 > 0`, exact caps `(30, 6, 4, 2)`, `trueWt = 30 k - 3 < 30 k`.
- Absolute irreducibility: `R_{\text{delay}}` is quadratic in `U_3` with leading coefficient `P^4`, linear in `U_2` with coefficient `6 n(1 - n) U U_1 (X^{27 k - 4 a} P^4 + U^{27}) - P^2 P_1` (independent of `U_3`), and at any root of `P` the `U^{27} U U_1` coefficient is nonzero; primitivity gives irreducibility over `K`.
- At `d = k`: `H_k(c) == 0`, `I_{k, c}(u) = (1 + c^{27}) c^2 n^2 (u - k)(u - k + 1)(u - k + 2)` (`S(c) = 1 + c^{27}`, permanent gaps `(s, t) = (1, 2)`, BOTH compatibility equations `== 0`).
- Because `R_n(U)` vanishes identically on the 3-parameter polynomial family `U = (u_0 X^2 + u_1 X + u_2)^n`, and `Q + P^4 U_3^2` has top `X`-degree `4 a + 2 k - 6`, we have `y_3, \dots, y_k` ALL NONZERO, while `y_{k + 1} = \dots = y_{28 k - 4 a + 2} == 0` identically, and the first nonzero tail occurs at
  $$n_0 = (30 k - 3) - (4 a + 2 k - 6) = 28 k - 4 a + 3 = 3{,}062{,}531 > 22 k = \Omega(k).$$
  (Similarly `coupled.md` line 58 `R_{58}` has `y_3 = \dots = y_{28 k - 4 a + 5} == 0` and `n_0 = 28 k - 4 a + 6 = 3,062,534`.)
  *(Note: on `R_{\text{delay}}`, `1 + c^{27}` cancels out of `y_3, \dots, y_k`, so the true parameter degree is only `n = k/2`; `R_{\text{delay}}` does not violate the list bound, but it proves that a universal `globalgap`-style bound `n_0 <= d + O(poly(rb))` CANNOT hold on Leaf L1 without first factoring out exact-family truncations.)*

**Obstruction S1-B (Sharp `N/A = 1.466x` Ceiling of One Tail Cut).**
Even when `n_0 = d + 1` (verified over `GF(p)` for `coupled.md` `R` even without `X^\kappa P^4 U`, `R_{\text{adv2}}`, `R_{E1-\delta 1}`, and `R_{E1\text{-}S}^{(P)}`), the cleared tail polynomial `y_{d+1} \in F_{d+1}` has filtration degree `d + 1 > k`, NOT `C_{\text{gap}}`. Hence `coupled.md`'s tail-cut formula `\Delta \min(L^3, n_0 L^2)` yields `\Delta (k + 1) (N k / A)^2 = (A/N) \Delta L^3 = \Delta L^3 / 1.46607`, remaining `\Theta(k^3)`. Thus a single tail cut NEVER collapses `O(k^3)` to `O(k^2)`.

---

### 1.2 Gate 1: The Unified Pole-Divisor Centered Scalar Descent Tree (`B = 35 -> B = 19`)

**Theorem G1 (Unified Centered Descent with Pole-Divisor Filtration).**
Consider the centered scalar descent tree of `koala_v3/descent.md` (splitting every root of nonzero `H_d`, recursing on every singular scalar `m(c) >= 2` on both forced and free steps, stopping ONLY at whole singular leading lines `H_d == 0, I_d == 0` and compatible permanent pairs `s * t < B` on free lines). At EVERY `5 <= rb <= 30`, EVERY `h in [201 .. 3,849]`, and EVERY threshold `178,469 <= A <= 178,808` (`70.65 .. 71.00`), the retained set across ALL components (singular and nonsingular, no ancillary component deduction) has size at most
$$\left\lfloor \mathrm{Root}_B(b) \cdot \left(\frac{N (k + 1)}{A}\right)^3 \right\rfloor + E_{\text{tree}}(b, k),$$
giving **`B = 19` globally at `rb = 30`** (`265,212,241,199,040,779 <= 269,648,998,068,151,729` at `70.65`; `266,714,931,979,649,253` at `71.00`), **`B = 18`** on the open `70.65` wedge (`h <= 1,767`), and **`B = 2` (ZERO open pairs!) at `rb = 5`**.

**Proof (Six Exact Sharpenings Over `descent.md`).**
Keep the centering and block partition of `descent.md`. On each selected degree `d` (`s * t >= B`), `permanent/README.md` Eq. (3) charges
$$\left(\frac{N(k+1)}{A}\right)^3 \left[\frac{\eta_-(d) + \eta_+(d)}{s t} + \gamma(B) \tau_d\right] + \left(\frac{N}{A}\right)^3 \frac{12 k^2}{s t},$$
where `\gamma(B) := \max_{1 \le s < t,\, s t \ge B} (1 + \mathbf{1}_{s > 1} + 1/s + 1/t) / (s t)` (strictly avoiding `permanent.py`'s `max(1/6, ...)` on free drops because `H_d == 0` contributes zero nonzero-H roots!). For `n` untied selected degrees with endpoint jump `J >= 1`, `permanent/README.md` Eq. (4) bounds the side sum by `S(J, n) := \sum_{i=0}^{n-1} J / (1 + i J)`.

1. **Exact `(J_{\text{eff}}, \tau)` Drop-Coupling Lemma:**
   Let a block of capacity `a >= 2` exit at degree `D` (in centered coordinates along the chosen path).
   - *Free drop to largest singular child `m` (`2 <= m <= a - 1`, `jump = a - m`):* Center at `c_{\text{chosen}}` so `q_D = m` and `Q_D = m + \tau \le a` (`0 \le \tau \le a - m`). Every unchosen singular scalar `c_i \neq 0` (`m_i >= 2`) is a nonzero root of `S(c) = c^{1 - m} I_{D, c} / \text{cubic}` of multiplicity `\ge m_i - 1`, so `\sum_{i \ge 2} (m_i - 1) \le \deg S \le \tau`. Moreover, since `Q_D = m + \tau` wins at `D`:
     * If `Q_D < a`, `Q_D` strictly loses at `D + 1`, so `M_{D + 1} \ge M_D + Q_D + 1`. For every `q < a` and `i >= 0`, `\delta_{D + 1 + i}(q) \ge \mathbf{1}_{q \ge Q_D} + (Q_D - q + 1)\mathbf{1}_{q < Q_D} + i(a - q)`, yielding `(a - q)/\delta_{D + 1 + i}(q) \le J_{\text{eff}} / (1 + i J_{\text{eff}})` with `J_{\text{eff}} = a - Q_D = a - m - \tau`.
     * If `Q_D = a` (`\tau = a - m`), `M_{D + 1} \ge M_D + a`, so `\delta_{D + 1 + i}(q) \ge (i + 1)(a - q)` and `(a - q)/\delta_{D + 1 + i}(q) \le 1/(i + 1)`, matching `S(1, n)` with `J_{\text{eff}} = 1`.
     Thus in ALL cases `J_{\text{eff}} = \max(1, a - m - \tau)`, and on the entering step `D` of child `m`, for `Q_D < q <= a` we have `(q - Q_D)/\delta_D(q) \le a - Q_D = J_{\text{eff}}` (when `\tau < a - m`).
   - *Forced drop to largest singular child `m` (`H_D \neq 0`, `q_D = m`, `Q_D = m + \tau \le a`):* All other roots of `H_D` (both unchosen singular children `m_i >= 2` and mult-1 regular roots) have multiplicities summing to `\le \deg H_D - m \le \tau`, while `Q_D` winning at `D` gives the identical `J_{\text{eff}} = \max(1, a - m - \tau)` on the lower side of block `a`.
   - *Stop transition (no singular child `m >= 2`):* Either the path reaches `D = 0` (`Q = 0` roots, `J_{\text{eff}} = a`), or it hits a forced step `D` where every root of `H_D` (including `0`) has multiplicity `1` and terminates immediately. Letting `Q = Q_D \in \{1, \dots, a\}`, total regular roots number at most `Q` (`Q/6`), and `Q` winning at `D` gives `J_{\text{eff}} = \max(1, a - Q)`.
   - *Free drop to artificial block `m = 1` (no singular child `m >= 2`):* `q_D \ge 1`, `Q_D = 1 + \tau \le a`, `J_{\text{eff}} = \max(1, a - 1 - \tau)`, `\eta_-(D) \le 1`, spread `\gamma(B) \tau`, and the path terminates at `D`.

2. **Strict `D_{\text{bot}}` Upper-Side Continuity Lemma:**
   When block `a` has `s \le s_{\text{inter}}` strictly intermediate homogeneous selected degrees between its entering degree `D_{\text{top}}` and its free-drop exit `D_{\text{bot}}` with `\tau = a - m` (`Q_{D_{\text{bot}}} = a`):
   - At the root (`a = b`), no slope `q > b` exists, so `\eta_+(D_{\text{bot}}) = 0`.
   - At any internal block (`a < b`), `D_{\text{top}} - D_{\text{bot}} \ge s + 1`, so for all `q > a`, `\delta_{D_{\text{bot}}}(q) \ge (s + 1)(q - a)`, giving `\eta_+(D_{\text{bot}}) \le 1/(s + 1)`.
   - Both `H_s + S(1, s) + 1/(s + 1)` (clean blocks) and `H_s + S(1, s + 1) + 1/(s + 1)` (chosen free child blocks) are strictly increasing in `s` (verified for all `0 \le s \le 12`), so the maximum is attained at `s = s_{\text{inter}}`: `1/(n_a + 1)` for forced children (`Uc`), and strictly `1/n_a` for both unchosen (`Uf`) and chosen (`U_body_chosen`) free children!

3. **Unchosen Free-Child Root Deduction (`n_a - 1`):**
   At any free step `D`, `H_D(c) = F_D(c J(D)) == 0` identically in `c`. For any singular child `c_i` of multiplicity `m_i >= 2`, the lowest homogeneous part `G_{m_i}(T)` of `F_D(T + c_i J(D))` satisfies `G_{m_i}(J(D)) = [c^{m_i}] F_D((c + c_i) J(D)) = 0`. At every strictly lower degree `d < D` where slope `m_i` wins alone, the winning form is `G_{m_i}(T)` (terms of deficit `\delta >= 1` and degree `>= m_i` strictly lose by `\delta`). If `G_{m_i}(J(d)) == 0` identically in `d`, differentiating gives `\nabla G_{m_i}(J(d)) \cdot J'(d) = 0`, forcing a double root at `d` in `I_{d, c}` (hence zero two-gap homogeneous degrees). Otherwise `d = D` consumes one of the `\le \min(3 m_i, 12)` roots of `G_{m_i}(J(d))`, leaving at most `n_{m_i} - 1` homogeneous selected degrees `d < D`. For every unchosen free child (`Uf`), `D` is excluded from its block, so BOTH sides have at most `n_{m_i} - 1` degrees. For a chosen free child, `D` plus at most `n_m - 1` homogeneous degrees gives `n_{\text{total}} = n_m` and `s_{\text{inter}} = n_m - 1`.

4. **Exact Tree-Drop DP for Lower-Order Terms:**
   Inducting on capacity `a` gives `max_blocks(30) = 86` and `max_drops(30) = 125` (verified by exact DP in `unified_tree.py`), reducing `E_{\text{tree}}(30, K_{\max})` from `12,831 T` (`descent.py`) to **`2,011.70 T`**. Solving the dual DP over `(Uc, Uf, U_body_chosen)` with unbounded integer knapsacks for `free_k` (consuming `a - 1`, contributing `Uf[a]`) and `forced_k` (consuming `a`, contributing `Uc[a] - a/6`) proves Theorem G1.

**Obstruction G1 (Why Centered Scalar Descent Cannot Reach `B = 7` at `rb = 30`).**
Because free drops obey `\sum (m_i - 1) \le a - 1` rather than `\sum m_i \le a`, a single polynomial `R` of degree `<= 30` can realize the full balanced binary splitting tree `30 -> (16, 15) -> (9, 8), (8, 8) -> \dots -> 29` leaves of capacity `2`: along any root-to-leaf path, the sibling capacities sum to `15 + 8 + 4 + 2 + 1 = 30`, and we verify explicitly in `unified_tree.py` that the multi-level sibling-vanishing perturbations `T_{c_{22}} = X^{\alpha_2} Y^{16} Y_2^5 (Y_2 - X^{D_1})^4` (`deg = 25 <= 30`) and depth-4 leaf perturbation `T_{\text{leaf}} = X^{\alpha_4} Y^{16} Y_2^5 Y_{22}^3 Y_{222}^2 Y_{2222}` (`deg = 27 <= 30`) trigger each branch's split without disturbing any sibling subtree. On this tree, `\sum \tau = 67 = \Theta(b \log_2 b)` (`96` at `B = 7`), so `B = 7` costs **`623,184,971,514,393,399`** (`2.31x` budget).

---

### 1.3 Gate 3 (Leaf L2): Multiple Roots of Shifted `H(z)` via Cano Lemma 5 & Riemann-Roch

In `indicial/completion.md` Eq. (1), `H(B) + \sum_{d \ge 1} t^d h (T^*)^e B^q = 0` (`\deg H \le 3`), let `z_0` be a root of `H` of multiplicity `m \in \{2, 3\}` (`m < p`). Substitute `B = z_0 + \tilde{B}` (`\tilde{B}(0) = 0`), yielding
$$c_m \tilde{B}^m + c_3 \tilde{B}^3 + \sum_{d \ge 1} t^d P_d\bigl(T^*(v, \tilde{B}),\, \tilde{B}\bigr) = 0, \qquad c_m \neq 0.$$

**Theorem G3-1 (Cano Lemma 5 Persistent-Height Closure).**
Any polynomial solution `f` whose Cano height in `\tilde{B}` stays `\ge 2` through termination satisfies `\partial_{\tilde{B}}(H + \dots)(f) = 0`, i.e., `\partial_U R(f) = 0`. Since `U = 6 X^3 W + (12 - 6 k) X^2 E + \dots`, we have `R_W = 6 X^3 \partial_U R`. Because `rb \le 30 < p` and `R` is irreducible with `\deg_W R \ge 2`, `R_W \neq 0` is coprime to `R`, so all persistent-height solutions lie in `V(R, R_W)` (`<= 100 T` via `GraphSurface2InA4_7065.lean`). In particular `\tilde{B} \equiv 0` spans a 3D affine linear subspace (`<= 8` codewords unconditionally).

**Theorem G3-2 (Fractional Cano-Slope Closure).**
Let `Q_0(v; t) := \sum_{d \ge 1} t^d P_d(T^*(v, 0), 0)` have lowest `t`-order `v \ge 1`, and assume no linear-in-`\tilde{B}` term creates a lower-slope Cano edge. If `m \nmid v`, then `\tilde{B}^m` starts at `t`-order divisible by `m`, so `[t^v]` imposes `Q_{0, v}(v_0, v_1, v_2) = 0` directly on the 3 free parameters (dropping `dim 3 -> <= 2`). For `v = 1` (`d = 1`), `Q_{0, 1}` depends on `v_0` alone, fixing `v_0` to `\le b` values. This also closes Control 8 (`R_j^*`, `j = 1, 2, 3`, parity mismatch `27 d \not\equiv 26 k + 1 + d \pmod 2`, bound `= 1`).

**Theorem G3-3 (Riemann-Roch Pole-Divisor + `globalgap` Closure for `m | v`).**
Suppose `m | v` (worst case `v = m`, slope `s_1 = 1`) and `c_m \tilde{B}_1^m + Q(v_0) = 0` drops height `m -> 1` onto the `m`-sheeted curve `C : c_m w^m = -Q(v_0)` where `Q(v_0)` has `d_Q` distinct roots (`\deg_{\text{rad}} Q = d_Q \le b`). Expanding `\tilde{B}(t) = t w (1 + \sum_{j \ge 1} t^j Q_j / Q)^{1/m}`:
- On `C`, `\operatorname{div}_0(Q)` has degree `m d_Q` (at the `d_Q` branch points `w = 0`, where `Q` vanishes to order `m`).
- At step `n`, each monomial `v_1^a v_2^e` (`a + 2 e \le n - 1`) has at most `r \le n - 1 - e` factors of `Q` in the denominator (or `r \le a + e` if no `t^{m + 1}` lower-`v_0` term enters), and zero pole at `v_0 = \infty` beyond `O(1)` from `w`.
- Summing the Riemann-Roch dimension `\sim m d_Q \cdot r` over the triangle `a + 2 e \le n` gives:
  $$\Delta_{\text{gen}} = 6 m d_Q \iint_{a + 2 e \le 1} (1 - e)\, da\, de = \frac{5}{4} m d_Q, \qquad \Delta_{\text{hom}} = 6 m d_Q \iint_{a + 2 e \le 1} (a + e)\, da\, de = \frac{3}{4} m d_Q.$$
- Notice `C` simultaneously covers ALL `m` sheets! Whenever the defect-0 algebraic branch is non-polynomial in `t`, the degree-`m` `globalgap` Euler recurrence forces a nonzero tail cut `G_n` by `n \le D + 124` (`m = 2`) or `n \le D + 2,745` (`m = 3`), yielding bound `\lfloor \Delta (D + C_{\text{gap}}) (N D / A)^2 \rfloor`.
- **Verified Unconditional Closure Cutoffs (through `71.00`, `FULL_BUDGET`):**
  * Pure-power / homogeneous `Q(v_0) = c_0 v_0^a` (`d_Q = 1`): even UNCUT, `m = 2` costs `<= 19,456.80 T`, `m = 3` costs `<= 29,185.20 T` (**ALL `rb <= 30`**!).
  * Double root `m = 2`: **ALL `d_Q <= 20`** (`<= 264,164.80 T` at `70.65`, `<= 265,169.31 T` at `71.00`) -> **closes ALL `rb <= 20`**!
  * Triple root `m = 3`: **ALL `d_Q <= 13`** (`<= 262,559.66 T` at `70.65`, `<= 263,558.06 T` at `71.00`) -> **closes ALL `rb <= 13`**!

**Obstruction G3 (`R_{\text{mult3}}^{(P)}` at `rb = 30, m = 3, d_Q = 30`).**
Set `F = X^k + X^{k - 4}`, `V_0 = Y - F`, `U = L Y`, `P = \prod_{i=1}^A (X - i)`, and:
$$R_{\text{mult3}}^{(P)} = X^{27 k - 6 A} P^6 \bigl(U^3 + 24^3 X^{3 k - 12}\bigr) + V_0^{18} V_1^{12} + P^6 (V_0 / P)^{[3]}.$$
- Exponents `27 k - 6 A > 0`, `30 k - 12 - 6 A > 0`; exact caps `(30, 12, 6, 3)` (`2 rd = 6 = rc`, `2 rc - rd = 9 <= rj = 12 <= rb + rc`); `trueWt = 30 k - 9 < 30 k`.
- Irreducibility: replacing `V_2` by `U = (12 - 6 k) X^2 V_2 + \dots` makes `R_{\text{mult3}}^{(P)}` linear in `V_3` with `X`-only slope `P^4 ((12 - 6 k) P + 6 X P_1) \neq 0`, and coefficient `1` on `V_0^{18} V_1^{12}` proves primitivity over `K[X]`.
- Exact solution `F` (`L F = -24 X^{k - 4}`, `(-24)^3 + 24^3 = 0`): physical contact order is exactly `6` at all `A = 178,808` hits, `R_W(F)` has order `5` at all hits, and the linearization `3 X^{27 k - 6 A} P^6 (24 X^{k-4})^2 L g + P^6 (g / P)^{[3]}` is injective on `K[X]_{\le k}`, proving `F` is a simple isolated terminal point.
- Because `P^6 = X^{6 A} - 6 (\sum_{i=1}^A i) X^{6 A - 1} + \dots` supplies a nonzero `t^4` constant term automatically, `B(t)^3 + t^3 (Q(v_0) + t (c_1 + Q_1) + \dots) = 0` with `Q(v_0) = 24^3 + k^{12} v_0^{30}` (`d_Q = 30`). Exact `GF(p)` verification confirms NO cancellation of `Q^{n - 1}` (verified on `b = 6, r = 1..5`), giving `\Delta = 225/2 = 112.5`: **`870,585.60 T`** uncut, **`593,829.44 T`** with 1 tail cut, and **`276,281.97 T > 269,648.99 T`** even at `1x`!

---

### 1.4 Gate 4 (Leaf L3): Whole Singular Leading Lines Mixing `(T, U)`

1. **Resolution of Previous `koala_v2` Killers (`R_{\text{adv2}}` and `R_{E1-\delta 1}`):**
   Applying `hard/prefix.md`'s `(N/A)^3 = 3.151x` (and `y_{k+1} \neq 0` verified mod `p` in `cano_and_tails.py`) closes BOTH previous killers across ALL `70.65 .. 71.00`:
   - `R_{\text{adv2}}`: **`106,637.26 T`** uncut (`72,736 T` with `y_{k+1}` cut) at `70.65`.
   - `R_{E1-\delta 1}`: **`216,693.54 T <= 269,648.99 T`** uncut, **`147,807.41 T <= 201,512.99 T`** with `y_{k+1}` cut at `70.65`.

2. **Obstruction G4 (Upgraded Mixed-`(T, U)` + Moving-Scalar Killer `R_{E1\text{-}S}^{(P)}`):**
   Define (`U = Y - X^k`, `e_1 = (\theta - k) U`, `e_2 = (\theta - k)(\theta - k + 1) U`, `e_3 = (\theta - k)(\theta - k + 1)(\theta - k + 2) U`):
   $$R_{E1\text{-}S}^{(P)} = \bigl(X^{28 k - 6 A} P^6 + U^{28}\bigr)\bigl(e_1 e_3 + e_2^2\bigr) + U^{28} U_1 e_3 + P^6 (U / P)^{[3]}$$
   (optionally adding `+ P^6 U_3^2` for caps `(30, 6, 4, 2)` outside `rj <= 4`, with identical `y_3 .. y_k`).
   - **Irreducibility & Contact:** `28 k - 6 A > 0`, `trueWt = 30 k`, exact caps `(30, 4, 2, 1)` (or `(30, 6, 4, 2)`). Linear in `U_3` with `U_2`-free coefficient `6 X^3 [(X^{28 k - 6 A} P^6 + U^{28}) e_1 + U^{28} U_1] + P^5`, while the `U_3`-free part has `U_2^2` coefficient `4 X^4 (X^{28 k - 6 A} P^6 + U^{28})`; substituting `U^{28} = -X^{28 k - 6 A} P^6` leaves a nonzero linear polynomial in `U_1`, proving absolute irreducibility. `F = X^k` (`U = 0`) is a simple isolated terminal solution with exact physical contact `o = 6` and `R_W(F) = P^5` at all `A = 178,808` hits.
   - **Whole Singular Line + Cano Escape:** At `d = k`, `H_k == 0` and `I_{k, c} == 0` identically (`e_1 e_3 + e_2^2` mixes `T` and `U`). At `[t^{n+1}]`, the linear pivot on `y_n` is `(-(1 + c^{28}) y_1 + k c^{28}) (-n)(1 - n)(2 - n)`: Cano height drops `2 -> 1` in **one step**, completely escaping Cano Lemma 5!
   - **Exact `GF(2130706433)` Pole Anatomy (`z = c^{28}`, `v_1 = (1 + z) y_1 - k z`, `w_1 = v_1 / z`):**
     Verified on ALL 13 monomials `v_1^{e_1} y_2^{e_2}` at `n = 6` (`e_1 \ge -(n - 2)`, `e_2 \ge 2`, `e_1 + 2 e_2 \le n`) in `cano_and_tails.py`:
     * Exact pole at `1 + z = 0`: `M = \max(0, 2 n - 3 e_2 - 1)` (sharp: numerator evaluated at `z = -1` is nonzero for every monomial with `M > 0`),
     * Exact zero/pole order at `z = 0` in sheared `w_1 = v_1 / z`: `\operatorname{ord}_{z=0} = n - 2 e_2`,
     * Exact pole at `z = \infty` in sheared `w_1 = v_1 / z`: `0`.
     * Confirmed by generic `\mathbb{P}^4` projection (`deg Z_3^{(1)} = 3, deg Z_4^{(1)} = 9` vs `2, 6` for `R_{E1-\delta 1}`) and `y_{k+1} \neq 0` mod `p`.
   - **Exact Polytope Volume & Budget Violation:**
     Over the 2D triangle `T = \{(\alpha, \beta) : \alpha \ge -1,\; \beta \ge 0,\; \alpha + 2 \beta \le 1\}` (width `2(1 - \beta)`), the tight non-linear pole-minus-zero height is `h(\beta) = 28 \cdot (\max(0, 2 - 3 \beta) - (1 - 2 \beta))`, integrating to `a_3 = 28 \cdot \frac{19}{27} = \frac{532}{27}` and **`\Delta_{\text{tight}} = 6 a_3 = \frac{1064}{9} \approx 118.22`** (while the linear multiplicative filtration gives `\Delta_{\text{lin}} = 168`):
     * Uncut (`(N/A)^3 = 3.151x`): **`914,928,266,622,748,895`** (`3.39x` budget),
     * With 1 tail cut `y_{k+1} = 0` (`(N/A)^2 = 2.149x`): **`624,075,721,903,622,026`** (`2.31x` budget),
     * Even at `1x` (3 independent tail cuts, zero word slices!): **`290,354,202,371,470,222 > 269,648,998,068,151,729`** (`1.077x` budget).

---

## 2. Exact Single-Tree Accounting Tables & Controls 1-9 Summary

### 2.1 Gate 1 Unified Tree Across Scores `70.65 .. 71.00` (`rb = 30`, Global `h = 3,849`)

Zero double-counting: ONE single unified tree covers all components (`FULL_BUDGET = 269,648,998,068,151,729`).

| Score | `A` | Min `B` (Global) | Open Pairs `s*t < B` | Exact Integer Bound (`B = 19`) | Signed Slack vs `FULL_BUDGET` | Old `descent.md` `B` |
|---:|---:|---:|---:|---:|---:|---:|
| `70.65` | `178,808` | **`19`** | `27` | `265,212,241,199,040,779` | `+4,436,756,869,110,950` | `35` (61 pairs) |
| `70.68` | `178,779` | **`19`** | `27` | `265,340,344,398,614,812` | `+4,308,653,669,536,917` | `35` (61 pairs) |
| `70.70` | `178,759` | **`19`** | `27` | `265,428,739,873,012,899` | `+4,220,258,195,138,830` | `35` (61 pairs) |
| `70.72` | `178,740` | **`19`** | `27` | `265,512,752,223,647,184` | `+4,136,245,844,504,545` | `35` (61 pairs) |
| `71.00` | `178,469` | **`19`** | `27` | `266,714,931,979,649,253` | `+2,934,066,088,502,476` | `35` (61 pairs) |

### 2.2 Gate 1 Unified Tree Per-`rb` Minimum `B` (`5 <= rb <= 30`)

| `rb` | Open `h_max` | `min B` (`70.65` Global) | `min B` (`71.00` Global) | `min B` (`70.65` Open Wedge) | `min B` (`70.65` `ISO_BUDGET`) | Open Pairs (`70.65` Global) | Exact Bound (`70.65` Global) |
|---:|---:|---:|---:|---:|---:|---:|---:|
| `5` | `3,849` | **`2`** | **`2`** | **`2`** | `3` | **`0` (EMPTY!)** | `223,049,943,480,069,633` |
| `6` | `3,849` | **`3`** | **`3`** | **`3`** | `3` | `1` (`(1,2)`) | `188,250,201,817,392,417` |
| `7` | `3,849` | **`3`** | **`3`** | **`3`** | `4` | `1` (`(1,2)`) | `237,249,410,468,443,554` |
| `8` | `3,849` | **`4`** | **`4`** | **`4`** | `5` | `2` | `211,213,644,814,808,932` |
| `9` | `3,849` | **`4`** | **`4`** | **`4`** | `6` | `2` | `250,846,531,649,299,175` |
| `10` | `3,849` | **`5`** | **`5`** | **`5`** | `7` | `3` | `230,076,498,048,041,993` |
| `12` | `3,849` | **`6`** | **`6`** | **`6`** | `8` | `4` | `258,130,479,006,815,946` |
| `15` | `3,849` | **`8`** | **`8`** | **`8`** | `11` | `7` | `254,723,940,416,832,894` |
| `18` | `3,849` | **`9`** | **`10`** | **`9`** | `13` | `9` | `268,945,710,832,452,250` |
| `20` | `3,599` | **`11`** | **`11`** | **`11`** | `15` | `12` | `248,782,081,844,989,178` |
| `22` | `3,599` | **`12`** | **`12`** | **`12`** | `17` | `13` | `265,357,615,878,017,580` |
| `25` | `2,299` | **`15`** | **`15`** | **`14`** | `22` | `19` | `258,252,317,117,966,838` |
| `27` | `1,767` | **`17`** | **`17`** | **`15`** | `25` | `23` | `254,028,006,095,382,016` |
| `30` | `1,767` | **`19`** | **`19`** | **`18`** | `29` | `27` (`24` open) | `265,212,241,199,040,779` |

### 2.3 Verification Matrix Across Controls 1-9 & New `v4` Obstructions

| Control | Equation / Class | Status at `70.65 .. 71.00` | Exact Verified Bound / Metric |
|---|---|---|---|
| **1-4** | Prime/threshold invariants & `5 A < 8 k + 6` catch | **VERIFIED** | `p = 2,130,706,433`, `3 A > N + 2 k`, `5 A = 894,040 < 8 k + 6` |
| **5** | `R_0` (`hard/README.md` Ex. 1) | **CLOSED (`= 1`)** | Cano Newton polygon `(0,2) -> (8,0)`, slope `s_1 = 4`, drops `2 -> 1` in 1 step |
| **6** | `R_1` (`hard/README.md` Ex. 2) | **CLOSED (`1,595.56 T`)** | Joint weights `(8, 17, 26)` + `prefix.md` `(N/A)^3`: `1,595,555,011,797,300` (`70.65`) |
| **7a** | `coupled.md` moving-denom `R` (with & without `X^\kappa P^4 U`) | **CLOSED (`191,360.71 T`)** | `y_{k+1} != 0` verified mod `p` EVEN without `X^\kappa P^4 U`; `191,360,714,209,389,757` |
| **7b** | `coupled.md` line 58 `R_{58}` & **NEW `R_{\text{delay}}`** | **TAIL OBSTRUCTION** | `R_{58}`: `n_0 = 3,062,534`; `R_{\text{delay}}`: `y_3..y_k != 0`, `n_0 = 3,062,531 > 22 k` |
| **8a** | `coupled.md` `R_j^*` (`j = 1, 2, 3`) | **CLOSED (`= 1`)** | Cano fractional slope / parity `27 d != 26 k + 1 + d (mod 2)` |
| **8b** | **NEW `R_{\text{mult3}}^{(P)}`** (`H(B) = B^3`, `d_Q = 30`) | **GATE 3 OBSTRUCTION** | Caps `(30, 12, 6, 3)`, order-6 hits, `\Delta = 112.5`: `870,586 T` uncut, `593,829 T` 1-cut, `276,282 T` at `1x` |
| **9a** | `R_{\text{adv2}}`, `R_{E1-\delta 1}`, `R_n` | **ALL 3 CLOSED!** | `R_{\text{adv2}} = 106,637 T`; `R_{E1-\delta 1} = 216,694 T` uncut (`147,807 T` 1-cut); `R_n`: `0` in `Gamma_isolated` |
| **9b** | **NEW `R_{E1\text{-}S}^{(P)}`** (`(X^{28k-6A} P^6 + U^{28})(e_1 e_3 + e_2^2) + \dots`) | **GATE 4 OBSTRUCTION** | Caps `(30, 4, 2, 1)` / `(30, 6, 4, 2)`, order-6 hits, 13/13 `n = 6` poles exact, `\Delta_{\text{tight}} = 1064/9`: `914,928 T` uncut, `624,076 T` 1-cut, `290,354 T` at `1x` |

---

## 3. Exact Replay & Hygiene Verification

From `koala_v4_closer/`, run:

```sh
sh run.sh
```

Files in package:
- `audit_hygiene.py`: AST verifier enforcing 0 float literals, 0 `float()`, 0 `ast.Div` `/`, 0 external imports, and 0 Unicode em/en dashes (`U+2014`, `U+2013`) across all `.py`, `.md`, `.sh`, `.txt` files.
- `unified_tree.py`: Exact Gate 1 dual-DP verifier, `(J_{\text{eff}}, \tau)` inequality verifier, binary-tree realization verifier, and `70.65 .. 71.00` / `5 <= rb <= 30` tables.
- `cano_and_tails.py`: Exact `GF(2130706433)` verifier for Controls 1-9, `R_{\text{delay}}`, Theorem G3-3 cutoffs, `R_{\text{mult3}}^{(P)}`, `R_{\text{adv2}}`, `R_{E1-\delta 1}`, and `R_{E1\text{-}S}^{(P)}`.
- `verification.txt`: Checked byte-for-byte reference output (`EXACT_DIFF_ZERO`).

---

## 4. Compact Lean 4 Blueprint (`<= 2,200` LOC / Module, Zero Scheme Theory, Zero `modR -> dense6Q`)

All modules sit in namespace `KoalaV4` and connect directly to the existing `701`-file `leanchecker`-verified KoalaBear `70.65` repository (`GraphSurface2InA4_7065`, `QuadSingStrat7065`, `QuadZeroPole7065`, `QuadSupport3Cap7065`, `QuadOrdinary7065`) using only `Finset`, `Polynomial`, `MvPolynomial`, and elementary affine-degree / filtered-Hilbert counting:

1. `K4UnifiedDropCoupling.lean` (`~1,200` LOC): Formalizes centered translation along a chosen singular path, the `(J_{\text{eff}}, \tau)` deficit inequality `J_{\text{eff}} = max 1 (a - m - \tau)` for free, forced, and stop exits, the `D_{\text{bot}}` upper-side continuity lemma `1 / (s_{\text{inter}} + 1)`, and the unchosen free-child root deduction `G_a(J(D_{\text{parent}})) = 0 -> n_a - 1`.
2. `K4UnifiedTreeDP.lean` (`~1,400` LOC): Formalizes the exact rational dual-DP `(Uc, Uf, U_body_chosen)` over `a in 2..30`, the exact tree-drop DP (`max_blocks(30) = 86`, `max_drops(30) = 125`), and `decide`/`norm_num` certificates proving `B = 19` globally across `70.65 .. 71.00`, `B = 18` on the open `70.65` wedge, and `B = 2` (EMPTY!) at `rb = 5`.
3. `K4CanoLemma5.lean` (`~1,100` LOC): Formalizes Cano's shifted Newton polygon at `X = \infty`, the chain-rule identity `R_W = 6 X^3 \partial_U R`, persistent-height routing directly into `GraphSurface2InA4_7065.total5_sing`, and the fractional-slope proper-cut lemma (closing `R_0` and `R_j^*`).
4. `K4MultipleRootRR.lean` (`~1,800` LOC): Formalizes the elementary coordinate-ring filtration on the `m`-sheeted cover `c_m w^m = -Q(v_0)` (without scheme theory, using explicit cleared polynomial spaces modulo `c_m w^m + Q(v_0)` and the two-weight triangle sum `5/24` / `1/8`) plus the degree-`m` `globalgap` backward recurrence, proving unconditional closure for `d_Q = 1` (all `rb <= 30`), `m = 2, d_Q <= 20`, and `m = 3, d_Q <= 13`.
5. `K4TailDichotomy.lean` (`~900` LOC): Formalizes the `Gamma_isolated` vs `dim >= 1` exact-solution-family dichotomy (`y_n == 0` for all `d < n <= M_d` -> routes to `GraphSurface2InA4_7065.family_incidence_bound_param`), integrating cleanly with `QuadSingStrat7065`, `QuadZeroPole7065`, `QuadSupport3Cap7065`, and `QuadOrdinary7065`.

```lean
namespace KoalaV4

/-- Gate 1: Single unified centered descent tree at B = 19 across 70.65 .. 71.00. -/
theorem unified_centered_tree_19 (C : Ctx) (S : Candidates C)
    (hb : 5 ≤ C.b) (hb30 : C.b ≤ 30) (ha : 178469 ≤ C.A)
    (hret : S.allRetained (unifiedTree C 19)) :
    S.size ≤ 266714931979649253

/-- Gate 1 corollary: Complete empty-pair closure (B = 2) at rb = 5 across 70.65 .. 71.00! -/
theorem unified_centered_tree_rb5_empty (C : Ctx) (S : Candidates C)
    (hb : C.b = 5) (ha : 178469 ≤ C.A)
    (hret : S.allRetained (unifiedTree C 2)) :
    S.size ≤ 224321927492253624

/-- Gate 3: Persistent Cano height >= 2 routes directly into GraphSurface2InA4_7065. -/
theorem cano_lemma5_persistent_height (C : Ctx) (S : Candidates C)
    (hpers : ∀ f ∈ S.polys, PersistentCanoHeightGE2 C.R f) :
    S.polys ⊆ V_sing C.R

/-- Gate 3: Riemann-Roch + globalgap closure for multiple roots of shifted H(B). -/
theorem shifted_multiple_root_rr (C : Ctx) (S : Candidates C)
    (m dQ : ℕ) (hm : m = 2 ∧ dQ ≤ 20 ∨ m = 3 ∧ dQ ≤ 13)
    (hH : ShiftedMultipleRootProfile C m dQ) (ha : 178469 ≤ C.A) :
    S.size ≤ 265169313662940047

/-- Step 1: Identically vanishing tail forces dim = 3 polynomial family (0 in Gamma_isolated). -/
theorem tail_vanishing_dichotomy (C : Ctx) (B : FormalBranch3 C)
    (hzero : ∀ n, B.d < n → n ≤ B.Md → B.tailCoeff n = 0) :
    B.candidates ∩ C.Gamma_isolated = ∅

end KoalaV4
```

---

## 5. Strategic Next Direction (Beyond Pure Infinity + Cano + Tail Cuts)

Our four explicit `GF(2130706433)` obstructions (`R_{\text{delay}}`, `R_{\text{mult3}}^{(P)}`, `R_{E1\text{-}S}^{(P)}`, and the realizable binary free-splitting tree) prove a sharp structural theorem about the **entire `X = \infty` + Cano + tail-cut paradigm**:
- On `rb = 5`, Gate 1 (`B = 2`, 0 open gap pairs!) leaves **ONLY** whole singular leading lines (`H_d == 0, I_d == 0`), where Gate 3 ALREADY closes ALL multiple-root `H(B)` (`rb = 5 <= 13`), leaving only mixed `(T, U)` singular cones at `rb = 5` (which have `deg_c <= 5`, vastly smaller than `rb = 30`'s `28`!). **A complete `rb = 5` closure across all `h in [201 .. 3,849]` is now within immediate reach!**
- At `rb = 30`, however, ALL THREE remaining obstructions (`R_{\text{mult3}}^{(P)}`, `R_{E1\text{-}S}^{(P)}`, and multi-degree `R_{\text{cram}}`) share ONE exact feature: they achieve `\Delta \in [80, 120]` ONLY by spending `trueWt` near `30 k`, while hiding from `ordinary.md` via a `P^6` contact factor that costs `6 A \approx 1.07M` of `X`-degree. Closing `rb = 30` unconditionally requires **a genuinely coupled global-local bound** (bounding the interaction between the `A`-site contact multiplicity `P^o` and the `X = \infty` pole/branch divisor `d_Q` or `S(c)` simultaneously, rather than treating finite sites only through `(N/A)^3` word slices).
