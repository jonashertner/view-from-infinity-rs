# A View from Infinity: Concrete List Decoding for Reed-Solomon Codes Beyond Order Two

Public verification artifacts, Lean 4 formalization, and exact-integer proof archives accompanying:

**Jonas Hertner**, *A View from Infinity: Concrete List Decoding for Reed-Solomon Codes Beyond Order Two* (23 December 2026).

## Three-Tier Epistemic Scope

Every claim in the paper is separated into three strictly distinct tiers:

1. **Tier I (Machine-Checked in Lean 4, `lean4/`):** 704 distinct Lean 4 modules (682,080 lines of code) sealing every regime of the KoalaBear 70.65-bit benchmark (`p = 2,130,706,433`, `L = F_{p^6}`, `N = 2^18`, `K = 2^17`, `A = 178,808`, `B_full = 269,648,998,068,151,729`) outside irreducible static order-three equations of jet degree `5 <= b <= 30` on `201 <= h <= 3,849`, together with the field-independent Universal Common-Hit Prefix Lemma (`QuadPrefixSlice7065.lean`). All modules pass `lake build` and `lake env leanchecker` using only `[propext, Classical.choice, Quot.sound]`.
2. **Tier II (Proved and Exact-Integer Verified, `proofs_v15/`, `rigidity_and_separant/`, `koala_v4_closer/`, and Release `v1.1` `koala_v15.zip`):** Byte-exact standard-library Python 3.12 proofs replaying `v2` through `v15` (and `koala_foundations.zip` Controls 1 through 6) to `EXACT_DIFF_ZERO`, together with standalone exact finite-field and integer scripts in `rigidity_and_separant/`. These unconditionally establish:
   - **First unconditional all-degree (`5 <= b <= 30`, all `(r, c, u)`, zero `H_0` or `M_eta` assumptions) Order-3 closures:** every equation in `5 <= b <= 30` closed through height **`h = 764` at `70.65` bits (`<= 268.60 T`, `+1.05 T` slack)** and **`h = 335` at `71.00` bits** (`b = 30` alone through `h = 1,336` at `70.65` / `907` at `71.00`), plus **full-height (`201 <= h <= 3,849`) all-degree (`5 <= b <= 30`) Order-3 closure at `67.94` bits (`A >= 181,448`)** rising to `68.54` bits at `b = 30` (`66.56` bits standalone with zero `v12/v13` casework) via the 4-line Universal Separant Order Bound (`p_x >= max(0, s_x - 1)`);
   - **Full-height consecutive degree closures and near-complete decics (`201 <= h <= 3,849`, `70.65 .. 71.00`):** every equation through degree nine (`b = 5` at `239.35 T`, `b = 6` at `196.86 T`, `b = 7` at `267.97 T`, `b = 8` at `259.58 T`, `b = 9` at `242.70 T`), every quadratic-`W` (`106.11 T`) and cubic-`W` (`102.42 T`) decic, plus unrestricted decics through **`h = 3,023` at `70.65`** (`245.03 T`, **52 of 55 `EW` patterns** through full height `h = 3,849` including **all degree-8 `EW` patterns `8x1`, `6x1 1x2`, `4x2`** through `70.72`!) and `h = 2,598` at `71.00` (`49` of `55`, leaving only three degree-7 patterns past `3,023`);
   - **Global resultant bounds for affine separants (`global15.md`, zero `M_eta` assumption):** for `R_W = H(X, Y)(U(X, Y) + Z V(X, Y))` (covering every `r = 4` separant), local intersection lengths `i(i-1)` bounded by `deg_X Res_Y(U, V)` close all heights for `H in L[X]` at **`r = 4, b = 23..30`** (`10.57 T` at `b = 30`), **`r = 5, b = 25..30`**, and **`r = 6, b = 28..30`** at `70.65` (`r = 4, b = 25..30` and `r = 5, b = 28..30` through `71.00`), plus arbitrary `H(X, Y)` of weight `< 6k + 4` at `70.65` (`< 4k + 4` through `71.00`) at `b = 30, r = 4` for `19.05 T`;
   - **Full-height support and family closures through `b = 30`:** every `r <= 3` through `b = 30` (`231.34 T`), every `r <= 4` through `b = 20` (`268.59 T`), every `EW`-free `r <= 5` through `b = 11` (`251.63 T`), every `u = 3` through `b = 11` (`246.48 T`), `EW`-present linear-`W` closures at `b = 10` (`257.11 T`) and `b = 30` (`249.35 T`), uniform top-layer cuts `H_0 >= 4..9` across `b = 11..30` (`<= 204.68 T`), all vanishing-numerator equations (`55.29 T`) and all zero-separant plus positive-dimensional polynomial families (`27.73 T`) across all `W`-degrees through `b = 30`, Nakayama-length differential cuts for isolated points, localized high-order `M_eta` band cuts (`s in 16..29`), and projected-curve witnesses (`h <= 21,780` at `b = 30` linear `W`).
3. **Tier III (Exact Sharpness & Impossibility Barriers):** Explicitly proves exact boundaries pinpointing the remaining open frontier to **multi-solution list correlation** (`|L| > 269.65 T`) or `w`-coupled isolated-section bounds in `10 <= b <= 30`: (i) in-window irreducible ODEs `R_6, R_12, R_18` (`818.69 T` to `2,456.06 T` isolated solutions over `K_0`, refuting `w`-free rigidity and curve-witness bounds), (ii) Order-4 `(R, R')` global `P`-saturation and local `t`-adic syzygy collapse (`1.46x..1.76x` over budget), (iii) `u = 2, 3` clearing sharpness (`P^{2i-7}`), (iv) raw `r = 4` convex cone sharpness at `b = 20`, (v) uniqueness of `d = 1` (`P = R_W`) across all jet layers plus high-order `s/b = 2/3` irreducible `M_eta = 100%` controls and arbitrary nonlinear site-schedule negative surpluses (`shadow14`), and (vi) global pigeonhole overdetermination (`>= 25M` extra equations above `s_avg = 22.18`).

## Repository Contents

- `paper/`: LaTeX source (`main.tex`), BibTeX (`references.bib`), and compiled pure-monochrome PDF (`2026-12-23_a_view_from_infinity_eprint.pdf`).
- `lean4/`: Complete buildable Lean 4 repository (704 distinct modules under `ProximityPrize/SubmissionLower/`) plus `verify_tier1.sh`.
- `proofs_v15/`: All 79 unpacked human-readable Markdown proofs (`README.md`, `global15.md`, `center15.md`, `split15.md`, `groups15.md`, `extra15.md`, `repeat15.md`, `seven15.md`, `lean.md`), exact Python 3.12 verifiers (`*.py`), `verification.txt`, `centibits.csv`, `patterns.csv`, and `SHA256SUMS`.
- `rigidity_and_separant/`: Standalone exact finite-field and integer Python 3.12 verification suite (`exp1` through `exp19` and `REPORT.md`) for `R_6/R_12/R_18`, Order-4 local syzygy collapse, full-height `67.94b..68.54b` universal separant closures, homogeneous-layer `d = 1` optimality, high-order `s/b = 2/3` `M_eta = 100%` controls, and global pigeonhole thresholds.
- `koala_v4_closer/`: Independent exact-integer verification of the unified centered descent tree (`B = 19` globally at `b <= 30`, `B = 2` empty open list at `b = 5`) and Cano/Riemann-Roch controls (`sh run.sh` -> `EXACT_DIFF_ZERO`).
- **GitHub Release `v1.1` asset `koala_v15.zip`** (`381 MB`, SHA-256 `3fdc8c9ebb03e15ee4dd5cc9b0f057d993d62717bf66d2d97c7e5f4c497f805a`): Complete self-contained nested verification archive recursively embedding `koala_v2.zip` through `koala_v15.zip`, `koala_foundations.zip`, and full `grid.csv`. (Release `v1.0` preserves `koala_v14.zip`, SHA-256 `d4769485f70c877dfe8872870b59c1f6ee3bcc9595207b2b2c109440206a2159`.)

## Independent Reproduction

### 1. Replay the Complete Exact-Integer Proof Chain (`v2` through `v15`)

Download `koala_v15.zip` from GitHub Release `v1.1` (`https://github.com/jonashertner/view-from-infinity-rs/releases/tag/v1.1`), verify its SHA-256 digest, and run `sh run.sh` with standard-library Python 3.12 (no third-party packages, no network access):

```sh
shasum -a 256 koala_v15.zip
# Expected: 3fdc8c9ebb03e15ee4dd5cc9b0f057d993d62717bf66d2d97c7e5f4c497f805a
unzip koala_v15.zip
cd koala_v15
sh run.sh
# Expected final line: EXACT_DIFF_ZERO
```

### 2. Replay the Rigidity, Syzygy, and Universal Separant Suite

```sh
cd rigidity_and_separant
python3 exp1_counterexample.py
python3 exp14_unconditional_map_and_sq13_attack.py
python3 exp18_final_verifications.py
```

### 3. Replay the Unified Centered Descent & Cano Controls

```sh
cd koala_v4_closer
sh run.sh
# Expected output: EXACT_DIFF_ZERO
```

### 4. Kernel-Check the Tier I Lean 4 Architecture

Requires `elan` / Lean 4 toolchain pinned in `lean4/lean-toolchain` (Mathlib cache fetched via `lake exe cache get`):

```sh
cd lean4
lake exe cache get
bash verify_tier1.sh
# Expected final line: TIER1_LEAN4_VERIFIED_OK
```

## License

Licensed under the Apache License, Version 2.0 (see `LICENSE`), preserving upstream Proximity Prize Lean 4 benchmark notices in `lean4/`.
