# A View from Infinity: Concrete List Decoding for Reed-Solomon Codes Beyond Order Two

Public verification artifacts, Lean 4 formalization, and exact-integer proof archives accompanying:

**Jonas Hertner**, *A View from Infinity: Concrete List Decoding for Reed-Solomon Codes Beyond Order Two* (23 December 2026).

## Three-Tier Epistemic Scope

Every claim in the paper is separated into three strictly distinct tiers:

1. **Tier I (Machine-Checked in Lean 4, `lean4/`):** 704 distinct Lean 4 modules (682,080 lines of code) sealing every regime of the KoalaBear 70.65-bit benchmark (`p = 2,130,706,433`, `L = F_{p^6}`, `N = 2^18`, `K = 2^17`, `A = 178,808`, `B_full = 269,648,998,068,151,729`) outside irreducible static order-three equations of jet degree `5 <= b <= 30` on `201 <= h <= 3,849`, together with the field-independent Universal Common-Hit Prefix Lemma (`QuadPrefixSlice7065.lean`). All modules pass `lake build` and `lake env leanchecker` using only `[propext, Classical.choice, Quot.sound]`.
2. **Tier II (Proved and Exact-Integer Verified, `proofs_v13/`, `koala_v4_closer/`, and Release `v1.0` `koala_v13.zip`):** Byte-exact standard-library Python 3.12 proofs replaying `v2` through `v13` (and `koala_foundations.zip` Controls 1 through 6) to `EXACT_DIFF_ZERO`. Across all 3,649 heights `201 <= h <= 3,849` and thresholds `70.65` to `71.00`, these unconditionally close:
   - **Every equation through degree nine (`b = 5` at `2.39 x 10^17`, `b = 6` at `1.97 x 10^17`, `b = 7` at `2.68 x 10^17`, `b = 8` at `2.60 x 10^17`, `b = 9` at `2.43 x 10^17` with `+2.69 x 10^16` slack)**;
   - **Every decic (`b = 10`) quadratic in `W` (`1.06 x 10^17`, `+1.64 x 10^17` slack) or cubic in `W` (`1.02 x 10^17`) across all 3,649 heights**, plus **every unrestricted decic (`b = 10`) through height `h = 2,001` at `70.65` (`2.39 x 10^17`, 44 of 55 `EW` patterns through `h = 3,849`) and `h = 1,572` at `71.00` (`2.37 x 10^17`, 42 of 55)**;
   - **Every actual derivative-weight-3 equation through degree 30 (`2.31 x 10^17`)**, **every actual weight `<= 4` equation through degree 20 (`2.69 x 10^17`)**, **every `r <= 5` (`EW`-free) equation through degree 11 (`2.52 x 10^17`)**, and **every cubic-`W` equation through degree 11 (`<= 2.47 x 10^17`)**;
   - **Uniform top-layer `H_0` thresholds across degrees 11 through 30** (`H_0 >= 4` for `b = 11..14`, `>= 5` for `15..17`, `>= 6` for `18..21`, `>= 7` for `22..25`, `>= 8` for `26..29`, `>= 9` or capped order sum `<= 5,635,694` for `b = 30`, all `<= 2.05 x 10^17`);
   - **All vanishing-numerator (`N_{k+1} == 0`) equations (`5.53 x 10^16`) and all zero-separant plus positive-dimensional polynomial families (`2.77 x 10^16`) across every `W`-degree through `b = 30`** via the moving-evaluation theorem (`deg C <= D^(l-1) deg J`), together with **Nakayama-length differential cuts for isolated points** (`deg Q <= 131` unconditional or `<= 26,472` with zero invariant surface mass at `b = 30`), **individual curve detector cuts** (`e_C <= 102` general / `533` linear `W`), and **universal 2x tighter linear-`W` separant clearing `P^(i-3)`** (including `EW`).
3. **Tier III (Exact Sharpness Obstructions and Remaining Open Frontier):** Proves explicit sharpness counterexamples for `u = 2, 3` clearing exponents (`P^(2i-7)`), the raw convex `r = 4` increment polytope stopping at `b = 20`, and Order-4 `(R, R')` saturation modulo `P`, and narrows the entire remaining open frontier strictly to **isolated nonzero-separant points** in degrees `10 <= b <= 30` (starting at linear-`W` weight-5 `8x1` with `U = 0` for `b = 10` above `h = 2,001`, leaving `2.42 x 10^17` isolated allowance at `b = 30`).

## Repository Contents

- `paper/`: LaTeX source (`main.tex`), BibTeX (`references.bib`), and compiled PDF (`2026-12-23_a_view_from_infinity_eprint.pdf`).
- `lean4/`: Complete buildable Lean 4 repository (704 distinct modules under `ProximityPrize/SubmissionLower/`) plus `verify_tier1.sh`.
- `proofs_v13/`: All 68 unpacked human-readable Markdown proofs (`README.md`, `isolated.md`, `curve13.md`, `ram13.md`, `cone13.md`, `wider13.md`, `rank13.md`, `quad13.md`, `lin13.md`, `group13.md`, `gcd13.md`, `align13.md`, `pair13.md`, `ewseven.md`, `sq13.md`, `zero13.md`, `sensitiv.md`, `lean.md`), exact Python 3.12 verifiers (`*.py`), `verification.txt`, `centibits.csv`, `patterns.csv`, and `SHA256SUMS`.
- `koala_v4_closer/`: Independent exact-integer verification of the unified centered descent tree (`B = 19` globally at `b <= 30`, `B = 2` empty open list at `b = 5`) and Cano/Riemann-Roch controls (`sh run.sh` -> `EXACT_DIFF_ZERO`).
- **GitHub Release `v1.0` asset `koala_v13.zip`** (`272 MB`, SHA-256 `93ffa367ef186b2c0f9c8f9584dfc80cca70bcdccc9d088c02b11c01185ae09f`): Complete self-contained nested verification archive embedding `koala_v2.zip` through `koala_v13.zip`, `koala_foundations.zip`, and full `grid.csv` (`21,930,490` grid entries).

## Independent Reproduction

### 1. Replay the Complete Exact-Integer Proof Chain (`v2` through `v13`)

Download `koala_v13.zip` from GitHub Release `v1.0` (`https://github.com/jonashertner/view-from-infinity-rs/releases/tag/v1.0`), verify its SHA-256 digest, and run `sh run.sh` with standard-library Python 3.12 (no third-party packages, no network access):

```sh
shasum -a 256 koala_v13.zip
# Expected: 93ffa367ef186b2c0f9c8f9584dfc80cca70bcdccc9d088c02b11c01185ae09f
unzip koala_v13.zip
cd koala_v13
sh run.sh
# Expected final line: EXACT_DIFF_ZERO
```

### 2. Replay the Unified Centered Descent & Cano Controls

```sh
cd koala_v4_closer
sh run.sh
# Expected output: EXACT_DIFF_ZERO
```

### 3. Kernel-Check the Tier I Lean 4 Architecture

Requires `elan` / Lean 4 toolchain pinned in `lean4/lean-toolchain` (Mathlib cache fetched via `lake exe cache get`):

```sh
cd lean4
lake exe cache get
bash verify_tier1.sh
# Expected final line: TIER1_LEAN4_VERIFIED_OK
```

## License

Licensed under the Apache License, Version 2.0 (see `LICENSE`), preserving upstream Proximity Prize Lean 4 benchmark notices in `lean4/`.
