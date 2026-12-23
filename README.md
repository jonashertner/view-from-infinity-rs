# A View from Infinity: Concrete List Decoding for Reed-Solomon Codes Beyond Order Two

Public verification artifacts, Lean 4 formalization, and exact-integer proof archives accompanying:

**Jonas Hertner**, *A View from Infinity: Concrete List Decoding for Reed-Solomon Codes Beyond Order Two* (23 December 2026).

## Three-Tier Epistemic Scope

Every claim in the paper is separated into three strictly distinct tiers:

1. **Tier I (Machine-Checked in Lean 4, `lean4/`):** 704 distinct Lean 4 modules (682,080 lines of code) sealing every regime of the KoalaBear 70.65-bit benchmark (`p = 2,130,706,433`, `L = F_{p^6}`, `N = 2^18`, `K = 2^17`, `A = 178,808`, `B_full = 269,648,998,068,151,729`) outside irreducible static order-three equations of jet degree `5 <= b <= 30` on `201 <= h <= 3,849`, together with the field-independent Universal Common-Hit Prefix Lemma (`QuadPrefixSlice7065.lean`). All modules pass `lake build` and `lake env leanchecker` using only `[propext, Classical.choice, Quot.sound]`.
2. **Tier II (Proved and Exact-Integer Verified, `proofs_v10/`, `koala_v4_closer/`, and Release `v1.0` `koala_v10.zip`):** Byte-exact zero-float, zero-true-division standard-library Python 3.12 proofs replaying `v2` through `v10` to `EXACT_DIFF_ZERO`. These unconditionally close **every degree-5 (`2.39 x 10^17`), every degree-6 (`1.97 x 10^17`, all `u >= 2` or `g >= 2` at `1.89 x 10^16`), and every degree-7 (`2.68 x 10^17`, actual derivative weight `>= 4` at `1.89 x 10^17`, `u >= 2` at `3.17 x 10^16`)** equation across all 3,649 heights `201 <= h <= 3,849` and thresholds `70.65` to `71.00`, plus all degree-8 `u >= 2` (`4.94 x 10^16` / `7.42 x 10^16`) and degree-9 `u = 3` (`7.27 x 10^16`), and close all degree-30 equations with top horizontal degree `H_0 >= 9` uniformly through `71.00` (`2.16 x 10^17`).
3. **Tier III (Exact Obstructions and Remaining Open Frontier):** Explicitly isolates the first unresolved case (linear-`W` octics `b = 8, u = 1` with `H_0 <= 2`), degree-9 (`u <= 2`), and degrees `10 <= b <= 30` with `H_0 <= 8` and high summed physical order.

## Repository Contents

- `paper/`: LaTeX source (`main.tex`), BibTeX (`references.bib`), automated verification script (`audit_eprint.py`), and compiled PDF (`2026-12-23_a_view_from_infinity_eprint.pdf`).
- `lean4/`: Complete buildable Lean 4 repository (704 modules under `ProximityPrize/SubmissionLower/`) plus `verify_tier1.sh`.
- `proofs_v10/`: Unpacked human-readable Markdown proofs (`README.md`, `upper.md`, `polar.md`, `last.md`, `pure.md`, `pivot.md`, `higher.md`, `enhance.md`, `universal.md`, `center.md`, `lean.md`) and exact Python 3.12 verifiers (`*.py`, `verification.txt`, `centibits.csv`, `SHA256SUMS`).
- `koala_v4_closer/`: Independent exact-integer verification of the unified centered descent tree (`B = 19` globally at `b <= 30`, `B = 2` empty open list at `b = 5`) and Cano/Riemann-Roch controls (`sh run.sh` -> `EXACT_DIFF_ZERO`).
- **GitHub Release `v1.0` asset `koala_v10.zip`** (`136 MB`, SHA-256 `2dab5c1ee0de40c80bd82b86a37cad9e3a192cfe510182e215670bd39da98e7e`): Complete self-contained nested verification archive embedding `koala_v2.zip` through `koala_v10.zip` and full `grid.csv` (`21,930,490` grid entries).

## Independent Reproduction

### 1. Replay the Complete Exact-Integer Proof Chain (`v2` through `v10`)

Download `koala_v10.zip` from GitHub Release `v1.0` (`https://github.com/jonashertner/view-from-infinity-rs/releases/tag/v1.0`), verify its SHA-256 digest, and run `sh run.sh` with standard-library Python 3.12 (no third-party packages, no network access):

```sh
shasum -a 256 koala_v10.zip
# Expected: 2dab5c1ee0de40c80bd82b86a37cad9e3a192cfe510182e215670bd39da98e7e
unzip koala_v10.zip
cd koala_v10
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
