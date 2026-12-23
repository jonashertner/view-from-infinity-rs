# A View from Infinity: Concrete List Decoding for Reed-Solomon Codes Beyond Order Two

Public verification artifacts, Lean 4 formalization, and exact-integer proof archives accompanying:

**Jonas Hertner**, *A View from Infinity: Concrete List Decoding for Reed-Solomon Codes Beyond Order Two* (23 December 2026).

## Three-Tier Epistemic Scope

Every claim in the paper is separated into three strictly distinct tiers:

1. **Tier I (Machine-Checked in Lean 4, `lean4/`):** 704 distinct Lean 4 modules (682,080 lines of code) sealing every regime of the KoalaBear 70.65-bit benchmark (`p = 2,130,706,433`, `L = F_{p^6}`, `N = 2^18`, `K = 2^17`, `A = 178,808`, `B_full = 269,648,998,068,151,729`) outside irreducible static order-three equations of jet degree `5 <= b <= 30` on `201 <= h <= 3,849`, together with the field-independent Universal Common-Hit Prefix Lemma (`QuadPrefixSlice7065.lean`). All modules pass `lake build` and `lake env leanchecker` using only `[propext, Classical.choice, Quot.sound]`.
2. **Tier II (Proved and Exact-Integer Verified, `proofs_v11/`, `koala_v4_closer/`, and Release `v1.0` `koala_v11.zip`):** Byte-exact zero-float, zero-true-division standard-library Python 3.12 proofs replaying `v2` through `v11` to `EXACT_DIFF_ZERO`. These unconditionally close **every equation through degree eight (`b = 5` at `2.39 x 10^17`, `b = 6` at `1.97 x 10^17`, `b = 7` at `2.68 x 10^17`, `b = 8` at `2.60 x 10^17` with `+1.01 x 10^16` slack)** across all 3,649 heights `201 <= h <= 3,849` and thresholds `70.65` to `71.00`, **every actual derivative-weight-3 equation through degree 30 (`2.31 x 10^17`)**, **every cubic-`W` equation through degree 11 (`b = 9` at `7.27 x 10^16`, `b = 10` at `1.02 x 10^17`, `b = 11` at `2.46 x 10^17`)**, all `g = 1` degree-9 equations (`2.22 x 10^17`) and quadratic-`W` degree-9 equations with `H_0 >= 2` (`1.51 x 10^17`), and every degree-30 equation with `H_0 >= 9`, `H_1 >= 11`, `H_2 >= 12`, `H_3 >= 13`, or `(H_0 = 8, H_1 >= 10)` (`2.16 x 10^17`).
3. **Tier III (Exact Obstructions and Remaining Open Frontier):** Explicitly isolates the first unresolved cases starting at degree nine (linear-`W` degree-9 with `g >= 2`, narrow quadratic-`W` degree-9 with `H_0 <= 1` and `r = 6`) and degrees `10 <= b <= 30` with small horizontal degrees across all top layers and high summed physical order.

## Repository Contents

- `paper/`: LaTeX source (`main.tex`), BibTeX (`references.bib`), and compiled PDF (`2026-12-23_a_view_from_infinity_eprint.pdf`).
- `lean4/`: Complete buildable Lean 4 repository (704 distinct modules under `ProximityPrize/SubmissionLower/`) plus `verify_tier1.sh`.
- `proofs_v11/`: Unpacked human-readable Markdown proofs (`README.md`, `octlow.md`, `octhigh.md`, `chart.md`, `wronskian.md`, `nonic.md`, `nine.md`, `received.md`, `lean.md`) and exact Python 3.12 verifiers (`*.py`, `verification.txt`, `centibits.csv`, `SHA256SUMS`).
- `koala_v4_closer/`: Independent exact-integer verification of the unified centered descent tree (`B = 19` globally at `b <= 30`, `B = 2` empty open list at `b = 5`) and Cano/Riemann-Roch controls (`sh run.sh` -> `EXACT_DIFF_ZERO`).
- **GitHub Release `v1.0` asset `koala_v11.zip`** (`163 MB`, SHA-256 `7381a37570c4d0101b74551e788078762c039788eae628d3a03fd06493e4d577`): Complete self-contained nested verification archive embedding `koala_v2.zip` through `koala_v11.zip` and full `grid.csv` (`21,930,490` grid entries).

## Independent Reproduction

### 1. Replay the Complete Exact-Integer Proof Chain (`v2` through `v11`)

Download `koala_v11.zip` from GitHub Release `v1.0` (`https://github.com/jonashertner/view-from-infinity-rs/releases/tag/v1.0`), verify its SHA-256 digest, and run `sh run.sh` with standard-library Python 3.12 (no third-party packages, no network access):

```sh
shasum -a 256 koala_v11.zip
# Expected: 7381a37570c4d0101b74551e788078762c039788eae628d3a03fd06493e4d577
unzip koala_v11.zip
cd koala_v11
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
