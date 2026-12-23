#!/usr/bin/env bash
set -euo pipefail

cd "$(dirname "$0")"

MODULES=(
  ProximityPrize.SubmissionLower.QuadPrefixSlice7065
  ProximityPrize.SubmissionLower.ScalarTraj7065
  ProximityPrize.SubmissionLower.ScalarGraph7065
  ProximityPrize.SubmissionLower.HybridScalar7065
  ProximityPrize.SubmissionLower.Range34Switch7065
  ProximityPrize.SubmissionLower.Height1640Scale7065
  ProximityPrize.SubmissionLower.QuadRouteSuite7065
  ProximityPrize.SubmissionLower.GraphSurface2InA4_7065
  ProximityPrize.SubmissionLower.QuadSingStrat7065
  ProximityPrize.SubmissionLower.QuadZeroPole7065
  ProximityPrize.SubmissionLower.QuadSupport3Cap7065
  ProximityPrize.SubmissionLower.QuadWeightedBezout7065
  ProximityPrize.SubmissionLower.QuadOrdinary7065
)

echo "=== Step 1: Building all Tier I Lean 4 modules ==="
lake build "${MODULES[@]}"

echo "=== Step 2: Independent kernel verification via leanchecker ==="
lake env leanchecker --verbose "${MODULES[@]}"

echo "=== Step 3: Checking standard axioms on key exported theorems ==="
lake env lean --stdin <<'EOF'
import ProximityPrize.SubmissionLower.QuadPrefixSlice7065
import ProximityPrize.SubmissionLower.ScalarGraph7065
import ProximityPrize.SubmissionLower.Range34Switch7065
import ProximityPrize.SubmissionLower.Height1640Scale7065
import ProximityPrize.SubmissionLower.QuadRouteSuite7065
import ProximityPrize.SubmissionLower.GraphSurface2InA4_7065
import ProximityPrize.SubmissionLower.QuadSingStrat7065
import ProximityPrize.SubmissionLower.QuadZeroPole7065
import ProximityPrize.SubmissionLower.QuadSupport3Cap7065
import ProximityPrize.SubmissionLower.QuadWeightedBezout7065
import ProximityPrize.SubmissionLower.QuadOrdinary7065

#print axioms Koala7065.QuadPrefixSlice.multiblock_prefix_bound_rat
#print axioms Koala7065.ScalarGraph.scalar_list_7065_final
#print axioms Koala7065.Switch.protocol_7065_of_scalar_and_range2
#print axioms Koala7065.Height1640Scale.low_window_7065
#print axioms Koala7065.QuadRouteSuite.suite3_subT_range2_7065
#print axioms Koala7065.GraphSurface2InA4.exists_pencil_exact_static_gcd
#print axioms Koala7065.QuadSingStrat.card_sing_level_le
#print axioms Koala7065.QuadZeroPole.zero_pole_johnson_dual_card_le
#print axioms Koala7065.QuadSupport3Cap.quad_support_3cap_bound_7065
#print axioms Koala7065.QuadWeightedBezout.weighted_iso_card_le_three
#print axioms Koala7065.QuadOrdinary.ordinary_window2_rb30_rj12_7065
EOF

echo "TIER1_LEAN4_VERIFIED_OK"
