module

public import HermiteBeyondPiSqLean.SpecGate

@[expose] public section

/-!
# Axiom Audit (`Audit.lean`)

Prints exact axioms for every headline theorem, component proposition, and native `rfl` Spec-Gate.
Expected axioms ONLY: `{propext, Classical.choice, Quot.sound}` (or empty for pure `rfl` gates).
-/

-- Headline theorems (Section 1 / Main Theorems A, B, C, Prop 1, KL comparison)
#print axioms HermiteBeyondPiSq.prop_oneSidedGap
#print axioms HermiteBeyondPiSq.thm_A
#print axioms HermiteBeyondPiSq.thm_B_rate
#print axioms HermiteBeyondPiSq.thm_B_log2
#print axioms HermiteBeyondPiSq.thm_C
#print axioms HermiteBeyondPiSq.thm_C_eventually
#print axioms HermiteBeyondPiSq.thm_CE_dominates_packing
#print axioms HermiteBeyondPiSq.thm_DeltaCE_scale_invariant
#print axioms HermiteBeyondPiSq.thm_KL_comparison

-- Key structural propositions (Sections 5, 6, 9, 11, 13, 14, 15)
#print axioms HermiteBeyondPiSq.dual_envelope_bound
#print axioms HermiteBeyondPiSq.reconstruction_moving_cutoff
#print axioms HermiteBeyondPiSq.closed_cone_laplace_data
#print axioms HermiteBeyondPiSq.lattice_arc_saving
#print axioms HermiteBeyondPiSq.tilted_primal_bound
#print axioms HermiteBeyondPiSq.tilted_high_energy_bound
#print axioms HermiteBeyondPiSq.tilted_low_energy_pos
#print axioms HermiteBeyondPiSq.tilted_zero_lower

-- Native `rfl` Spec-Gates
#print axioms HermiteBeyondPiSq.SpecGate.native_rfl_prop_oneSidedGap
#print axioms HermiteBeyondPiSq.SpecGate.native_rfl_thm_A
#print axioms HermiteBeyondPiSq.SpecGate.native_rfl_thm_B_rate
#print axioms HermiteBeyondPiSq.SpecGate.native_rfl_thm_B_log2
#print axioms HermiteBeyondPiSq.SpecGate.native_rfl_thm_C
#print axioms HermiteBeyondPiSq.SpecGate.native_rfl_thm_C_eventually
#print axioms HermiteBeyondPiSq.SpecGate.native_rfl_thm_KL_comparison
#print axioms HermiteBeyondPiSq.SpecGate.native_rfl_thm_CE_dominates_packing
#print axioms HermiteBeyondPiSq.SpecGate.native_rfl_thm_DeltaCE_scale_invariant
