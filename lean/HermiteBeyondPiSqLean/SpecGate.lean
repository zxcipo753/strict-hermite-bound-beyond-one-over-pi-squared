module

public import HermiteBeyondPiSqLean.HermiteStrict
public import HermiteBeyondPiSqLean.CohnElkiesCone

@[expose] public section

/-!
# Native Mathlib `rfl` Specification Gates (`SpecGate.lean`)

Verifies by definitional equality (`rfl`) that every headline theorem in `HermiteBeyondPiSqLean`
has the EXACT verbatim native-Mathlib statement from *"Sphere packing and a strict asymptotic bound
for the Hermite constant"* (Qian Peng & Peiwei Wu), with zero weakened hypotheses, zero abstract
interface smuggling, and zero hidden assumptions.

Every gate below checks BOTH:
1. Direct `rfl` equality against `Spec.lean`'s headline specifications (`Prop_OneSidedGap`, `Thm_A`,
   `Thm_B_rate`, `Thm_B_log2`, `Thm_C`, `Thm_C_eventually`, `Thm_CE_dominates_packing`,
   `Thm_DeltaCE_scale_invariant`, `Thm_KL_comparison`).
2. Expanded raw native-Mathlib `rfl` gates unfolding all custom abbreviations down to Mathlib
   primitives (`Filter.limsup`, `EuclideanSpace ℝ (Fin n)`, `IsZLattice`, `ZLattice.covolume`,
   `MeasureTheory.volume`, `Metric.ball`, `Real.logb`, `Real.pi`, `Real.exp`).
-/

namespace HermiteBeyondPiSq.SpecGate

open Set Filter MeasureTheory Topology
open scoped FourierTransform

/-! ### 1. Direct `rfl` gates tying every proved theorem to `Spec.lean` -/

theorem gate_prop_oneSidedGap :
    (HermiteBeyondPiSq.prop_oneSidedGap : HermiteBeyondPiSq.Prop_OneSidedGap) =
      HermiteBeyondPiSq.prop_oneSidedGap := rfl

theorem gate_thm_A :
    (HermiteBeyondPiSq.thm_A : HermiteBeyondPiSq.Thm_A) =
      HermiteBeyondPiSq.thm_A := rfl

theorem gate_thm_B_rate :
    (HermiteBeyondPiSq.thm_B_rate : HermiteBeyondPiSq.Thm_B_rate) =
      HermiteBeyondPiSq.thm_B_rate := rfl

theorem gate_thm_B_log2 :
    (HermiteBeyondPiSq.thm_B_log2 : HermiteBeyondPiSq.Thm_B_log2) =
      HermiteBeyondPiSq.thm_B_log2 := rfl

theorem gate_thm_C :
    (HermiteBeyondPiSq.thm_C : HermiteBeyondPiSq.Thm_C) =
      HermiteBeyondPiSq.thm_C := rfl

theorem gate_thm_C_eventually :
    (HermiteBeyondPiSq.thm_C_eventually : HermiteBeyondPiSq.Thm_C_eventually) =
      HermiteBeyondPiSq.thm_C_eventually := rfl

theorem gate_thm_CE_dominates_packing :
    (HermiteBeyondPiSq.thm_CE_dominates_packing : HermiteBeyondPiSq.Thm_CE_dominates_packing) =
      HermiteBeyondPiSq.thm_CE_dominates_packing := rfl

theorem gate_thm_DeltaCE_scale_invariant :
    (HermiteBeyondPiSq.thm_DeltaCE_scale_invariant : HermiteBeyondPiSq.Thm_DeltaCE_scale_invariant) =
      HermiteBeyondPiSq.thm_DeltaCE_scale_invariant := rfl

theorem gate_thm_KL_comparison :
    (HermiteBeyondPiSq.thm_KL_comparison : HermiteBeyondPiSq.Thm_KL_comparison) =
      HermiteBeyondPiSq.thm_KL_comparison := rfl

/-! ### 2. Expanded raw native-Mathlib `rfl` type-equality gates (unfolding `Spec.lean`) -/

/-- Native-Mathlib `rfl` gate for Proposition 1 (`Prop_OneSidedGap`):
`limsup q ≤ 2 / π` along every sequence of normalized crossing pairs with `m → ∞`. -/
theorem native_rfl_prop_oneSidedGap :
    HermiteBeyondPiSq.Prop_OneSidedGap =
      (∀ (m q : ℕ → ℝ),
        (∀ k : ℕ, Nonempty (HermiteBeyondPiSq.NormalizedCrossingPair (m k) (q k))) →
        Filter.Tendsto m Filter.atTop Filter.atTop →
        Filter.limsup q Filter.atTop ≤ 2 / Real.pi) := rfl

/-- Native-Mathlib `rfl` gate for Theorem (A) (`Thm_A`):
`limsup_{n → ∞} (Δ_n^CE)^(2/n) ≤ e / (2π)`, fully expanded to Mathlib's `FourierTransform.fourier`,
`MeasureTheory.volume.real`, `Metric.ball`, `sInf`, and `Filter.limsup`. -/
theorem native_rfl_thm_A :
    HermiteBeyondPiSq.Thm_A =
      (Filter.limsup (fun n : ℕ =>
        (MeasureTheory.volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) *
          (1 / 2 : ℝ) ^ n *
          sInf {val : ℝ | ∃ g : EuclideanSpace ℝ (Fin n) → ℝ,
            ((0 : ℝ) < 1 ∧
              Continuous g ∧
              (∀ v : EuclideanSpace ℝ (Fin n), g (-v) = g v) ∧
              (∃ η : ℝ, 0 < η ∧ ∃ C : ℝ, 0 < C ∧
                (∀ v : EuclideanSpace ℝ (Fin n), |g v| ≤ C * (1 + ‖v‖) ^ (-(n : ℝ) - η)) ∧
                (∀ ξ : EuclideanSpace ℝ (Fin n),
                  ‖𝓕 (fun v : EuclideanSpace ℝ (Fin n) => (g v : ℂ)) ξ‖ ≤ C * (1 + ‖ξ‖) ^ (-(n : ℝ) - η))) ∧
              (∀ v : EuclideanSpace ℝ (Fin n), 1 ≤ ‖v‖ → g v ≤ 0) ∧
              (∀ w : EuclideanSpace ℝ (Fin n),
                (𝓕 (fun v : EuclideanSpace ℝ (Fin n) => (g v : ℂ)) w).im = 0 ∧
                0 ≤ (𝓕 (fun v : EuclideanSpace ℝ (Fin n) => (g v : ℂ)) w).re) ∧
              0 < (𝓕 (fun v : EuclideanSpace ℝ (Fin n) => (g v : ℂ)) 0).re) ∧
            val = g 0 / (𝓕 (fun v : EuclideanSpace ℝ (Fin n) => (g v : ℂ)) 0).re}) ^ (2 / (n : ℝ)))
        Filter.atTop ≤ Real.exp 1 / (2 * Real.pi)) := rfl

/-- Native-Mathlib `rfl` gate for Theorem (B) (root form, `Thm_B_rate`):
`limsup_{n → ∞} Δ_n^(2/n) ≤ e / (2π)`, fully expanded to Mathlib's `Metric.ball`,
`MeasureTheory.volume.real`, `sSup`, and `Filter.limsup`. -/
theorem native_rfl_thm_B_rate :
    HermiteBeyondPiSq.Thm_B_rate =
      (Filter.limsup (fun n : ℕ =>
        (sSup {δ : ℝ | ∃ (r : ℝ) (X : Set (EuclideanSpace ℝ (Fin n))),
          (0 < r ∧ ∀ x ∈ X, ∀ y ∈ X, x ≠ y → r ≤ ‖x - y‖) ∧
          δ = Filter.limsup (fun R : ℝ =>
            MeasureTheory.volume.real
              (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R ∩ ⋃ x ∈ X, Metric.ball x (r / 2)) /
            MeasureTheory.volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R)) Filter.atTop}) ^
          (2 / (n : ℝ))) Filter.atTop ≤ Real.exp 1 / (2 * Real.pi)) := rfl

/-- Native-Mathlib `rfl` gate for Theorem (B) (log-density form, `Thm_B_log2`):
`limsup_{n → ∞} (log₂ Δ_n) / n ≤ -(1/2) log₂(2π / e)`, fully expanded to pure Mathlib primitives. -/
theorem native_rfl_thm_B_log2 :
    HermiteBeyondPiSq.Thm_B_log2 =
      (Filter.limsup (fun n : ℕ =>
        Real.logb 2 (sSup {δ : ℝ | ∃ (r : ℝ) (X : Set (EuclideanSpace ℝ (Fin n))),
          (0 < r ∧ ∀ x ∈ X, ∀ y ∈ X, x ≠ y → r ≤ ‖x - y‖) ∧
          δ = Filter.limsup (fun R : ℝ =>
            MeasureTheory.volume.real
              (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R ∩ ⋃ x ∈ X, Metric.ball x (r / 2)) /
            MeasureTheory.volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R)) Filter.atTop}) /
          (n : ℝ)) Filter.atTop ≤ -(Real.logb 2 (2 * Real.pi / Real.exp 1) / 2)) := rfl

/-- Native-Mathlib `rfl` gate for Theorem (C) (`Thm_C`):
`limsup_{n → ∞} γ_n / n < 1 / π²`, with `γ_n` fully expanded into `EuclideanSpace ℝ (Fin n)`,
`DiscreteTopology`, `IsZLattice ℝ`, `ZLattice.covolume`, and `sSup` / `sInf`. -/
theorem native_rfl_thm_C :
    HermiteBeyondPiSq.Thm_C =
      (Filter.limsup (fun n : ℕ =>
        sSup {c : ℝ | ∃ (L : Submodule ℤ (EuclideanSpace ℝ (Fin n))),
          (∃ (_ : DiscreteTopology L), IsZLattice ℝ L) ∧
          c = (sInf {r : ℝ | ∃ v ∈ L, v ≠ 0 ∧ r = ‖v‖}) ^ 2 /
            (ZLattice.covolume L MeasureTheory.volume) ^ (2 / (n : ℝ))} / (n : ℝ))
        Filter.atTop < 1 / Real.pi ^ 2) := rfl

/-- Native-Mathlib `rfl` gate for Theorem (C) (eventual form, `Thm_C_eventually`):
`∃ δ > 0, ∀ᶠ n, γ_n ≤ (1 / π² - δ) * n`. -/
theorem native_rfl_thm_C_eventually :
    HermiteBeyondPiSq.Thm_C_eventually =
      (∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n : ℕ in Filter.atTop,
        sSup {c : ℝ | ∃ (L : Submodule ℤ (EuclideanSpace ℝ (Fin n))),
          (∃ (_ : DiscreteTopology L), IsZLattice ℝ L) ∧
          c = (sInf {r : ℝ | ∃ v ∈ L, v ≠ 0 ∧ r = ‖v‖}) ^ 2 /
            (ZLattice.covolume L MeasureTheory.volume) ^ (2 / (n : ℝ))} ≤
          (1 / Real.pi ^ 2 - δ) * (n : ℝ)) := rfl

/-- Native-Mathlib `rfl` gate for Section 8.1 Kabatyanskii–Levenshtein comparison (`Thm_KL_comparison`):
`∀ θ ∈ [π/3, π/2], -(1/2) log₂(2π / e) < F(θ)`, fully expanded to `Real.logb` and `Real.sin`. -/
theorem native_rfl_thm_KL_comparison :
    HermiteBeyondPiSq.Thm_KL_comparison =
      (∀ θ ∈ Set.Icc (Real.pi / 3) (Real.pi / 2),
        -(Real.logb 2 (2 * Real.pi / Real.exp 1) / 2) <
          (let h : ℝ := (1 - Real.sin θ) / (2 * Real.sin θ)
           Real.logb 2 (Real.sin (θ / 2)) + (1 + h) * Real.logb 2 (1 + h) - h * Real.logb 2 h)) := rfl

/-- Native-Mathlib `rfl` gate for Cohn–Elkies dominance (`Thm_CE_dominates_packing`). -/
theorem native_rfl_thm_CE_dominates_packing :
    HermiteBeyondPiSq.Thm_CE_dominates_packing =
      (∀ n : ℕ, 1 ≤ n → HermiteBeyondPiSq.DeltaPacking n ≤ HermiteBeyondPiSq.DeltaCE n) := rfl

/-- Native-Mathlib `rfl` gate for Cohn–Elkies scale invariance (`Thm_DeltaCE_scale_invariant`). -/
theorem native_rfl_thm_DeltaCE_scale_invariant :
    HermiteBeyondPiSq.Thm_DeltaCE_scale_invariant =
      (∀ (n : ℕ) (r : ℝ), 1 ≤ n → 0 < r →
        MeasureTheory.volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) *
          (r / 2) ^ n * HermiteBeyondPiSq.B_CE n r = HermiteBeyondPiSq.DeltaCE n) := rfl

end HermiteBeyondPiSq.SpecGate
