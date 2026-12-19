module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Algebra.Module.ZLattice.Covolume
public import Mathlib.Analysis.Fourier.FourierTransform
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

@[expose] public section

/-!
# Exact Specifications for "Sphere packing and a strict asymptotic bound for the Hermite constant"

This file defines all mathematical objects and headline theorem statements using native Mathlib
types (`EuclideanSpace ℝ (Fin n)`, `MeasureTheory.volume`, `IsZLattice`, `ZLattice.covolume`,
`FourierTransform.fourier`, `Metric.ball`, `Filter.limsup`), with zero proof dependencies.
-/

noncomputable section

open Set Filter MeasureTheory Topology
open scoped RealInnerProductSpace FourierTransform

namespace HermiteBeyondPiSq

/-- Ambient `n`-dimensional Euclidean space. -/
abbrev Euc (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- Half-period constant `T = π / 2`. -/
def T : ℝ := Real.pi / 2

/-- Critical gap constant `p = 1 / T = 2 / π`. -/
def pCrit : ℝ := 2 / Real.pi

/-- Cohn–Elkies / sphere-packing upper exponent `α = (1/2) log₂(2π / e)`. -/
def alphaRate : ℝ := Real.logb 2 (2 * Real.pi / Real.exp 1) / 2

/-- Volume `V_n` of the unit Euclidean ball in `ℝ^n`. -/
def unitBallVol (n : ℕ) : ℝ :=
  volume.real (Metric.ball (0 : Euc n) 1)

/-- A full-rank lattice in `ℝ^n` is a discrete `ℤ`-submodule spanning `ℝ^n` over `ℝ`. -/
def IsFullRankLattice {n : ℕ} (L : Submodule ℤ (Euc n)) : Prop :=
  ∃ (_ : DiscreteTopology L), IsZLattice ℝ L

/-- Dual lattice `L* = {w ∈ ℝ^n : ∀ v ∈ L, ⟪w, v⟫ ∈ ℤ}`. -/
def dualLattice {n : ℕ} (L : Submodule ℤ (Euc n)) : Submodule ℤ (Euc n) where
  carrier := {w : Euc n | ∀ v ∈ L, ∃ k : ℤ, ⟪w, v⟫ = (k : ℝ)}
  zero_mem' := fun _ _ => ⟨0, by simp⟩
  add_mem' := by
    intro a b ha hb v hv
    rcases ha v hv with ⟨ka, hka⟩
    rcases hb v hv with ⟨kb, hkb⟩
    refine ⟨ka + kb, ?_⟩
    rw [inner_add_left, hka, hkb, Int.cast_add]
  smul_mem' := by
    intro c x hx v hv
    rcases hx v hv with ⟨k, hk⟩
    refine ⟨c * k, ?_⟩
    rw [← Int.cast_smul_eq_zsmul ℝ c x, real_inner_smul_left, hk, Int.cast_mul]

/-- Covolume `d = covol(L)` (volume of a fundamental cell, not the Gram determinant `d^2`). -/
def covol {n : ℕ} (L : Submodule ℤ (Euc n)) : ℝ :=
  ZLattice.covolume L volume

/-- Shortest nonzero vector length `λ₁(L) = inf_{0 ≠ v ∈ L} ‖v‖`. -/
def lambda1 {n : ℕ} (L : Submodule ℤ (Euc n)) : ℝ :=
  sInf {r : ℝ | ∃ v ∈ L, v ≠ 0 ∧ r = ‖v‖}

/-- Ordinary Hermite constant `γ_n = sup_{L ⊂ ℝ^n} λ₁(L)^2 / covol(L)^(2/n)`. -/
def hermiteConst (n : ℕ) : ℝ :=
  sSup {c : ℝ | ∃ (L : Submodule ℤ (Euc n)), IsFullRankLattice L ∧
    c = (lambda1 L) ^ 2 / (covol L) ^ (2 / (n : ℝ))}

/-- A set of ball centers `X ⊂ ℝ^n` with minimum pairwise distance at least `r > 0`
(equivalently, pairwise disjoint open balls of radius `r / 2`). -/
def IsPacking {n : ℕ} (r : ℝ) (X : Set (Euc n)) : Prop :=
  0 < r ∧ ∀ x ∈ X, ∀ y ∈ X, x ≠ y → r ≤ ‖x - y‖

/-- Upper density of a packing of open balls of radius `r / 2` centered at `X` in `ℝ^n`. -/
def packingUpperDensity {n : ℕ} (r : ℝ) (X : Set (Euc n)) : ℝ :=
  limsup (fun R : ℝ =>
    volume.real (Metric.ball (0 : Euc n) R ∩ ⋃ x ∈ X, Metric.ball x (r / 2)) /
      volume.real (Metric.ball (0 : Euc n) R)) atTop

/-- Supremum `Δ_n` of upper densities of packings of congruent balls in `ℝ^n`. -/
def DeltaPacking (n : ℕ) : ℝ :=
  sSup {δ : ℝ | ∃ (r : ℝ) (X : Set (Euc n)), IsPacking r X ∧ δ = packingUpperDensity r X}

/-- Fourier transform `ĝ(ξ) = ∫_{ℝ^n} g(v) e^{-2πi ⟪v, ξ⟫} dv` of a real function on `ℝ^n`. -/
def fourierReal {n : ℕ} (g : Euc n → ℝ) (ξ : Euc n) : ℂ :=
  𝓕 (fun v : Euc n => (g v : ℂ)) ξ

/-- Cohn–Elkies admissible real even auxiliary function at radius `r > 0` (Section 9). -/
def IsCEAdmissible {n : ℕ} (r : ℝ) (g : Euc n → ℝ) : Prop :=
  0 < r ∧
  Continuous g ∧
  (∀ v : Euc n, g (-v) = g v) ∧
  (∃ η : ℝ, 0 < η ∧ ∃ C : ℝ, 0 < C ∧
    (∀ v : Euc n, |g v| ≤ C * (1 + ‖v‖) ^ (-(n : ℝ) - η)) ∧
    (∀ ξ : Euc n, ‖fourierReal g ξ‖ ≤ C * (1 + ‖ξ‖) ^ (-(n : ℝ) - η))) ∧
  (∀ v : Euc n, r ≤ ‖v‖ → g v ≤ 0) ∧
  (∀ w : Euc n, (fourierReal g w).im = 0 ∧ 0 ≤ (fourierReal g w).re) ∧
  0 < (fourierReal g 0).re

/-- Cohn–Elkies point-density infimum `B_CE(r)`. -/
def B_CE (n : ℕ) (r : ℝ) : ℝ :=
  sInf {val : ℝ | ∃ g : Euc n → ℝ, IsCEAdmissible r g ∧ val = g 0 / (fourierReal g 0).re}

/-- Cohn–Elkies sphere-packing density bound `Δ_n^CE = V_n (1/2)^n B_CE(1)`
(proved independent of `r > 0`). -/
def DeltaCE (n : ℕ) : ℝ :=
  unitBallVol n * (1 / 2 : ℝ) ^ n * B_CE n 1

/-- Real Laplace transform `L_μ(m, t) = ∫ exp(-m t x) dμ(x)`. -/
def laplaceReal (m : ℝ) (μ : Measure ℝ) (t : ℝ) : ℝ :=
  ∫ x : ℝ, Real.exp (-(m * t * x)) ∂μ

/-- Complex Laplace transform `L_μ(m, z) = ∫ exp(-m z x) dμ(x)`. -/
def laplaceComplex (m : ℝ) (μ : Measure ℝ) (z : ℂ) : ℂ :=
  ∫ x : ℝ, Complex.exp (-(m : ℂ) * z * (x : ℂ)) ∂μ

/-- A positive-measure crossing pair `(μ, ν)` at dimension parameter `m > 0` and primal gap `q > 0`
(Section 1, eqs. (2)–(3)). -/
structure CrossingPair (m q : ℝ) where
  μ : Measure ℝ
  ν : Measure ℝ
  hm : 0 < m
  hq : 0 < q
  hμ_ne : μ ≠ 0
  hμ_supp : μ (Set.Iio q) = 0
  hν_supp : ν (Set.Iio 0) = 0
  hμ_int : ∀ t : ℝ, 0 < t → Integrable (fun x : ℝ => Real.exp (-(m * t * x))) μ
  hν_int : ∀ t : ℝ, 0 < t → Integrable (fun x : ℝ => Real.exp (-(m * t * x))) ν
  hcross : ∀ t : ℝ, 0 < t →
    laplaceReal m ν t = t ^ (-m) * (1 + laplaceReal m μ (1 / t))

/-- A crossing pair normalized by `sup_{t > 0} t^m f(t) = 1` (Section 2, eq. (6)). -/
structure NormalizedCrossingPair (m q : ℝ) extends CrossingPair m q where
  hnorm : (⨆ t : Set.Ioi (0 : ℝ), (t : ℝ) ^ m * laplaceReal m μ t) = 1

/-- Kabatyanskii–Levenshtein spherical-code log-density benchmark `F(θ)` (Section 8.1). -/
def klF (θ : ℝ) : ℝ :=
  let h : ℝ := (1 - Real.sin θ) / (2 * Real.sin θ)
  Real.logb 2 (Real.sin (θ / 2)) + (1 + h) * Real.logb 2 (1 + h) - h * Real.logb 2 h

/-! ### Exact Headline Statements from `main.tex` -/

/-- Proposition 1 (One-sided gap): Along every sequence of normalized crossing pairs with
`m → ∞`, `limsup q ≤ p = 2 / π`. -/
def Prop_OneSidedGap : Prop :=
  ∀ (m q : ℕ → ℝ),
    (∀ k : ℕ, Nonempty (NormalizedCrossingPair (m k) (q k))) →
    Tendsto m atTop atTop →
    limsup q atTop ≤ pCrit

/-- Theorem (A): `limsup_{n → ∞} (Δ_n^CE)^(2/n) ≤ e / (2π)`. -/
def Thm_A : Prop :=
  limsup (fun n : ℕ => (DeltaCE n) ^ (2 / (n : ℝ))) atTop ≤ Real.exp 1 / (2 * Real.pi)

/-- Theorem (B) (density root form): `limsup_{n → ∞} Δ_n^(2/n) ≤ e / (2π)`. -/
def Thm_B_rate : Prop :=
  limsup (fun n : ℕ => (DeltaPacking n) ^ (2 / (n : ℝ))) atTop ≤ Real.exp 1 / (2 * Real.pi)

/-- Theorem (B) (log-density exponent form): `limsup_{n → ∞} (log₂ Δ_n) / n ≤ -α`. -/
def Thm_B_log2 : Prop :=
  limsup (fun n : ℕ => Real.logb 2 (DeltaPacking n) / (n : ℝ)) atTop ≤ -alphaRate

/-- Theorem (C) (strict Hermite constant bound): `limsup_{n → ∞} γ_n / n < 1 / π^2`. -/
def Thm_C : Prop :=
  limsup (fun n : ℕ => hermiteConst n / (n : ℝ)) atTop < 1 / Real.pi ^ 2

/-- Theorem (C) (equivalent eventual strict saving): `∃ δ > 0, ∀ᶠ n, γ_n ≤ (1/π^2 - δ) n`. -/
def Thm_C_eventually : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n : ℕ in atTop, hermiteConst n ≤ (1 / Real.pi ^ 2 - δ) * (n : ℝ)

/-- Cohn–Elkies linear programming dominance: `Δ_n ≤ Δ_n^CE` for all `n ≥ 1`. -/
def Thm_CE_dominates_packing : Prop :=
  ∀ n : ℕ, 1 ≤ n → DeltaPacking n ≤ DeltaCE n

/-- Scale invariance of `Δ_n^CE = V_n (r/2)^n B_CE(r)` for all `n ≥ 1, r > 0`. -/
def Thm_DeltaCE_scale_invariant : Prop :=
  ∀ (n : ℕ) (r : ℝ), 1 ≤ n → 0 < r →
    unitBallVol n * (r / 2) ^ n * B_CE n r = DeltaCE n

/-- Section 8.1 strict comparison against the classical Kabatyanskii–Levenshtein benchmark:
`-min_{θ ∈ [π/3, π/2]} F(θ) < α`, equivalently `-α < F(θ)` for all `θ ∈ [π/3, π/2]`. -/
def Thm_KL_comparison : Prop :=
  ∀ θ ∈ Set.Icc (Real.pi / 3) (Real.pi / 2), -alphaRate < klF θ

end HermiteBeyondPiSq
