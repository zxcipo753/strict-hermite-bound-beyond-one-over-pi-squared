module

public import HermiteBeyondPiSqLean.PackingDensity
public import Mathlib.MeasureTheory.Measure.Stieltjes
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.Topology.Order.Monotone
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Topology.Algebra.Module.LocallyConvex
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

@[expose] public section

/-!
# From Crossing to the Cohn–Elkies Infimum (Section 9)

Proves:
1. `thm_DeltaCE_scale_invariant : Thm_DeltaCE_scale_invariant` (`V_n (r/2)^n B_CE(r) = Δ_n^CE`).
2. `thm_CE_dominates_packing : Thm_CE_dominates_packing` (`Δ_n ≤ Δ_n^CE` for all `n ≥ 1`).
3. Gaussian linear-combination infimum `B_G n r`, two-Gaussian witness (eq. (50)), and
   `r^(-n) ≤ B_CE n r ≤ B_G n r`.
4. **Lemma 1 (`closed_cone_laplace_data`)**: for `0 < β < B_G n r`, existence of nonnegative
   measures `μ, σ` supported on `[q, ∞)` and `[0, ∞)` satisfying eq. (49) for all `t > 0`,
   via Helly selection (`StieltjesFunction.measure` + Tonelli + DCT) and Hahn–Banach
   strict separation in `ℝ^{ℚ_{>0}}`.
5. **Headline Theorem (A)** (`thm_A : Thm_A`): `limsup_{n → ∞} (Δ_n^CE)^(2/n) ≤ e / (2π)`.
-/

noncomputable section

open Set Filter MeasureTheory Topology
open scoped Real RealInnerProductSpace FourierTransform ENNReal

namespace HermiteBeyondPiSq

/-! ### 1. Gaussian Fourier Transform, Two-Gaussian Witness & Scaling of `B_CE` -/

/-- Rescaling formula for `fourierReal`: `𝓕(g(r ·))(ξ) = r^(-n) 𝓕(g)(r⁻¹ ξ)`. -/
lemma fourierReal_comp_smul {n : ℕ} (g : Euc n → ℝ) {r : ℝ} (hr : 0 < r) (ξ : Euc n) :
    fourierReal (fun v : Euc n => g (r • v)) ξ =
      ((r ^ n : ℝ)⁻¹ : ℂ) * fourierReal g (r⁻¹ • ξ) := by
  unfold fourierReal
  rw [Real.fourier_eq, Real.fourier_eq]
  have hrew : (fun v : Euc n => 𝐞 (-⟪v, ξ⟫) • (g (r • v) : ℂ)) =
      fun v : Euc n => (fun u : Euc n => 𝐞 (-⟪u, r⁻¹ • ξ⟫) • (g u : ℂ)) (r • v) := by
    ext v
    dsimp only
    have hinner : ⟪r • v, r⁻¹ • ξ⟫ = ⟪v, ξ⟫ := by
      rw [real_inner_smul_left, real_inner_smul_right, ← mul_assoc, mul_inv_cancel₀ hr.ne', one_mul]
    rw [hinner]
  rw [hrew, Measure.integral_comp_smul_of_nonneg volume
    (fun u : Euc n => 𝐞 (-⟪u, r⁻¹ • ξ⟫) • (g u : ℂ)) r (hR := hr.le)]
  rw [finrank_euclideanSpace_fin, Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_pow]

/-- Scaling an admissible function `g` at radius `r > 0` by `v ↦ g (r • v)` gives an admissible
function at radius `1`. -/
lemma isCEAdmissible_scale {n : ℕ} {r : ℝ} {g : Euc n → ℝ} (hg : IsCEAdmissible r g) :
    IsCEAdmissible 1 (fun v : Euc n => g (r • v)) := by
  rcases hg with ⟨hr, hcont, heven, ⟨η, hη, C, hC, hdec_g, hdec_f⟩, hneg, hfour, hpos0⟩
  let C' : ℝ := max (C * max 1 r⁻¹ ^ ((n : ℝ) + η)) (C * (r ^ n)⁻¹ * max 1 r ^ ((n : ℝ) + η))
  have hM1_inv : 0 < max 1 r⁻¹ := lt_of_lt_of_le one_pos (le_max_left _ _)
  have hM1_r : 0 < max 1 r := lt_of_lt_of_le one_pos (le_max_left _ _)
  have hC'_pos : 0 < C' := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  refine ⟨one_pos, hcont.comp (continuous_const_smul r),
    fun v => by simpa [smul_neg] using heven (r • v),
    ⟨η, hη, C', hC'_pos, ?_, ?_⟩, ?_, ?_, ?_⟩
  · intro v
    have h1 := hdec_g (r • v)
    have hnorm : ‖r • v‖ = r * ‖v‖ := by rw [norm_smul, Real.norm_of_nonneg hr.le]
    rw [hnorm] at h1
    have hcomp : 1 + ‖v‖ ≤ max 1 r⁻¹ * (1 + r * ‖v‖) := by
      have hm1 : (1 : ℝ) ≤ max 1 r⁻¹ := le_max_left _ _
      have hmr : r⁻¹ ≤ max 1 r⁻¹ := le_max_right _ _
      have hv_le : ‖v‖ ≤ max 1 r⁻¹ * (r * ‖v‖) := by
        calc ‖v‖ = r⁻¹ * (r * ‖v‖) := by field_simp [hr.ne']
          _ ≤ max 1 r⁻¹ * (r * ‖v‖) := mul_le_mul_of_nonneg_right hmr (by positivity)
      linarith
    have hrpow : (1 + r * ‖v‖) ^ (-(n : ℝ) - η) ≤
        max 1 r⁻¹ ^ ((n : ℝ) + η) * (1 + ‖v‖) ^ (-(n : ℝ) - η) := by
      have hpos1 : 0 < 1 + ‖v‖ := by positivity
      have hpos2 : 0 < 1 + r * ‖v‖ := by positivity
      have hpow := Real.rpow_le_rpow hpos1.le hcomp (show 0 ≤ (n : ℝ) + η by positivity)
      rw [Real.mul_rpow hM1_inv.le hpos2.le] at hpow
      have hneg_exp : -(n : ℝ) - η = -((n : ℝ) + η) := by ring
      rw [hneg_exp, Real.rpow_neg hpos2.le, Real.rpow_neg hpos1.le]
      rw [inv_le_iff_one_le_mul₀ (Real.rpow_pos_of_pos hpos2 _)]
      calc (1 : ℝ) = (1 + ‖v‖) ^ ((n : ℝ) + η) * ((1 + ‖v‖) ^ ((n : ℝ) + η))⁻¹ :=
            (mul_inv_cancel₀ (Real.rpow_pos_of_pos hpos1 _).ne').symm
        _ ≤ (max 1 r⁻¹ ^ ((n : ℝ) + η) * (1 + r * ‖v‖) ^ ((n : ℝ) + η)) * ((1 + ‖v‖) ^ ((n : ℝ) + η))⁻¹ :=
            mul_le_mul_of_nonneg_right hpow (by positivity)
        _ = max 1 r⁻¹ ^ ((n : ℝ) + η) * ((1 + ‖v‖) ^ ((n : ℝ) + η))⁻¹ * (1 + r * ‖v‖) ^ ((n : ℝ) + η) := by ring
    exact h1.trans ((mul_le_mul_of_nonneg_left hrpow hC.le).trans
      (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)))
  · intro ξ
    rw [fourierReal_comp_smul g hr ξ, norm_mul, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg (pow_nonneg hr.le n)]
    have h1 := hdec_f (r⁻¹ • ξ)
    have hnorm : ‖r⁻¹ • ξ‖ = r⁻¹ * ‖ξ‖ := by rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr hr).le]
    rw [hnorm] at h1
    have hcomp : 1 + ‖ξ‖ ≤ max 1 r * (1 + r⁻¹ * ‖ξ‖) := by
      have hm1 : (1 : ℝ) ≤ max 1 r := le_max_left _ _
      have hmr : r ≤ max 1 r := le_max_right _ _
      have hξ_le : ‖ξ‖ ≤ max 1 r * (r⁻¹ * ‖ξ‖) := by
        calc ‖ξ‖ = r * (r⁻¹ * ‖ξ‖) := by field_simp [hr.ne']
          _ ≤ max 1 r * (r⁻¹ * ‖ξ‖) := mul_le_mul_of_nonneg_right hmr (by positivity)
      linarith
    have hrpow : (1 + r⁻¹ * ‖ξ‖) ^ (-(n : ℝ) - η) ≤
        max 1 r ^ ((n : ℝ) + η) * (1 + ‖ξ‖) ^ (-(n : ℝ) - η) := by
      have hpos1 : 0 < 1 + ‖ξ‖ := by positivity
      have hpos2 : 0 < 1 + r⁻¹ * ‖ξ‖ := by positivity
      have hpow := Real.rpow_le_rpow hpos1.le hcomp (show 0 ≤ (n : ℝ) + η by positivity)
      rw [Real.mul_rpow hM1_r.le hpos2.le] at hpow
      have hneg_exp : -(n : ℝ) - η = -((n : ℝ) + η) := by ring
      rw [hneg_exp, Real.rpow_neg hpos2.le, Real.rpow_neg hpos1.le]
      rw [inv_le_iff_one_le_mul₀ (Real.rpow_pos_of_pos hpos2 _)]
      calc (1 : ℝ) = (1 + ‖ξ‖) ^ ((n : ℝ) + η) * ((1 + ‖ξ‖) ^ ((n : ℝ) + η))⁻¹ :=
            (mul_inv_cancel₀ (Real.rpow_pos_of_pos hpos1 _).ne').symm
        _ ≤ (max 1 r ^ ((n : ℝ) + η) * (1 + r⁻¹ * ‖ξ‖) ^ ((n : ℝ) + η)) * ((1 + ‖ξ‖) ^ ((n : ℝ) + η))⁻¹ :=
            mul_le_mul_of_nonneg_right hpow (by positivity)
        _ = max 1 r ^ ((n : ℝ) + η) * ((1 + ‖ξ‖) ^ ((n : ℝ) + η))⁻¹ * (1 + r⁻¹ * ‖ξ‖) ^ ((n : ℝ) + η) := by ring
    calc (r ^ n)⁻¹ * ‖fourierReal g (r⁻¹ • ξ)‖
        ≤ (r ^ n)⁻¹ * (C * (1 + r⁻¹ * ‖ξ‖) ^ (-(n : ℝ) - η)) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ ≤ (r ^ n)⁻¹ * (C * (max 1 r ^ ((n : ℝ) + η) * (1 + ‖ξ‖) ^ (-(n : ℝ) - η))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hrpow hC.le) (by positivity)
      _ = (C * (r ^ n)⁻¹ * max 1 r ^ ((n : ℝ) + η)) * (1 + ‖ξ‖) ^ (-(n : ℝ) - η) := by ring
      _ ≤ C' * (1 + ‖ξ‖) ^ (-(n : ℝ) - η) := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
  · intro v hv
    apply hneg (r • v)
    rw [norm_smul, Real.norm_of_nonneg hr.le]
    nlinarith
  · intro w
    rw [fourierReal_comp_smul g hr w]
    have hw := hfour (r⁻¹ • w)
    have hcast : ((r ^ n : ℝ)⁻¹ : ℂ) = (((r ^ n)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
    rw [hcast, Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, hw.1]
    exact ⟨by ring, by rw [zero_mul, sub_zero]; exact mul_nonneg (by positivity) hw.2⟩
  · rw [fourierReal_comp_smul g hr 0, smul_zero]
    have h0 := hfour 0
    have hcast : ((r ^ n : ℝ)⁻¹ : ℂ) = (((r ^ n)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
    rw [hcast, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, h0.1, zero_mul, sub_zero]
    exact mul_pos (by positivity) hpos0

/-- Inverse scaling: an admissible function `g₁` at radius `1` scales to `v ↦ g₁ (r⁻¹ • v)` at radius `r > 0`. -/
lemma isCEAdmissible_unscale {n : ℕ} {r : ℝ} (hr : 0 < r) {g₁ : Euc n → ℝ} (hg₁ : IsCEAdmissible 1 g₁) :
    IsCEAdmissible r (fun v : Euc n => g₁ (r⁻¹ • v)) := by
  rcases hg₁ with ⟨_, hcont, heven, ⟨η, hη, C, hC, hdec_g, hdec_f⟩, hneg, hfour, hpos0⟩
  let C' : ℝ := max (C * max 1 r ^ ((n : ℝ) + η)) (C * r ^ n * max 1 r⁻¹ ^ ((n : ℝ) + η))
  have hM1_r : 0 < max 1 r := lt_of_lt_of_le one_pos (le_max_left _ _)
  have hM1_inv : 0 < max 1 r⁻¹ := lt_of_lt_of_le one_pos (le_max_left _ _)
  have hC'_pos : 0 < C' := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  refine ⟨hr, hcont.comp (continuous_const_smul r⁻¹),
    fun v => by simpa [smul_neg] using heven (r⁻¹ • v),
    ⟨η, hη, C', hC'_pos, ?_, ?_⟩, ?_, ?_, ?_⟩
  · intro v
    have h1 := hdec_g (r⁻¹ • v)
    have hnorm : ‖r⁻¹ • v‖ = r⁻¹ * ‖v‖ := by rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr hr).le]
    rw [hnorm] at h1
    have hcomp : 1 + ‖v‖ ≤ max 1 r * (1 + r⁻¹ * ‖v‖) := by
      have hm1 : (1 : ℝ) ≤ max 1 r := le_max_left _ _
      have hmr : r ≤ max 1 r := le_max_right _ _
      have hv_le : ‖v‖ ≤ max 1 r * (r⁻¹ * ‖v‖) := by
        calc ‖v‖ = r * (r⁻¹ * ‖v‖) := by field_simp [hr.ne']
          _ ≤ max 1 r * (r⁻¹ * ‖v‖) := mul_le_mul_of_nonneg_right hmr (by positivity)
      linarith
    have hrpow : (1 + r⁻¹ * ‖v‖) ^ (-(n : ℝ) - η) ≤
        max 1 r ^ ((n : ℝ) + η) * (1 + ‖v‖) ^ (-(n : ℝ) - η) := by
      have hpos1 : 0 < 1 + ‖v‖ := by positivity
      have hpos2 : 0 < 1 + r⁻¹ * ‖v‖ := by positivity
      have hpow := Real.rpow_le_rpow hpos1.le hcomp (show 0 ≤ (n : ℝ) + η by positivity)
      rw [Real.mul_rpow hM1_r.le hpos2.le] at hpow
      have hneg_exp : -(n : ℝ) - η = -((n : ℝ) + η) := by ring
      rw [hneg_exp, Real.rpow_neg hpos2.le, Real.rpow_neg hpos1.le]
      rw [inv_le_iff_one_le_mul₀ (Real.rpow_pos_of_pos hpos2 _)]
      calc (1 : ℝ) = (1 + ‖v‖) ^ ((n : ℝ) + η) * ((1 + ‖v‖) ^ ((n : ℝ) + η))⁻¹ :=
            (mul_inv_cancel₀ (Real.rpow_pos_of_pos hpos1 _).ne').symm
        _ ≤ (max 1 r ^ ((n : ℝ) + η) * (1 + r⁻¹ * ‖v‖) ^ ((n : ℝ) + η)) * ((1 + ‖v‖) ^ ((n : ℝ) + η))⁻¹ :=
            mul_le_mul_of_nonneg_right hpow (by positivity)
        _ = max 1 r ^ ((n : ℝ) + η) * ((1 + ‖v‖) ^ ((n : ℝ) + η))⁻¹ * (1 + r⁻¹ * ‖v‖) ^ ((n : ℝ) + η) := by ring
    exact h1.trans ((mul_le_mul_of_nonneg_left hrpow hC.le).trans
      (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)))
  · intro ξ
    rw [fourierReal_comp_smul g₁ (inv_pos.mpr hr) ξ, inv_inv, norm_mul, norm_inv,
      Complex.norm_real, Real.norm_of_nonneg (pow_nonneg (inv_pos.mpr hr).le n), inv_pow, inv_inv]
    have h1 := hdec_f (r • ξ)
    have hnorm : ‖r • ξ‖ = r * ‖ξ‖ := by rw [norm_smul, Real.norm_of_nonneg hr.le]
    rw [hnorm] at h1
    have hcomp : 1 + ‖ξ‖ ≤ max 1 r⁻¹ * (1 + r * ‖ξ‖) := by
      have hm1 : (1 : ℝ) ≤ max 1 r⁻¹ := le_max_left _ _
      have hmr : r⁻¹ ≤ max 1 r⁻¹ := le_max_right _ _
      have hξ_le : ‖ξ‖ ≤ max 1 r⁻¹ * (r * ‖ξ‖) := by
        calc ‖ξ‖ = r⁻¹ * (r * ‖ξ‖) := by field_simp [hr.ne']
          _ ≤ max 1 r⁻¹ * (r * ‖ξ‖) := mul_le_mul_of_nonneg_right hmr (by positivity)
      linarith
    have hrpow : (1 + r * ‖ξ‖) ^ (-(n : ℝ) - η) ≤
        max 1 r⁻¹ ^ ((n : ℝ) + η) * (1 + ‖ξ‖) ^ (-(n : ℝ) - η) := by
      have hpos1 : 0 < 1 + ‖ξ‖ := by positivity
      have hpos2 : 0 < 1 + r * ‖ξ‖ := by positivity
      have hpow := Real.rpow_le_rpow hpos1.le hcomp (show 0 ≤ (n : ℝ) + η by positivity)
      rw [Real.mul_rpow hM1_inv.le hpos2.le] at hpow
      have hneg_exp : -(n : ℝ) - η = -((n : ℝ) + η) := by ring
      rw [hneg_exp, Real.rpow_neg hpos2.le, Real.rpow_neg hpos1.le]
      rw [inv_le_iff_one_le_mul₀ (Real.rpow_pos_of_pos hpos2 _)]
      calc (1 : ℝ) = (1 + ‖ξ‖) ^ ((n : ℝ) + η) * ((1 + ‖ξ‖) ^ ((n : ℝ) + η))⁻¹ :=
            (mul_inv_cancel₀ (Real.rpow_pos_of_pos hpos1 _).ne').symm
        _ ≤ (max 1 r⁻¹ ^ ((n : ℝ) + η) * (1 + r * ‖ξ‖) ^ ((n : ℝ) + η)) * ((1 + ‖ξ‖) ^ ((n : ℝ) + η))⁻¹ :=
            mul_le_mul_of_nonneg_right hpow (by positivity)
        _ = max 1 r⁻¹ ^ ((n : ℝ) + η) * ((1 + ‖ξ‖) ^ ((n : ℝ) + η))⁻¹ * (1 + r * ‖ξ‖) ^ ((n : ℝ) + η) := by ring
    calc r ^ n * ‖fourierReal g₁ (r • ξ)‖
        ≤ r ^ n * (C * (1 + r * ‖ξ‖) ^ (-(n : ℝ) - η)) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ ≤ r ^ n * (C * (max 1 r⁻¹ ^ ((n : ℝ) + η) * (1 + ‖ξ‖) ^ (-(n : ℝ) - η))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hrpow hC.le) (by positivity)
      _ = (C * r ^ n * max 1 r⁻¹ ^ ((n : ℝ) + η)) * (1 + ‖ξ‖) ^ (-(n : ℝ) - η) := by ring
      _ ≤ C' * (1 + ‖ξ‖) ^ (-(n : ℝ) - η) := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
  · intro v hv
    apply hneg (r⁻¹ • v)
    rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr hr).le]
    have := mul_le_mul_of_nonneg_left hv (inv_pos.mpr hr).le
    rwa [inv_mul_cancel₀ hr.ne'] at this
  · intro w
    rw [fourierReal_comp_smul g₁ (inv_pos.mpr hr) w, inv_inv]
    have hw := hfour (r • w)
    have hcast : ((r⁻¹ ^ n : ℝ)⁻¹ : ℂ) = ((r ^ n : ℝ) : ℂ) := by
      rw [inv_pow, Complex.ofReal_inv, inv_inv]
    rw [hcast, Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, hw.1]
    exact ⟨by ring, by rw [zero_mul, sub_zero]; exact mul_nonneg (by positivity) hw.2⟩
  · rw [fourierReal_comp_smul g₁ (inv_pos.mpr hr) 0, smul_zero]
    have h0 := hfour 0
    have hcast : ((r⁻¹ ^ n : ℝ)⁻¹ : ℂ) = ((r ^ n : ℝ) : ℂ) := by
      rw [inv_pow, Complex.ofReal_inv, inv_inv]
    rw [hcast, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, h0.1, zero_mul, sub_zero]
    exact mul_pos (by positivity) hpos0

/-- Exact Fourier transform of a real Gaussian `v ↦ exp(-π t ‖v‖²)`. -/
lemma fourierReal_gaussian {n : ℕ} {t : ℝ} (ht : 0 < t) (ξ : Euc n) :
    fourierReal (fun v : Euc n => Real.exp (-Real.pi * t * ‖v‖ ^ 2)) ξ =
      ((t ^ (-((n : ℝ) / 2)) * Real.exp (-Real.pi * ‖ξ‖ ^ 2 / t) : ℝ) : ℂ) := by
  unfold fourierReal
  have hfn : (fun v : Euc n => (Real.exp (-Real.pi * t * ‖v‖ ^ 2) : ℂ)) =
      fun v : Euc n =>
        Complex.exp (-Real.pi * (t : ℂ) * (‖v‖ ^ 2 : ℂ) + 2 * Real.pi * Complex.I * (⟪(0 : Euc n), v⟫ : ℂ)) := by
    ext v; rw [inner_zero_left, Complex.ofReal_zero, mul_zero, add_zero, Complex.ofReal_exp]
    congr 1; push_cast; ring
  rw [hfn, fourier_complex_gaussian (z := (t : ℂ)) (by simpa using ht) 0 ξ, sub_zero]
  have hpow : (t : ℂ) ^ (-(n : ℂ) / 2) = ((t ^ (-((n : ℝ) / 2)) : ℝ) : ℂ) :=
    ofReal_cpow_neg_div_two ht n
  rw [hpow, Complex.ofReal_mul, Complex.ofReal_exp]
  congr 2; push_cast; ring

/-- Elementary Gaussian super-polynomial decay: for any `c > 0`, `exp(-c ‖v‖²) ≤ C (1 + ‖v‖)^(-n-1)`. -/
lemma exp_neg_mul_norm_sq_decay (n : ℕ) {c : ℝ} (hc : 0 < c) :
    ∃ C : ℝ, 0 < C ∧ ∀ v : Euc n,
      Real.exp (-c * ‖v‖ ^ 2) ≤ C * (1 + ‖v‖) ^ (-(n : ℝ) - 1) := by
  -- Use `e^u ≥ u^k / k!` for `u = c ‖v‖² ≥ 0` with `k = n + 1`:
  -- `(1 + ‖v‖)^(n+1) ≤ 2^(n+1) * (1 + ‖v‖^(n+1)) ≤ 2^(n+1) * (2 + ‖v‖^(2(n+1)))`!
  let k : ℕ := n + 1
  let C : ℝ := (2 : ℝ) ^ k * (2 + (Nat.factorial k : ℝ) / c ^ k)
  refine ⟨C, by positivity, fun v => ?_⟩
  have hpos1 : 0 < 1 + ‖v‖ := by positivity
  have hexp_ge : (1 : ℝ) ≤ Real.exp (c * ‖v‖ ^ 2) := Real.one_le_exp (by positivity)
  have hpow_ge : (c * ‖v‖ ^ 2) ^ k / (Nat.factorial k : ℝ) ≤ Real.exp (c * ‖v‖ ^ 2) :=
    Real.pow_div_factorial_le_exp (c * ‖v‖ ^ 2) (by positivity) k
  have hv2k : ‖v‖ ^ (2 * k) ≤ ((Nat.factorial k : ℝ) / c ^ k) * Real.exp (c * ‖v‖ ^ 2) := by
    have hmul := (div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos k))).mp hpow_ge
    rw [mul_pow, ← pow_mul, mul_comm 2 k] at hmul
    rw [mul_comm 2 k, div_mul_eq_mul_div, le_div_iff₀' (pow_pos hc k)]
    linarith
  have h1v_le : (1 + ‖v‖) ^ k ≤ C * Real.exp (c * ‖v‖ ^ 2) := by
    have hmax : 1 + ‖v‖ ≤ 2 * max 1 ‖v‖ := by
      have h1 : (1 : ℝ) ≤ max 1 ‖v‖ := le_max_left _ _
      have h2 : ‖v‖ ≤ max 1 ‖v‖ := le_max_right _ _
      linarith
    have hpk : (1 + ‖v‖) ^ k ≤ (2 : ℝ) ^ k * (max 1 ‖v‖) ^ k := by
      calc (1 + ‖v‖) ^ k ≤ (2 * max 1 ‖v‖) ^ k := pow_le_pow_left₀ hpos1.le hmax k
        _ = (2 : ℝ) ^ k * (max 1 ‖v‖) ^ k := mul_pow _ _ _
    have hmax_le : (max 1 ‖v‖) ^ k ≤ 2 + ‖v‖ ^ (2 * k) := by
      rcases le_total 1 ‖v‖ with h1v | hv1
      · rw [max_eq_right h1v]
        have hpow_mono : ‖v‖ ^ k ≤ ‖v‖ ^ (2 * k) := pow_le_pow_right₀ h1v (by omega)
        linarith
      · rw [max_eq_left hv1, one_pow]
        have : 0 ≤ ‖v‖ ^ (2 * k) := by positivity
        linarith
    calc (1 + ‖v‖) ^ k ≤ (2 : ℝ) ^ k * (2 + ‖v‖ ^ (2 * k)) :=
          hpk.trans (mul_le_mul_of_nonneg_left hmax_le (by positivity))
      _ ≤ (2 : ℝ) ^ k * (2 * Real.exp (c * ‖v‖ ^ 2) + ((Nat.factorial k : ℝ) / c ^ k) * Real.exp (c * ‖v‖ ^ 2)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          linarith
      _ = C * Real.exp (c * ‖v‖ ^ 2) := by dsimp only [C]; ring
  have hneg_exp : -(n : ℝ) - 1 = -(k : ℝ) := by dsimp only [k]; push_cast; ring
  rw [hneg_exp, Real.rpow_neg hpos1.le, Real.rpow_natCast, neg_mul, Real.exp_neg, ← div_eq_mul_inv]
  rw [inv_le_iff_one_le_mul₀ (Real.exp_pos _), div_mul_eq_mul_div, one_le_div (pow_pos hpos1 k)]
  linarith

/-- Finite real linear combination of centered Gaussians `v ↦ exp(-π t ‖v‖²)` (`t > 0`). -/
def IsGaussianCombo {n : ℕ} (g : Euc n → ℝ) : Prop :=
  ∃ (I : Finset ℝ) (c : ℝ → ℝ), (∀ t ∈ I, 0 < t) ∧
    ∀ v : Euc n, g v = ∑ t ∈ I, c t * Real.exp (-Real.pi * t * ‖v‖ ^ 2)

/-- Exact Fourier transform of a finite Gaussian linear combination. -/
lemma fourierReal_gaussianCombo {n : ℕ} {I : Finset ℝ} {c : ℝ → ℝ} (hI : ∀ t ∈ I, 0 < t)
    (ξ : Euc n) :
    fourierReal (fun v : Euc n => ∑ t ∈ I, c t * Real.exp (-Real.pi * t * ‖v‖ ^ 2)) ξ =
      ((∑ t ∈ I, c t * t ^ (-((n : ℝ) / 2)) * Real.exp (-Real.pi * ‖ξ‖ ^ 2 / t) : ℝ) : ℂ) := by
  unfold fourierReal
  rw [Real.fourier_eq]
  have hsum_fn : (fun v : Euc n =>
      𝐞 (-⟪v, ξ⟫) • ((∑ t ∈ I, c t * Real.exp (-Real.pi * t * ‖v‖ ^ 2) : ℝ) : ℂ)) =
      fun v : Euc n => ∑ t ∈ I,
        (c t : ℂ) * (𝐞 (-⟪v, ξ⟫) • (Real.exp (-Real.pi * t * ‖v‖ ^ 2) : ℂ)) := by
    ext v; rw [Complex.ofReal_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Complex.ofReal_mul, Circle.smul_def, Circle.smul_def, smul_eq_mul, smul_eq_mul]; ring
  rw [hsum_fn, integral_finsetSum]
  · rw [Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun t ht => ?_
    rw [integral_const_mul]
    have hg := fourierReal_gaussian (n := n) (hI t ht) ξ
    unfold fourierReal at hg
    rw [Real.fourier_eq] at hg
    rw [hg, Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_mul]
    ring
  · intro t ht
    have hdec := exp_neg_mul_norm_sq_decay n (mul_pos Real.pi_pos (hI t ht))
    rcases hdec with ⟨C, hC, hbound⟩
    have hint_jap : Integrable (fun v : Euc n => (1 + ‖v‖) ^ (-(n : ℝ) - 1)) volume := by
      have := integrable_one_add_norm (E := Euc n) (μ := volume) (r := (n : ℝ) + 1)
        (by rw [finrank_euclideanSpace_fin]; linarith)
      simpa only [show -((n : ℝ) + 1) = -(n : ℝ) - 1 by ring] using this
    refine (hint_jap.const_mul (|c t| * C)).mono' ?_ (Eventually.of_forall fun v => ?_)
    · exact (continuous_const.mul ((Real.continuous_fourierChar.comp
        (continuous_id.inner continuous_const).neg).smul
        (Complex.continuous_ofReal.comp (Real.continuous_exp.comp
          (continuous_const.mul (continuous_norm.pow 2)))))).aestronglyMeasurable
    · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Circle.smul_def, smul_eq_mul, norm_mul,
        Circle.norm_coe, one_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
        mul_assoc (|c t|)]
      have hbd_v : Real.exp (-Real.pi * t * ‖v‖ ^ 2) ≤ C * (1 + ‖v‖) ^ (-(n : ℝ) - 1) := by
        simpa [neg_mul] using hbound v
      exact mul_le_mul_of_nonneg_left hbd_v (abs_nonneg _)

/-- Every finite Gaussian linear combination automatically satisfies continuity, evenness,
real-valued Fourier transform, and `O((1 + ‖v‖)^(-n-1))` decay for both `g` and `𝓕 g`. -/
lemma gaussianCombo_regularity {n : ℕ} {I : Finset ℝ} {c : ℝ → ℝ} (hI : ∀ t ∈ I, 0 < t) :
    let g : Euc n → ℝ := fun v => ∑ t ∈ I, c t * Real.exp (-Real.pi * t * ‖v‖ ^ 2)
    Continuous g ∧
    (∀ v : Euc n, g (-v) = g v) ∧
    (∃ η : ℝ, 0 < η ∧ ∃ C : ℝ, 0 < C ∧
      (∀ v : Euc n, |g v| ≤ C * (1 + ‖v‖) ^ (-(n : ℝ) - η)) ∧
      (∀ ξ : Euc n, ‖fourierReal g ξ‖ ≤ C * (1 + ‖ξ‖) ^ (-(n : ℝ) - η))) ∧
    (∀ w : Euc n, (fourierReal g w).im = 0) := by
  intro g
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact continuous_finsetSum I fun t _ =>
      continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul (continuous_norm.pow 2)))
  · intro v; simp [g, norm_neg]
  · refine ⟨1, one_pos, ?_⟩
    have hdec_each : ∀ t : ℝ, 0 < t →
        ∃ C : ℝ, 0 < C ∧
          (∀ v : Euc n, Real.exp (-Real.pi * t * ‖v‖ ^ 2) ≤ C * (1 + ‖v‖) ^ (-(n : ℝ) - 1)) ∧
          (∀ ξ : Euc n, Real.exp (-Real.pi * ‖ξ‖ ^ 2 / t) ≤ C * (1 + ‖ξ‖) ^ (-(n : ℝ) - 1)) := by
      intro t ht
      rcases exp_neg_mul_norm_sq_decay n (mul_pos Real.pi_pos ht) with ⟨C₁, hC₁, hb₁⟩
      rcases exp_neg_mul_norm_sq_decay n (div_pos Real.pi_pos ht) with ⟨C₂, hC₂, hb₂⟩
      refine ⟨max C₁ C₂, lt_of_lt_of_le hC₁ (le_max_left _ _), fun v => ?_, fun ξ => ?_⟩
      · have hv1 : Real.exp (-Real.pi * t * ‖v‖ ^ 2) ≤ C₁ * (1 + ‖v‖) ^ (-(n : ℝ) - 1) := by
          simpa [neg_mul] using hb₁ v
        exact hv1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
      · have hrew : -(Real.pi / t) * ‖ξ‖ ^ 2 = -Real.pi * ‖ξ‖ ^ 2 / t := by ring
        rw [← hrew]
        exact (hb₂ ξ).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
    choose Cfun hCfun_pos hCfun_g hCfun_f using hdec_each
    let Ctot : ℝ := 1 + ∑ t ∈ I.attach,
      (|c t.1| * (1 + t.1 ^ (-((n : ℝ) / 2))) * Cfun t.1 (hI t.1 t.2))
    refine ⟨Ctot, ?_, fun v => ?_, fun ξ => ?_⟩
    · have hsum_nn : 0 ≤ ∑ t ∈ I.attach,
          (|c t.1| * (1 + t.1 ^ (-((n : ℝ) / 2))) * Cfun t.1 (hI t.1 t.2)) :=
        Finset.sum_nonneg fun t _ => by
          have ht := hI t.1 t.2
          have hC := hCfun_pos t.1 ht
          positivity
      dsimp only [Ctot]; linarith
    · calc |g v| = |∑ t ∈ I, c t * Real.exp (-Real.pi * t * ‖v‖ ^ 2)| := rfl
        _ ≤ ∑ t ∈ I, |c t * Real.exp (-Real.pi * t * ‖v‖ ^ 2)| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ t ∈ I.attach, |c t.1| * Real.exp (-Real.pi * t.1 * ‖v‖ ^ 2) := by
            rw [← Finset.sum_attach]
            refine Finset.sum_congr rfl fun t _ => ?_
            rw [abs_mul, abs_of_pos (Real.exp_pos _)]
        _ ≤ ∑ t ∈ I.attach, (|c t.1| * (1 + t.1 ^ (-((n : ℝ) / 2))) * Cfun t.1 (hI t.1 t.2)) *
              (1 + ‖v‖) ^ (-(n : ℝ) - 1) := by
            refine Finset.sum_le_sum fun t _ => ?_
            have ht := hI t.1 t.2
            have h1 := hCfun_g t.1 ht v
            have hpos_pow : 0 ≤ t.1 ^ (-((n : ℝ) / 2)) := by positivity
            have h1_le : |c t.1| * Cfun t.1 ht ≤
                |c t.1| * (1 + t.1 ^ (-((n : ℝ) / 2))) * Cfun t.1 ht := by
              have hC := (hCfun_pos t.1 ht).le
              have hnn : 0 ≤ |c t.1| * t.1 ^ (-((n : ℝ) / 2)) * Cfun t.1 ht := by positivity
              linarith
            calc |c t.1| * Real.exp (-Real.pi * t.1 * ‖v‖ ^ 2)
                ≤ |c t.1| * (Cfun t.1 ht * (1 + ‖v‖) ^ (-(n : ℝ) - 1)) :=
                  mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
              _ = (|c t.1| * Cfun t.1 ht) * (1 + ‖v‖) ^ (-(n : ℝ) - 1) := by ring
              _ ≤ (|c t.1| * (1 + t.1 ^ (-((n : ℝ) / 2))) * Cfun t.1 ht) * (1 + ‖v‖) ^ (-(n : ℝ) - 1) :=
                  mul_le_mul_of_nonneg_right h1_le (by positivity)
        _ = (∑ t ∈ I.attach, |c t.1| * (1 + t.1 ^ (-((n : ℝ) / 2))) * Cfun t.1 (hI t.1 t.2)) *
              (1 + ‖v‖) ^ (-(n : ℝ) - 1) := (Finset.sum_mul _ _ _).symm
        _ ≤ Ctot * (1 + ‖v‖) ^ (-(n : ℝ) - 1) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            dsimp only [Ctot]; linarith
    · rw [fourierReal_gaussianCombo hI ξ, Complex.norm_real, Real.norm_eq_abs]
      calc |∑ t ∈ I, c t * t ^ (-((n : ℝ) / 2)) * Real.exp (-Real.pi * ‖ξ‖ ^ 2 / t)|
          ≤ ∑ t ∈ I, |c t * t ^ (-((n : ℝ) / 2)) * Real.exp (-Real.pi * ‖ξ‖ ^ 2 / t)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ = ∑ t ∈ I.attach, |c t.1| * t.1 ^ (-((n : ℝ) / 2)) * Real.exp (-Real.pi * ‖ξ‖ ^ 2 / t.1) := by
            rw [← Finset.sum_attach]
            refine Finset.sum_congr rfl fun t _ => ?_
            have ht := hI t.1 t.2
            rw [abs_mul, abs_mul, abs_of_pos (Real.rpow_pos_of_pos ht _), abs_of_pos (Real.exp_pos _)]
        _ ≤ ∑ t ∈ I.attach, (|c t.1| * (1 + t.1 ^ (-((n : ℝ) / 2))) * Cfun t.1 (hI t.1 t.2)) *
              (1 + ‖ξ‖) ^ (-(n : ℝ) - 1) := by
            refine Finset.sum_le_sum fun t _ => ?_
            have ht := hI t.1 t.2
            have h1 := hCfun_f t.1 ht ξ
            have hC := (hCfun_pos t.1 ht).le
            have hle_c : |c t.1| * t.1 ^ (-((n : ℝ) / 2)) * Cfun t.1 ht ≤
                |c t.1| * (1 + t.1 ^ (-((n : ℝ) / 2))) * Cfun t.1 ht := by
              nlinarith [abs_nonneg (c t.1)]
            calc |c t.1| * t.1 ^ (-((n : ℝ) / 2)) * Real.exp (-Real.pi * ‖ξ‖ ^ 2 / t.1)
                ≤ |c t.1| * t.1 ^ (-((n : ℝ) / 2)) * (Cfun t.1 ht * (1 + ‖ξ‖) ^ (-(n : ℝ) - 1)) :=
                  mul_le_mul_of_nonneg_left h1 (by positivity)
              _ = (|c t.1| * t.1 ^ (-((n : ℝ) / 2)) * Cfun t.1 ht) * (1 + ‖ξ‖) ^ (-(n : ℝ) - 1) := by ring
              _ ≤ (|c t.1| * (1 + t.1 ^ (-((n : ℝ) / 2))) * Cfun t.1 ht) * (1 + ‖ξ‖) ^ (-(n : ℝ) - 1) :=
                  mul_le_mul_of_nonneg_right hle_c (by positivity)
        _ = (∑ t ∈ I.attach, |c t.1| * (1 + t.1 ^ (-((n : ℝ) / 2))) * Cfun t.1 (hI t.1 t.2)) *
              (1 + ‖ξ‖) ^ (-(n : ℝ) - 1) := (Finset.sum_mul _ _ _).symm
        _ ≤ Ctot * (1 + ‖ξ‖) ^ (-(n : ℝ) - 1) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            dsimp only [Ctot]; linarith
  · intro w; rw [fourierReal_gaussianCombo hI w, Complex.ofReal_im]

/-- Helper: given `q > 0` and `a > 0`, there exists a rational `b > a` (and arbitrarily large `b ≥ B`)
satisfying `(b - a) * q > Real.log (b / a)`. -/
lemma exists_rat_witness_pair {q : ℝ} (hq : 0 < q) (a : ℚ) (ha : (0 : ℚ) < a) (B : ℝ) :
    ∃ b : ℚ, a < b ∧ B ≤ (b : ℝ) ∧ Real.log ((b : ℝ) / (a : ℝ)) < ((b : ℝ) - (a : ℝ)) * q := by
  have haR : (0 : ℝ) < (a : ℝ) := Rat.cast_pos.mpr ha
  -- Since `log x ≤ x - 1` fails to beat linear, use `log u ≤ 2 * √u` for `u ≥ 1`!
  -- Specifically, for `u = b / a ≥ 1`: `log u = 2 log(√u) ≤ 2 (√u - 1) < 2 √u`,
  -- so it suffices to pick `b = a + N` with `2 √(1 + N/a) < N * q`, i.e., `4 (1 + N/a) < N² q²`.
  let N : ℕ := Nat.ceil (max B (8 / (q ^ 2 * (a : ℝ)) + 4 / q + 2)) + 1
  let b : ℚ := a + (N : ℚ)
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos _)
  have hN_gt_B : B < (N : ℝ) := by
    have h1 : B ≤ max B (8 / (q ^ 2 * (a : ℝ)) + 4 / q + 2) := le_max_left _ _
    have h2 : max B (8 / (q ^ 2 * (a : ℝ)) + 4 / q + 2) < (N : ℝ) := by
      dsimp only [N]; push_cast; linarith [Nat.le_ceil (max B (8 / (q ^ 2 * (a : ℝ)) + 4 / q + 2))]
    linarith
  have hN_gt_bnd : 8 / (q ^ 2 * (a : ℝ)) + 4 / q + 2 < (N : ℝ) := by
    have h1 : 8 / (q ^ 2 * (a : ℝ)) + 4 / q + 2 ≤ max B (8 / (q ^ 2 * (a : ℝ)) + 4 / q + 2) := le_max_right _ _
    have h2 : max B (8 / (q ^ 2 * (a : ℝ)) + 4 / q + 2) < (N : ℝ) := by
      dsimp only [N]; push_cast; linarith [Nat.le_ceil (max B (8 / (q ^ 2 * (a : ℝ)) + 4 / q + 2))]
    linarith
  refine ⟨b, by dsimp only [b]; exact_mod_cast (by linarith : (a : ℝ) < (a : ℝ) + (N : ℝ)),
    by dsimp only [b]; push_cast; linarith, ?_⟩
  have hb_cast : (b : ℝ) = (a : ℝ) + (N : ℝ) := by dsimp only [b]; push_cast; ring
  rw [hb_cast, show (a : ℝ) + (N : ℝ) - (a : ℝ) = (N : ℝ) by ring]
  have hu_pos : 0 < ((a : ℝ) + (N : ℝ)) / (a : ℝ) := div_pos (by linarith) haR
  have hlog_sqrt : Real.log (((a : ℝ) + (N : ℝ)) / (a : ℝ)) ≤ 2 * Real.sqrt (((a : ℝ) + (N : ℝ)) / (a : ℝ)) := by
    have hsq : ((a : ℝ) + (N : ℝ)) / (a : ℝ) = (Real.sqrt (((a : ℝ) + (N : ℝ)) / (a : ℝ))) ^ 2 :=
      (Real.sq_sqrt hu_pos.le).symm
    conv_lhs => rw [hsq]
    rw [Real.log_pow]
    have h1 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hu_pos)
    push_cast; linarith
  refine lt_of_le_of_lt hlog_sqrt ?_
  rw [← Real.sqrt_sq (mul_nonneg hN_pos.le hq.le),
    show 2 * Real.sqrt (((a : ℝ) + (N : ℝ)) / (a : ℝ)) = Real.sqrt (4 * (((a : ℝ) + (N : ℝ)) / (a : ℝ))) by
      rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  refine Real.sqrt_lt_sqrt (by positivity) ?_
  have hq2a : 0 < q ^ 2 * (a : ℝ) := by positivity
  have h1 : 8 / (q ^ 2 * (a : ℝ)) < (N : ℝ) := by
    have : 0 < 4 / q := by positivity
    linarith
  have h2 : 4 / q < (N : ℝ) := by
    have : 0 < 8 / (q ^ 2 * (a : ℝ)) := by positivity
    linarith
  have hNq : 4 < (N : ℝ) * q := (div_lt_iff₀ hq).mp h2
  have hNq2a : 8 < (N : ℝ) * (q ^ 2 * (a : ℝ)) := (div_lt_iff₀ hq2a).mp h1
  have hNq2_div : 8 / (a : ℝ) < (N : ℝ) * q ^ 2 := by
    rw [div_lt_iff₀ haR]; linarith
  have h4N_a : 4 * ((N : ℝ) / (a : ℝ)) < (N : ℝ) ^ 2 * q ^ 2 / 2 := by
    have hmul := mul_lt_mul_of_pos_left hNq2_div hN_pos
    rw [show (N : ℝ) * (8 / (a : ℝ)) = 8 * ((N : ℝ) / (a : ℝ)) by ring,
      show (N : ℝ) * ((N : ℝ) * q ^ 2) = (N : ℝ) ^ 2 * q ^ 2 by ring] at hmul
    linarith
  have h4_le : (4 : ℝ) < (N : ℝ) ^ 2 * q ^ 2 / 2 := by
    have : (16 : ℝ) < ((N : ℝ) * q) ^ 2 := by nlinarith
    nlinarith
  have hlhs : 4 * (((a : ℝ) + (N : ℝ)) / (a : ℝ)) = 4 + 4 * ((N : ℝ) / (a : ℝ)) := by
    field_simp [haR.ne']
  rw [hlhs]
  nlinarith

/-- Explicit two-Gaussian witness (Section 9, eq. (50)): for any `n ≥ 1`, `r > 0`, there exists
a finite Gaussian linear combination `g` satisfying `IsCEAdmissible r g`. -/
lemma exists_twoGaussianWitness {n : ℕ} (hn : 1 ≤ n) {r : ℝ} (hr : 0 < r) :
    ∃ g : Euc n → ℝ, IsGaussianCombo g ∧ IsCEAdmissible r g := by
  let m : ℝ := (n : ℝ) / 2
  have hm : 0 < m := by dsimp only [m]; positivity
  let q : ℝ := Real.pi * r ^ 2 / m
  have hq : 0 < q := by dsimp only [q]; positivity
  rcases exists_rat_witness_pair hq (1 : ℚ) (by norm_num) 2 with ⟨bQ, hb_gt1, _, hlog_lt⟩
  let a : ℝ := 1
  let b : ℝ := (bQ : ℝ)
  have ha : 0 < a := one_pos
  have hab : a < b := by dsimp only [a, b]; exact_mod_cast hb_gt1
  have hb : 0 < b := lt_trans ha hab
  have hba_q : Real.log (b / a) < (b - a) * q := by simpa [a, b] using hlog_lt
  have hexp_lt : Real.exp (-(m * (b - a) * q)) < (a / b) ^ m := by
    have h1 : Real.log ((a / b) ^ m) = -(m * Real.log (b / a)) := by
      rw [Real.log_rpow (div_pos ha hb), show a / b = (b / a)⁻¹ by field_simp, Real.log_inv]; ring
    rw [← Real.exp_log (Real.rpow_pos_of_pos (div_pos ha hb) m), h1]
    exact Real.exp_lt_exp.mpr (by nlinarith)
  let A : ℝ := (Real.exp (-(m * (b - a) * q)) + (a / b) ^ m) / 2
  have hA_gt : Real.exp (-(m * (b - a) * q)) < A := by dsimp only [A]; linarith
  have hA_lt : A < (a / b) ^ m := by dsimp only [A]; linarith
  have hA_pos : 0 < A := lt_trans (Real.exp_pos _) hA_gt
  let I : Finset ℝ := {b, a}
  let c : ℝ → ℝ := fun t => if t = b then 1 else -A
  have hI_pos : ∀ t ∈ I, 0 < t := by
    intro t ht
    rcases Finset.mem_insert.mp ht with rfl | ht'
    · exact hb
    · rw [Finset.mem_singleton.mp ht']; exact ha
  let g : Euc n → ℝ := fun v => ∑ t ∈ I, c t * Real.exp (-Real.pi * t * ‖v‖ ^ 2)
  have hg_eval : ∀ v : Euc n, g v = Real.exp (-Real.pi * b * ‖v‖ ^ 2) - A * Real.exp (-Real.pi * a * ‖v‖ ^ 2) := by
    intro v
    dsimp only [g, I, c]
    rw [Finset.sum_pair hab.ne']
    simp [hab.ne, sub_eq_add_neg]
  have hfour_eval : ∀ w : Euc n,
      (fourierReal g w).re =
        b ^ (-m) * Real.exp (-Real.pi * ‖w‖ ^ 2 / b) - A * a ^ (-m) * Real.exp (-Real.pi * ‖w‖ ^ 2 / a) := by
    intro w
    dsimp only [g]
    rw [fourierReal_gaussianCombo hI_pos w, Complex.ofReal_re]
    dsimp only [I, c, m]
    rw [Finset.sum_pair hab.ne']
    simp [hab.ne, sub_eq_add_neg]
  have hreg := gaussianCombo_regularity (n := n) hI_pos (c := c)
  refine ⟨g, ⟨I, c, hI_pos, fun _ => rfl⟩,
    ⟨hr, hreg.1, hreg.2.1, hreg.2.2.1, ?_, ?_, ?_⟩⟩
  · intro v hv
    rw [hg_eval v]
    have hnorm_ge : r ^ 2 ≤ ‖v‖ ^ 2 := pow_le_pow_left₀ hr.le hv 2
    have hexp_le : Real.exp (-Real.pi * b * ‖v‖ ^ 2) ≤
        Real.exp (-(m * (b - a) * q)) * Real.exp (-Real.pi * a * ‖v‖ ^ 2) := by
      rw [← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have hmq : m * q = Real.pi * r ^ 2 := by dsimp only [q]; field_simp [hm.ne']
      have hsub : -(m * (b - a) * q) = -Real.pi * (b - a) * r ^ 2 := by
        calc -(m * (b - a) * q) = -(b - a) * (m * q) := by ring
          _ = -(b - a) * (Real.pi * r ^ 2) := by rw [hmq]
          _ = -Real.pi * (b - a) * r ^ 2 := by ring
      rw [hsub]
      have : 0 ≤ Real.pi * (b - a) * (‖v‖ ^ 2 - r ^ 2) := by
        have hba : 0 < b - a := by linarith
        have hdiff : 0 ≤ ‖v‖ ^ 2 - r ^ 2 := by linarith
        positivity
      linarith
    have : Real.exp (-(m * (b - a) * q)) * Real.exp (-Real.pi * a * ‖v‖ ^ 2) ≤
        A * Real.exp (-Real.pi * a * ‖v‖ ^ 2) :=
      mul_le_mul_of_nonneg_right hA_gt.le (Real.exp_pos _).le
    linarith
  · intro w
    refine ⟨hreg.2.2.2 w, ?_⟩
    rw [hfour_eval w]
    have hexp_le : Real.exp (-Real.pi * ‖w‖ ^ 2 / a) ≤ Real.exp (-Real.pi * ‖w‖ ^ 2 / b) := by
      refine Real.exp_le_exp.mpr ?_
      have h1 : 1 / b ≤ 1 / a := one_div_le_one_div_of_le ha hab.le
      have h2 : Real.pi * ‖w‖ ^ 2 / b ≤ Real.pi * ‖w‖ ^ 2 / a := by
        simpa [div_eq_mul_inv] using mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ Real.pi * ‖w‖ ^ 2)
      have h3 : -Real.pi * ‖w‖ ^ 2 / a = -(Real.pi * ‖w‖ ^ 2 / a) := by ring
      have h4 : -Real.pi * ‖w‖ ^ 2 / b = -(Real.pi * ‖w‖ ^ 2 / b) := by ring
      linarith
    have hcoeff : A * a ^ (-m) < b ^ (-m) := by
      have hab_pow : (a / b) ^ m = a ^ m * b ^ (-m) := by
        rw [Real.div_rpow ha.le hb.le, div_eq_mul_inv, Real.rpow_neg hb.le]
      rw [hab_pow] at hA_lt
      have := mul_lt_mul_of_pos_right hA_lt (Real.rpow_pos_of_pos ha (-m))
      rw [mul_assoc, mul_comm (b ^ (-m)) _, ← mul_assoc, ← Real.rpow_add ha, add_neg_cancel,
        Real.rpow_zero, one_mul] at this
      exact this
    have h1 : A * a ^ (-m) * Real.exp (-Real.pi * ‖w‖ ^ 2 / a) ≤
        A * a ^ (-m) * Real.exp (-Real.pi * ‖w‖ ^ 2 / b) :=
      mul_le_mul_of_nonneg_left hexp_le (by positivity)
    have h2 : A * a ^ (-m) * Real.exp (-Real.pi * ‖w‖ ^ 2 / b) ≤
        b ^ (-m) * Real.exp (-Real.pi * ‖w‖ ^ 2 / b) :=
      mul_le_mul_of_nonneg_right hcoeff.le (Real.exp_pos _).le
    linarith
  · rw [hfour_eval 0]
    simp only [norm_zero, zero_pow two_ne_zero, mul_zero, zero_div, Real.exp_zero, mul_one]
    have hab_pow : (a / b) ^ m = a ^ m * b ^ (-m) := by
      rw [Real.div_rpow ha.le hb.le, div_eq_mul_inv, Real.rpow_neg hb.le]
    rw [hab_pow] at hA_lt
    have := mul_lt_mul_of_pos_right hA_lt (Real.rpow_pos_of_pos ha (-m))
    rw [mul_assoc, mul_comm (b ^ (-m)) _, ← mul_assoc, ← Real.rpow_add ha, add_neg_cancel,
      Real.rpow_zero, one_mul] at this
    linarith

/-- Testing any Cohn–Elkies admissible `g` on the lattice `r ℤ^n` gives `r^(-n) ≤ g 0 / (𝓕 g 0).re`. -/
lemma isCEAdmissible_ratio_ge {n : ℕ} {r : ℝ} {g : Euc n → ℝ} (hg : IsCEAdmissible r g) :
    (r ^ n)⁻¹ ≤ g 0 / (fourierReal g 0).re := by
  have hr : 0 < r := hg.1
  have hL : IsFullRankLattice (scaleLattice r (stdLattice n)) :=
    scaleLattice_isFullRank (stdLattice_isFullRank n) hr.ne'
  have hsep : ∀ v ∈ scaleLattice r (stdLattice n), ∀ x ∈ ({(0 : Euc n)} : Finset (Euc n)),
      ∀ y ∈ ({(0 : Euc n)} : Finset (Euc n)), (v ≠ 0 ∨ x ≠ y) → r ≤ ‖(v : Euc n) + x - y‖ := by
    intro v hv x hx y hy hdisj
    rw [Finset.mem_singleton.mp hx, Finset.mem_singleton.mp hy] at hdisj ⊢
    have hv0 : v ≠ 0 := hdisj.resolve_right (not_not.mpr rfl)
    have hvinv : r⁻¹ • v ∈ stdLattice n := (mem_scaleLattice_iff hr.ne' v).mp hv
    have hcoord_ne : ∃ i : Fin n, v i ≠ 0 := by
      by_contra hall; push Not at hall; exact hv0 (by ext i; exact hall i)
    rcases hcoord_ne with ⟨i, hi⟩
    rcases (mem_stdLattice_iff _).mp hvinv i with ⟨k, hk⟩
    have hk0 : k ≠ 0 := by
      intro h0; apply hi
      have h1 : r⁻¹ * v i = 0 := by simpa [h0] using hk
      exact (mul_eq_zero.mp h1).resolve_left (inv_ne_zero hr.ne')
    have hvi : v i = r * (k : ℝ) := by
      have h1 : r⁻¹ * v i = (k : ℝ) := hk
      have := congrArg (r * ·) h1
      rwa [← mul_assoc, mul_inv_cancel₀ hr.ne', one_mul] at this
    have hnorm_ge : |v i| ≤ ‖v‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v i
    have hvi_ge : r ≤ |v i| := by
      rw [hvi, abs_mul, abs_of_pos hr, ← Int.cast_abs]
      have hk1 : (1 : ℝ) ≤ ((|k| : ℤ) : ℝ) := by exact_mod_cast Int.one_le_abs hk0
      nlinarith
    simpa using hvi_ge.trans hnorm_ge
  have hbound := ce_periodic_density_bound hL (Finset.singleton_nonempty (0 : Euc n)) hg hsep
  rw [Finset.card_singleton, Nat.cast_one, covol_scaleLattice (stdLattice_isFullRank n) hr,
    covol_stdLattice, mul_one, one_div] at hbound
  exact hbound

lemma B_CE_ge_inv_pow {n : ℕ} (hn : 1 ≤ n) {r : ℝ} (hr : 0 < r) :
    (r ^ n)⁻¹ ≤ B_CE n r := by
  unfold B_CE
  rcases exists_twoGaussianWitness hn hr with ⟨g₀, _, hg₀⟩
  refine le_csInf ⟨g₀ 0 / (fourierReal g₀ 0).re, g₀, hg₀, rfl⟩ ?_
  rintro _ ⟨g, hg, rfl⟩
  exact isCEAdmissible_ratio_ge hg

lemma B_CE_one_eq_mul_B_CE {n : ℕ} (hn : 1 ≤ n) {r : ℝ} (hr : 0 < r) :
    B_CE n 1 = r ^ n * B_CE n r := by
  unfold B_CE
  have hne_r : {val : ℝ | ∃ g : Euc n → ℝ, IsCEAdmissible r g ∧ val = g 0 / (fourierReal g 0).re}.Nonempty := by
    rcases exists_twoGaussianWitness hn hr with ⟨g₀, _, hg₀⟩
    exact ⟨_, g₀, hg₀, rfl⟩
  have hne_1 : {val : ℝ | ∃ g : Euc n → ℝ, IsCEAdmissible 1 g ∧ val = g 0 / (fourierReal g 0).re}.Nonempty := by
    rcases exists_twoGaussianWitness hn one_pos with ⟨g₀, _, hg₀⟩
    exact ⟨_, g₀, hg₀, rfl⟩
  have hbdd_r : BddBelow {val : ℝ | ∃ g : Euc n → ℝ, IsCEAdmissible r g ∧ val = g 0 / (fourierReal g 0).re} :=
    ⟨(r ^ n)⁻¹, by rintro _ ⟨g, hg, rfl⟩; exact isCEAdmissible_ratio_ge hg⟩
  have hbdd_1 : BddBelow {val : ℝ | ∃ g : Euc n → ℝ, IsCEAdmissible 1 g ∧ val = g 0 / (fourierReal g 0).re} :=
    ⟨1, by rintro _ ⟨g, hg, rfl⟩; simpa using isCEAdmissible_ratio_ge hg⟩
  apply le_antisymm
  · rw [← div_le_iff₀' (pow_pos hr n)]
    refine le_csInf hne_r ?_
    rintro _ ⟨g, hg, rfl⟩
    rw [div_le_iff₀' (pow_pos hr n)]
    have hg1 := isCEAdmissible_scale hg
    have hval : (fun v : Euc n => g (r • v)) 0 / (fourierReal (fun v : Euc n => g (r • v)) 0).re =
        r ^ n * (g 0 / (fourierReal g 0).re) := by
      dsimp only
      rw [smul_zero, fourierReal_comp_smul g hr 0, smul_zero]
      have hcast : ((r ^ n : ℝ)⁻¹ : ℂ) = (((r ^ n)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
      rw [hcast, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, (hg.2.2.2.2.2.1 0).1, zero_mul, sub_zero]
      field_simp [(pow_pos hr n).ne', hg.2.2.2.2.2.2.ne']
    rw [← hval]
    exact csInf_le hbdd_1 ⟨_, hg1, rfl⟩
  · refine le_csInf hne_1 ?_
    rintro _ ⟨g₁, hg₁, rfl⟩
    have hgr := isCEAdmissible_unscale hr hg₁
    have hval : (fun v : Euc n => g₁ (r⁻¹ • v)) 0 / (fourierReal (fun v : Euc n => g₁ (r⁻¹ • v)) 0).re =
        (r ^ n)⁻¹ * (g₁ 0 / (fourierReal g₁ 0).re) := by
      dsimp only
      rw [smul_zero, fourierReal_comp_smul g₁ (inv_pos.mpr hr) 0, smul_zero]
      have hcast : ((r⁻¹ ^ n : ℝ)⁻¹ : ℂ) = ((r ^ n : ℝ) : ℂ) := by
        rw [inv_pow, Complex.ofReal_inv, inv_inv]
      rw [hcast, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, (hg₁.2.2.2.2.2.1 0).1, zero_mul, sub_zero]
      field_simp [(pow_pos hr n).ne', hg₁.2.2.2.2.2.2.ne']
    have hle : sInf {val : ℝ | ∃ g : Euc n → ℝ, IsCEAdmissible r g ∧ val = g 0 / (fourierReal g 0).re} ≤
        (r ^ n)⁻¹ * (g₁ 0 / (fourierReal g₁ 0).re) := by
      rw [← hval]
      exact csInf_le hbdd_r ⟨_, hgr, rfl⟩
    have := mul_le_mul_of_nonneg_left hle (pow_nonneg hr.le n)
    rwa [← mul_assoc, mul_inv_cancel₀ (pow_pos hr n).ne', one_mul] at this

/-- **Headline Scale Invariance of `Δ_n^CE`**: `V_n (r/2)^n B_CE(r) = Δ_n^CE` for all `n ≥ 1, r > 0`. -/
theorem thm_DeltaCE_scale_invariant : Thm_DeltaCE_scale_invariant := by
  intro n r hn hr
  unfold DeltaCE
  rw [B_CE_one_eq_mul_B_CE hn hr]
  rw [div_pow, div_pow, one_pow]
  ring

/-- **Headline Cohn–Elkies Dominance**: `Δ_n ≤ Δ_n^CE` for all `n ≥ 1`. -/
theorem thm_CE_dominates_packing : Thm_CE_dominates_packing := by
  intro n hn
  unfold DeltaPacking
  have hne : {δ : ℝ | ∃ (r : ℝ) (X : Set (Euc n)), IsPacking r X ∧ δ = packingUpperDensity r X}.Nonempty :=
    ⟨packingUpperDensity 1 ∅, 1, ∅, ⟨one_pos, fun _ h => absurd h (Set.notMem_empty _)⟩, rfl⟩
  refine csSup_le hne ?_
  rintro _ ⟨r, X, hX, rfl⟩
  have hDCE_nn : 0 ≤ DeltaCE n := by
    unfold DeltaCE
    have hVn := unitBallVol_pos n
    have hB : (1 : ℝ) ≤ B_CE n 1 := by simpa using B_CE_ge_inv_pow hn one_pos
    positivity
  by_cases hδ0 : packingUpperDensity r X = 0
  · rw [hδ0]; exact hDCE_nn
  have hδ_pos : 0 < packingUpperDensity r X := lt_of_le_of_ne (packingUpperDensity_nonneg r X) (Ne.symm hδ0)
  by_contra hgt
  push Not at hgt
  let ε : ℝ := (packingUpperDensity r X - DeltaCE n) / (2 * packingUpperDensity r X)
  have hε0 : 0 < ε := div_pos (by linarith) (by positivity)
  have hε1 : ε < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  rcases periodic_approx_packing hn hX hδ_pos hε0 hε1 with
    ⟨S, T_pts, hS_pos, hT_ne, hsep, hper_ge⟩
  let L := scaleLattice (S + r) (stdLattice n)
  have hL : IsFullRankLattice L := scaleLattice_isFullRank (stdLattice_isFullRank n) (by linarith [hX.1])
  have hcov_L : covol L = (S + r) ^ n := by
    dsimp only [L]; rw [covol_scaleLattice (stdLattice_isFullRank n) (by linarith [hX.1]), covol_stdLattice, mul_one]
  -- Every admissible `g` at radius `r` bounds `(T_pts.card / (S + r)^n) ≤ g 0 / (𝓕 g 0).re`:
  have hrho_le_B : (T_pts.card : ℝ) / (S + r) ^ n ≤ B_CE n r := by
    unfold B_CE
    rcases exists_twoGaussianWitness hn hX.1 with ⟨g₀, _, hg₀⟩
    refine le_csInf ⟨_, g₀, hg₀, rfl⟩ ?_
    rintro _ ⟨g, hg, rfl⟩
    have hbd := ce_periodic_density_bound hL hT_ne hg hsep
    rw [hcov_L] at hbd
    exact hbd
  have hper_le : (T_pts.card : ℝ) * unitBallVol n * (r / 2) ^ n / (S + r) ^ n ≤ DeltaCE n := by
    rw [← thm_DeltaCE_scale_invariant n r hn hX.1]
    have hrew : (T_pts.card : ℝ) * unitBallVol n * (r / 2) ^ n / (S + r) ^ n =
        unitBallVol n * (r / 2) ^ n * ((T_pts.card : ℝ) / (S + r) ^ n) := by ring
    rw [hrew]
    have hVn := unitBallVol_pos n
    have hr_pos := hX.1
    exact mul_le_mul_of_nonneg_left hrho_le_B (by positivity)
  have hcomb : (1 - ε) * packingUpperDensity r X ≤ DeltaCE n := hper_ge.trans hper_le
  have hval : (1 - ε) * packingUpperDensity r X = (packingUpperDensity r X + DeltaCE n) / 2 := by
    dsimp only [ε]; field_simp [hδ_pos.ne']; ring
  linarith

/-! ### 2. Gaussian Linear-Combination Infimum `B_G` -/

/-- Point-density infimum `B_G(r)` over finite real linear combinations of centered Gaussians. -/
def B_G (n : ℕ) (r : ℝ) : ℝ :=
  sInf {val : ℝ | ∃ g : Euc n → ℝ, IsGaussianCombo g ∧ IsCEAdmissible r g ∧ val = g 0 / (fourierReal g 0).re}

lemma B_CE_le_B_G {n : ℕ} (hn : 1 ≤ n) {r : ℝ} (hr : 0 < r) :
    B_CE n r ≤ B_G n r := by
  unfold B_CE B_G
  rcases exists_twoGaussianWitness hn hr with ⟨g₀, hgc₀, hg₀⟩
  refine csInf_le_csInf ⟨(r ^ n)⁻¹, by rintro _ ⟨g, hg, rfl⟩; exact isCEAdmissible_ratio_ge hg⟩
    ⟨_, g₀, hgc₀, hg₀, rfl⟩ ?_
  rintro _ ⟨g, _, hg, rfl⟩
  exact ⟨g, hg, rfl⟩

lemma B_G_pos {n : ℕ} (hn : 1 ≤ n) {r : ℝ} (hr : 0 < r) : 0 < B_G n r :=
  lt_of_lt_of_le (by positivity) ((B_CE_ge_inv_pow hn hr).trans (B_CE_le_B_G hn hr))

/-! ### 3. Tonelli Integration-by-Parts Formula & Continuity of `laplaceReal` -/

/-- A measure on `ℝ` finite on every `Iic (k : ℝ)` is `SigmaFinite`. -/
lemma sigmaFinite_of_Iic_lt_top {μ : Measure ℝ} (hfin : ∀ k : ℕ, μ (Set.Iic (k : ℝ)) < ⊤) :
    SigmaFinite μ := by
  refine Measure.FiniteSpanningSetsIn.sigmaFinite (C := Set.univ)
    { set := fun k : ℕ => Set.Iic (k : ℝ)
      set_mem := fun _ => Set.mem_univ _
      finite := hfin
      spanning := by
        ext x; simp only [Set.mem_iUnion, Set.mem_Iic, Set.mem_univ, iff_true]
        exact ⟨Nat.ceil x, Nat.le_ceil x⟩ }

/-- `∫⁻ u in Ioi 0, indicator (Ici x) (ofReal (exp(-a u))) = ofReal (exp(-a x) / a)` for `x ≥ 0, a > 0`. -/
lemma lintegral_indicator_Ici_exp {x a : ℝ} (hx : 0 ≤ x) (ha : 0 < a) :
    ∫⁻ u : ℝ in Set.Ioi 0,
        (Set.Ici x).indicator (fun u => ENNReal.ofReal (Real.exp (-(a * u)))) u =
      ENNReal.ofReal (Real.exp (-(a * x)) / a) := by
  rw [MeasureTheory.lintegral_indicator measurableSet_Ici, Measure.restrict_restrict measurableSet_Ici]
  have hae : (Set.Ici x ∩ Set.Ioi (0 : ℝ) : Set ℝ) =ᵐ[volume] Set.Ioi x := by
    by_cases hx0 : x = 0
    · subst hx0
      have : Set.Ici (0 : ℝ) ∩ Set.Ioi (0 : ℝ) = Set.Ioi 0 := Set.inter_eq_right.mpr Set.Ioi_subset_Ici_self
      rw [this]
    · have hxp : 0 < x := lt_of_le_of_ne hx (Ne.symm hx0)
      have h1 : Set.Ici x ∩ Set.Ioi (0 : ℝ) = Set.Ici x :=
        Set.inter_eq_left.mpr fun y hy => lt_of_lt_of_le hxp hy
      rw [h1]
      exact MeasureTheory.Ioi_ae_eq_Ici.symm
  rw [Measure.restrict_congr_set hae]
  have hderiv : ∀ u ∈ Set.Ici x, HasDerivAt (fun u : ℝ => -Real.exp (-(a * u)) / a)
      (Real.exp (-(a * u))) u := fun u _ => by
    have h1 : HasDerivAt (fun u : ℝ => -(a * u)) (-a) u := by
      convert (hasDerivAt_id u).const_mul (-a) using 1
      · ext y; dsimp only [id]; ring
      · ring
    have h2 := (h1.exp.neg).div_const a
    refine h2.congr_deriv ?_; field_simp [ha.ne']
  have htop : Tendsto (fun u : ℝ => -Real.exp (-(a * u)) / a) atTop (𝓝 0) := by
    have h1 : Tendsto (fun u : ℝ => -(a * u)) atTop atBot :=
      tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop ha)
    have h2 : Tendsto (fun u : ℝ => -Real.exp (-(a * u)) / a) atTop (𝓝 (-0 / a)) :=
      ((Real.tendsto_exp_atBot.comp h1).neg).div_const a
    simpa using h2
  have hint : IntegrableOn (fun u : ℝ => Real.exp (-(a * u))) (Set.Ioi x) volume :=
    MeasureTheory.integrableOn_Ioi_deriv_of_nonneg' hderiv (fun u _ => (Real.exp_pos _).le) htop
  have hval : ∫ u in Set.Ioi x, Real.exp (-(a * u)) = Real.exp (-(a * x)) / a := by
    have := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint htop
    simpa [sub_neg_eq_add, zero_add, neg_div, neg_neg] using this
  rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint
    (Eventually.of_forall fun u => (Real.exp_pos _).le), hval]

/-- Master Tonelli identity for nonnegative measures supported on `[0, ∞)` (valid in `ℝ≥0∞`!). -/
lemma lintegral_exp_eq_mul_lintegral_Iic {μ : Measure ℝ} [SigmaFinite μ]
    (hsupp : μ (Set.Iio 0) = 0) {a : ℝ} (ha : 0 < a) :
    ∫⁻ x : ℝ, ENNReal.ofReal (Real.exp (-(a * x))) ∂μ =
      ENNReal.ofReal a * ∫⁻ u : ℝ in Set.Ioi 0, ENNReal.ofReal (Real.exp (-(a * u))) * μ (Set.Iic u) := by
  have hae : ∀ᵐ x ∂μ, (0 : ℝ) ≤ x := by
    rw [ae_iff]; exact measure_mono_null (fun x hx => not_le.mp hx) hsupp
  have hlhs : ∫⁻ x : ℝ, ENNReal.ofReal (Real.exp (-(a * x))) ∂μ =
      ∫⁻ x : ℝ, ENNReal.ofReal a *
        (∫⁻ u : ℝ in Set.Ioi 0,
          ({p : ℝ × ℝ | p.1 ≤ p.2}.indicator (fun p => ENNReal.ofReal (Real.exp (-(a * p.2)))) (x, u))) ∂μ := by
    refine lintegral_congr_ae (hae.mono fun x hx => ?_)
    have hind : (fun u : ℝ =>
        ({p : ℝ × ℝ | p.1 ≤ p.2}.indicator (fun p => ENNReal.ofReal (Real.exp (-(a * p.2)))) (x, u))) =
        (Set.Ici x).indicator (fun u => ENNReal.ofReal (Real.exp (-(a * u)))) := by
      ext u; by_cases hxu : x ≤ u <;> simp [Set.indicator, hxu]
    dsimp only
    rw [hind, lintegral_indicator_Ici_exp hx ha, ← ENNReal.ofReal_mul ha.le, mul_div_cancel₀ _ ha.ne']
  rw [hlhs, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  congr 1
  have hmeas : Measurable (fun p : ℝ × ℝ =>
      ({p : ℝ × ℝ | p.1 ≤ p.2}.indicator (fun p => ENNReal.ofReal (Real.exp (-(a * p.2)))) p)) := by
    refine Measurable.indicator ?_ ?_
    · exact ENNReal.continuous_ofReal.measurable.comp
        (Real.continuous_exp.measurable.comp (measurable_const.mul measurable_snd).neg)
    · exact isClosed_le continuous_fst continuous_snd |>.measurableSet
  rw [MeasureTheory.lintegral_lintegral_swap hmeas.aemeasurable]
  refine setLIntegral_congr_fun measurableSet_Ioi fun u _ => ?_
  have hind : (fun x : ℝ =>
      ({p : ℝ × ℝ | p.1 ≤ p.2}.indicator (fun p => ENNReal.ofReal (Real.exp (-(a * p.2)))) (x, u))) =
      (Set.Iic u).indicator (fun _ => ENNReal.ofReal (Real.exp (-(a * u)))) := by
    ext x; by_cases hxu : x ≤ u <;> simp [Set.indicator, hxu]
  rw [hind, lintegral_indicator measurableSet_Iic, lintegral_const, Measure.restrict_apply_univ]

/-- For a measure supported on `[0, ∞)` with `Integrable (exp(-m t x)) μ`:
1. `μ (Iic R) < ⊤` and `μ.real (Iic R) ≤ exp(m t max R 0) * laplaceReal m μ t`.
2. `laplaceReal m μ t = (m * t) * ∫ u in Ioi 0, exp(-(m * t * u)) * μ.real (Iic u)`. -/
lemma measure_Iic_bound_of_laplace {m t : ℝ} (hm : 0 < m) (ht : 0 < t) {μ : Measure ℝ}
    (_hsupp : μ (Set.Iio 0) = 0)
    (hint : Integrable (fun x : ℝ => Real.exp (-(m * t * x))) μ) (R : ℝ) :
    μ (Set.Iic R) < ⊤ ∧
    μ.real (Set.Iic R) ≤ Real.exp (m * t * max R 0) * laplaceReal m μ t := by
  have ha : 0 < m * t := mul_pos hm ht
  have hc : 0 < Real.exp (-(m * t * max R 0)) := Real.exp_pos _
  have hle_lint : ENNReal.ofReal (Real.exp (-(m * t * max R 0))) * μ (Set.Iic R) ≤
      ∫⁻ x : ℝ, ENNReal.ofReal (Real.exp (-(m * t * x))) ∂μ := by
    calc ENNReal.ofReal (Real.exp (-(m * t * max R 0))) * μ (Set.Iic R)
        = ∫⁻ _ in Set.Iic R, ENNReal.ofReal (Real.exp (-(m * t * max R 0))) ∂μ := by
            rw [lintegral_const, Measure.restrict_apply_univ]
      _ ≤ ∫⁻ x in Set.Iic R, ENNReal.ofReal (Real.exp (-(m * t * x))) ∂μ := by
            refine setLIntegral_mono' measurableSet_Iic fun x hx => ?_
            refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
            have hle : x ≤ max R 0 := le_trans hx (le_max_left R 0)
            nlinarith
      _ ≤ ∫⁻ x : ℝ, ENNReal.ofReal (Real.exp (-(m * t * x))) ∂μ :=
            setLIntegral_le_lintegral _ _
  have hlint_lt : ∫⁻ x : ℝ, ENNReal.ofReal (Real.exp (-(m * t * x))) ∂μ < ⊤ := by
    have := hint.2
    refine lt_of_eq_of_lt ?_ this
    refine lintegral_congr fun x => ?_
    rw [Real.enorm_eq_ofReal (Real.exp_pos _).le]
  have hfin : μ (Set.Iic R) < ⊤ := by
    by_contra htop
    rw [not_lt, top_le_iff] at htop
    rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hc).ne'] at hle_lint
    exact not_lt_of_ge hle_lint hlint_lt
  refine ⟨hfin, ?_⟩
  have hreal : Real.exp (-(m * t * max R 0)) * μ.real (Set.Iic R) ≤ laplaceReal m μ t := by
    have h1 := ENNReal.toReal_mono hlint_lt.ne hle_lint
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hc.le] at h1
    rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint
      (Eventually.of_forall fun _ => (Real.exp_pos _).le),
      ENNReal.toReal_ofReal (integral_nonneg fun _ => (Real.exp_pos _).le)] at h1
    exact h1
  have := mul_le_mul_of_nonneg_left hreal (Real.exp_pos (m * t * max R 0)).le
  rwa [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul] at this

lemma laplaceReal_eq_mul_integral_cdf {m t : ℝ} (hm : 0 < m) (ht : 0 < t) {μ : Measure ℝ}
    (hsupp : μ (Set.Iio 0) = 0)
    (hint : Integrable (fun x : ℝ => Real.exp (-(m * t * x))) μ) :
    laplaceReal m μ t =
      (m * t) * ∫ u : ℝ in Set.Ioi 0, Real.exp (-(m * t * u)) * μ.real (Set.Iic u) := by
  have ha : 0 < m * t := mul_pos hm ht
  have : SigmaFinite μ := sigmaFinite_of_Iic_lt_top fun k =>
    (measure_Iic_bound_of_laplace hm ht hsupp hint (k : ℝ)).1
  have hton := lintegral_exp_eq_mul_lintegral_Iic hsupp ha
  have hlint_eq : ∫⁻ x : ℝ, ENNReal.ofReal (Real.exp (-(m * t * x))) ∂μ =
      ENNReal.ofReal (laplaceReal m μ t) :=
    (MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint
      (Eventually.of_forall fun _ => (Real.exp_pos _).le)).symm
  have hrh_eq : ∫⁻ u : ℝ in Set.Ioi 0, ENNReal.ofReal (Real.exp (-(m * t * u))) * μ (Set.Iic u) =
      ∫⁻ u : ℝ in Set.Ioi 0, ENNReal.ofReal (Real.exp (-(m * t * u)) * μ.real (Set.Iic u)) := by
    refine setLIntegral_congr_fun measurableSet_Ioi fun u _ => ?_
    have hfin := (measure_Iic_bound_of_laplace hm ht hsupp hint u).1
    rw [ENNReal.ofReal_mul (Real.exp_pos _).le, Measure.real, ENNReal.ofReal_toReal hfin.ne]
  rw [hlint_eq, hrh_eq] at hton
  have hrh_lt : ∫⁻ u : ℝ in Set.Ioi 0, ENNReal.ofReal (Real.exp (-(m * t * u)) * μ.real (Set.Iic u)) < ⊤ := by
    by_contra htop
    rw [not_lt, top_le_iff] at htop
    rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr ha).ne'] at hton
    exact ENNReal.ofReal_ne_top hton
  have hmeas_cdf : Measurable (fun u : ℝ => μ.real (Set.Iic u)) :=
    (Monotone.measurable fun u v huv =>
      MeasureTheory.measureReal_mono (Set.Iic_subset_Iic.mpr huv)
        (measure_Iic_bound_of_laplace hm ht hsupp hint v).1.ne)
  have hint_rhs : IntegrableOn (fun u : ℝ => Real.exp (-(m * t * u)) * μ.real (Set.Iic u)) (Set.Ioi 0) volume := by
    refine ⟨((Real.continuous_exp.measurable.comp (measurable_const.mul measurable_id).neg).mul
      hmeas_cdf).aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    refine lt_of_eq_of_lt ?_ hrh_lt
    refine setLIntegral_congr_fun measurableSet_Ioi fun u _ => ?_
    exact Real.enorm_eq_ofReal (mul_nonneg (Real.exp_pos _).le MeasureTheory.measureReal_nonneg)
  rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint_rhs
    (Eventually.of_forall fun u => mul_nonneg (Real.exp_pos _).le MeasureTheory.measureReal_nonneg),
    ← ENNReal.ofReal_mul ha.le] at hton
  have h1 := congrArg ENNReal.toReal hton
  unfold laplaceReal at h1 ⊢
  rw [ENNReal.toReal_ofReal (integral_nonneg fun _ => (Real.exp_pos _).le),
    ENNReal.toReal_ofReal (mul_nonneg ha.le (integral_nonneg fun _ => mul_nonneg (Real.exp_pos _).le
      MeasureTheory.measureReal_nonneg))] at h1
  exact h1

/-- Converse: if `μ (Iio 0) = 0`, `μ (Iic u) < ⊤` for all `u`, and `μ.real (Iic u) ≤ C * exp(m t' u)`
for some `0 < t' < t`, then `Integrable (exp(-m t x)) μ` and the Tonelli formula holds! -/
lemma integrable_exp_of_cdf_bound {m t t' C : ℝ} (hm : 0 < m) (ht' : 0 < t') (hlt : t' < t) (hC : 0 ≤ C)
    {μ : Measure ℝ} (hsupp : μ (Set.Iio 0) = 0)
    (hfin : ∀ u : ℝ, μ (Set.Iic u) < ⊤)
    (hcdf : ∀ u : ℝ, 0 < u → μ.real (Set.Iic u) ≤ C * Real.exp (m * t' * u)) :
    Integrable (fun x : ℝ => Real.exp (-(m * t * x))) μ := by
  have ht : 0 < t := lt_trans ht' hlt
  have ha : 0 < m * t := mul_pos hm ht
  have : SigmaFinite μ := sigmaFinite_of_Iic_lt_top fun k => hfin (k : ℝ)
  refine ⟨(Real.continuous_exp.comp (continuous_const.mul continuous_id).neg).aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral]
  have hnorm_eq : ∫⁻ x : ℝ, ‖Real.exp (-(m * t * x))‖ₑ ∂μ =
      ∫⁻ x : ℝ, ENNReal.ofReal (Real.exp (-(m * t * x))) ∂μ :=
    lintegral_congr fun _ => Real.enorm_eq_ofReal (Real.exp_pos _).le
  rw [hnorm_eq, lintegral_exp_eq_mul_lintegral_Iic hsupp ha]
  refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_
  have hdom : ∀ u ∈ Set.Ioi (0 : ℝ),
      ENNReal.ofReal (Real.exp (-(m * t * u))) * μ (Set.Iic u) ≤
        ENNReal.ofReal (C * Real.exp (-(m * (t - t') * u))) := by
    intro u hu
    rw [← ENNReal.ofReal_toReal (hfin u).ne, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
    refine ENNReal.ofReal_le_ofReal ?_
    calc Real.exp (-(m * t * u)) * μ.real (Set.Iic u)
        ≤ Real.exp (-(m * t * u)) * (C * Real.exp (m * t' * u)) :=
          mul_le_mul_of_nonneg_left (hcdf u hu) (Real.exp_pos _).le
      _ = C * Real.exp (-(m * (t - t') * u)) := by
          rw [mul_left_comm, ← Real.exp_add]; congr 2; ring
  have hlt_int : ∫⁻ u : ℝ in Set.Ioi 0, ENNReal.ofReal (C * Real.exp (-(m * (t - t') * u))) < ⊤ := by
    have hdiff : 0 < m * (t - t') := mul_pos hm (by linarith)
    have h1 := lintegral_indicator_Ici_exp (x := 0) le_rfl hdiff
    have heq : ∫⁻ u : ℝ in Set.Ioi 0, ENNReal.ofReal (Real.exp (-(m * (t - t') * u))) =
        ENNReal.ofReal (Real.exp (-(m * (t - t') * 0)) / (m * (t - t'))) := by
      rw [← h1]
      refine setLIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
      rw [Set.indicator_of_mem (show u ∈ Set.Ici (0 : ℝ) from le_of_lt hu)]
    calc ∫⁻ u : ℝ in Set.Ioi 0, ENNReal.ofReal (C * Real.exp (-(m * (t - t') * u)))
        = ENNReal.ofReal C * ∫⁻ u : ℝ in Set.Ioi 0, ENNReal.ofReal (Real.exp (-(m * (t - t') * u))) := by
            rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
            refine setLIntegral_congr_fun measurableSet_Ioi fun u _ => ?_
            rw [ENNReal.ofReal_mul hC]
      _ = ENNReal.ofReal C * ENNReal.ofReal (Real.exp (-(m * (t - t') * 0)) / (m * (t - t'))) := by rw [heq]
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
  exact lt_of_le_of_lt (setLIntegral_mono' measurableSet_Ioi hdom) hlt_int

/-- Continuity of `t ↦ laplaceReal m μ t` on `(0, ∞)`. -/
lemma continuousOn_laplaceReal {m : ℝ} (hm : 0 < m) {μ : Measure ℝ} (hsupp : μ (Set.Iio 0) = 0)
    (hint : ∀ t : ℝ, 0 < t → Integrable (fun x : ℝ => Real.exp (-(m * t * x))) μ) :
    ContinuousOn (laplaceReal m μ) (Set.Ioi 0) := by
  intro t₀ ht₀
  refine ContinuousAt.continuousWithinAt ?_
  have ht0_half : 0 < t₀ / 2 := half_pos ht₀
  have hae : ∀ᵐ x ∂μ, (0 : ℝ) ≤ x := by
    rw [ae_iff]; exact measure_mono_null (fun x hx => not_le.mp hx) hsupp
  refine MeasureTheory.continuousAt_of_dominated (bound := fun x => Real.exp (-(m * (t₀ / 2) * x))) ?_ ?_ ?_ ?_
  · exact Filter.Eventually.of_forall fun t =>
      (Real.continuous_exp.comp (continuous_const.mul continuous_id).neg).aestronglyMeasurable
  · filter_upwards [Ioi_mem_nhds (half_lt_self ht₀)] with t ht
    filter_upwards [hae] with x hx
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    refine Real.exp_le_exp.mpr ?_
    have hmul : m * (t₀ / 2) * x ≤ m * t * x :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht.le hm.le) hx
    linarith
  · exact hint (t₀ / 2) ht0_half
  · exact Filter.Eventually.of_forall fun x =>
      (Real.continuous_exp.comp ((continuous_const.mul continuous_id).mul continuous_const).neg).continuousAt

/-! ### 4. Helly Selection Theorem for Uniformly Laplace-Controlled Measures -/

/-- Standard Cantor diagonal extraction on a countable family of bounded real sequences. -/
lemma diagonal_subseq_rat (F : ℕ → ℚ → ℝ)
    (hbdd : ∀ q : ℚ, ∃ B : ℝ, 0 ≤ B ∧ ∀ k : ℕ, F k q ∈ Set.Icc 0 B) :
    ∃ (ψ : ℕ → ℕ) (L : ℚ → ℝ), StrictMono ψ ∧
      ∀ q : ℚ, Tendsto (fun j : ℕ => F (ψ j) q) atTop (𝓝 (L q)) := by
  rcases exists_surjective_nat ℚ with ⟨e, he⟩
  -- Step function: given `φ : ℕ → ℕ` strictly mono and `j : ℕ`, extract a strictly mono `σ`
  -- such that `F (φ (σ i)) (e j)` converges!
  have hstep : ∀ (j : ℕ) (φ : ℕ → ℕ), StrictMono φ →
      ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ l : ℝ, Tendsto (fun i : ℕ => F (φ (σ i)) (e j)) atTop (𝓝 l) := by
    intro j φ _
    rcases hbdd (e j) with ⟨B, _, hB⟩
    rcases isCompact_Icc.tendsto_subseq (fun i => hB (φ i)) with ⟨l, _, σ, hσ, hlim⟩
    exact ⟨σ, hσ, l, hlim⟩
  -- Build nested sequence `nest : ℕ → {φ : ℕ → ℕ // StrictMono φ}` by recursion:
  let nextStep (j : ℕ) (p : {φ : ℕ → ℕ // StrictMono φ}) :
      {q : {φ : ℕ → ℕ // StrictMono φ} // ∃ σ : ℕ → ℕ, StrictMono σ ∧ q.1 = p.1 ∘ σ ∧
        ∃ l : ℝ, Tendsto (fun i => F (q.1 i) (e (j + 1))) atTop (𝓝 l)} :=
    let h := hstep (j + 1) p.1 p.2
    ⟨⟨p.1 ∘ h.choose, p.2.comp h.choose_spec.1⟩,
      ⟨h.choose, h.choose_spec.1, rfl, h.choose_spec.2⟩⟩
  let base : {φ : ℕ → ℕ // StrictMono φ} :=
    let h := hstep 0 id strictMono_id
    ⟨h.choose, h.choose_spec.1⟩
  have hbase_conv : ∃ l : ℝ, Tendsto (fun i => F (base.1 i) (e 0)) atTop (𝓝 l) :=
    (hstep 0 id strictMono_id).choose_spec.2
  let nest : ℕ → {φ : ℕ → ℕ // StrictMono φ} :=
    Nat.rec base (fun j p => (nextStep j p).1)
  have hnest_conv : ∀ j : ℕ, ∃ l : ℝ, Tendsto (fun i => F ((nest j).1 i) (e j)) atTop (𝓝 l) := by
    intro j
    cases j with
    | zero => exact hbase_conv
    | succ j => exact (nextStep j (nest j)).2.choose_spec.2.2
  have hnest_sub : ∀ (j d : ℕ), ∃ τ : ℕ → ℕ, StrictMono τ ∧ (nest (j + d)).1 = (nest j).1 ∘ τ := by
    intro j d
    induction d with
    | zero => exact ⟨id, strictMono_id, rfl⟩
    | succ d ih =>
        rcases ih with ⟨τ₁, hτ₁, heq₁⟩
        rcases (nextStep (j + d) (nest (j + d))).2 with ⟨σ, hσ, heq₂, _⟩
        refine ⟨τ₁ ∘ σ, hτ₁.comp hσ, ?_⟩
        change (nextStep (j + d) (nest (j + d))).1.1 = (nest j).1 ∘ (τ₁ ∘ σ)
        rw [heq₂, heq₁]; rfl
  let ψ : ℕ → ℕ := fun n => (nest n).1 n
  have hψ_mono : StrictMono ψ := by
    intro m n hmn
    have heq_n : n = m + (n - m) := (Nat.add_sub_cancel' hmn.le).symm
    rcases hnest_sub m (n - m) with ⟨τ, hτ, hcomp⟩
    dsimp only [ψ]
    rw [heq_n, hcomp, Function.comp_apply]
    have hτ_ge : m + (n - m) ≤ τ (m + (n - m)) := hτ.id_le _
    exact (nest m).2 (by omega)
  choose L_nat hL_nat using hnest_conv
  refine ⟨ψ, fun q => L_nat (he q).choose, hψ_mono, fun q => ?_⟩
  let j := (he q).choose
  have hej : e j = q := (he q).choose_spec
  change Tendsto (fun n : ℕ => F (ψ n) q) atTop (𝓝 (L_nat j))
  rw [← hej]
  have hshift : Tendsto (fun k : ℕ => F (ψ (k + j)) (e j)) atTop (𝓝 (L_nat j)) := by
    have hidx : ∀ k : ℕ, ∃ m : ℕ, k + j ≤ m ∧ ψ (k + j) = (nest j).1 m := by
      intro k
      rcases hnest_sub j k with ⟨τ, hτ, hcomp⟩
      refine ⟨τ (k + j), hτ.id_le (k + j), ?_⟩
      dsimp only [ψ]; rw [add_comm k j, hcomp]; rfl
    choose g hg_ge hg_eq using hidx
    have hg_top : Tendsto g atTop atTop :=
      Filter.tendsto_atTop_atTop.mpr fun b => ⟨b, fun k hk => le_trans hk (le_trans (Nat.le_add_right k j) (hg_ge k))⟩
    have hlim := (hL_nat j).comp hg_top
    refine hlim.congr fun k => ?_
    simp [hg_eq k]
  exact (tendsto_add_atTop_iff_nat j).mp hshift

/-- Helly selection theorem for nonnegative measures supported on `[c, ∞)` (`c ≥ 0`) with
uniform Laplace bounds on `(0, ∞)`. -/
lemma helly_laplace_subseq {m c : ℝ} (hm : 0 < m) (hc : 0 ≤ c) (μ : ℕ → Measure ℝ)
    (hsupp : ∀ k : ℕ, μ k (Set.Iio c) = 0)
    (hint : ∀ k : ℕ, ∀ t : ℝ, 0 < t → Integrable (fun x : ℝ => Real.exp (-(m * t * x))) (μ k))
    (hub : ∀ t : ℝ, 0 < t → ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℕ, laplaceReal m (μ k) t ≤ C) :
    ∃ (ψ : ℕ → ℕ) (μ_lim : Measure ℝ), StrictMono ψ ∧
      μ_lim (Set.Iio c) = 0 ∧
      (∀ t : ℝ, 0 < t → Integrable (fun x : ℝ => Real.exp (-(m * t * x))) μ_lim) ∧
      (∀ t : ℝ, 0 < t → Tendsto (fun j : ℕ => laplaceReal m (μ (ψ j)) t) atTop (𝓝 (laplaceReal m μ_lim t))) := by
  have hsupp0 : ∀ k : ℕ, μ k (Set.Iio 0) = 0 := fun k =>
    measure_mono_null (Set.Iio_subset_Iio hc) (hsupp k)
  let F : ℕ → ℝ → ℝ := fun k x => (μ k).real (Set.Iic x)
  have hF_fin : ∀ k : ℕ, ∀ x : ℝ, μ k (Set.Iic x) < ⊤ := fun k x =>
    (measure_Iic_bound_of_laplace hm one_pos (hsupp0 k) (hint k 1 one_pos) x).1
  have hF_mono : ∀ k : ℕ, Monotone (F k) := fun k x y hxy =>
    MeasureTheory.measureReal_mono (Set.Iic_subset_Iic.mpr hxy) (hF_fin k y).ne
  have hF_zero : ∀ k : ℕ, ∀ x : ℝ, x < c → F k x = 0 := fun k x hx => by
    dsimp only [F, Measure.real]
    rw [measure_mono_null (Set.Iic_subset_Iio.mpr hx) (hsupp k), ENNReal.toReal_zero]
  have hF_ub : ∀ t : ℝ, 0 < t → ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℕ, ∀ x : ℝ,
      F k x ≤ C * Real.exp (m * t * max x 0) := by
    intro t ht
    rcases hub t ht with ⟨C, hC, hC_ub⟩
    refine ⟨C, hC, fun k x => ?_⟩
    have hb := (measure_Iic_bound_of_laplace hm ht (hsupp0 k) (hint k t ht) x).2
    calc F k x ≤ Real.exp (m * t * max x 0) * laplaceReal m (μ k) t := hb
      _ ≤ Real.exp (m * t * max x 0) * C := mul_le_mul_of_nonneg_left (hC_ub k) (Real.exp_pos _).le
      _ = C * Real.exp (m * t * max x 0) := mul_comm _ _
  -- Apply Cantor diagonal extraction on `ℚ`:
  have hrat_bdd : ∀ q : ℚ, ∃ B : ℝ, 0 ≤ B ∧ ∀ k : ℕ, F k (q : ℝ) ∈ Set.Icc 0 B := by
    intro q
    rcases hF_ub 1 one_pos with ⟨C, hC, hCub⟩
    exact ⟨C * Real.exp (m * 1 * max (q : ℝ) 0), by positivity,
      fun k => ⟨MeasureTheory.measureReal_nonneg, hCub k (q : ℝ)⟩⟩
  rcases diagonal_subseq_rat (fun k q => F k (q : ℝ)) hrat_bdd with ⟨ψ, L, hψ_mono, hL_lim⟩
  have hL_nonneg : ∀ q : ℚ, 0 ≤ L q := fun q =>
    ge_of_tendsto' (hL_lim q) fun _ => MeasureTheory.measureReal_nonneg
  have hL_mono : Monotone L := fun q₁ q₂ hq =>
    le_of_tendsto_of_tendsto (hL_lim q₁) (hL_lim q₂)
      (Eventually.of_forall fun j => hF_mono (ψ j) (Rat.cast_le.mpr hq))
  have hL_zero : ∀ q : ℚ, (q : ℝ) < c → L q = 0 := fun q hq => by
    have hconst : (fun j : ℕ => F (ψ j) (q : ℝ)) = fun _ => 0 := funext fun j => hF_zero (ψ j) q hq
    have hq_lim := hL_lim q
    rw [hconst] at hq_lim
    exact tendsto_nhds_unique hq_lim tendsto_const_nhds
  -- Right-continuous regularization `G(x) = inf_{q : ℚ, x < q} L q`:
  let G : ℝ → ℝ := fun x => sInf {y : ℝ | ∃ q : ℚ, x < (q : ℝ) ∧ y = L q}
  have hG_ne : ∀ x : ℝ, {y : ℝ | ∃ q : ℚ, x < (q : ℝ) ∧ y = L q}.Nonempty := fun x => by
    rcases exists_rat_gt x with ⟨q, hq⟩
    exact ⟨L q, q, hq, rfl⟩
  have hG_bdd : ∀ x : ℝ, BddBelow {y : ℝ | ∃ q : ℚ, x < (q : ℝ) ∧ y = L q} := fun _ =>
    ⟨0, by rintro _ ⟨q, _, rfl⟩; exact hL_nonneg q⟩
  have hG_nonneg : ∀ x : ℝ, 0 ≤ G x := fun x =>
    le_csInf (hG_ne x) (by rintro _ ⟨q, _, rfl⟩; exact hL_nonneg q)
  have hG_le_L : ∀ (x : ℝ) (q : ℚ), x < (q : ℝ) → G x ≤ L q := fun x q hq =>
    csInf_le (hG_bdd x) ⟨q, hq, rfl⟩
  have hL_le_G : ∀ (q : ℚ) (x : ℝ), (q : ℝ) ≤ x → L q ≤ G x := fun q x hqx =>
    le_csInf (hG_ne x) (by
      rintro _ ⟨r, hxr, rfl⟩
      exact hL_mono (Rat.cast_le.mp (le_trans hqx hxr.le)))
  have hG_mono : Monotone G := fun x y hxy =>
    le_csInf (hG_ne y) (by
      rintro _ ⟨q, hyq, rfl⟩
      exact hG_le_L x q (lt_of_le_of_lt hxy hyq))
  have hG_zero : ∀ x : ℝ, x < c → G x = 0 := fun x hx => by
    rcases exists_rat_btwn hx with ⟨q, hxq, hqc⟩
    exact le_antisymm ((hG_le_L x q hxq).trans (by rw [hL_zero q hqc])) (hG_nonneg x)
  have hG_right : ∀ x : ℝ, ContinuousWithinAt G (Set.Ici x) x := by
    intro x
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    rcases exists_lt_of_csInf_lt (hG_ne x) (show G x < G x + ε by linarith) with ⟨_, ⟨q, hxq, rfl⟩, hLq⟩
    refine ⟨(q : ℝ) - x, by linarith, fun y hy hdist => ?_⟩
    have hyx : x ≤ y := hy
    have hxy_lt : y < (q : ℝ) := by
      have h1 : |y - x| < (q : ℝ) - x := by simpa [Real.dist_eq] using hdist
      linarith [(abs_lt.mp h1).2]
    have hG_ge : G x ≤ G y := hG_mono hyx
    have hG_le : G y ≤ L q := hG_le_L y q hxy_lt
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hG_ge)]
    linarith
  let S : StieltjesFunction ℝ := ⟨G, hG_mono, hG_right⟩
  let μ_lim : Measure ℝ := S.measure
  have hG_bot : Tendsto S atBot (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.eventually_lt_atBot c] with x hx
    exact (hG_zero x hx).symm
  have hμ_Iic : ∀ x : ℝ, μ_lim (Set.Iic x) = ENNReal.ofReal (G x) := fun x => by
    simpa [μ_lim, S] using S.measure_Iic hG_bot x
  have hμ_Iic_fin : ∀ x : ℝ, μ_lim (Set.Iic x) < ⊤ := fun x => by
    rw [hμ_Iic x]; exact ENNReal.ofReal_lt_top
  have hμ_Iic_real : ∀ x : ℝ, μ_lim.real (Set.Iic x) = G x := fun x => by
    rw [Measure.real, hμ_Iic x, ENNReal.toReal_ofReal (hG_nonneg x)]
  have hμ_supp : μ_lim (Set.Iio c) = 0 := by
    have hleft : Function.leftLim S c = 0 := by
      have h1 : Tendsto S (𝓝[<] c) (𝓝 0) := by
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with x hx
        exact (hG_zero x hx).symm
      exact tendsto_nhds_unique (S.mono.tendsto_leftLim c) h1
    simpa [μ_lim, hleft] using S.measure_Iio hG_bot c
  have hμ_supp0 : μ_lim (Set.Iio 0) = 0 :=
    measure_mono_null (Set.Iio_subset_Iio hc) hμ_supp
  -- Uniform exponential bound for `G`:
  have hG_ub : ∀ t : ℝ, 0 < t → ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 0 < x →
      G x ≤ C * Real.exp (m * t * x) := by
    intro t ht
    rcases hF_ub t ht with ⟨C, hC, hCub⟩
    refine ⟨C, hC, fun x hx => ?_⟩
    have hL_ub : ∀ q : ℚ, x < (q : ℝ) → L q ≤ C * Real.exp (m * t * (q : ℝ)) := fun q hxq => by
      have hq_pos : 0 < (q : ℝ) := lt_trans hx hxq
      refine le_of_tendsto (hL_lim q) (Eventually.of_forall fun j => ?_)
      simpa [max_eq_left hq_pos.le] using hCub (ψ j) (q : ℝ)
    -- Take rationals `q_n ↓ x`:
    have hle_all : ∀ ε : ℝ, 0 < ε → G x ≤ C * Real.exp (m * t * (x + ε)) := fun ε hε => by
      rcases exists_rat_btwn (show x < x + ε by linarith) with ⟨q, hxq, hqxe⟩
      calc G x ≤ L q := hG_le_L x q hxq
        _ ≤ C * Real.exp (m * t * (q : ℝ)) := hL_ub q hxq
        _ ≤ C * Real.exp (m * t * (x + ε)) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hqxe.le (mul_pos hm ht).le)) hC
    have hlim_rhs : Tendsto (fun n : ℕ => C * Real.exp (m * t * (x + 1 / ((n : ℝ) + 1))))
        atTop (𝓝 (C * Real.exp (m * t * x))) := by
      have h1 : Tendsto (fun n : ℕ => x + 1 / ((n : ℝ) + 1)) atTop (𝓝 (x + 0)) :=
        tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat)
      rw [add_zero] at h1
      exact tendsto_const_nhds.mul (Real.continuous_exp.continuousAt.tendsto.comp (tendsto_const_nhds.mul h1))
    exact ge_of_tendsto hlim_rhs (Eventually.of_forall fun n => hle_all (1 / ((n : ℝ) + 1)) (by positivity))
  -- Pointwise convergence `F (ψ j) u → G u` at every continuity point of `G`, hence a.e.:
  have hconv_ae : ∀ᵐ u ∂volume, Tendsto (fun j : ℕ => F (ψ j) u) atTop (𝓝 (G u)) := by
    have hnull : volume {u : ℝ | ¬ContinuousAt G u} = 0 :=
      (hG_mono.countable_not_continuousAt).measure_zero volume
    have hae_cont : ∀ᵐ u ∂volume, ContinuousAt G u := by
      rw [ae_iff]; exact hnull
    refine hae_cont.mono fun u hu => ?_
    rw [Metric.tendsto_atTop]
    intro ε hε
    rcases Metric.continuousAt_iff.mp hu ε hε with ⟨δ, hδ, hG_close⟩
    rcases exists_rat_btwn (show u - δ < u by linarith) with ⟨q₁, hq₁_lo, hq₁_hi⟩
    rcases exists_rat_btwn (show u < u + δ by linarith) with ⟨q₂, hq₂_lo, hq₂_hi⟩
    have hG_q1 : G (u - δ / 2) ≤ L q₁ ∨ True := Or.inr trivial
    -- Pick `q₁` in `(u - δ, u)` and `q₂` in `(u, u + δ)`, and pick `u₁ ∈ (u - δ, q₁)`:
    rcases exists_rat_btwn hq₁_lo with ⟨r₁, hr₁_lo, hr₁_hi⟩
    have hLr1_ge : G (u - δ) ≤ L q₁ := by
      -- Since `u - δ < q₁`, `G (u - δ) ≤ L q₁` directly!
      exact hG_le_L (u - δ) q₁ hq₁_lo
    have hLq2_le : L q₂ ≤ G (u + δ) := hL_le_G q₂ (u + δ) hq₂_hi.le
    -- Wait: we need `G (u - δ / 2)` inside `B(u, δ)`! Choose `q₁ ∈ (u - δ / 2, u)` and `q₂ ∈ (u, u + δ / 2)`!
    rcases exists_rat_btwn (show u - δ / 2 < u by linarith) with ⟨p₁, hp₁_lo, hp₁_hi⟩
    rcases exists_rat_btwn (show u < u + δ / 2 by linarith) with ⟨p₂, hp₂_lo, hp₂_hi⟩
    have hG_lo : G u - ε < L p₁ := by
      have h1 : |G (u - δ / 2) - G u| < ε := by
        simpa [Real.dist_eq] using hG_close (show dist (u - δ / 2) u < δ by
          rw [Real.dist_eq, show u - δ / 2 - u = -(δ / 2) by ring, abs_neg, abs_of_pos (half_pos hδ)]
          linarith)
      have h2 : G (u - δ / 2) ≤ L p₁ := hG_le_L (u - δ / 2) p₁ hp₁_lo
      linarith [(abs_lt.mp h1).1]
    have hG_hi : L p₂ < G u + ε := by
      have h1 : |G (u + δ / 2) - G u| < ε := by
        simpa [Real.dist_eq] using hG_close (show dist (u + δ / 2) u < δ by
          rw [Real.dist_eq, show u + δ / 2 - u = δ / 2 by ring, abs_of_pos (half_pos hδ)]
          linarith)
      have h2 : L p₂ ≤ G (u + δ / 2) := hL_le_G p₂ (u + δ / 2) hp₂_hi.le
      linarith [(abs_lt.mp h1).2]
    rcases Metric.tendsto_atTop.mp (hL_lim p₁) (L p₁ - (G u - ε)) (by linarith) with ⟨N₁, hN₁⟩
    rcases Metric.tendsto_atTop.mp (hL_lim p₂) (G u + ε - L p₂) (by linarith) with ⟨N₂, hN₂⟩
    refine ⟨max N₁ N₂, fun j hj => ?_⟩
    have h1 := hN₁ j (le_trans (le_max_left _ _) hj)
    have h2 := hN₂ j (le_trans (le_max_right _ _) hj)
    rw [Real.dist_eq] at h1 h2 ⊢
    have hF1 : F (ψ j) (p₁ : ℝ) ≤ F (ψ j) u := hF_mono (ψ j) hp₁_hi.le
    have hF2 : F (ψ j) u ≤ F (ψ j) (p₂ : ℝ) := hF_mono (ψ j) hp₂_lo.le
    exact abs_lt.mpr ⟨by linarith [(abs_lt.mp h1).1], by linarith [(abs_lt.mp h2).2]⟩
  -- Prove integrability for `μ_lim` and convergence of `laplaceReal m (μ (ψ j)) t → laplaceReal m μ_lim t`:
  have hμ_int : ∀ t : ℝ, 0 < t → Integrable (fun x : ℝ => Real.exp (-(m * t * x))) μ_lim := fun t ht => by
    rcases hG_ub (t / 2) (half_pos ht) with ⟨C, hC, hCub⟩
    refine integrable_exp_of_cdf_bound hm (half_pos ht) (half_lt_self ht) hC hμ_supp0 hμ_Iic_fin ?_
    intro u hu; rw [hμ_Iic_real u]; exact hCub u hu
  refine ⟨ψ, μ_lim, hψ_mono, hμ_supp, hμ_int, fun t ht => ?_⟩
  have hton_k : ∀ j : ℕ, laplaceReal m (μ (ψ j)) t =
      (m * t) * ∫ u : ℝ in Set.Ioi 0, Real.exp (-(m * t * u)) * F (ψ j) u := fun j =>
    laplaceReal_eq_mul_integral_cdf hm ht (hsupp0 (ψ j)) (hint (ψ j) t ht)
  have hton_lim : laplaceReal m μ_lim t =
      (m * t) * ∫ u : ℝ in Set.Ioi 0, Real.exp (-(m * t * u)) * G u := by
    have := laplaceReal_eq_mul_integral_cdf hm ht hμ_supp0 (hμ_int t ht)
    simpa only [hμ_Iic_real] using this
  simp_rw [hton_k, hton_lim]
  refine Tendsto.const_mul (m * t) ?_
  -- Apply dominated convergence on `volume.restrict (Set.Ioi 0)` using `t' = t / 2`!
  rcases hF_ub (t / 2) (half_pos ht) with ⟨C, hC, hCub⟩
  have hbound_int : IntegrableOn (fun u : ℝ => C * Real.exp (-(m * (t / 2) * u))) (Set.Ioi 0) volume := by
    have hderiv : ∀ u ∈ Set.Ici (0 : ℝ), HasDerivAt
        (fun u : ℝ => -Real.exp (-(m * (t / 2) * u)) / (m * (t / 2)))
        (Real.exp (-(m * (t / 2) * u))) u := fun u _ => by
      have h1 : HasDerivAt (fun u : ℝ => -(m * (t / 2) * u)) (-(m * (t / 2))) u := by
        convert (hasDerivAt_id u).const_mul (-(m * (t / 2))) using 1
        · ext y; dsimp only [id]; ring
        · ring
      refine ((h1.exp.neg).div_const (m * (t / 2))).congr_deriv ?_
      have hpos : 0 < m * (t / 2) := by positivity
      field_simp [hpos.ne']
    have htop : Tendsto (fun u : ℝ => -Real.exp (-(m * (t / 2) * u)) / (m * (t / 2))) atTop (𝓝 0) := by
      have h1 : Tendsto (fun u : ℝ => -(m * (t / 2) * u)) atTop atBot :=
        tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop (by positivity))
      simpa using ((Real.tendsto_exp_atBot.comp h1).neg).div_const (m * (t / 2))
    exact (MeasureTheory.integrableOn_Ioi_deriv_of_nonneg' hderiv
      (fun _ _ => (Real.exp_pos _).le) htop).const_mul C
  refine MeasureTheory.tendsto_integral_of_dominated_convergence
    (bound := fun u : ℝ => C * Real.exp (-(m * (t / 2) * u))) ?_ hbound_int ?_ ?_
  · intro j
    exact ((Real.continuous_exp.measurable.comp (measurable_const.mul measurable_id).neg).mul
      (hF_mono (ψ j)).measurable).aestronglyMeasurable
  · intro j
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le MeasureTheory.measureReal_nonneg)]
    have h1 : F (ψ j) u ≤ C * Real.exp (m * (t / 2) * u) := by
      simpa [max_eq_left hu.le] using hCub (ψ j) u
    calc Real.exp (-(m * t * u)) * F (ψ j) u
        ≤ Real.exp (-(m * t * u)) * (C * Real.exp (m * (t / 2) * u)) :=
          mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
      _ = C * Real.exp (-(m * (t / 2) * u)) := by
          rw [mul_left_comm, ← Real.exp_add]; congr 2; ring
  · filter_upwards [ae_restrict_of_ae hconv_ae] with u hu
    exact tendsto_const_nhds.mul hu

/-! ### 5. Lemma 1: Closed Cone of Laplace Data (Section 9) -/

/-- **Lemma 1 (Section 9)**: For `n ≥ 1`, `r > 0`, `m = n / 2`, `q = π r² / m`, and `0 < β < B_G n r`,
there exist nonnegative measures `μ, σ` supported on `[q, ∞)` and `[0, ∞)` with finite positive-argument
Laplace transforms satisfying eq. (49) for all `t > 0`. -/
theorem closed_cone_laplace_data {n : ℕ} (hn : 1 ≤ n) {r β : ℝ} (hr : 0 < r)
    (hβ0 : 0 < β) (hβlt : β < B_G n r) :
    let m : ℝ := (n : ℝ) / 2
    let q : ℝ := Real.pi * r ^ 2 / m
    ∃ (μ σ : Measure ℝ),
      μ (Set.Iio q) = 0 ∧
      σ (Set.Iio 0) = 0 ∧
      (∀ t : ℝ, 0 < t → Integrable (fun x : ℝ => Real.exp (-(m * t * x))) μ) ∧
      (∀ t : ℝ, 0 < t → Integrable (fun x : ℝ => Real.exp (-(m * t * x))) σ) ∧
      (∀ t : ℝ, 0 < t →
        1 + laplaceReal m μ t = t ^ (-m) * (β + laplaceReal m σ (1 / t))) := by
  intro m q
  have hm : 0 < m := by dsimp only [m]; positivity
  have hq : 0 < q := by dsimp only [q]; positivity
  let Qpos := {t : ℚ // (0 : ℚ) < t}
  let qR : Qpos → ℝ := fun t => (t.1 : ℝ)
  have hqR_pos : ∀ t : Qpos, 0 < qR t := fun t => Rat.cast_pos.mpr t.2
  -- Define the convex cone `K ⊆ (Qpos → ℝ)`:
  let K : Set (Qpos → ℝ) :=
    {V : Qpos → ℝ | ∃ (μ σ : Measure ℝ),
      μ (Set.Iio q) = 0 ∧
      σ (Set.Iio 0) = 0 ∧
      (∀ t : ℝ, 0 < t → Integrable (fun x : ℝ => Real.exp (-(m * t * x))) μ) ∧
      (∀ t : ℝ, 0 < t → Integrable (fun x : ℝ => Real.exp (-(m * t * x))) σ) ∧
      ∀ t : Qpos, V t = (qR t) ^ (-m) * laplaceReal m σ (1 / qR t) - laplaceReal m μ (qR t)}
  have hK_zero : (0 : Qpos → ℝ) ∈ K := by
    refine ⟨0, 0, by simp, by simp, fun _ _ => integrable_zero_measure, fun _ _ => integrable_zero_measure,
      fun t => by simp [laplaceReal]⟩
  have hK_smul : ∀ {c : ℝ}, 0 ≤ c → ∀ {V : Qpos → ℝ}, V ∈ K → c • V ∈ K := by
    intro c hc V hV
    rcases hV with ⟨μ, σ, hμs, hσs, hμi, hσi, hVeq⟩
    refine ⟨ENNReal.ofReal c • μ, ENNReal.ofReal c • σ,
      by simp [Measure.smul_apply, hμs], by simp [Measure.smul_apply, hσs],
      fun t ht => (hμi t ht).smul_measure ENNReal.ofReal_ne_top,
      fun t ht => (hσi t ht).smul_measure ENNReal.ofReal_ne_top, fun t => ?_⟩
    simp only [Pi.smul_apply, smul_eq_mul, hVeq t, laplaceReal, integral_smul_measure,
      ENNReal.toReal_ofReal hc]
    ring
  have hK_add : ∀ {V₁ V₂ : Qpos → ℝ}, V₁ ∈ K → V₂ ∈ K → V₁ + V₂ ∈ K := by
    intro V₁ V₂ hV₁ hV₂
    rcases hV₁ with ⟨μ₁, σ₁, hμs₁, hσs₁, hμi₁, hσi₁, hVeq₁⟩
    rcases hV₂ with ⟨μ₂, σ₂, hμs₂, hσs₂, hμi₂, hσi₂, hVeq₂⟩
    refine ⟨μ₁ + μ₂, σ₁ + σ₂,
      by simp [Measure.add_apply, hμs₁, hμs₂], by simp [Measure.add_apply, hσs₁, hσs₂],
      fun t ht => (hμi₁ t ht).add_measure (hμi₂ t ht),
      fun t ht => (hσi₁ t ht).add_measure (hσi₂ t ht), fun t => ?_⟩
    simp only [Pi.add_apply, hVeq₁ t, hVeq₂ t, laplaceReal]
    rw [integral_add_measure (hσi₁ _ (one_div_pos.mpr (hqR_pos t))) (hσi₂ _ (one_div_pos.mpr (hqR_pos t))),
      integral_add_measure (hμi₁ _ (hqR_pos t)) (hμi₂ _ (hqR_pos t))]
    ring
  have hK_convex : Convex ℝ K := fun x hx y hy a b ha hb _ => hK_add (hK_smul ha hx) (hK_smul hb hy)
  -- Closedness of `K` in the product topology on `Qpos → ℝ` (countable product ⇒ first-countable ⇒ sequential!):
  have hK_closed : IsClosed K := by
    have : Countable Qpos := Subtype.countable
    refine IsSeqClosed.isClosed fun Vseq Vlim hVmem hVlim => ?_
    choose μs σs hμs_supp hσs_supp hμs_int hσs_int hVseq_eq using hVmem
    -- Step A: Two-Gaussian uniform Laplace control at every `t > 0`!
    have h_ub_both : ∀ t : ℝ, 0 < t → ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℕ,
        laplaceReal m (μs k) t ≤ C ∧ laplaceReal m (σs k) t ≤ C := by
      intro t ht
      rcases exists_rat_btwn ht with ⟨aQ, haQ_pos, haQ_lt⟩
      have haQ : (0 : ℚ) < aQ := Rat.cast_pos.mp haQ_pos
      rcases exists_rat_witness_pair hq aQ haQ (1 / t + 1) with ⟨bQ, habQ, hbQ_ge, hlog_lt⟩
      have hbQ : (0 : ℚ) < bQ := lt_trans haQ habQ
      let a : Qpos := ⟨aQ, haQ⟩
      let b : Qpos := ⟨bQ, hbQ⟩
      have ha_pos : 0 < qR a := hqR_pos a
      have hb_pos : 0 < qR b := hqR_pos b
      have hab : qR a < qR b := Rat.cast_lt.mpr habQ
      have hexp_lt : Real.exp (-(m * (qR b - qR a) * q)) < (qR a / qR b) ^ m := by
        have h1 : Real.log ((qR a / qR b) ^ m) = -(m * Real.log (qR b / qR a)) := by
          rw [Real.log_rpow (div_pos ha_pos hb_pos), show qR a / qR b = (qR b / qR a)⁻¹ by field_simp,
            Real.log_inv]; ring
        rw [← Real.exp_log (Real.rpow_pos_of_pos (div_pos ha_pos hb_pos) m), h1]
        exact Real.exp_lt_exp.mpr (by nlinarith)
      let A : ℝ := (Real.exp (-(m * (qR b - qR a) * q)) + (qR a / qR b) ^ m) / 2
      have hA_gt : Real.exp (-(m * (qR b - qR a) * q)) < A := by dsimp only [A]; linarith
      have hA_lt : A < (qR a / qR b) ^ m := by dsimp only [A]; linarith
      have hA_pos : 0 < A := lt_trans (Real.exp_pos _) hA_gt
      have hc₁ : 0 < A - Real.exp (-(m * (qR b - qR a) * q)) := by linarith
      have hc₂ : 0 < (qR b) ^ (-m) - A * (qR a) ^ (-m) := by
        have hab_pow : (qR a / qR b) ^ m = (qR a) ^ m * (qR b) ^ (-m) := by
          rw [Real.div_rpow ha_pos.le hb_pos.le, div_eq_mul_inv, Real.rpow_neg hb_pos.le]
        rw [hab_pow] at hA_lt
        have := mul_lt_mul_of_pos_right hA_lt (Real.rpow_pos_of_pos ha_pos (-m))
        rw [mul_assoc, mul_comm ((qR b) ^ (-m)) _, ← mul_assoc, ← Real.rpow_add ha_pos, add_neg_cancel,
          Real.rpow_zero, one_mul] at this
        linarith
      -- Bound `Vseq k b - A * Vseq k a` from above uniformly in `k` (since it converges!):
      have hcomb_lim : Tendsto (fun k : ℕ => Vseq k b - A * Vseq k a) atTop (𝓝 (Vlim b - A * Vlim a)) :=
        ((tendsto_pi_nhds.mp hVlim) b).sub (tendsto_const_nhds.mul ((tendsto_pi_nhds.mp hVlim) a))
      rcases (Metric.isBounded_range_of_tendsto _ hcomb_lim).subset_closedBall 0 with ⟨M, hM⟩
      have hM_ub : ∀ k : ℕ, Vseq k b - A * Vseq k a ≤ max M 0 := fun k => by
        have hk := hM (Set.mem_range_self k)
        rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hk
        exact le_trans (le_abs_self _) (hk.trans (le_max_left _ _))
      have hkey : ∀ k : ℕ,
          (A - Real.exp (-(m * (qR b - qR a) * q))) * laplaceReal m (μs k) (qR a) +
            ((qR b) ^ (-m) - A * (qR a) ^ (-m)) * laplaceReal m (σs k) (1 / qR b) ≤
          Vseq k b - A * Vseq k a := by
        intro k
        rw [hVseq_eq k b, hVseq_eq k a]
        have hμ_le : laplaceReal m (μs k) (qR b) ≤
            Real.exp (-(m * (qR b - qR a) * q)) * laplaceReal m (μs k) (qR a) := by
          unfold laplaceReal
          rw [← integral_const_mul]
          refine integral_mono_ae (hμs_int k (qR b) hb_pos) ((hμs_int k (qR a) ha_pos).const_mul _) ?_
          have hae : ∀ᵐ x ∂(μs k), q ≤ x := by
            rw [ae_iff]; exact measure_mono_null (fun x hx => not_le.mp hx) (hμs_supp k)
          refine hae.mono fun x hx => ?_
          dsimp only
          rw [← Real.exp_add]
          refine Real.exp_le_exp.mpr ?_
          have h1 : m * (qR b - qR a) * q ≤ m * (qR b - qR a) * x :=
            mul_le_mul_of_nonneg_left hx (mul_pos hm (sub_pos.mpr hab)).le
          linarith
        have hσ_le : laplaceReal m (σs k) (1 / qR a) ≤ laplaceReal m (σs k) (1 / qR b) := by
          unfold laplaceReal
          refine integral_mono_ae (hσs_int k (1 / qR a) (one_div_pos.mpr ha_pos))
            (hσs_int k (1 / qR b) (one_div_pos.mpr hb_pos)) ?_
          have hae : ∀ᵐ x ∂(σs k), 0 ≤ x := by
            rw [ae_iff]; exact measure_mono_null (fun x hx => not_le.mp hx) (hσs_supp k)
          refine hae.mono fun x hx => Real.exp_le_exp.mpr ?_
          have h1 : 1 / qR b ≤ 1 / qR a := one_div_le_one_div_of_le ha_pos hab.le
          have h2 : m * (1 / qR b) * x ≤ m * (1 / qR a) * x :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 hm.le) hx
          linarith
        have hσ_mul : A * (qR a) ^ (-m) * laplaceReal m (σs k) (1 / qR a) ≤
            A * (qR a) ^ (-m) * laplaceReal m (σs k) (1 / qR b) :=
          mul_le_mul_of_nonneg_left hσ_le (by positivity)
        linarith
      refine ⟨max (max M 0 / (A - Real.exp (-(m * (qR b - qR a) * q))))
        (max M 0 / ((qR b) ^ (-m) - A * (qR a) ^ (-m))), by positivity, fun k => ⟨?_, ?_⟩⟩
      · have hμ_nn : 0 ≤ laplaceReal m (μs k) (qR a) := integral_nonneg fun _ => (Real.exp_pos _).le
        have hσ_nn : 0 ≤ laplaceReal m (σs k) (1 / qR b) := integral_nonneg fun _ => (Real.exp_pos _).le
        have hle_a : laplaceReal m (μs k) (qR a) ≤ max M 0 / (A - Real.exp (-(m * (qR b - qR a) * q))) := by
          rw [le_div_iff₀' hc₁]
          have := hkey k; have := hM_ub k
          nlinarith
        have hmono_t : laplaceReal m (μs k) t ≤ laplaceReal m (μs k) (qR a) := by
          unfold laplaceReal
          refine integral_mono_ae (hμs_int k t ht) (hμs_int k (qR a) ha_pos) ?_
          have hae : ∀ᵐ x ∂(μs k), 0 ≤ x := by
            rw [ae_iff]; exact measure_mono_null (fun x hx => lt_trans (not_le.mp hx) hq) (hμs_supp k)
          refine hae.mono fun x hx => Real.exp_le_exp.mpr ?_
          have h1 : m * qR a * x ≤ m * t * x :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (show qR a ≤ t from haQ_lt.le) hm.le) hx
          linarith
        exact (hmono_t.trans hle_a).trans (le_max_left _ _)
      · have hμ_nn : 0 ≤ laplaceReal m (μs k) (qR a) := integral_nonneg fun _ => (Real.exp_pos _).le
        have hσ_nn : 0 ≤ laplaceReal m (σs k) (1 / qR b) := integral_nonneg fun _ => (Real.exp_pos _).le
        have hle_b : laplaceReal m (σs k) (1 / qR b) ≤ max M 0 / ((qR b) ^ (-m) - A * (qR a) ^ (-m)) := by
          rw [le_div_iff₀' hc₂]
          have := hkey k; have := hM_ub k
          nlinarith
        have hinv_b_lt : 1 / qR b < t := by
          rw [div_lt_iff₀ hb_pos]
          have h1 : 1 / t < qR b := by dsimp only [qR, b]; linarith
          have := (div_lt_iff₀ ht).mp h1
          linarith
        have hmono_t : laplaceReal m (σs k) t ≤ laplaceReal m (σs k) (1 / qR b) := by
          unfold laplaceReal
          refine integral_mono_ae (hσs_int k t ht) (hσs_int k (1 / qR b) (one_div_pos.mpr hb_pos)) ?_
          have hae : ∀ᵐ x ∂(σs k), 0 ≤ x := by
            rw [ae_iff]; exact measure_mono_null (fun x hx => not_le.mp hx) (hσs_supp k)
          refine hae.mono fun x hx => Real.exp_le_exp.mpr ?_
          have h1 : m * (1 / qR b) * x ≤ m * t * x :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hinv_b_lt.le hm.le) hx
          linarith
        exact (hmono_t.trans hle_b).trans (le_max_right _ _)
    -- Step B: Apply Helly selection first to `μs`, then to `σs ∘ ψ₁`!
    rcases helly_laplace_subseq hm hq.le μs hμs_supp hμs_int
      (fun t ht => let ⟨C, hC, h⟩ := h_ub_both t ht; ⟨C, hC, fun k => (h k).1⟩) with
      ⟨ψ₁, μ_lim, hψ₁_mono, hμ_supp, hμ_int, hμ_lim⟩
    rcases helly_laplace_subseq hm le_rfl (fun j => σs (ψ₁ j)) (fun j => hσs_supp (ψ₁ j))
      (fun j => hσs_int (ψ₁ j))
      (fun t ht => let ⟨C, hC, h⟩ := h_ub_both t ht; ⟨C, hC, fun j => (h (ψ₁ j)).2⟩) with
      ⟨ψ₂, σ_lim, hψ₂_mono, hσ_supp, hσ_int, hσ_lim⟩
    refine ⟨μ_lim, σ_lim, hμ_supp, hσ_supp, hμ_int, hσ_int, fun t => ?_⟩
    have hsub_lim : Tendsto (fun j : ℕ => Vseq (ψ₁ (ψ₂ j)) t) atTop (𝓝 (Vlim t)) :=
      ((tendsto_pi_nhds.mp hVlim) t).comp (hψ₁_mono.tendsto_atTop.comp hψ₂_mono.tendsto_atTop)
    have hrhs_lim : Tendsto (fun j : ℕ =>
        (qR t) ^ (-m) * laplaceReal m (σs (ψ₁ (ψ₂ j))) (1 / qR t) -
          laplaceReal m (μs (ψ₁ (ψ₂ j))) (qR t)) atTop
        (𝓝 ((qR t) ^ (-m) * laplaceReal m σ_lim (1 / qR t) - laplaceReal m μ_lim (qR t))) :=
      (tendsto_const_nhds.mul (hσ_lim (1 / qR t) (one_div_pos.mpr (hqR_pos t)))).sub
        ((hμ_lim (qR t) (hqR_pos t)).comp hψ₂_mono.tendsto_atTop)
    have heq_seq : (fun j : ℕ => Vseq (ψ₁ (ψ₂ j)) t) =
        fun j : ℕ => (qR t) ^ (-m) * laplaceReal m (σs (ψ₁ (ψ₂ j))) (1 / qR t) -
          laplaceReal m (μs (ψ₁ (ψ₂ j))) (qR t) := funext fun j => hVseq_eq (ψ₁ (ψ₂ j)) t
    rw [heq_seq] at hsub_lim
    exact tendsto_nhds_unique hsub_lim hrhs_lim
  -- Step C: Show `v₀ := (fun t => 1 - β * (qR t)^(-m)) ∈ K` by strict Hahn–Banach separation!
  let v₀ : Qpos → ℝ := fun t => 1 - β * (qR t) ^ (-m)
  have hv₀_mem : v₀ ∈ K := by
    by_contra hv₀_not
    rcases geometric_hahn_banach_closed_point hK_convex hK_closed hv₀_not with ⟨φ, u, hφ_lt, hu_lt⟩
    -- Since `K` is a cone (`0 ∈ K` and `∀ c ≥ 0, c • a ∈ K`), `∀ a ∈ K, φ a ≤ 0` and `0 < φ v₀`!
    have h0_lt_u : 0 < u := by simpa using hφ_lt 0 hK_zero
    have hφ_v0_pos : 0 < φ v₀ := lt_trans h0_lt_u hu_lt
    have hφ_nonpos : ∀ a ∈ K, φ a ≤ 0 := by
      intro a ha
      by_contra hpos; push Not at hpos
      let c : ℝ := (u + 1) / φ a
      have hc : 0 ≤ c := div_nonneg (by linarith) hpos.le
      have hca := hφ_lt (c • a) (hK_smul hc ha)
      rw [map_smul, smul_eq_mul] at hca
      have hval : c * φ a = u + 1 := div_mul_cancel₀ _ hpos.ne'
      linarith
    -- Finite coordinate support of continuous linear functional `φ : StrongDual ℝ (Qpos → ℝ)`:
    have hpre : φ ⁻¹' Set.Ioo (-1 : ℝ) 1 ∈ 𝓝 (0 : Qpos → ℝ) :=
      φ.continuous.continuousAt.preimage_mem_nhds (by rw [map_zero]; exact Ioo_mem_nhds (by norm_num) (by norm_num))
    rw [nhds_pi, Filter.mem_pi'] at hpre
    rcases hpre with ⟨I, s, hs_nhds, hs_sub⟩
    have hφ_vanish : ∀ x : Qpos → ℝ, (∀ t ∈ I, x t = 0) → φ x = 0 := by
      intro x hx
      by_contra hne
      let lam : ℝ := 2 / φ x
      have hmem : lam • x ∈ Set.pi (I : Set Qpos) s := fun t ht => by
        simp only [Pi.smul_apply, smul_eq_mul, hx t ht, mul_zero]
        exact mem_of_mem_nhds (hs_nhds t)
      have h1 := hs_sub hmem
      simp only [Set.mem_preimage, Set.mem_Ioo, map_smul, smul_eq_mul] at h1
      have hval : lam * φ x = 2 := div_mul_cancel₀ _ hne
      linarith [h1.2]
    have hφ_sum : ∀ x : Qpos → ℝ, φ x = ∑ t ∈ I, φ (Pi.single t 1) * x t := by
      intro x
      classical
      let y : Qpos → ℝ := x - ∑ t ∈ I, x t • Pi.single t 1
      have hy_van : ∀ t ∈ I, y t = 0 := fun t ht => by
        simp only [y, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        rw [Finset.sum_eq_single t]
        · simp [Pi.single_eq_same]
        · intro t' _ hne; simp [Pi.single_eq_of_ne (Ne.symm hne)]
        · intro hnot; exact absurd ht hnot
      have hφy : φ y = 0 := hφ_vanish y hy_van
      have hx_eq : x = y + ∑ t ∈ I, x t • Pi.single t 1 := by simp [y]
      conv_lhs => rw [hx_eq]
      rw [map_add, hφy, zero_add, map_sum]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [map_smul, smul_eq_mul, mul_comm]
    -- Set `d t := -φ (Pi.single t 1)`, so `∑_{t ∈ I} d t * a t ≥ 0` for `a ∈ K` and `∑ d t * v₀ t < 0`!
    let d : Qpos → ℝ := fun t => -φ (Pi.single t 1)
    have hd_nonneg : ∀ a ∈ K, 0 ≤ ∑ t ∈ I, d t * a t := fun a ha => by
      have h1 := hφ_nonpos a ha
      rw [hφ_sum a] at h1
      have h2 : ∑ t ∈ I, d t * a t = -(∑ t ∈ I, φ (Pi.single t 1) * a t) := by
        rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun t _ => by dsimp only [d]; ring
      linarith
    have hd_v0_neg : ∑ t ∈ I, d t * v₀ t < 0 := by
      have h1 := hφ_v0_pos
      rw [hφ_sum v₀] at h1
      have h2 : ∑ t ∈ I, d t * v₀ t = -(∑ t ∈ I, φ (Pi.single t 1) * v₀ t) := by
        rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun t _ => by dsimp only [d]; ring
      linarith
    -- Build the Gaussian linear combination `g(v) = ∑ t ∈ I, d t * exp(-π qR t ‖v‖²)`:
    classical
    let I_real : Finset ℝ := I.image qR
    have hqR_inj : Function.Injective qR := fun t₁ t₂ h => Subtype.ext (Rat.cast_injective h)
    let c_real : ℝ → ℝ := fun x => if h : ∃ t ∈ I, qR t = x then d h.choose else 0
    have hc_at : ∀ t ∈ I, c_real (qR t) = d t := fun t ht => by
      have hex : ∃ t' ∈ I, qR t' = qR t := ⟨t, ht, rfl⟩
      simp only [c_real, hex, ↓reduceDIte]
      have heq : hex.choose = t := hqR_inj hex.choose_spec.2
      rw [heq]
    have hI_real_pos : ∀ x ∈ I_real, 0 < x := fun x hx => by
      rcases Finset.mem_image.mp hx with ⟨t, _, rfl⟩; exact hqR_pos t
    let g : Euc n → ℝ := fun v => ∑ x ∈ I_real, c_real x * Real.exp (-Real.pi * x * ‖v‖ ^ 2)
    have hg_sum : ∀ v : Euc n, g v = ∑ t ∈ I, d t * Real.exp (-Real.pi * qR t * ‖v‖ ^ 2) := fun v => by
      dsimp only [g, I_real]
      rw [Finset.sum_image (fun t₁ _ t₂ _ h => hqR_inj h)]
      refine Finset.sum_congr rfl fun t ht => by rw [hc_at t ht]
    have hfour_sum : ∀ w : Euc n,
        (fourierReal g w).re = ∑ t ∈ I, d t * (qR t) ^ (-m) * Real.exp (-Real.pi * ‖w‖ ^ 2 / qR t) := fun w => by
      dsimp only [g]
      rw [fourierReal_gaussianCombo hI_real_pos w, Complex.ofReal_re]
      dsimp only [I_real, m]
      rw [Finset.sum_image (fun t₁ _ t₂ _ h => hqR_inj h)]
      refine Finset.sum_congr rfl fun t ht => by rw [hc_at t ht]
    -- Test on `μ = δ_{π ‖v‖² / m}, σ = 0` for `‖v‖ ≥ r` -> `g v ≤ 0`!
    have hg_neg : ∀ v : Euc n, r ≤ ‖v‖ → g v ≤ 0 := by
      intro v hv
      let x_v : ℝ := Real.pi * ‖v‖ ^ 2 / m
      have hxv_ge : q ≤ x_v := by
        dsimp only [q, x_v]
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr.le hv 2) Real.pi_pos.le) hm.le
      have hdir_mem : (fun t : Qpos => -Real.exp (-Real.pi * qR t * ‖v‖ ^ 2)) ∈ K := by
        refine ⟨Measure.dirac x_v, 0, ?_, by simp,
          fun t _ => integrable_dirac (by simp), fun _ _ => integrable_zero_measure, fun t => ?_⟩
        · rw [Measure.dirac_apply' _ measurableSet_Iio, Set.indicator_of_notMem (show x_v ∉ Set.Iio q from not_lt.mpr hxv_ge)]
        · simp only [laplaceReal, integral_zero_measure, mul_zero, zero_sub, integral_dirac]
          congr 2; dsimp only [x_v]; field_simp [hm.ne']
      have hnn := hd_nonneg _ hdir_mem
      rw [hg_sum v]
      have hrew : ∑ t ∈ I, d t * -Real.exp (-Real.pi * qR t * ‖v‖ ^ 2) =
          -(∑ t ∈ I, d t * Real.exp (-Real.pi * qR t * ‖v‖ ^ 2)) := by
        rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun t _ => by ring
      linarith
    -- Test on `μ = 0, σ = δ_{π ‖w‖² / m}` -> `(fourierReal g w).re ≥ 0`!
    have hfour_nn : ∀ w : Euc n, 0 ≤ (fourierReal g w).re := by
      intro w
      let y_w : ℝ := Real.pi * ‖w‖ ^ 2 / m
      have hyw_ge : 0 ≤ y_w := by dsimp only [y_w]; positivity
      have hdir_mem : (fun t : Qpos => (qR t) ^ (-m) * Real.exp (-Real.pi * ‖w‖ ^ 2 / qR t)) ∈ K := by
        refine ⟨0, Measure.dirac y_w, by simp, ?_,
          fun _ _ => integrable_zero_measure, fun t _ => integrable_dirac (by simp), fun t => ?_⟩
        · rw [Measure.dirac_apply' _ measurableSet_Iio, Set.indicator_of_notMem (show y_w ∉ Set.Iio 0 from not_lt.mpr hyw_ge)]
        · simp only [laplaceReal, integral_zero_measure, sub_zero, integral_dirac]
          congr 2; dsimp only [y_w]; field_simp [hm.ne', (hqR_pos t).ne']
      rw [hfour_sum w]
      have hnn := hd_nonneg _ hdir_mem
      simpa only [mul_assoc] using hnn
    -- Evaluate `g 0 - β * (𝓕 g 0).re = ∑ d t * v₀ t < 0`!
    have hdiff_neg : g 0 - β * (fourierReal g 0).re < 0 := by
      have hg0 : g 0 = ∑ t ∈ I, d t := by
        rw [hg_sum 0]; simp
      have hf0 : (fourierReal g 0).re = ∑ t ∈ I, d t * (qR t) ^ (-m) := by
        rw [hfour_sum 0]; simp
      rw [hg0, hf0, Finset.mul_sum, ← Finset.sum_sub_distrib]
      have heq : ∑ t ∈ I, (d t - β * (d t * (qR t) ^ (-m))) = ∑ t ∈ I, d t * v₀ t :=
        Finset.sum_congr rfl fun t _ => by dsimp only [v₀]; ring
      rw [heq]; exact hd_v0_neg
    -- Fourier inversion at `0` for Gaussian combinations: `g 0 = ∫ w, (𝓕 g w).re ≥ 0`!
    have hg0_nonneg : 0 ≤ g 0 := by
      have hg0_eq : g 0 = ∫ w : Euc n, (fourierReal g w).re := by
        have hterm : ∀ t ∈ I,
            ∫ w : Euc n, (d t * (qR t) ^ (-m) * Real.exp (-Real.pi * ‖w‖ ^ 2 / qR t)) = d t := by
          intro t ht
          have hqt := hqR_pos t
          have hgauss := fourierReal_gaussian (n := n) (inv_pos.mpr hqt) 0
          unfold fourierReal at hgauss
          rw [Real.fourier_eq] at hgauss
          simp only [inner_zero_right, neg_zero, AddChar.map_zero_eq_one, one_smul, norm_zero,
            zero_pow two_ne_zero, mul_zero, zero_div, Real.exp_zero, mul_one] at hgauss
          have hint_C : Integrable (fun v : Euc n => (Real.exp (-Real.pi * (qR t)⁻¹ * ‖v‖ ^ 2) : ℂ)) volume := by
            rcases exp_neg_mul_norm_sq_decay n (mul_pos Real.pi_pos (inv_pos.mpr hqt)) with ⟨C, _, hbd⟩
            have hint_jap : Integrable (fun v : Euc n => (1 + ‖v‖) ^ (-(n : ℝ) - 1)) volume := by
              have := integrable_one_add_norm (E := Euc n) (μ := volume) (r := (n : ℝ) + 1)
                (by rw [finrank_euclideanSpace_fin]; linarith)
              simpa only [show -((n : ℝ) + 1) = -(n : ℝ) - 1 by ring] using this
            refine (hint_jap.const_mul C).mono'
              (Complex.continuous_ofReal.comp (Real.continuous_exp.comp
                (continuous_const.mul (continuous_norm.pow 2)))).aestronglyMeasurable
              (Eventually.of_forall fun v => ?_)
            rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
            simpa [neg_mul] using hbd v
          have hre := congrArg Complex.re hgauss
          rw [Complex.ofReal_re] at hre
          have hcomm := Complex.reCLM.integral_comp_comm hint_C
          simp only [Complex.reCLM_apply, Complex.ofReal_re] at hcomm
          rw [← hcomm] at hre
          have hpow : (qR t)⁻¹ ^ (-((n : ℝ) / 2)) = (qR t) ^ m := by
            dsimp only [m]; rw [Real.inv_rpow hqt.le, Real.rpow_neg hqt.le, inv_inv]
          rw [hpow] at hre
          have hint_eq : (fun w : Euc n => Real.exp (-Real.pi * ‖w‖ ^ 2 / qR t)) =
              fun w : Euc n => Real.exp (-Real.pi * (qR t)⁻¹ * ‖w‖ ^ 2) := by
            ext w; congr 1; ring
          rw [integral_const_mul, hint_eq, hre, mul_assoc, ← Real.rpow_add hqt, neg_add_cancel,
            Real.rpow_zero, mul_one]
        have hint_each : ∀ t ∈ I, Integrable (fun w : Euc n =>
            d t * (qR t) ^ (-m) * Real.exp (-Real.pi * ‖w‖ ^ 2 / qR t)) volume := by
          intro t _
          have hqt := hqR_pos t
          rcases exp_neg_mul_norm_sq_decay n (div_pos Real.pi_pos hqt) with ⟨C, _, hbd⟩
          have hint_jap : Integrable (fun v : Euc n => (1 + ‖v‖) ^ (-(n : ℝ) - 1)) volume := by
            have := integrable_one_add_norm (E := Euc n) (μ := volume) (r := (n : ℝ) + 1)
              (by rw [finrank_euclideanSpace_fin]; linarith)
            simpa only [show -((n : ℝ) + 1) = -(n : ℝ) - 1 by ring] using this
          refine (hint_jap.const_mul (|d t * (qR t) ^ (-m)| * C)).mono'
            (continuous_const.mul (Real.continuous_exp.comp
              ((continuous_const.mul (continuous_norm.pow 2)).div_const _))).aestronglyMeasurable
            (Eventually.of_forall fun v => ?_)
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), mul_assoc]
          have hrew : -Real.pi * ‖v‖ ^ 2 / qR t = -(Real.pi / qR t) * ‖v‖ ^ 2 := by ring
          rw [hrew]
          exact mul_le_mul_of_nonneg_left (hbd v) (abs_nonneg _)
        simp_rw [hfour_sum]
        rw [integral_finsetSum I hint_each, hg_sum 0]
        refine Finset.sum_congr rfl fun t ht => ?_
        simp only [norm_zero, zero_pow two_ne_zero, mul_zero, Real.exp_zero, mul_one]
        exact (hterm t ht).symm
      rw [hg0_eq]
      exact integral_nonneg hfour_nn
    have hf0_pos : 0 < (fourierReal g 0).re := by nlinarith
    have hreg := gaussianCombo_regularity (n := n) hI_real_pos (c := c_real)
    have hg_adm : IsCEAdmissible r g :=
      ⟨hr, hreg.1, hreg.2.1, hreg.2.2.1, hg_neg, fun w => ⟨hreg.2.2.2 w, hfour_nn w⟩, hf0_pos⟩
    have hg_ratio_lt : g 0 / (fourierReal g 0).re < β := (div_lt_iff₀ hf0_pos).mpr (by linarith)
    have hBG_le : B_G n r ≤ g 0 / (fourierReal g 0).re := by
      unfold B_G
      refine csInf_le ⟨(r ^ n)⁻¹, ?_⟩ ⟨g, ⟨I_real, c_real, hI_real_pos, fun _ => rfl⟩, hg_adm, rfl⟩
      rintro _ ⟨g', _, hg', rfl⟩
      exact isCEAdmissible_ratio_ge hg'
    linarith
  -- Step D: Extend eq. (49) from `t ∈ Qpos` to ALL `t > 0` by continuity!
  rcases hv₀_mem with ⟨μ, σ, hμ_supp, hσ_supp, hμ_int, hσ_int, hVeq⟩
  refine ⟨μ, σ, hμ_supp, hσ_supp, hμ_int, hσ_int, fun t ht => ?_⟩
  have hμ_supp0 : μ (Set.Iio 0) = 0 := measure_mono_null (Set.Iio_subset_Iio hq.le) hμ_supp
  have hcont_lhs : ContinuousOn (fun s : ℝ => 1 + laplaceReal m μ s) (Set.Ioi 0) :=
    continuousOn_const.add (continuousOn_laplaceReal hm hμ_supp0 hμ_int)
  have hcont_rhs : ContinuousOn (fun s : ℝ => s ^ (-m) * (β + laplaceReal m σ (1 / s))) (Set.Ioi 0) := by
    have hpow : ContinuousOn (fun s : ℝ => s ^ (-m)) (Set.Ioi 0) :=
      fun s hs => (Real.continuousAt_rpow_const s (-m) (Or.inl hs.ne')).continuousWithinAt
    have hinv : ContinuousOn (fun s : ℝ => 1 / s) (Set.Ioi 0) :=
      continuousOn_const.div continuousOn_id fun s hs => hs.ne'
    have hcomp : ContinuousOn (fun s : ℝ => laplaceReal m σ (1 / s)) (Set.Ioi 0) :=
      (continuousOn_laplaceReal hm hσ_supp hσ_int).comp hinv fun s hs => one_div_pos.mpr hs
    exact hpow.mul (continuousOn_const.add hcomp)
  -- Pick a sequence of positive rationals `q_k → t`:
  have hrat_seq : ∃ s : ℕ → Qpos, Tendsto (fun k => qR (s k)) atTop (𝓝 t) := by
    have hex : ∀ k : ℕ, ∃ r : ℚ, max (t / 2) (t - 1 / ((k : ℝ) + 1)) < (r : ℝ) ∧ (r : ℝ) < t := by
      intro k
      have hpos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
      exact exists_rat_btwn (max_lt (half_lt_self ht) (by linarith))
    choose r hr_lo hr_hi using hex
    refine ⟨fun k => ⟨r k, Rat.cast_pos.mp (lt_of_lt_of_le (half_pos ht) ((le_max_left _ _).trans (hr_lo k).le))⟩, ?_⟩
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le
      (g := fun k : ℕ => t - 1 / ((k : ℝ) + 1)) (h := fun _ => t) ?_ tendsto_const_nhds
      (fun k => (le_max_right _ _).trans (hr_lo k).le) (fun k => (hr_hi k).le)
    have hsub := (tendsto_const_nhds (x := t)).sub tendsto_one_div_add_atTop_nhds_zero_nat
    rwa [sub_zero] at hsub
  rcases hrat_seq with ⟨s, hs_lim⟩
  have h1 : Tendsto (fun k => 1 + laplaceReal m μ (qR (s k))) atTop (𝓝 (1 + laplaceReal m μ t)) :=
    (hcont_lhs.continuousAt (Ioi_mem_nhds ht)).tendsto.comp hs_lim
  have h2 : Tendsto (fun k => (qR (s k)) ^ (-m) * (β + laplaceReal m σ (1 / qR (s k)))) atTop
      (𝓝 (t ^ (-m) * (β + laplaceReal m σ (1 / t)))) :=
    (hcont_rhs.continuousAt (Ioi_mem_nhds ht)).tendsto.comp hs_lim
  have heq_k : ∀ k : ℕ, 1 + laplaceReal m μ (qR (s k)) =
      (qR (s k)) ^ (-m) * (β + laplaceReal m σ (1 / qR (s k))) := fun k => by
    have h := hVeq (s k)
    dsimp only [v₀] at h
    linarith
  exact tendsto_nhds_unique h1 (h2.congr fun k => (heq_k k).symm)

/-! ### 6. Headline Theorem (A): `limsup_{n → ∞} (Δ_n^CE)^(2/n) ≤ e / (2π)` -/

/-- Construct a `CrossingPair (n / 2) (π r² / (n / 2))` from Lemma 1 with `ν({0}) ≥ β`. -/
def coneCrossingPair {n : ℕ} (hn : 1 ≤ n) {r β : ℝ} (hr : 0 < r)
    (hβ0 : 0 < β) (hβlt : β < B_G n r) :
    {P : CrossingPair ((n : ℝ) / 2) (Real.pi * r ^ 2 / ((n : ℝ) / 2)) // β ≤ P.ν.real {(0 : ℝ)}} := by
  have hm : (0 : ℝ) < (n : ℝ) / 2 := by positivity
  have hq : 0 < Real.pi * r ^ 2 / ((n : ℝ) / 2) := by positivity
  have hdata := closed_cone_laplace_data hn hr hβ0 hβlt
  let μ := hdata.choose
  let σ := hdata.choose_spec.choose
  have hspec := hdata.choose_spec.choose_spec
  have hμ_supp : μ (Set.Iio (Real.pi * r ^ 2 / ((n : ℝ) / 2))) = 0 := hspec.1
  have hσ_supp : σ (Set.Iio 0) = 0 := hspec.2.1
  have hμ_int : ∀ t : ℝ, 0 < t → Integrable (fun x : ℝ => Real.exp (-((n : ℝ) / 2 * t * x))) μ := hspec.2.2.1
  have hσ_int : ∀ t : ℝ, 0 < t → Integrable (fun x : ℝ => Real.exp (-((n : ℝ) / 2 * t * x))) σ := hspec.2.2.2.1
  have hcross_eq : ∀ t : ℝ, 0 < t →
      1 + laplaceReal ((n : ℝ) / 2) μ t = t ^ (-((n : ℝ) / 2)) * (β + laplaceReal ((n : ℝ) / 2) σ (1 / t)) :=
    hspec.2.2.2.2
  have hμ_ne : μ ≠ 0 := by
    intro h0
    have hpos_t : ∀ t : ℝ, 0 < t → t ^ (-((n : ℝ) / 2)) * β ≤ 1 := fun t ht => by
      have h := hcross_eq t ht
      rw [h0, laplaceReal, integral_zero_measure, add_zero] at h
      have hσ_nn : 0 ≤ laplaceReal ((n : ℝ) / 2) σ (1 / t) := integral_nonneg fun _ => (Real.exp_pos _).le
      have : t ^ (-((n : ℝ) / 2)) * β ≤ t ^ (-((n : ℝ) / 2)) * (β + laplaceReal ((n : ℝ) / 2) σ (1 / t)) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      linarith
    let t₀ : ℝ := (β / 2) ^ (1 / ((n : ℝ) / 2))
    have ht₀ : 0 < t₀ := Real.rpow_pos_of_pos (half_pos hβ0) _
    have hpow : t₀ ^ (-((n : ℝ) / 2)) = 2 / β := by
      dsimp only [t₀]
      rw [← Real.rpow_mul (half_pos hβ0).le, show 1 / ((n : ℝ) / 2) * -((n : ℝ) / 2) = -1 by
        field_simp [hm.ne'], Real.rpow_neg_one, inv_div]
    have hbd := hpos_t t₀ ht₀
    rw [hpow, div_mul_cancel₀ _ hβ0.ne'] at hbd
    norm_num at hbd
  let ν : Measure ℝ := ENNReal.ofReal β • Measure.dirac (0 : ℝ) + σ
  have hν_supp : ν (Set.Iio 0) = 0 := by
    simp only [ν, Measure.add_apply, Measure.smul_apply, hσ_supp, add_zero]
    rw [Measure.dirac_apply' _ measurableSet_Iio,
      Set.indicator_of_notMem (show (0 : ℝ) ∉ Set.Iio 0 from not_lt.mpr le_rfl), smul_zero]
  have hν_int : ∀ t : ℝ, 0 < t → Integrable (fun x : ℝ => Real.exp (-((n : ℝ) / 2 * t * x))) ν := fun t ht =>
    ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top).add_measure (hσ_int t ht)
  have hν_cross : ∀ t : ℝ, 0 < t →
      laplaceReal ((n : ℝ) / 2) ν t = t ^ (-((n : ℝ) / 2)) * (1 + laplaceReal ((n : ℝ) / 2) μ (1 / t)) := by
    intro t ht
    have heval : laplaceReal ((n : ℝ) / 2) ν t = β + laplaceReal ((n : ℝ) / 2) σ t := by
      unfold laplaceReal
      rw [integral_add_measure ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top) (hσ_int t ht),
        integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal hβ0.le]
      simp
    rw [heval]
    have h1 := hcross_eq (1 / t) (one_div_pos.mpr ht)
    rw [one_div_one_div] at h1
    have hpow : (1 / t) ^ (-((n : ℝ) / 2)) = t ^ ((n : ℝ) / 2) := by
      rw [one_div, Real.inv_rpow ht.le, ← Real.rpow_neg ht.le, neg_neg]
    rw [hpow] at h1
    have hmul := congrArg (t ^ (-((n : ℝ) / 2)) * ·) h1
    rw [← mul_assoc, ← Real.rpow_add ht, neg_add_cancel, Real.rpow_zero, one_mul] at hmul
    exact hmul.symm
  have hν_zero_ge : β ≤ ν.real {(0 : ℝ)} := by
    have hfin_σ : σ {(0 : ℝ)} < ⊤ := by
      have h0_sub : ({(0 : ℝ)} : Set ℝ) ⊆ Set.Iic 0 := Set.singleton_subset_iff.mpr le_rfl
      exact lt_of_le_of_lt (measure_mono h0_sub)
        (measure_Iic_bound_of_laplace hm one_pos hσ_supp (hσ_int 1 one_pos) 0).1
    rw [Measure.real, Measure.add_apply, Measure.smul_apply, Measure.dirac_apply' _ (measurableSet_singleton 0),
      Set.indicator_of_mem (Set.mem_singleton (0 : ℝ)), Pi.one_apply, smul_eq_mul, mul_one,
      ENNReal.toReal_add ENNReal.ofReal_ne_top hfin_σ.ne, ENNReal.toReal_ofReal hβ0.le]
    linarith [ENNReal.toReal_nonneg (a := σ {0})]
  exact ⟨⟨μ, ν, hm, hq, hμ_ne, hμ_supp, hν_supp, hμ_int, hν_int, hν_cross⟩, hν_zero_ge⟩

/-- **Headline Theorem (A)**: `limsup_{n → ∞} (Δ_n^CE)^(2/n) ≤ e / (2π)`. -/
theorem thm_A : Thm_A := by
  unfold Thm_A
  have hcob : Filter.IsCoboundedUnder (· ≤ ·) atTop (fun n : ℕ => (DeltaCE n) ^ (2 / (n : ℝ))) :=
    Filter.isCoboundedUnder_le_of_le atTop (x := 0) fun n =>
      Real.rpow_nonneg (by
        unfold DeltaCE
        by_cases hn : 1 ≤ n
        · have hVn := unitBallVol_pos n
          have hB : (1 : ℝ) ≤ B_CE n 1 := by simpa using B_CE_ge_inv_pow hn one_pos
          positivity
        · have h0 : n = 0 := by omega
          subst h0; simp only [pow_zero, mul_one]
          have hVn := unitBallVol_pos 0
          have hB0 : 0 ≤ B_CE 0 1 := by
            unfold B_CE
            refine Real.sInf_nonneg ?_
            rintro _ ⟨g, hg, rfl⟩
            exact le_trans (by norm_num) (isCEAdmissible_ratio_ge hg)
          positivity) _
  have hev : ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      (DeltaCE n) ^ (2 / (n : ℝ)) ≤ Real.exp 1 / (2 * Real.pi) + ε := by
    intro ε hε
    have hlim_prod : Tendsto
        (fun n : ℕ => (2 : ℝ) ^ (2 / (n : ℝ)) * ((n : ℝ) * (unitBallVol n) ^ (2 / (n : ℝ)) / 4))
        atTop (𝓝 (1 * (2 * Real.pi * Real.exp 1 / 4))) := by
      have h2 : Tendsto (fun n : ℕ => (2 : ℝ) ^ (2 / (n : ℝ))) atTop (𝓝 ((2 : ℝ) ^ (0 : ℝ))) :=
        (Real.continuousAt_const_rpow two_pos.ne').tendsto.comp
          (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
      rw [Real.rpow_zero] at h2
      exact h2.mul (tendsto_mul_unitBallVol_rpow.div_const 4)
    let A0 : ℝ := 2 * Real.pi * Real.exp 1 / 4
    have hcont : ContinuousAt (fun p : ℝ × ℝ => p.1 * p.2) (A0, 1 / Real.pi ^ 2) :=
      continuous_fst.continuousAt.mul continuous_snd.continuousAt
    have hball_mem : Set.Iio (Real.exp 1 / (2 * Real.pi) + ε) ∈ 𝓝 (A0 * (1 / Real.pi ^ 2)) := by
      have heq : A0 * (1 / Real.pi ^ 2) = Real.exp 1 / (2 * Real.pi) := by
        dsimp only [A0]; field_simp [Real.pi_pos.ne']; ring
      rw [heq]; exact Iio_mem_nhds (by linarith)
    rcases Metric.mem_nhds_iff.mp (hcont.preimage_mem_nhds hball_mem) with ⟨δ, hδ_pos, hδ_ball⟩
    rcases crossingPair_r_sq_rho_le (half_pos hδ_pos) with ⟨N₁, hN₁_ge1, hcross_ub⟩
    have hlim_ev : ∀ᶠ n : ℕ in atTop,
        |(2 : ℝ) ^ (2 / (n : ℝ)) * ((n : ℝ) * (unitBallVol n) ^ (2 / (n : ℝ)) / 4) - A0| < δ / 2 := by
      have h1 : Tendsto
          (fun n : ℕ => (2 : ℝ) ^ (2 / (n : ℝ)) * ((n : ℝ) * (unitBallVol n) ^ (2 / (n : ℝ)) / 4))
          atTop (𝓝 A0) := by simpa [A0] using hlim_prod
      rcases Metric.tendsto_atTop.mp h1 (δ / 2) (half_pos hδ_pos) with ⟨N, hN⟩
      exact Filter.eventually_atTop.mpr ⟨N, fun n hn => by simpa [Real.dist_eq] using hN n hn⟩
    filter_upwards [hlim_ev, Filter.eventually_ge_atTop N₁] with n hn_lim hn_ge
    have hn1 : 1 ≤ n := le_trans hN₁_ge1 hn_ge
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
    have hVn : 0 < unitBallVol n := unitBallVol_pos n
    have hBG_pos : 0 < B_G n 1 := B_G_pos hn1 one_pos
    let β : ℝ := B_G n 1 / 2
    have hβ_pos : 0 < β := half_pos hBG_pos
    have hβ_lt : β < B_G n 1 := half_lt_self hBG_pos
    let pair := coneCrossingPair hn1 one_pos hβ_pos hβ_lt
    have hcross_n := hcross_ub n hn_ge one_pos hβ_pos pair.1 pair.2
    have hBCE_le : B_CE n 1 ≤ 2 * β := by
      dsimp only [β]; rw [mul_div_cancel₀ _ two_ne_zero]; exact B_CE_le_B_G hn1 one_pos
    have hDCE_pos : 0 < DeltaCE n := by
      unfold DeltaCE
      have hB : (1 : ℝ) ≤ B_CE n 1 := by simpa using B_CE_ge_inv_pow hn1 one_pos
      positivity
    have hDCE_le : DeltaCE n ≤ 2 * (β * unitBallVol n * (1 / 2 : ℝ) ^ n) := by
      unfold DeltaCE
      have := mul_le_mul_of_nonneg_left hBCE_le (show 0 ≤ unitBallVol n * (1 / 2 : ℝ) ^ n by positivity)
      linarith
    have hrpow_le : (DeltaCE n) ^ (2 / (n : ℝ)) ≤
        (2 * (β * unitBallVol n * (1 / 2 : ℝ) ^ n)) ^ (2 / (n : ℝ)) :=
      Real.rpow_le_rpow hDCE_pos.le hDCE_le (by positivity)
    have hrpow_eq : (2 * (β * unitBallVol n * (1 / 2 : ℝ) ^ n)) ^ (2 / (n : ℝ)) =
        ((2 : ℝ) ^ (2 / (n : ℝ)) * ((n : ℝ) * (unitBallVol n) ^ (2 / (n : ℝ)) / 4)) *
          ((1 : ℝ) ^ 2 * β ^ (2 / (n : ℝ)) / (n : ℝ)) := by
      have hhalf : ((1 / 2 : ℝ) ^ n) ^ (2 / (n : ℝ)) = 1 / 4 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
          mul_div_cancel₀ _ hn_pos.ne', Real.rpow_two]; norm_num
      rw [Real.mul_rpow two_pos.le (by positivity), Real.mul_rpow (by positivity) (by positivity),
        Real.mul_rpow hβ_pos.le hVn.le, hhalf]
      field_simp [hn_pos.ne']
    rw [hrpow_eq] at hrpow_le
    have hprod_le : ((2 : ℝ) ^ (2 / (n : ℝ)) * ((n : ℝ) * (unitBallVol n) ^ (2 / (n : ℝ)) / 4)) *
        ((1 : ℝ) ^ 2 * β ^ (2 / (n : ℝ)) / (n : ℝ)) ≤
        ((2 : ℝ) ^ (2 / (n : ℝ)) * ((n : ℝ) * (unitBallVol n) ^ (2 / (n : ℝ)) / 4)) *
          (1 / Real.pi ^ 2 + δ / 2) :=
      mul_le_mul_of_nonneg_left hcross_n (by positivity)
    have hmem_ball : ((2 : ℝ) ^ (2 / (n : ℝ)) * ((n : ℝ) * (unitBallVol n) ^ (2 / (n : ℝ)) / 4),
        1 / Real.pi ^ 2 + δ / 2) ∈ Metric.ball (A0, 1 / Real.pi ^ 2) δ := by
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
      refine ⟨?_, ?_⟩
      · simpa [Real.dist_eq] using lt_trans hn_lim (half_lt_self hδ_pos)
      · rw [Real.dist_eq, show 1 / Real.pi ^ 2 + δ / 2 - 1 / Real.pi ^ 2 = δ / 2 by ring,
          abs_of_pos (half_pos hδ_pos)]
        exact half_lt_self hδ_pos
    exact (hrpow_le.trans hprod_le).trans (hδ_ball hmem_ball).le
  by_contra hgt
  push Not at hgt
  let ε := (limsup (fun n : ℕ => (DeltaCE n) ^ (2 / (n : ℝ))) atTop - Real.exp 1 / (2 * Real.pi)) / 2
  have hε : 0 < ε := by dsimp only [ε]; linarith
  have hle := Filter.limsup_le_of_le hcob (hev ε hε)
  dsimp only [ε] at hle; linarith

end HermiteBeyondPiSq

