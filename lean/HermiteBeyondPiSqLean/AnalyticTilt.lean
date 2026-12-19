module

public import HermiteBeyondPiSqLean.StripSigns
public import HermiteBeyondPiSqLean.LatticeArcSaving
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

@[expose] public section

/-!
# Section 12: Constructing the Analytic Tilt `ψ`

Constructs the holomorphic tilt `ψ` directly via a single shifted cotangent Cauchy-type integral
\[
  F_{\sigma}(w) = -1 + \frac{1}{2} \int_{-\infty}^{\infty}
    \cot\!\bigl(T(w - i(u + i c_\sigma))\bigr)\, h_\sigma(u + i c_\sigma)\,du
\]
where `h_σ(t) = 1 + g_σ(t)` is an even rational function decaying like `O((1 + t²)^{-1})` with
poles bounded strictly away from `ℝ` by `c_σ = min(1/4, σ/50)`.

This single integral formula simultaneously yields:
- Holomorphy on the open enlarged strip `-c_σ < Re w < 2 - c_σ`, strictly containing `[0, 1] × ℝ`.
- Uniform bounds on `‖ψ‖, ‖ψ'‖, ‖ψ''‖, ‖ψ'''‖` on `[-δ_ψ, 1 + δ_ψ] × ℝ` (`δ_ψ = c_σ / 2`).
- Conjugation symmetry `ψ(conj w) = conj(ψ(w))` (hence real on the real axis).
- Exact boundary values `Re ψ(1 + iy) = -κ` (eq. (61)) and `Re ψ(iy) = κ g_σ(y)` (eq. (62)),
  giving `Re ψ(iy) ≤ -κ y² / (1 + y²)` off `arcI`.
- `ψ(0) = 0` and `ψ'(0) = 1` (eq. (60)), with `κ = 1 / d_* > 0` for a chosen `σ ∈ (0, 1/8]`.
-/

noncomputable section

open Set Filter MeasureTheory Topology Complex
open scoped Real

namespace HermiteBeyondPiSq

/-! ### 1. Horizontal contour shifting without poles -/

/-- Horizontal contour shift without poles: if `F` is holomorphic on `ℝ × [c, d]`, integrable on
both horizontal edges, and has vanishing vertical caps at `±R`, then the two horizontal integrals
are equal. -/
lemma horizontal_shift_strip {c d : ℝ} {F : ℂ → ℂ} (hcd : c ≤ d)
    (hF : DifferentiableOn ℂ F (Set.univ ×ℂ Set.Icc c d))
    (hintc : Integrable (fun x : ℝ => F ((x : ℂ) + (c : ℂ) * I)) volume)
    (hintd : Integrable (fun x : ℝ => F ((x : ℂ) + (d : ℂ) * I)) volume)
    (hright : Tendsto (fun R : ℝ => ∫ y : ℝ in c..d, F ((R : ℂ) + (y : ℂ) * I)) atTop (𝓝 0))
    (hleft : Tendsto (fun R : ℝ => ∫ y : ℝ in c..d, F (((-R : ℝ) : ℂ) + (y : ℂ) * I)) atTop (𝓝 0)) :
    (∫ x : ℝ, F ((x : ℂ) + (c : ℂ) * I)) = (∫ x : ℝ, F ((x : ℂ) + (d : ℂ) * I)) := by
  have hdiff : ∀ R : ℝ, 0 ≤ R →
      (∫ x : ℝ in (-R)..R, F ((x : ℂ) + (c : ℂ) * I)) -
      (∫ x : ℝ in (-R)..R, F ((x : ℂ) + (d : ℂ) * I)) =
      -I * ((∫ y : ℝ in c..d, F ((R : ℂ) + (y : ℂ) * I)) -
            (∫ y : ℝ in c..d, F (((-R : ℝ) : ℂ) + (y : ℂ) * I))) := by
    intro R hR
    have hrect : (Set.uIcc (-R) R ×ℂ Set.uIcc c d) ⊆ (Set.univ ×ℂ Set.Icc c d) := by
      rw [Set.uIcc_of_le hcd]
      exact Set.inter_subset_inter (Set.preimage_mono (Set.subset_univ _)) subset_rfl
    have hz := Complex.integral_boundary_rect_eq_zero_of_differentiableOn
      F (⟨-R, c⟩ : ℂ) (⟨R, d⟩ : ℂ) (hF.mono (by simpa using hrect))
    simp only [smul_eq_mul] at hz
    linear_combination hz
  have hlhs : Tendsto (fun R : ℝ =>
      (∫ x : ℝ in (-R)..R, F ((x : ℂ) + (c : ℂ) * I)) -
      (∫ x : ℝ in (-R)..R, F ((x : ℂ) + (d : ℂ) * I))) atTop
      (𝓝 ((∫ x : ℝ, F ((x : ℂ) + (c : ℂ) * I)) - (∫ x : ℝ, F ((x : ℂ) + (d : ℂ) * I)))) := by
    exact (MeasureTheory.intervalIntegral_tendsto_integral hintc tendsto_neg_atTop_atBot tendsto_id).sub
      (MeasureTheory.intervalIntegral_tendsto_integral hintd tendsto_neg_atTop_atBot tendsto_id)
  have hrhs : Tendsto (fun R : ℝ =>
      -I * ((∫ y : ℝ in c..d, F ((R : ℂ) + (y : ℂ) * I)) -
            (∫ y : ℝ in c..d, F (((-R : ℝ) : ℂ) + (y : ℂ) * I)))) atTop (𝓝 0) := by
    simpa using (hright.sub hleft).const_mul (-I)
  have hzero : (∫ x : ℝ, F ((x : ℂ) + (c : ℂ) * I)) - (∫ x : ℝ, F ((x : ℂ) + (d : ℂ) * I)) = 0 := by
    refine tendsto_nhds_unique hlhs (hrhs.congr' ?_)
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR
    exact (hdiff R hR).symm
  exact sub_eq_zero.mp hzero

/-! ### 2. The rational boundary profile `g_σ` and `h_σ = 1 + g_σ` -/

def aTilt : ℝ := 5 / 2
def bTilt : ℝ := 3
def yTilt : ℝ := 11 / 4

/-- Real boundary profile `g_σ(y)` on the left edge (Section 12). -/
def gTiltR (σ y : ℝ) : ℝ :=
  -y ^ 2 / (1 + y ^ 2) +
    y ^ 2 * (y ^ 2 - aTilt ^ 2) * (bTilt ^ 2 - y ^ 2) / ((y ^ 2 - yTilt ^ 2) ^ 2 + σ ^ 2) ^ 2

/-- Real shifted profile `h_σ(y) = 1 + g_σ(y)`. -/
def hTiltR (σ y : ℝ) : ℝ := 1 + gTiltR σ y

/-- Complex rational extension `h_σ(t)` of `1 + g_σ(t)`. -/
def hTiltC (σ : ℝ) (t : ℂ) : ℂ :=
  1 / (1 + t ^ 2) +
    t ^ 2 * (t ^ 2 - (aTilt : ℂ) ^ 2) * ((bTilt : ℂ) ^ 2 - t ^ 2) /
      ((t ^ 2 - (yTilt : ℂ) ^ 2) ^ 2 + (σ : ℂ) ^ 2) ^ 2

/-- Half-width of the horizontal analyticity band around `ℝ` for `hTiltC σ`. -/
def cTilt (σ : ℝ) : ℝ := min (1 / 4) (σ / 50)

lemma cTilt_pos {σ : ℝ} (hσ : 0 < σ) : 0 < cTilt σ :=
  lt_min (by norm_num) (by positivity)

lemma cTilt_le_quarter (σ : ℝ) : cTilt σ ≤ 1 / 4 := min_le_left _ _
lemma cTilt_le_div50 (σ : ℝ) : cTilt σ ≤ σ / 50 := min_le_right _ _

lemma gTiltR_zero (σ : ℝ) : gTiltR σ 0 = 0 := by
  unfold gTiltR; simp

lemma gTiltR_even (σ y : ℝ) : gTiltR σ (-y) = gTiltR σ y := by
  unfold gTiltR; simp

lemma gTiltR_le_off_arc {σ y : ℝ} (hy : y ∉ arcI) :
    gTiltR σ y ≤ -y ^ 2 / (1 + y ^ 2) := by
  unfold gTiltR
  suffices h : y ^ 2 * (y ^ 2 - aTilt ^ 2) * (bTilt ^ 2 - y ^ 2) /
      ((y ^ 2 - yTilt ^ 2) ^ 2 + σ ^ 2) ^ 2 ≤ 0 by linarith
  refine div_nonpos_of_nonpos_of_nonneg ?_ (sq_nonneg _)
  have hnot : ¬(5 / 2 ≤ |y| ∧ |y| ≤ 3) := hy
  have hprod : (y ^ 2 - aTilt ^ 2) * (bTilt ^ 2 - y ^ 2) ≤ 0 := by
    unfold aTilt bTilt
    by_cases h1 : |y| < 5 / 2
    · have hsq1 : y ^ 2 < (5 / 2) ^ 2 := by
        rw [← sq_abs]; exact pow_lt_pow_left₀ h1 (abs_nonneg y) two_ne_zero
      have hsq2 : y ^ 2 ≤ 3 ^ 2 := by linarith
      nlinarith
    · push Not at h1
      have h2 : 3 < |y| := lt_of_not_ge fun hle => hnot ⟨h1, hle⟩
      have hsq1 : (5 / 2) ^ 2 ≤ y ^ 2 := by
        rw [← sq_abs y]; exact pow_le_pow_left₀ (by norm_num) h1 2
      have hsq2 : 3 ^ 2 < y ^ 2 := by
        rw [← sq_abs y]; exact pow_lt_pow_left₀ h2 (by norm_num) two_ne_zero
      nlinarith
  rw [mul_assoc]
  exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg y) hprod

lemma hTiltC_ofReal (σ y : ℝ) : hTiltC σ (y : ℂ) = (hTiltR σ y : ℂ) := by
  unfold hTiltC hTiltR gTiltR
  have h1 : (1 : ℝ) + -y ^ 2 / (1 + y ^ 2) = 1 / (1 + y ^ 2) := by
    have hden : (1 : ℝ) + y ^ 2 ≠ 0 := by positivity
    field_simp [hden]; ring
  have h2 : (1 : ℝ) + (-y ^ 2 / (1 + y ^ 2) +
      y ^ 2 * (y ^ 2 - aTilt ^ 2) * (bTilt ^ 2 - y ^ 2) / ((y ^ 2 - yTilt ^ 2) ^ 2 + σ ^ 2) ^ 2) =
      1 / (1 + y ^ 2) +
      y ^ 2 * (y ^ 2 - aTilt ^ 2) * (bTilt ^ 2 - y ^ 2) / ((y ^ 2 - yTilt ^ 2) ^ 2 + σ ^ 2) ^ 2 := by
    linarith
  rw [h2]; push_cast; rfl

lemma hTiltC_even (σ : ℝ) (t : ℂ) : hTiltC σ (-t) = hTiltC σ t := by
  unfold hTiltC; simp

lemma hTiltC_conj (σ : ℝ) (t : ℂ) :
    hTiltC σ (starRingEnd ℂ t) = starRingEnd ℂ (hTiltC σ t) := by
  unfold hTiltC
  simp only [map_add, map_div₀, map_one, map_pow, map_mul, map_sub, Complex.conj_ofReal]

/-- First denominator lower bound on `|Im t| ≤ cTilt σ`: `‖1 + t²‖ ≥ (15/16) (1 + Re(t)²)`. -/
lemma hTiltC_denom1_lb {σ : ℝ} {t : ℂ} (him : |t.im| ≤ cTilt σ) :
    (15 / 16 : ℝ) * (1 + t.re ^ 2) ≤ ‖1 + t ^ 2‖ := by
  have hv : |t.im| ≤ 1 / 4 := him.trans (cTilt_le_quarter σ)
  have hv2 : t.im ^ 2 ≤ 1 / 16 := by
    rw [← sq_abs]; nlinarith [abs_nonneg t.im]
  have hre : (1 + t ^ 2).re = 1 + t.re ^ 2 - t.im ^ 2 := by
    simp [sq, mul_re]; ring
  calc (15 / 16 : ℝ) * (1 + t.re ^ 2)
      ≤ 1 + t.re ^ 2 - t.im ^ 2 := by nlinarith [sq_nonneg t.re]
    _ = (1 + t ^ 2).re := hre.symm
    _ ≤ ‖1 + t ^ 2‖ := Complex.re_le_norm _

/-- Second denominator lower bound on `|Im t| ≤ cTilt σ` for `0 < σ ≤ 1`:
`‖(t² - y_*²)² + σ²‖ ≥ (σ² / 30000) * (1 + Re(t)²)²`. -/
lemma hTiltC_denom2_lb {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ ≤ 1) {t : ℂ} (him : |t.im| ≤ cTilt σ) :
    (σ ^ 2 / 30000 : ℝ) * (1 + t.re ^ 2) ^ 2 ≤
      ‖(t ^ 2 - (yTilt : ℂ) ^ 2) ^ 2 + (σ : ℂ) ^ 2‖ := by
  set z : ℂ := t ^ 2 - (yTilt : ℂ) ^ 2
  have hfac : z ^ 2 + (σ : ℂ) ^ 2 = (z - (σ : ℂ) * I) * (z + (σ : ℂ) * I) := by
    have hI2 : I ^ 2 = -1 := I_sq
    linear_combination (σ : ℂ) ^ 2 * hI2
  rw [hfac, norm_mul]
  have hv1 : |t.im| ≤ 1 / 4 := him.trans (cTilt_le_quarter σ)
  have hv2 : |t.im| ≤ σ / 50 := him.trans (cTilt_le_div50 σ)
  have hz_re : z.re = t.re ^ 2 - t.im ^ 2 - yTilt ^ 2 := by
    dsimp only [z]; simp [sq, mul_re]
  have hz_im : z.im = 2 * t.re * t.im := by
    dsimp only [z]; simp [sq, mul_im]; ring
  by_cases hu : |t.re| ≤ 10
  · have hzim : |z.im| ≤ (2 / 5 : ℝ) * σ := by
      rw [hz_im, abs_mul, abs_mul, abs_of_pos two_pos]
      calc 2 * |t.re| * |t.im| ≤ 2 * 10 * (σ / 50) := by
            have h1 : 2 * |t.re| ≤ 2 * 10 := by linarith
            exact mul_le_mul h1 hv2 (abs_nonneg _) (by positivity)
        _ = (2 / 5 : ℝ) * σ := by ring
    have h1 : (3 / 5 : ℝ) * σ ≤ ‖z - (σ : ℂ) * I‖ := by
      have him_eq : (z - (σ : ℂ) * I).im = z.im - σ := by simp
      have habs : (3 / 5 : ℝ) * σ ≤ |(z - (σ : ℂ) * I).im| := by
        rw [him_eq]; linarith [(abs_le.mp hzim).2, neg_le_abs (z.im - σ)]
      exact habs.trans (Complex.abs_im_le_norm _)
    have h2 : (3 / 5 : ℝ) * σ ≤ ‖z + (σ : ℂ) * I‖ := by
      have him_eq : (z + (σ : ℂ) * I).im = z.im + σ := by simp
      have habs : (3 / 5 : ℝ) * σ ≤ |(z + (σ : ℂ) * I).im| := by
        rw [him_eq]; linarith [(abs_le.mp hzim).1, le_abs_self (z.im + σ)]
      exact habs.trans (Complex.abs_im_le_norm _)
    have hprod : (9 / 25 : ℝ) * σ ^ 2 ≤ ‖z - (σ : ℂ) * I‖ * ‖z + (σ : ℂ) * I‖ := by
      calc (9 / 25 : ℝ) * σ ^ 2 = ((3 / 5 : ℝ) * σ) * ((3 / 5 : ℝ) * σ) := by ring
        _ ≤ ‖z - (σ : ℂ) * I‖ * ‖z + (σ : ℂ) * I‖ :=
          mul_le_mul h1 h2 (by positivity) (norm_nonneg _)
    have hu2 : t.re ^ 2 ≤ 100 := by
      rw [← sq_abs]; nlinarith [abs_nonneg t.re]
    have h1u : (1 + t.re ^ 2) ^ 2 ≤ 10201 := by nlinarith
    have hcmp : (σ ^ 2 / 30000 : ℝ) * (1 + t.re ^ 2) ^ 2 ≤ (9 / 25 : ℝ) * σ ^ 2 := by
      have hsq : 0 ≤ σ ^ 2 := sq_nonneg σ
      nlinarith
    exact hcmp.trans hprod
  · push Not at hu
    have hu2 : 100 < t.re ^ 2 := by
      rw [← sq_abs]; nlinarith [abs_nonneg t.re]
    have hv_sq : t.im ^ 2 ≤ 1 / 16 := by
      rw [← sq_abs]; nlinarith [abs_nonneg t.im]
    have hre_lb : (1 / 2 : ℝ) * (1 + t.re ^ 2) ≤ z.re := by
      rw [hz_re]; unfold yTilt; nlinarith
    have h1 : (1 / 2 : ℝ) * (1 + t.re ^ 2) ≤ ‖z - (σ : ℂ) * I‖ := by
      have hreq : (z - (σ : ℂ) * I).re = z.re := by simp
      rw [← hreq] at hre_lb
      exact hre_lb.trans (Complex.re_le_norm _)
    have h2 : (1 / 2 : ℝ) * (1 + t.re ^ 2) ≤ ‖z + (σ : ℂ) * I‖ := by
      have hreq : (z + (σ : ℂ) * I).re = z.re := by simp
      rw [← hreq] at hre_lb
      exact hre_lb.trans (Complex.re_le_norm _)
    have hprod : (1 / 4 : ℝ) * (1 + t.re ^ 2) ^ 2 ≤ ‖z - (σ : ℂ) * I‖ * ‖z + (σ : ℂ) * I‖ := by
      calc (1 / 4 : ℝ) * (1 + t.re ^ 2) ^ 2
          = ((1 / 2 : ℝ) * (1 + t.re ^ 2)) * ((1 / 2 : ℝ) * (1 + t.re ^ 2)) := by ring
        _ ≤ ‖z - (σ : ℂ) * I‖ * ‖z + (σ : ℂ) * I‖ :=
          mul_le_mul h1 h2 (by positivity) (norm_nonneg _)
    have hσ2 : σ ^ 2 ≤ 1 := by nlinarith
    have hcmp : (σ ^ 2 / 30000 : ℝ) * (1 + t.re ^ 2) ^ 2 ≤ (1 / 4 : ℝ) * (1 + t.re ^ 2) ^ 2 := by
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      linarith
    exact hcmp.trans hprod

/-- Uniform `O((1 + Re(t)²)^{-1})` bound on `hTiltC σ` across the closed horizontal band
`|Im t| ≤ cTilt σ`. -/
lemma norm_hTiltC_le {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ ≤ 1) :
    ∃ M : ℝ, 0 < M ∧ ∀ t : ℂ, |t.im| ≤ cTilt σ → ‖hTiltC σ t‖ ≤ M / (1 + t.re ^ 2) := by
  let M : ℝ := 2 + 80 * (30000 / σ ^ 2) ^ 2
  refine ⟨M, by dsimp only [M]; positivity, fun t him => ?_⟩
  have h1u : 0 < 1 + t.re ^ 2 := by positivity
  have hden1 : (15 / 16 : ℝ) * (1 + t.re ^ 2) ≤ ‖1 + t ^ 2‖ := hTiltC_denom1_lb him
  have hden2 : (σ ^ 2 / 30000 : ℝ) * (1 + t.re ^ 2) ^ 2 ≤
      ‖(t ^ 2 - (yTilt : ℂ) ^ 2) ^ 2 + (σ : ℂ) ^ 2‖ := hTiltC_denom2_lb hσ0 hσ1 him
  have ht2 : ‖t ^ 2‖ ≤ 1 + t.re ^ 2 := by
    rw [norm_pow, Complex.sq_norm, Complex.normSq_apply]
    have hv1 : |t.im| ≤ 1 / 4 := him.trans (cTilt_le_quarter σ)
    have hv2 : t.im ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg t.im]
    nlinarith
  have hterm1 : ‖(1 : ℂ) / (1 + t ^ 2)‖ ≤ 2 / (1 + t.re ^ 2) := by
    rw [norm_div, norm_one]
    have hpos : 0 < ‖1 + t ^ 2‖ := lt_of_lt_of_le (by positivity) hden1
    rw [div_le_div_iff₀ hpos h1u]
    nlinarith
  have hnum2 : ‖t ^ 2 * (t ^ 2 - (aTilt : ℂ) ^ 2) * ((bTilt : ℂ) ^ 2 - t ^ 2)‖ ≤
      80 * (1 + t.re ^ 2) ^ 3 := by
    rw [norm_mul, norm_mul]
    have ha : ‖t ^ 2 - (aTilt : ℂ) ^ 2‖ ≤ 8 * (1 + t.re ^ 2) := by
      have ha_n : ‖(aTilt : ℂ) ^ 2‖ = aTilt ^ 2 := by
        rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg (by unfold aTilt; norm_num)]
      calc ‖t ^ 2 - (aTilt : ℂ) ^ 2‖ ≤ ‖t ^ 2‖ + ‖(aTilt : ℂ) ^ 2‖ := norm_sub_le _ _
        _ = ‖t ^ 2‖ + aTilt ^ 2 := by rw [ha_n]
        _ ≤ 8 * (1 + t.re ^ 2) := by unfold aTilt; nlinarith [sq_nonneg t.re]
    have hb : ‖(bTilt : ℂ) ^ 2 - t ^ 2‖ ≤ 10 * (1 + t.re ^ 2) := by
      have hb_n : ‖(bTilt : ℂ) ^ 2‖ = bTilt ^ 2 := by
        rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg (by unfold bTilt; norm_num)]
      calc ‖(bTilt : ℂ) ^ 2 - t ^ 2‖ ≤ ‖(bTilt : ℂ) ^ 2‖ + ‖t ^ 2‖ := norm_sub_le _ _
        _ = bTilt ^ 2 + ‖t ^ 2‖ := by rw [hb_n]
        _ ≤ 10 * (1 + t.re ^ 2) := by unfold bTilt; nlinarith [sq_nonneg t.re]
    have h12 : ‖t ^ 2‖ * ‖t ^ 2 - (aTilt : ℂ) ^ 2‖ ≤ (1 + t.re ^ 2) * (8 * (1 + t.re ^ 2)) :=
      mul_le_mul ht2 ha (norm_nonneg _) h1u.le
    calc ‖t ^ 2‖ * ‖t ^ 2 - (aTilt : ℂ) ^ 2‖ * ‖(bTilt : ℂ) ^ 2 - t ^ 2‖
        ≤ (1 + t.re ^ 2) * (8 * (1 + t.re ^ 2)) * (10 * (1 + t.re ^ 2)) :=
          mul_le_mul h12 hb (norm_nonneg _) (by positivity)
      _ = 80 * (1 + t.re ^ 2) ^ 3 := by ring
  have hden2_sq : ((σ ^ 2 / 30000 : ℝ) * (1 + t.re ^ 2) ^ 2) ^ 2 ≤
      ‖((t ^ 2 - (yTilt : ℂ) ^ 2) ^ 2 + (σ : ℂ) ^ 2) ^ 2‖ := by
    rw [norm_pow]
    exact pow_le_pow_left₀ (by positivity) hden2 2
  have hterm2 : ‖t ^ 2 * (t ^ 2 - (aTilt : ℂ) ^ 2) * ((bTilt : ℂ) ^ 2 - t ^ 2) /
      ((t ^ 2 - (yTilt : ℂ) ^ 2) ^ 2 + (σ : ℂ) ^ 2) ^ 2‖ ≤
      80 * (30000 / σ ^ 2) ^ 2 / (1 + t.re ^ 2) := by
    rw [norm_div]
    have hpos_d : 0 < ‖((t ^ 2 - (yTilt : ℂ) ^ 2) ^ 2 + (σ : ℂ) ^ 2) ^ 2‖ :=
      lt_of_lt_of_le (by positivity) hden2_sq
    calc ‖t ^ 2 * (t ^ 2 - (aTilt : ℂ) ^ 2) * ((bTilt : ℂ) ^ 2 - t ^ 2)‖ /
          ‖((t ^ 2 - (yTilt : ℂ) ^ 2) ^ 2 + (σ : ℂ) ^ 2) ^ 2‖
        ≤ (80 * (1 + t.re ^ 2) ^ 3) / ((σ ^ 2 / 30000 : ℝ) * (1 + t.re ^ 2) ^ 2) ^ 2 :=
          div_le_div₀ (by positivity) hnum2 (by positivity) hden2_sq
      _ = 80 * (30000 / σ ^ 2) ^ 2 / (1 + t.re ^ 2) := by
          field_simp [hσ0.ne', h1u.ne']
  unfold hTiltC
  calc ‖1 / (1 + t ^ 2) + t ^ 2 * (t ^ 2 - (aTilt : ℂ) ^ 2) * ((bTilt : ℂ) ^ 2 - t ^ 2) /
        ((t ^ 2 - (yTilt : ℂ) ^ 2) ^ 2 + (σ : ℂ) ^ 2) ^ 2‖
      ≤ ‖(1 : ℂ) / (1 + t ^ 2)‖ +
        ‖t ^ 2 * (t ^ 2 - (aTilt : ℂ) ^ 2) * ((bTilt : ℂ) ^ 2 - t ^ 2) /
          ((t ^ 2 - (yTilt : ℂ) ^ 2) ^ 2 + (σ : ℂ) ^ 2) ^ 2‖ := norm_add_le _ _
    _ ≤ 2 / (1 + t.re ^ 2) + 80 * (30000 / σ ^ 2) ^ 2 / (1 + t.re ^ 2) :=
        add_le_add hterm1 hterm2
    _ = M / (1 + t.re ^ 2) := by dsimp only [M]; ring

lemma differentiableAt_hTiltC {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ ≤ 1) {t : ℂ}
    (him : |t.im| ≤ cTilt σ) : DifferentiableAt ℂ (hTiltC σ) t := by
  have hd1 : 1 + t ^ 2 ≠ 0 := by
    intro h; have hlb := hTiltC_denom1_lb him; rw [h, norm_zero] at hlb
    have : (0 : ℝ) < (15 / 16 : ℝ) * (1 + t.re ^ 2) := by positivity
    linarith
  have hd2 : ((t ^ 2 - (yTilt : ℂ) ^ 2) ^ 2 + (σ : ℂ) ^ 2) ^ 2 ≠ 0 := by
    apply pow_ne_zero 2
    intro h; have hlb := hTiltC_denom2_lb hσ0 hσ1 him; rw [h, norm_zero] at hlb
    have : (0 : ℝ) < (σ ^ 2 / 30000 : ℝ) * (1 + t.re ^ 2) ^ 2 := by positivity
    linarith
  unfold hTiltC
  have h1 : DifferentiableAt ℂ (fun z : ℂ => (1 : ℂ) / (1 + z ^ 2)) t :=
    (differentiableAt_const _).div ((differentiableAt_const _).add (differentiableAt_id.pow 2)) hd1
  have hnum : DifferentiableAt ℂ
      (fun z : ℂ => z ^ 2 * (z ^ 2 - (aTilt : ℂ) ^ 2) * ((bTilt : ℂ) ^ 2 - z ^ 2)) t :=
    ((differentiableAt_id.pow 2).mul ((differentiableAt_id.pow 2).sub (differentiableAt_const _))).mul
      ((differentiableAt_const _).sub (differentiableAt_id.pow 2))
  have hden : DifferentiableAt ℂ
      (fun z : ℂ => ((z ^ 2 - (yTilt : ℂ) ^ 2) ^ 2 + (σ : ℂ) ^ 2) ^ 2) t :=
    ((((differentiableAt_id.pow 2).sub (differentiableAt_const _)).pow 2).add
      (differentiableAt_const _)).pow 2
  exact h1.add (hnum.div hden hd2)

lemma integrable_hTiltC_line {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ ≤ 1) {v : ℝ} (hv : |v| ≤ cTilt σ) :
    Integrable (fun u : ℝ => hTiltC σ ((u : ℂ) + (v : ℂ) * I)) volume := by
  rcases norm_hTiltC_le hσ0 hσ1 with ⟨M, hM, hbd⟩
  have hcont : Continuous (fun u : ℝ => hTiltC σ ((u : ℂ) + (v : ℂ) * I)) := by
    refine continuous_iff_continuousAt.mpr fun u => ?_
    have him : |((u : ℂ) + (v : ℂ) * I).im| ≤ cTilt σ := by simpa using hv
    exact (differentiableAt_hTiltC hσ0 hσ1 him).continuousAt.comp
      (f := fun x : ℝ => (x : ℂ) + (v : ℂ) * I)
      (Complex.continuous_ofReal.add continuous_const).continuousAt
  have hint_dom : Integrable (fun u : ℝ => M * (1 + u ^ 2)⁻¹) volume :=
    integrable_inv_one_add_sq.const_mul M
  refine hint_dom.mono' hcont.aestronglyMeasurable (Eventually.of_forall fun u => ?_)
  have him : |((u : ℂ) + (v : ℂ) * I).im| ≤ cTilt σ := by simpa using hv
  have hre : ((u : ℂ) + (v : ℂ) * I).re = u := by simp
  have hle := hbd ((u : ℂ) + (v : ℂ) * I) him
  rw [hre, div_eq_mul_inv] at hle
  exact hle

/-! ### 3. Complex cotangent `cotT ζ = cot(T ζ)` and its first three derivatives -/

/-- Rescaled cotangent `cotT(ζ) = cos(T ζ) / sin(T ζ)` (`T = π/2`). -/
def cotT (ζ : ℂ) : ℂ := Complex.cos ((T : ℂ) * ζ) / Complex.sin ((T : ℂ) * ζ)

def cotT1 (ζ : ℂ) : ℂ := -(T : ℂ) / Complex.sin ((T : ℂ) * ζ) ^ 2

def cotT2 (ζ : ℂ) : ℂ := 2 * (T : ℂ) ^ 2 * cotT ζ / Complex.sin ((T : ℂ) * ζ) ^ 2

def cotT3 (ζ : ℂ) : ℂ :=
  -2 * (T : ℂ) ^ 3 * (1 / Complex.sin ((T : ℂ) * ζ) ^ 2 + 2 * cotT ζ ^ 2) /
    Complex.sin ((T : ℂ) * ζ) ^ 2

lemma norm_sin_sq_eq (a b : ℝ) :
    ‖Complex.sin ((a : ℂ) + (b : ℂ) * I)‖ ^ 2 = Real.sin a ^ 2 + Real.sinh b ^ 2 := by
  rw [Complex.sin_add, Complex.sin_mul_I, Complex.cos_mul_I, Complex.sq_norm, Complex.normSq_apply]
  have hre : (Complex.sin (a : ℂ) * Complex.cosh (b : ℂ) +
      Complex.cos (a : ℂ) * (Complex.sinh (b : ℂ) * I)).re = Real.sin a * Real.cosh b := by
    rw [← Complex.ofReal_sin, ← Complex.ofReal_cosh, ← Complex.ofReal_cos, ← Complex.ofReal_sinh]
    simp only [add_re, mul_re, ofReal_re, ofReal_im, I_re, I_im]; ring
  have him : (Complex.sin (a : ℂ) * Complex.cosh (b : ℂ) +
      Complex.cos (a : ℂ) * (Complex.sinh (b : ℂ) * I)).im = Real.cos a * Real.sinh b := by
    rw [← Complex.ofReal_sin, ← Complex.ofReal_cosh, ← Complex.ofReal_cos, ← Complex.ofReal_sinh]
    simp only [add_im, mul_im, mul_re, ofReal_re, ofReal_im, I_re, I_im]; ring
  rw [hre, him]
  have h1 := Real.cosh_sq' b
  have h2 := Real.sin_sq_add_cos_sq a
  nlinarith

lemma norm_cos_sq_eq (a b : ℝ) :
    ‖Complex.cos ((a : ℂ) + (b : ℂ) * I)‖ ^ 2 = Real.cos a ^ 2 + Real.sinh b ^ 2 := by
  rw [Complex.cos_add, Complex.sin_mul_I, Complex.cos_mul_I, Complex.sq_norm, Complex.normSq_apply]
  have hre : (Complex.cos (a : ℂ) * Complex.cosh (b : ℂ) -
      Complex.sin (a : ℂ) * (Complex.sinh (b : ℂ) * I)).re = Real.cos a * Real.cosh b := by
    rw [← Complex.ofReal_sin, ← Complex.ofReal_cosh, ← Complex.ofReal_cos, ← Complex.ofReal_sinh]
    simp only [sub_re, mul_re, ofReal_re, ofReal_im, I_re, I_im]; ring
  have him : (Complex.cos (a : ℂ) * Complex.cosh (b : ℂ) -
      Complex.sin (a : ℂ) * (Complex.sinh (b : ℂ) * I)).im = -(Real.sin a * Real.sinh b) := by
    rw [← Complex.ofReal_sin, ← Complex.ofReal_cosh, ← Complex.ofReal_cos, ← Complex.ofReal_sinh]
    simp only [sub_im, mul_im, mul_re, ofReal_re, ofReal_im, I_re, I_im]; ring
  rw [hre, him]
  have h1 := Real.cosh_sq' b
  have h2 := Real.sin_sq_add_cos_sq a
  nlinarith

lemma sin_T_re_im (ζ : ℂ) :
    (T : ℂ) * ζ = ((T * ζ.re : ℝ) : ℂ) + ((T * ζ.im : ℝ) : ℂ) * I := by
  apply Complex.ext <;> simp [mul_re, mul_im]

lemma norm_sin_T_ge_of_re {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) {ζ : ℂ}
    (hlo : δ ≤ ζ.re) (hhi : ζ.re ≤ 2 - δ) :
    Real.sin (T * δ) ≤ ‖Complex.sin ((T : ℂ) * ζ)‖ := by
  have hsin_pos : 0 < Real.sin (T * δ) := by
    refine Real.sin_pos_of_pos_of_lt_pi (mul_pos T_pos hδ0) ?_
    unfold T; nlinarith [Real.pi_pos]
  have hsin_le : Real.sin (T * δ) ≤ Real.sin (T * ζ.re) := by
    have hTlo : T * δ ≤ T * ζ.re := mul_le_mul_of_nonneg_left hlo T_pos.le
    have hThi : T * ζ.re ≤ Real.pi - T * δ := by
      have h1 := mul_le_mul_of_nonneg_left hhi T_pos.le
      have h2 : T * (2 - δ) = Real.pi - T * δ := by unfold T; ring
      linarith
    by_cases hmid : T * ζ.re ≤ Real.pi / 2
    · exact Real.sin_le_sin_of_le_of_le_pi_div_two
        (by linarith [mul_pos T_pos hδ0, Real.pi_pos]) hmid hTlo
    · push Not at hmid
      have h1 : Real.sin (T * ζ.re) = Real.sin (Real.pi - T * ζ.re) := (Real.sin_pi_sub _).symm
      rw [h1]
      exact Real.sin_le_sin_of_le_of_le_pi_div_two
        (by linarith [mul_pos T_pos hδ0, Real.pi_pos]) (by linarith) (by linarith)
  have hsq : Real.sin (T * δ) ^ 2 ≤ ‖Complex.sin ((T : ℂ) * ζ)‖ ^ 2 := by
    rw [sin_T_re_im, norm_sin_sq_eq]
    have h2 : Real.sin (T * δ) ^ 2 ≤ Real.sin (T * ζ.re) ^ 2 :=
      pow_le_pow_left₀ hsin_pos.le hsin_le 2
    nlinarith [sq_nonneg (Real.sinh (T * ζ.im))]
  nlinarith [norm_nonneg (Complex.sin ((T : ℂ) * ζ))]

lemma sin_T_ne_zero_of_re {ζ : ℂ} (hlo : 0 < ζ.re) (hhi : ζ.re < 2) :
    Complex.sin ((T : ℂ) * ζ) ≠ 0 := by
  let δ : ℝ := min (min ζ.re (2 - ζ.re)) 1
  have hδ0 : 0 < δ := lt_min (lt_min hlo (sub_pos.mpr hhi)) one_pos
  have hδ1 : δ ≤ 1 := min_le_right _ _
  have hδ_re : δ ≤ ζ.re := le_trans (min_le_left _ _) (min_le_left _ _)
  have hδ_2 : δ ≤ 2 - ζ.re := le_trans (min_le_left _ _) (min_le_right _ _)
  have hge := norm_sin_T_ge_of_re hδ0 hδ1 hδ_re (by linarith)
  have hpos : 0 < Real.sin (T * δ) :=
    Real.sin_pos_of_pos_of_lt_pi (mul_pos T_pos hδ0) (by unfold T; nlinarith [Real.pi_pos])
  intro h0; rw [h0, norm_zero] at hge; linarith

lemma norm_cotT_le_of_re {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) {ζ : ℂ}
    (hlo : δ ≤ ζ.re) (hhi : ζ.re ≤ 2 - δ) :
    ‖cotT ζ‖ ≤ 1 / Real.sin (T * δ) := by
  have hsin_pos : 0 < Real.sin (T * δ) :=
    Real.sin_pos_of_pos_of_lt_pi (mul_pos T_pos hδ0) (by unfold T; nlinarith [Real.pi_pos])
  have hsin_le1 : Real.sin (T * δ) ≤ 1 := Real.sin_le_one _
  have hlb := norm_sin_T_ge_of_re hδ0 hδ1 hlo hhi
  have hs_pos : 0 < ‖Complex.sin ((T : ℂ) * ζ)‖ := lt_of_lt_of_le hsin_pos hlb
  unfold cotT; rw [norm_div, div_le_div_iff₀ hs_pos hsin_pos, one_mul]
  have hsq : (‖Complex.cos ((T : ℂ) * ζ)‖ * Real.sin (T * δ)) ^ 2 ≤
      ‖Complex.sin ((T : ℂ) * ζ)‖ ^ 2 := by
    rw [mul_pow, sin_T_re_im, norm_cos_sq_eq, norm_sin_sq_eq]
    have hcos_le1 : Real.cos (T * ζ.re) ^ 2 ≤ 1 := by
      have := Real.sin_sq_add_cos_sq (T * ζ.re); nlinarith [sq_nonneg (Real.sin (T * ζ.re))]
    have hsin_sq : Real.sin (T * δ) ^ 2 ≤ 1 := by nlinarith
    have hsin_le_re : Real.sin (T * δ) ^ 2 ≤ Real.sin (T * ζ.re) ^ 2 := by
      have hTlo : T * δ ≤ T * ζ.re := mul_le_mul_of_nonneg_left hlo T_pos.le
      have hThi : T * ζ.re ≤ Real.pi - T * δ := by
        have h1 := mul_le_mul_of_nonneg_left hhi T_pos.le
        have h2 : T * (2 - δ) = Real.pi - T * δ := by unfold T; ring
        linarith
      have hle : Real.sin (T * δ) ≤ Real.sin (T * ζ.re) := by
        by_cases hmid : T * ζ.re ≤ Real.pi / 2
        · exact Real.sin_le_sin_of_le_of_le_pi_div_two
            (by linarith [mul_pos T_pos hδ0, Real.pi_pos]) hmid hTlo
        · push Not at hmid
          rw [show Real.sin (T * ζ.re) = Real.sin (Real.pi - T * ζ.re) from (Real.sin_pi_sub _).symm]
          exact Real.sin_le_sin_of_le_of_le_pi_div_two
            (by linarith [mul_pos T_pos hδ0, Real.pi_pos]) (by linarith) (by linarith)
      exact pow_le_pow_left₀ hsin_pos.le hle 2
    nlinarith [sq_nonneg (Real.sinh (T * ζ.im)), sq_nonneg (Real.sin (T * δ))]
  nlinarith [norm_nonneg (Complex.cos ((T : ℂ) * ζ)), norm_nonneg (Complex.sin ((T : ℂ) * ζ))]

lemma norm_cotT_le_of_im {ζ : ℂ} (him : 1 ≤ |ζ.im|) :
    ‖cotT ζ‖ ≤ Real.cosh T / Real.sinh T := by
  have hshT_pos : 0 < Real.sinh T := Real.sinh_pos_iff.mpr T_pos
  have hsh_le : Real.sinh T ≤ |Real.sinh (T * ζ.im)| := by
    have hT_le : T ≤ T * |ζ.im| := by nlinarith [T_pos]
    have hmono : Real.sinh T ≤ Real.sinh (T * |ζ.im|) := Real.sinh_le_sinh.mpr hT_le
    rcases le_total 0 ζ.im with h0 | h0
    · rw [abs_of_nonneg h0] at hmono
      rwa [abs_of_nonneg (Real.sinh_nonneg_iff.mpr (mul_nonneg T_pos.le h0))]
    · rw [abs_of_nonpos h0, mul_neg, Real.sinh_neg] at hmono
      have hneg : Real.sinh (T * ζ.im) ≤ 0 := Real.sinh_nonpos_iff.mpr (mul_nonpos_of_nonneg_of_nonpos T_pos.le h0)
      rw [abs_of_nonpos hneg]; exact hmono
  have hsh_sq : Real.sinh T ^ 2 ≤ Real.sinh (T * ζ.im) ^ 2 := by
    rw [← sq_abs (Real.sinh (T * ζ.im))]
    exact pow_le_pow_left₀ hshT_pos.le hsh_le 2
  have hs_sq_ge : Real.sinh T ^ 2 ≤ ‖Complex.sin ((T : ℂ) * ζ)‖ ^ 2 := by
    rw [sin_T_re_im, norm_sin_sq_eq]; nlinarith [sq_nonneg (Real.sin (T * ζ.re))]
  have hs_pos : 0 < ‖Complex.sin ((T : ℂ) * ζ)‖ := by
    have hsh_sq_pos : 0 < Real.sinh T ^ 2 := sq_pos_of_pos hshT_pos
    nlinarith [norm_nonneg (Complex.sin ((T : ℂ) * ζ))]
  unfold cotT; rw [norm_div, div_le_div_iff₀ hs_pos hshT_pos]
  have hsq : (‖Complex.cos ((T : ℂ) * ζ)‖ * Real.sinh T) ^ 2 ≤
      (Real.cosh T * ‖Complex.sin ((T : ℂ) * ζ)‖) ^ 2 := by
    rw [mul_pow, mul_pow, sin_T_re_im, norm_cos_sq_eq, norm_sin_sq_eq]
    have hcos_le1 : Real.cos (T * ζ.re) ^ 2 ≤ 1 := by
      have := Real.sin_sq_add_cos_sq (T * ζ.re); nlinarith [sq_nonneg (Real.sin (T * ζ.re))]
    have hch_eq : Real.cosh T ^ 2 = 1 + Real.sinh T ^ 2 := by linarith [Real.cosh_sq' T]
    nlinarith [sq_nonneg (Real.sin (T * ζ.re)), sq_nonneg (Real.sinh (T * ζ.im))]
  have hnn1 : 0 ≤ ‖Complex.cos ((T : ℂ) * ζ)‖ * Real.sinh T := mul_nonneg (norm_nonneg _) hshT_pos.le
  have hnn2 : 0 ≤ Real.cosh T * ‖Complex.sin ((T : ℂ) * ζ)‖ := mul_nonneg (Real.cosh_pos T).le (norm_nonneg _)
  nlinarith

lemma hasDerivAt_cotT {ζ : ℂ} (hsin : Complex.sin ((T : ℂ) * ζ) ≠ 0) :
    HasDerivAt cotT (cotT1 ζ) ζ := by
  unfold cotT cotT1
  have hlin : HasDerivAt (fun z : ℂ => (T : ℂ) * z) (T : ℂ) ζ := by
    simpa using (hasDerivAt_id ζ).const_mul (T : ℂ)
  have hcos : HasDerivAt (fun z : ℂ => Complex.cos ((T : ℂ) * z))
      (-Complex.sin ((T : ℂ) * ζ) * (T : ℂ)) ζ := hlin.ccos
  have hsin_d : HasDerivAt (fun z : ℂ => Complex.sin ((T : ℂ) * z))
      (Complex.cos ((T : ℂ) * ζ) * (T : ℂ)) ζ := hlin.csin
  convert hcos.div hsin_d hsin using 1
  have hpyth := Complex.sin_sq_add_cos_sq ((T : ℂ) * ζ)
  field_simp [hsin]
  linear_combination (T : ℂ) * hpyth

lemma hasDerivAt_cotT1 {ζ : ℂ} (hsin : Complex.sin ((T : ℂ) * ζ) ≠ 0) :
    HasDerivAt cotT1 (cotT2 ζ) ζ := by
  unfold cotT1 cotT2 cotT
  have hlin : HasDerivAt (fun z : ℂ => (T : ℂ) * z) (T : ℂ) ζ := by
    simpa using (hasDerivAt_id ζ).const_mul (T : ℂ)
  have hsin_d : HasDerivAt (fun z : ℂ => Complex.sin ((T : ℂ) * z))
      (Complex.cos ((T : ℂ) * ζ) * (T : ℂ)) ζ := hlin.csin
  have hsq : HasDerivAt (fun z : ℂ => Complex.sin ((T : ℂ) * z) ^ 2)
      (2 * Complex.sin ((T : ℂ) * ζ) * (Complex.cos ((T : ℂ) * ζ) * (T : ℂ))) ζ := by
    convert hsin_d.pow 2 using 1; simp
  convert (hasDerivAt_const ζ (-(T : ℂ))).div hsq (pow_ne_zero 2 hsin) using 1
  field_simp [hsin]; ring

lemma hasDerivAt_cotT2 {ζ : ℂ} (hsin : Complex.sin ((T : ℂ) * ζ) ≠ 0) :
    HasDerivAt cotT2 (cotT3 ζ) ζ := by
  unfold cotT2 cotT3
  have hlin : HasDerivAt (fun z : ℂ => (T : ℂ) * z) (T : ℂ) ζ := by
    simpa using (hasDerivAt_id ζ).const_mul (T : ℂ)
  have hsin_d : HasDerivAt (fun z : ℂ => Complex.sin ((T : ℂ) * z))
      (Complex.cos ((T : ℂ) * ζ) * (T : ℂ)) ζ := hlin.csin
  have hsq : HasDerivAt (fun z : ℂ => Complex.sin ((T : ℂ) * z) ^ 2)
      (2 * Complex.sin ((T : ℂ) * ζ) * (Complex.cos ((T : ℂ) * ζ) * (T : ℂ))) ζ := by
    convert hsin_d.pow 2 using 1; simp
  have hnum : HasDerivAt (fun z : ℂ => 2 * (T : ℂ) ^ 2 * cotT z)
      (2 * (T : ℂ) ^ 2 * cotT1 ζ) ζ := (hasDerivAt_cotT hsin).const_mul _
  convert hnum.div hsq (pow_ne_zero 2 hsin) using 1
  unfold cotT cotT1
  field_simp [hsin]; ring

lemma norm_cotT1_le_of_re {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) {ζ : ℂ}
    (hlo : δ ≤ ζ.re) (hhi : ζ.re ≤ 2 - δ) :
    ‖cotT1 ζ‖ ≤ T / Real.sin (T * δ) ^ 2 := by
  have hsin_pos : 0 < Real.sin (T * δ) :=
    Real.sin_pos_of_pos_of_lt_pi (mul_pos T_pos hδ0) (by unfold T; nlinarith [Real.pi_pos])
  have hlb := norm_sin_T_ge_of_re hδ0 hδ1 hlo hhi
  unfold cotT1
  rw [norm_div, norm_neg, Complex.norm_real, Real.norm_of_nonneg T_pos.le, norm_pow]
  exact div_le_div_of_nonneg_left T_pos.le (sq_pos_of_pos hsin_pos) (pow_le_pow_left₀ hsin_pos.le hlb 2)

lemma norm_cotT2_le_of_re {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) {ζ : ℂ}
    (hlo : δ ≤ ζ.re) (hhi : ζ.re ≤ 2 - δ) :
    ‖cotT2 ζ‖ ≤ 2 * T ^ 2 / Real.sin (T * δ) ^ 3 := by
  have hsin_pos : 0 < Real.sin (T * δ) :=
    Real.sin_pos_of_pos_of_lt_pi (mul_pos T_pos hδ0) (by unfold T; nlinarith [Real.pi_pos])
  have hlb := norm_sin_T_ge_of_re hδ0 hδ1 hlo hhi
  have hcot := norm_cotT_le_of_re hδ0 hδ1 hlo hhi
  unfold cotT2
  rw [norm_div, norm_mul, norm_mul, norm_pow, norm_pow,
    show ‖(2 : ℂ)‖ = 2 by norm_num, Complex.norm_real, Real.norm_of_nonneg T_pos.le]
  calc 2 * T ^ 2 * ‖cotT ζ‖ / ‖Complex.sin ((T : ℂ) * ζ)‖ ^ 2
      ≤ 2 * T ^ 2 * (1 / Real.sin (T * δ)) / Real.sin (T * δ) ^ 2 :=
        div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hcot (by positivity))
          (sq_pos_of_pos hsin_pos) (pow_le_pow_left₀ hsin_pos.le hlb 2)
    _ = 2 * T ^ 2 / Real.sin (T * δ) ^ 3 := by ring

lemma norm_cotT3_le_of_re {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) {ζ : ℂ}
    (hlo : δ ≤ ζ.re) (hhi : ζ.re ≤ 2 - δ) :
    ‖cotT3 ζ‖ ≤ 6 * T ^ 3 / Real.sin (T * δ) ^ 4 := by
  have hsin_pos : 0 < Real.sin (T * δ) :=
    Real.sin_pos_of_pos_of_lt_pi (mul_pos T_pos hδ0) (by unfold T; nlinarith [Real.pi_pos])
  have hlb := norm_sin_T_ge_of_re hδ0 hδ1 hlo hhi
  have hcot := norm_cotT_le_of_re hδ0 hδ1 hlo hhi
  have hbr : ‖1 / Complex.sin ((T : ℂ) * ζ) ^ 2 + 2 * cotT ζ ^ 2‖ ≤ 3 / Real.sin (T * δ) ^ 2 := by
    calc ‖1 / Complex.sin ((T : ℂ) * ζ) ^ 2 + 2 * cotT ζ ^ 2‖
        ≤ ‖(1 : ℂ) / Complex.sin ((T : ℂ) * ζ) ^ 2‖ + ‖(2 : ℂ) * cotT ζ ^ 2‖ := norm_add_le _ _
      _ = 1 / ‖Complex.sin ((T : ℂ) * ζ)‖ ^ 2 + 2 * ‖cotT ζ‖ ^ 2 := by
          rw [norm_div, norm_one, norm_pow, norm_mul, norm_pow, show ‖(2 : ℂ)‖ = 2 by norm_num]
      _ ≤ 1 / Real.sin (T * δ) ^ 2 + 2 * (1 / Real.sin (T * δ)) ^ 2 := by
          refine add_le_add (div_le_div_of_nonneg_left zero_le_one (sq_pos_of_pos hsin_pos)
            (pow_le_pow_left₀ hsin_pos.le hlb 2))
            (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hcot 2) two_pos.le)
      _ = 3 / Real.sin (T * δ) ^ 2 := by ring
  unfold cotT3
  rw [norm_div, norm_mul, norm_mul, norm_neg, norm_pow, norm_pow,
    show ‖(2 : ℂ)‖ = 2 by norm_num, Complex.norm_real, Real.norm_of_nonneg T_pos.le]
  calc 2 * T ^ 3 * ‖1 / Complex.sin ((T : ℂ) * ζ) ^ 2 + 2 * cotT ζ ^ 2‖ /
        ‖Complex.sin ((T : ℂ) * ζ)‖ ^ 2
      ≤ 2 * T ^ 3 * (3 / Real.sin (T * δ) ^ 2) / Real.sin (T * δ) ^ 2 :=
        div_le_div₀ (mul_nonneg (mul_nonneg two_pos.le (pow_nonneg T_pos.le 3))
            (div_nonneg (by norm_num) (sq_nonneg _)))
          (mul_le_mul_of_nonneg_left hbr (mul_nonneg two_pos.le (pow_nonneg T_pos.le 3)))
          (sq_pos_of_pos hsin_pos) (pow_le_pow_left₀ hsin_pos.le hlb 2)
    _ = 6 * T ^ 3 / Real.sin (T * δ) ^ 4 := by ring

lemma cotT_neg (ζ : ℂ) : cotT (-ζ) = -cotT ζ := by
  unfold cotT; rw [mul_neg, Complex.cos_neg, Complex.sin_neg, div_neg]

lemma cotT_conj (ζ : ℂ) : cotT (starRingEnd ℂ ζ) = starRingEnd ℂ (cotT ζ) := by
  unfold cotT
  rw [map_div₀, ← Complex.cos_conj, ← Complex.sin_conj, map_mul, Complex.conj_ofReal]

lemma cotT_one_add_im_re (u : ℝ) : (cotT (1 + (u : ℂ) * I)).re = 0 := by
  unfold cotT
  have harg : (T : ℂ) * (1 + (u : ℂ) * I) = (Real.pi : ℂ) / 2 + ((T * u : ℝ) : ℂ) * I := by
    unfold T; push_cast; ring
  rw [harg, Complex.cos_add, Complex.sin_add, Complex.cos_pi_div_two, Complex.sin_pi_div_two]
  simp only [zero_mul, one_mul, zero_sub, add_zero, Complex.sin_mul_I, Complex.cos_mul_I]
  rw [← Complex.ofReal_sinh, ← Complex.ofReal_cosh]
  have heq : -(((Real.sinh (T * u) : ℝ) : ℂ) * I) / ((Real.cosh (T * u) : ℝ) : ℂ) =
      ((-(Real.sinh (T * u) / Real.cosh (T * u)) : ℝ) : ℂ) * I := by
    push_cast; ring
  rw [heq]; simp only [mul_re, ofReal_re, ofReal_im, I_re, I_im]; ring

lemma re_half_cotT {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (u : ℝ) :
    ((1 / 2 : ℂ) * cotT ((s : ℂ) + (u : ℂ) * I)).re =
      Real.sin (Real.pi * s) / (2 * (Real.cosh (Real.pi * u) - Real.cos (Real.pi * s))) := by
  set a := T * s
  set b := T * u
  have h2a : 2 * a = Real.pi * s := by dsimp only [a]; unfold T; ring
  have h2b : 2 * b = Real.pi * u := by dsimp only [b]; unfold T; ring
  have harg : (T : ℂ) * ((s : ℂ) + (u : ℂ) * I) = (a : ℂ) + (b : ℂ) * I := by
    dsimp only [a, b]; push_cast; ring
  unfold cotT
  rw [harg, Complex.cos_add, Complex.sin_add, Complex.sin_mul_I, Complex.cos_mul_I,
    ← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_sinh, ← Complex.ofReal_cosh]
  set c : ℂ := ((Real.cos a : ℝ) : ℂ) * ((Real.cosh b : ℝ) : ℂ) -
    ((Real.sin a : ℝ) : ℂ) * (((Real.sinh b : ℝ) : ℂ) * I)
  set d : ℂ := ((Real.sin a : ℝ) : ℂ) * ((Real.cosh b : ℝ) : ℂ) +
    ((Real.cos a : ℝ) : ℂ) * (((Real.sinh b : ℝ) : ℂ) * I)
  have hcre : c.re = Real.cos a * Real.cosh b := by
    dsimp only [c]; simp only [sub_re, mul_re, ofReal_re, ofReal_im, I_re, I_im]; ring
  have hcim : c.im = -(Real.sin a * Real.sinh b) := by
    dsimp only [c]; simp only [sub_im, mul_im, mul_re, ofReal_re, ofReal_im, I_re, I_im]; ring
  have hdre : d.re = Real.sin a * Real.cosh b := by
    dsimp only [d]; simp only [add_re, mul_re, ofReal_re, ofReal_im, I_re, I_im]; ring
  have hdim : d.im = Real.cos a * Real.sinh b := by
    dsimp only [d]; simp only [add_im, mul_im, mul_re, ofReal_re, ofReal_im, I_re, I_im]; ring
  have hd_nsq : Complex.normSq d = Real.sin a ^ 2 + Real.sinh b ^ 2 := by
    rw [Complex.normSq_apply, hdre, hdim]
    have h1 := Real.cosh_sq' b
    have h2 := Real.sin_sq_add_cos_sq a
    nlinarith
  have hnum : c.re * d.re + c.im * d.im = Real.sin a * Real.cos a := by
    rw [hcre, hcim, hdre, hdim]
    have h1 := Real.cosh_sq' b
    linear_combination (Real.sin a * Real.cos a) * h1
  have hsin2 : 2 * (Real.sin a * Real.cos a) = Real.sin (Real.pi * s) := by
    rw [← h2a, Real.sin_two_mul]; ring
  have hden2 : 2 * (Real.sin a ^ 2 + Real.sinh b ^ 2) = Real.cosh (Real.pi * u) - Real.cos (Real.pi * s) := by
    rw [← h2a, ← h2b, Real.cos_two_mul', Real.cosh_eq, Real.sinh_eq]
    have hexp : Real.exp (2 * b) = Real.exp b ^ 2 := by rw [sq, ← Real.exp_add]; congr 1; ring
    have hexp_neg : Real.exp (-(2 * b)) = Real.exp (-b) ^ 2 := by rw [sq, ← Real.exp_add]; congr 1; ring
    have hprod : Real.exp b * Real.exp (-b) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have hpyth := Real.sin_sq_add_cos_sq a
    rw [hexp, hexp_neg]; nlinarith
  have hden_pos : 0 < Real.cosh (Real.pi * u) - Real.cos (Real.pi * s) := by
    have hcos_lt1 : Real.cos (Real.pi * s) < 1 := by
      have h1 : 0 < Real.pi * s := mul_pos Real.pi_pos hs0
      have h2 : Real.pi * s < Real.pi := by nlinarith [Real.pi_pos]
      have hne : Real.cos (Real.pi * s) ≠ 1 := by
        intro hc
        have hsin0 : Real.sin (Real.pi * s) ^ 2 = 0 := by
          have := Real.sin_sq_add_cos_sq (Real.pi * s); rw [hc] at this; linarith
        have hsin_pos := Real.sin_pos_of_pos_of_lt_pi h1 h2
        nlinarith
      exact lt_of_le_of_ne (Real.cos_le_one _) hne
    have hch_ge1 : 1 ≤ Real.cosh (Real.pi * u) := Real.one_le_cosh _
    linarith
  have hre_div : ((1 / 2 : ℂ) * (c / d)).re = (1 / 2 : ℝ) * ((c.re * d.re + c.im * d.im) / Complex.normSq d) := by
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.div_re]
    ring
  rw [hre_div, hnum, hd_nsq]
  have hnsq_pos : 0 < Real.sin a ^ 2 + Real.sinh b ^ 2 := by linarith
  field_simp [hnsq_pos.ne', hden_pos.ne']
  rw [← hsin2, ← hden2]; ring

/-! ### 4. The holomorphic function `FPlus σ` and its derivatives -/

/-- Shifted cotangent integral defining `F_σ(w)` holomorphically on `-c_σ < Re w < 2 - c_σ`. -/
def FPlus (σ : ℝ) (w : ℂ) : ℂ :=
  -1 + (1 / 2 : ℂ) *
    ∫ u : ℝ, cotT (w - I * ((u : ℂ) + (cTilt σ : ℂ) * I)) *
      hTiltC σ ((u : ℂ) + (cTilt σ : ℂ) * I)

def FPlus1 (σ : ℝ) (w : ℂ) : ℂ :=
  (1 / 2 : ℂ) *
    ∫ u : ℝ, cotT1 (w - I * ((u : ℂ) + (cTilt σ : ℂ) * I)) *
      hTiltC σ ((u : ℂ) + (cTilt σ : ℂ) * I)

def FPlus2 (σ : ℝ) (w : ℂ) : ℂ :=
  (1 / 2 : ℂ) *
    ∫ u : ℝ, cotT2 (w - I * ((u : ℂ) + (cTilt σ : ℂ) * I)) *
      hTiltC σ ((u : ℂ) + (cTilt σ : ℂ) * I)

def FPlus3 (σ : ℝ) (w : ℂ) : ℂ :=
  (1 / 2 : ℂ) *
    ∫ u : ℝ, cotT3 (w - I * ((u : ℂ) + (cTilt σ : ℂ) * I)) *
      hTiltC σ ((u : ℂ) + (cTilt σ : ℂ) * I)

private lemma shift_arg_re (w : ℂ) (u c : ℝ) :
    (w - I * ((u : ℂ) + (c : ℂ) * I)).re = w.re + c := by
  simp [mul_add, mul_re, I_re, I_im]

private lemma shift_arg_hasDerivAt (w : ℂ) (u c : ℝ) :
    HasDerivAt (fun z : ℂ => z - I * ((u : ℂ) + (c : ℂ) * I)) 1 w :=
  (hasDerivAt_id w).sub_const _

/-- All three complex derivatives of `FPlus σ` exist on `-c_σ < Re w < 2 - c_σ` and equal the
corresponding differentiated integrals `FPlus1`, `FPlus2`, `FPlus3`. -/
lemma FPlus_hasDerivAt_all {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ ≤ 1) {w₀ : ℂ}
    (hlo : -cTilt σ < w₀.re) (hhi : w₀.re < 2 - cTilt σ) :
    HasDerivAt (FPlus σ) (FPlus1 σ w₀) w₀ ∧
    HasDerivAt (FPlus1 σ) (FPlus2 σ w₀) w₀ ∧
    HasDerivAt (FPlus2 σ) (FPlus3 σ w₀) w₀ := by
  set c := cTilt σ
  have hc0 : 0 < c := cTilt_pos hσ0
  rcases norm_hTiltC_le hσ0 hσ1 with ⟨Mh, hMh, hh_bd⟩
  have hh_int : Integrable (fun u : ℝ => Mh * (1 + u ^ 2)⁻¹) volume :=
    integrable_inv_one_add_sq.const_mul Mh
  have hh_norm : ∀ u : ℝ, ‖hTiltC σ ((u : ℂ) + (c : ℂ) * I)‖ ≤ Mh * (1 + u ^ 2)⁻¹ := fun u => by
    have him : |((u : ℂ) + (c : ℂ) * I).im| ≤ c := by simp [abs_of_pos hc0]
    have hre : ((u : ℂ) + (c : ℂ) * I).re = u := by simp
    have hle := hh_bd ((u : ℂ) + (c : ℂ) * I) him
    rwa [hre, div_eq_mul_inv] at hle
  have hh_cont : Continuous (fun u : ℝ => hTiltC σ ((u : ℂ) + (c : ℂ) * I)) := by
    refine continuous_iff_continuousAt.mpr fun u => ?_
    have him : |((u : ℂ) + (c : ℂ) * I).im| ≤ c := by simp [abs_of_pos hc0]
    exact (differentiableAt_hTiltC hσ0 hσ1 him).continuousAt.comp
      (f := fun x : ℝ => (x : ℂ) + (c : ℂ) * I)
      (Complex.continuous_ofReal.add continuous_const).continuousAt
  -- Choose `r > 0` and `δ ∈ (0, 1]` so that on `ball w₀ r`, `δ ≤ z.re + c ≤ 2 - δ`:
  let m0 : ℝ := min (w₀.re + c) (2 - (w₀.re + c))
  have hm0 : 0 < m0 := lt_min (by linarith) (by linarith)
  let r : ℝ := m0 / 2
  have hr : 0 < r := half_pos hm0
  let δ : ℝ := min r 1
  have hδ0 : 0 < δ := lt_min hr one_pos
  have hδ1 : δ ≤ 1 := min_le_right _ _
  have hsin_pos : 0 < Real.sin (T * δ) :=
    Real.sin_pos_of_pos_of_lt_pi (mul_pos T_pos hδ0) (by unfold T; nlinarith [Real.pi_pos])
  have hball : Metric.ball w₀ r ∈ 𝓝 w₀ := Metric.ball_mem_nhds w₀ hr
  have hstrip : ∀ z ∈ Metric.ball w₀ r, ∀ u : ℝ,
      δ ≤ (z - I * ((u : ℂ) + (c : ℂ) * I)).re ∧
      (z - I * ((u : ℂ) + (c : ℂ) * I)).re ≤ 2 - δ := by
    intro z hz u
    rw [shift_arg_re]
    have habs : |z.re - w₀.re| < r := by
      have h1 : |z.re - w₀.re| ≤ ‖z - w₀‖ := by
        rw [← Complex.sub_re]; exact Complex.abs_re_le_norm (z - w₀)
      have h2 : ‖z - w₀‖ < r := by rw [← dist_eq_norm]; exact Metric.mem_ball.mp hz
      exact lt_of_le_of_lt h1 h2
    have hlo_m0 : m0 ≤ w₀.re + c := min_le_left _ _
    have hhi_m0 : m0 ≤ 2 - (w₀.re + c) := min_le_right _ _
    have hδ_le_r : δ ≤ r := min_le_left _ _
    have hr_eq : r = m0 / 2 := rfl
    constructor <;> linarith [(abs_lt.mp habs).1, (abs_lt.mp habs).2]
  have hsin_ne : ∀ z ∈ Metric.ball w₀ r, ∀ u : ℝ,
      Complex.sin ((T : ℂ) * (z - I * ((u : ℂ) + (c : ℂ) * I))) ≠ 0 := by
    intro z hz u
    have hs := hstrip z hz u
    exact sin_T_ne_zero_of_re (lt_of_lt_of_le hδ0 hs.1) (by linarith [hs.2])
  have harg_cont : ∀ z : ℂ, Continuous (fun u : ℝ => z - I * ((u : ℂ) + (c : ℂ) * I)) := fun z =>
    continuous_const.sub (continuous_const.mul (Complex.continuous_ofReal.add continuous_const))
  have hsin_cont : ∀ z : ℂ, Continuous (fun u : ℝ => Complex.sin ((T : ℂ) * (z - I * ((u : ℂ) + (c : ℂ) * I)))) :=
    fun z => Complex.continuous_sin.comp (continuous_const.mul (harg_cont z))
  have hcos_cont : ∀ z : ℂ, Continuous (fun u : ℝ => Complex.cos ((T : ℂ) * (z - I * ((u : ℂ) + (c : ℂ) * I)))) :=
    fun z => Complex.continuous_cos.comp (continuous_const.mul (harg_cont z))
  have hcot_cont : ∀ z ∈ Metric.ball w₀ r,
      Continuous (fun u : ℝ => cotT (z - I * ((u : ℂ) + (c : ℂ) * I))) := fun z hz =>
    (hcos_cont z).div (hsin_cont z) (hsin_ne z hz)
  have hcot1_cont : ∀ z ∈ Metric.ball w₀ r,
      Continuous (fun u : ℝ => cotT1 (z - I * ((u : ℂ) + (c : ℂ) * I))) := fun z hz =>
    continuous_const.div ((hsin_cont z).pow 2) (fun u => pow_ne_zero 2 (hsin_ne z hz u))
  have hcot2_cont : ∀ z ∈ Metric.ball w₀ r,
      Continuous (fun u : ℝ => cotT2 (z - I * ((u : ℂ) + (c : ℂ) * I))) := fun z hz =>
    (continuous_const.mul (hcot_cont z hz)).div ((hsin_cont z).pow 2)
      (fun u => pow_ne_zero 2 (hsin_ne z hz u))
  have hcot3_cont : ∀ z ∈ Metric.ball w₀ r,
      Continuous (fun u : ℝ => cotT3 (z - I * ((u : ℂ) + (c : ℂ) * I))) := fun z hz => by
    unfold cotT3
    have h1 : Continuous (fun u : ℝ => (1 : ℂ) / Complex.sin ((T : ℂ) * (z - I * ((u : ℂ) + (c : ℂ) * I))) ^ 2) :=
      continuous_const.div ((hsin_cont z).pow 2) (fun u => pow_ne_zero 2 (hsin_ne z hz u))
    have h2 : Continuous (fun u : ℝ => 2 * cotT (z - I * ((u : ℂ) + (c : ℂ) * I)) ^ 2) :=
      continuous_const.mul ((hcot_cont z hz).pow 2)
    exact (continuous_const.mul (h1.add h2)).div ((hsin_cont z).pow 2)
      (fun u => pow_ne_zero 2 (hsin_ne z hz u))
  have hw₀_mem : w₀ ∈ Metric.ball w₀ r := Metric.mem_ball_self hr
  -- First derivative:
  have hd1 : HasDerivAt (FPlus σ) (FPlus1 σ w₀) w₀ := by
    have hstep := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (𝕜 := ℂ)
      (F := fun z (u : ℝ) => cotT (z - I * ((u : ℂ) + (c : ℂ) * I)) * hTiltC σ ((u : ℂ) + (c : ℂ) * I))
      (F' := fun z (u : ℝ) => cotT1 (z - I * ((u : ℂ) + (c : ℂ) * I)) * hTiltC σ ((u : ℂ) + (c : ℂ) * I))
      (bound := fun u : ℝ => (T / Real.sin (T * δ) ^ 2) * (Mh * (1 + u ^ 2)⁻¹))
      hball
      (by filter_upwards [hball] with z hz; exact ((hcot_cont z hz).mul hh_cont).aestronglyMeasurable)
      (by
        refine (hh_int.const_mul (1 / Real.sin (T * δ))).mono'
          ((hcot_cont w₀ hw₀_mem).mul hh_cont).aestronglyMeasurable (Eventually.of_forall fun u => ?_)
        rw [norm_mul]
        exact mul_le_mul (norm_cotT_le_of_re hδ0 hδ1 (hstrip w₀ hw₀_mem u).1 (hstrip w₀ hw₀_mem u).2)
          (hh_norm u) (norm_nonneg _) (by positivity))
      ((hcot1_cont w₀ hw₀_mem).mul hh_cont).aestronglyMeasurable
      (Eventually.of_forall fun u z hz => by
        rw [norm_mul]
        exact mul_le_mul (norm_cotT1_le_of_re hδ0 hδ1 (hstrip z hz u).1 (hstrip z hz u).2)
          (hh_norm u) (norm_nonneg _) (div_nonneg T_pos.le (sq_nonneg _)))
      (hh_int.const_mul _)
      (Eventually.of_forall fun u z hz => by
        have hc := (hasDerivAt_cotT (hsin_ne z hz u)).comp z (shift_arg_hasDerivAt z u c)
        simpa [mul_one] using hc.mul_const (hTiltC σ ((u : ℂ) + (c : ℂ) * I)))).2
    unfold FPlus FPlus1
    simpa using (hstep.const_mul (1 / 2 : ℂ)).const_add (-1 : ℂ)
  -- Second derivative:
  have hd2 : HasDerivAt (FPlus1 σ) (FPlus2 σ w₀) w₀ := by
    have hstep := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (𝕜 := ℂ)
      (F := fun z (u : ℝ) => cotT1 (z - I * ((u : ℂ) + (c : ℂ) * I)) * hTiltC σ ((u : ℂ) + (c : ℂ) * I))
      (F' := fun z (u : ℝ) => cotT2 (z - I * ((u : ℂ) + (c : ℂ) * I)) * hTiltC σ ((u : ℂ) + (c : ℂ) * I))
      (bound := fun u : ℝ => (2 * T ^ 2 / Real.sin (T * δ) ^ 3) * (Mh * (1 + u ^ 2)⁻¹))
      hball
      (by filter_upwards [hball] with z hz; exact ((hcot1_cont z hz).mul hh_cont).aestronglyMeasurable)
      (by
        refine (hh_int.const_mul (T / Real.sin (T * δ) ^ 2)).mono'
          ((hcot1_cont w₀ hw₀_mem).mul hh_cont).aestronglyMeasurable (Eventually.of_forall fun u => ?_)
        rw [norm_mul]
        exact mul_le_mul (norm_cotT1_le_of_re hδ0 hδ1 (hstrip w₀ hw₀_mem u).1 (hstrip w₀ hw₀_mem u).2)
          (hh_norm u) (norm_nonneg _) (div_nonneg T_pos.le (sq_nonneg _)))
      ((hcot2_cont w₀ hw₀_mem).mul hh_cont).aestronglyMeasurable
      (Eventually.of_forall fun u z hz => by
        rw [norm_mul]
        exact mul_le_mul (norm_cotT2_le_of_re hδ0 hδ1 (hstrip z hz u).1 (hstrip z hz u).2)
          (hh_norm u) (norm_nonneg _) (div_nonneg (mul_nonneg two_pos.le (sq_nonneg T)) (pow_nonneg hsin_pos.le 3)))
      (hh_int.const_mul _)
      (Eventually.of_forall fun u z hz => by
        have hc := (hasDerivAt_cotT1 (hsin_ne z hz u)).comp z (shift_arg_hasDerivAt z u c)
        simpa [mul_one] using hc.mul_const (hTiltC σ ((u : ℂ) + (c : ℂ) * I)))).2
    unfold FPlus1 FPlus2
    exact hstep.const_mul (1 / 2 : ℂ)
  -- Third derivative:
  have hd3 : HasDerivAt (FPlus2 σ) (FPlus3 σ w₀) w₀ := by
    have hstep := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (𝕜 := ℂ)
      (F := fun z (u : ℝ) => cotT2 (z - I * ((u : ℂ) + (c : ℂ) * I)) * hTiltC σ ((u : ℂ) + (c : ℂ) * I))
      (F' := fun z (u : ℝ) => cotT3 (z - I * ((u : ℂ) + (c : ℂ) * I)) * hTiltC σ ((u : ℂ) + (c : ℂ) * I))
      (bound := fun u : ℝ => (6 * T ^ 3 / Real.sin (T * δ) ^ 4) * (Mh * (1 + u ^ 2)⁻¹))
      hball
      (by filter_upwards [hball] with z hz; exact ((hcot2_cont z hz).mul hh_cont).aestronglyMeasurable)
      (by
        refine (hh_int.const_mul (2 * T ^ 2 / Real.sin (T * δ) ^ 3)).mono'
          ((hcot2_cont w₀ hw₀_mem).mul hh_cont).aestronglyMeasurable (Eventually.of_forall fun u => ?_)
        rw [norm_mul]
        exact mul_le_mul (norm_cotT2_le_of_re hδ0 hδ1 (hstrip w₀ hw₀_mem u).1 (hstrip w₀ hw₀_mem u).2)
          (hh_norm u) (norm_nonneg _) (div_nonneg (mul_nonneg two_pos.le (sq_nonneg T)) (pow_nonneg hsin_pos.le 3)))
      ((hcot3_cont w₀ hw₀_mem).mul hh_cont).aestronglyMeasurable
      (Eventually.of_forall fun u z hz => by
        rw [norm_mul]
        exact mul_le_mul (norm_cotT3_le_of_re hδ0 hδ1 (hstrip z hz u).1 (hstrip z hz u).2)
          (hh_norm u) (norm_nonneg _) (div_nonneg (mul_nonneg (by norm_num) (pow_nonneg T_pos.le 3)) (pow_nonneg hsin_pos.le 4)))
      (hh_int.const_mul _)
      (Eventually.of_forall fun u z hz => by
        have hc := (hasDerivAt_cotT2 (hsin_ne z hz u)).comp z (shift_arg_hasDerivAt z u c)
        simpa [mul_one] using hc.mul_const (hTiltC σ ((u : ℂ) + (c : ℂ) * I)))).2
    unfold FPlus2 FPlus3
    exact hstep.const_mul (1 / 2 : ℂ)
  exact ⟨hd1, hd2, hd3⟩

lemma FPlus_deriv_eqs {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ ≤ 1) {w : ℂ}
    (hlo : -cTilt σ < w.re) (hhi : w.re < 2 - cTilt σ) :
    deriv (FPlus σ) w = FPlus1 σ w ∧
    deriv (deriv (FPlus σ)) w = FPlus2 σ w ∧
    deriv (deriv (deriv (FPlus σ))) w = FPlus3 σ w := by
  have hU_open : IsOpen {z : ℂ | -cTilt σ < z.re ∧ z.re < 2 - cTilt σ} :=
    (isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt Complex.continuous_re continuous_const)
  have hw_nhds : {z : ℂ | -cTilt σ < z.re ∧ z.re < 2 - cTilt σ} ∈ 𝓝 w :=
    hU_open.mem_nhds ⟨hlo, hhi⟩
  have hd1_eq : deriv (FPlus σ) =ᶠ[𝓝 w] FPlus1 σ := by
    filter_upwards [hw_nhds] with z hz
    exact (FPlus_hasDerivAt_all hσ0 hσ1 hz.1 hz.2).1.deriv
  have hd2_eq : deriv (deriv (FPlus σ)) =ᶠ[𝓝 w] FPlus2 σ := by
    have h1 := hd1_eq.deriv
    filter_upwards [h1, hw_nhds] with z hz1 hz
    rw [hz1, (FPlus_hasDerivAt_all hσ0 hσ1 hz.1 hz.2).2.1.deriv]
  have hd3_eq : deriv (deriv (deriv (FPlus σ))) w = FPlus3 σ w := by
    rw [hd2_eq.deriv.self_of_nhds, (FPlus_hasDerivAt_all hσ0 hσ1 hlo hhi).2.2.deriv]
  exact ⟨hd1_eq.self_of_nhds, hd2_eq.self_of_nhds, hd3_eq⟩

/-- Uniform bounds on `FPlus σ` and its first three derivatives on `[-c_σ/2, 1 + c_σ/2] × ℝ`. -/
lemma FPlus_uniform_bounds {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ ≤ 1) :
    ∃ M : ℝ, 0 < M ∧ ∀ w : ℂ, -cTilt σ / 2 ≤ w.re → w.re ≤ 1 + cTilt σ / 2 →
      ‖FPlus σ w‖ ≤ M ∧ ‖deriv (FPlus σ) w‖ ≤ M ∧
      ‖deriv (deriv (FPlus σ)) w‖ ≤ M ∧ ‖deriv (deriv (deriv (FPlus σ))) w‖ ≤ M := by
  set c := cTilt σ
  have hc0 : 0 < c := cTilt_pos hσ0
  have hc14 : c ≤ 1 / 4 := cTilt_le_quarter σ
  set δ := c / 2
  have hδ0 : 0 < δ := half_pos hc0
  have hδ1 : δ ≤ 1 := by dsimp only [δ]; linarith
  have hsin_pos : 0 < Real.sin (T * δ) :=
    Real.sin_pos_of_pos_of_lt_pi (mul_pos T_pos hδ0) (by unfold T; nlinarith [Real.pi_pos])
  rcases norm_hTiltC_le hσ0 hσ1 with ⟨Mh, hMh, hh_bd⟩
  have hh_int : Integrable (fun u : ℝ => Mh * (1 + u ^ 2)⁻¹) volume :=
    integrable_inv_one_add_sq.const_mul Mh
  have hh_norm : ∀ u : ℝ, ‖hTiltC σ ((u : ℂ) + (c : ℂ) * I)‖ ≤ Mh * (1 + u ^ 2)⁻¹ := fun u => by
    have him : |((u : ℂ) + (c : ℂ) * I).im| ≤ c := by simp [abs_of_pos hc0]
    have hre : ((u : ℂ) + (c : ℂ) * I).re = u := by simp
    have hle := hh_bd ((u : ℂ) + (c : ℂ) * I) him
    rwa [hre, div_eq_mul_inv] at hle
  set I0 : ℝ := ∫ u : ℝ, Mh * (1 + u ^ 2)⁻¹
  have hI0_nn : 0 ≤ I0 := integral_nonneg fun _ => by positivity
  let Cmax : ℝ := max (max (1 / Real.sin (T * δ)) (T / Real.sin (T * δ) ^ 2))
    (max (2 * T ^ 2 / Real.sin (T * δ) ^ 3) (6 * T ^ 3 / Real.sin (T * δ) ^ 4))
  have hCmax_pos : 0 < Cmax := lt_of_lt_of_le (by positivity)
    ((le_max_left _ _).trans (le_max_left _ _))
  refine ⟨1 + (1 / 2) * Cmax * I0, by positivity, fun w hlo hhi => ?_⟩
  have hlo' : -c < w.re := by dsimp only [c] at hlo hc0 ⊢; linarith
  have hhi' : w.re < 2 - c := by dsimp only [δ, c] at hhi hc14 ⊢; linarith
  have hdeqs := FPlus_deriv_eqs hσ0 hσ1 hlo' hhi'
  have hre_in : ∀ u : ℝ, δ ≤ (w - I * ((u : ℂ) + (c : ℂ) * I)).re ∧
      (w - I * ((u : ℂ) + (c : ℂ) * I)).re ≤ 2 - δ := fun u => by
    rw [shift_arg_re]; dsimp only [δ, c] at hlo hhi ⊢; constructor <;> linarith
  have hhalf : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
  have hint_bd : ∀ {K : ℂ → ℂ} {B : ℝ}, 0 ≤ B →
      (∀ u : ℝ, ‖K (w - I * ((u : ℂ) + (c : ℂ) * I))‖ ≤ B) →
      ‖(1 / 2 : ℂ) * ∫ u : ℝ, K (w - I * ((u : ℂ) + (c : ℂ) * I)) * hTiltC σ ((u : ℂ) + (c : ℂ) * I)‖ ≤
        (1 / 2) * B * I0 := by
    intro K B hB hK
    rw [norm_mul, hhalf]
    calc (1 / 2 : ℝ) * ‖∫ u : ℝ, K (w - I * ((u : ℂ) + (c : ℂ) * I)) * hTiltC σ ((u : ℂ) + (c : ℂ) * I)‖
        ≤ (1 / 2 : ℝ) * ∫ u : ℝ, ‖K (w - I * ((u : ℂ) + (c : ℂ) * I)) * hTiltC σ ((u : ℂ) + (c : ℂ) * I)‖ :=
          mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (by norm_num)
      _ ≤ (1 / 2 : ℝ) * ∫ u : ℝ, B * (Mh * (1 + u ^ 2)⁻¹) := by
          refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
          by_cases hint : Integrable (fun u : ℝ => ‖K (w - I * ((u : ℂ) + (c : ℂ) * I)) * hTiltC σ ((u : ℂ) + (c : ℂ) * I)‖) volume
          · refine integral_mono hint (hh_int.const_mul B) fun u => ?_
            rw [norm_mul]; exact mul_le_mul (hK u) (hh_norm u) (norm_nonneg _) hB
          · rw [integral_undef hint]; exact integral_nonneg fun _ => by positivity
      _ = (1 / 2) * B * I0 := by rw [integral_const_mul]; ring
  have h0 : ‖FPlus σ w‖ ≤ 1 + (1 / 2) * Cmax * I0 := by
    unfold FPlus
    have hb := hint_bd (B := 1 / Real.sin (T * δ)) (by positivity)
      (fun u => norm_cotT_le_of_re hδ0 hδ1 (hre_in u).1 (hre_in u).2)
    have hC0 : 1 / Real.sin (T * δ) ≤ Cmax := (le_max_left _ _).trans (le_max_left _ _)
    calc ‖(-1 : ℂ) + (1 / 2 : ℂ) * ∫ u : ℝ, cotT (w - I * ((u : ℂ) + (c : ℂ) * I)) * hTiltC σ ((u : ℂ) + (c : ℂ) * I)‖
        ≤ ‖(-1 : ℂ)‖ + ‖(1 / 2 : ℂ) * ∫ u : ℝ, cotT (w - I * ((u : ℂ) + (c : ℂ) * I)) * hTiltC σ ((u : ℂ) + (c : ℂ) * I)‖ :=
          norm_add_le _ _
      _ ≤ 1 + (1 / 2) * (1 / Real.sin (T * δ)) * I0 := by simpa using hb
      _ ≤ 1 + (1 / 2) * Cmax * I0 := by nlinarith
  have h1 : ‖deriv (FPlus σ) w‖ ≤ 1 + (1 / 2) * Cmax * I0 := by
    rw [hdeqs.1]; unfold FPlus1
    have hb := hint_bd (B := T / Real.sin (T * δ) ^ 2) (div_nonneg T_pos.le (sq_nonneg _))
      (fun u => norm_cotT1_le_of_re hδ0 hδ1 (hre_in u).1 (hre_in u).2)
    have hC1 : T / Real.sin (T * δ) ^ 2 ≤ Cmax := (le_max_right _ _).trans (le_max_left _ _)
    nlinarith
  have h2 : ‖deriv (deriv (FPlus σ)) w‖ ≤ 1 + (1 / 2) * Cmax * I0 := by
    rw [hdeqs.2.1]; unfold FPlus2
    have hb := hint_bd (B := 2 * T ^ 2 / Real.sin (T * δ) ^ 3) (div_nonneg (by positivity) (pow_nonneg hsin_pos.le 3))
      (fun u => norm_cotT2_le_of_re hδ0 hδ1 (hre_in u).1 (hre_in u).2)
    have hC2 : 2 * T ^ 2 / Real.sin (T * δ) ^ 3 ≤ Cmax := (le_max_left _ _).trans (le_max_right _ _)
    nlinarith
  have h3 : ‖deriv (deriv (deriv (FPlus σ))) w‖ ≤ 1 + (1 / 2) * Cmax * I0 := by
    rw [hdeqs.2.2]; unfold FPlus3
    have hb := hint_bd (B := 6 * T ^ 3 / Real.sin (T * δ) ^ 4)
      (div_nonneg (mul_nonneg (by norm_num) (pow_nonneg T_pos.le 3)) (pow_nonneg hsin_pos.le 4))
      (fun u => norm_cotT3_le_of_re hδ0 hδ1 (hre_in u).1 (hre_in u).2)
    have hC3 : 6 * T ^ 3 / Real.sin (T * δ) ^ 4 ≤ Cmax := (le_max_right _ _).trans (le_max_right _ _)
    nlinarith
  exact ⟨h0, h1, h2, h3⟩

/-! ### 5. Unshifted representation, symmetry, and both boundary values -/

/-- For `0 < Re w < 2 - c_σ`, shifting the contour back from `ℝ + i c_σ` to `ℝ` crosses no poles. -/
lemma FPlus_eq_unshifted {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ ≤ 1) {w : ℂ}
    (hlo : 0 < w.re) (hhi : w.re < 2 - cTilt σ) :
    FPlus σ w = -1 + (1 / 2 : ℂ) * ∫ t : ℝ, cotT (w - I * (t : ℂ)) * hTiltC σ (t : ℂ) := by
  set c := cTilt σ
  have hc0 : 0 < c := cTilt_pos hσ0
  let G : ℂ → ℂ := fun t => cotT (w - I * t) * hTiltC σ t
  let δ := min (min w.re (2 - (w.re + c))) 1
  have hδ0 : 0 < δ := lt_min (lt_min hlo (by linarith)) one_pos
  have hδ1 : δ ≤ 1 := min_le_right _ _
  have hre_band : ∀ t ∈ (Set.univ ×ℂ Set.Icc 0 c),
      δ ≤ (w - I * t).re ∧ (w - I * t).re ≤ 2 - δ := by
    intro t ht
    have ht0 : 0 ≤ t.im := ht.2.1
    have htc : t.im ≤ c := ht.2.2
    have hre_eq : (w - I * t).re = w.re + t.im := by simp [mul_re]
    rw [hre_eq]
    have h1 : δ ≤ w.re := (min_le_left _ _).trans (min_le_left _ _)
    have h2 : δ ≤ 2 - (w.re + c) := (min_le_left _ _).trans (min_le_right _ _)
    constructor <;> linarith
  have hG_diff : DifferentiableOn ℂ G (Set.univ ×ℂ Set.Icc 0 c) := by
    intro t ht
    have hrb := hre_band t ht
    have hsin : Complex.sin ((T : ℂ) * (w - I * t)) ≠ 0 :=
      sin_T_ne_zero_of_re (lt_of_lt_of_le hδ0 hrb.1) (by linarith [hrb.2])
    have hcot_d : DifferentiableAt ℂ (fun z : ℂ => cotT (w - I * z)) t :=
      (hasDerivAt_cotT hsin).differentiableAt.comp t
        ((differentiableAt_const w).sub ((differentiableAt_const I).mul differentiableAt_id))
    have him : |t.im| ≤ c := abs_le.mpr ⟨by linarith [ht.2.1], ht.2.2⟩
    exact (hcot_d.mul (differentiableAt_hTiltC hσ0 hσ1 him)).differentiableWithinAt
  rcases norm_hTiltC_le hσ0 hσ1 with ⟨Mh, hMh, hh_bd⟩
  have hsin_pos : 0 < Real.sin (T * δ) :=
    Real.sin_pos_of_pos_of_lt_pi (mul_pos T_pos hδ0) (by unfold T; nlinarith [Real.pi_pos])
  have hG_bound : ∀ t ∈ (Set.univ ×ℂ Set.Icc 0 c),
      ‖G t‖ ≤ (1 / Real.sin (T * δ)) * (Mh / (1 + t.re ^ 2)) := by
    intro t ht
    have hrb := hre_band t ht
    have him : |t.im| ≤ c := abs_le.mpr ⟨by linarith [ht.2.1], ht.2.2⟩
    dsimp only [G]; rw [norm_mul]
    exact mul_le_mul (norm_cotT_le_of_re hδ0 hδ1 hrb.1 hrb.2) (hh_bd t him) (norm_nonneg _) (by positivity)
  have hint_line : ∀ v ∈ Set.Icc (0 : ℝ) c, Integrable (fun u : ℝ => G ((u : ℂ) + (v : ℂ) * I)) volume := by
    intro v hv
    have hcont : Continuous (fun u : ℝ => G ((u : ℂ) + (v : ℂ) * I)) := by
      refine continuous_iff_continuousAt.mpr fun u => ?_
      have hmem : ((u : ℂ) + (v : ℂ) * I) ∈ (Set.univ ×ℂ Set.Icc 0 c) := ⟨trivial, by simpa using hv⟩
      have hrb := hre_band _ hmem
      have hsin : Complex.sin ((T : ℂ) * (w - I * ((u : ℂ) + (v : ℂ) * I))) ≠ 0 :=
        sin_T_ne_zero_of_re (lt_of_lt_of_le hδ0 hrb.1) (by linarith [hrb.2])
      have him : |((u : ℂ) + (v : ℂ) * I).im| ≤ c := by
        simpa using abs_le.mpr ⟨by linarith [hv.1], hv.2⟩
      have hda : DifferentiableAt ℂ G ((u : ℂ) + (v : ℂ) * I) :=
        ((hasDerivAt_cotT hsin).differentiableAt.comp (f := fun z : ℂ => w - I * z) ((u : ℂ) + (v : ℂ) * I)
          ((differentiableAt_const w).sub ((differentiableAt_const I).mul differentiableAt_id))).mul
          (differentiableAt_hTiltC hσ0 hσ1 him)
      exact hda.continuousAt.comp (f := fun x : ℝ => (x : ℂ) + (v : ℂ) * I)
        (Complex.continuous_ofReal.add continuous_const).continuousAt
    refine ((integrable_inv_one_add_sq.const_mul Mh).const_mul (1 / Real.sin (T * δ))).mono'
      hcont.aestronglyMeasurable (Eventually.of_forall fun u => ?_)
    have hmem : ((u : ℂ) + (v : ℂ) * I) ∈ (Set.univ ×ℂ Set.Icc 0 c) := ⟨trivial, by simpa using hv⟩
    have hle := hG_bound _ hmem
    have hre : ((u : ℂ) + (v : ℂ) * I).re = u := by simp
    rwa [hre, div_eq_mul_inv] at hle
  have hcap : ∀ sgn : ℝ, |sgn| = 1 →
      Tendsto (fun R : ℝ => ∫ y : ℝ in (0 : ℝ)..c, G (((sgn * R : ℝ) : ℂ) + (y : ℂ) * I)) atTop (𝓝 0) := by
    intro sgn hsgn
    refine squeeze_zero_norm' (a := fun R : ℝ => c * ((1 / Real.sin (T * δ)) * (Mh / (1 + R ^ 2)))) ?_ ?_
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with R _
      have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := c)
        (C := (1 / Real.sin (T * δ)) * (Mh / (1 + R ^ 2))) (fun y hy => by
          rw [Set.uIoc_of_le hc0.le] at hy
          have hmem : (((sgn * R : ℝ) : ℂ) + (y : ℂ) * I) ∈ (Set.univ ×ℂ Set.Icc 0 c) :=
            ⟨trivial, by simpa using ⟨hy.1.le, hy.2⟩⟩
          have hle := hG_bound _ hmem
          have hre : (((sgn * R : ℝ) : ℂ) + (y : ℂ) * I).re ^ 2 = R ^ 2 := by
            simp [mul_pow, show sgn ^ 2 = 1 by rw [← sq_abs, hsgn, one_pow]]
          rwa [hre] at hle)
      rw [sub_zero, abs_of_pos hc0] at h1
      linarith
    · have hinv : Tendsto (fun R : ℝ => (1 + R ^ 2)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_left _ 1 (tendsto_pow_atTop two_ne_zero))
      simpa [div_eq_mul_inv, mul_assoc] using (hinv.const_mul (c * (1 / Real.sin (T * δ)) * Mh))
  have hshift := horizontal_shift_strip hc0.le hG_diff
    (hint_line 0 ⟨le_rfl, hc0.le⟩) (hint_line c ⟨hc0.le, le_rfl⟩)
    (by simpa using hcap 1 (by norm_num))
    (by simpa using hcap (-1) (by norm_num))
  unfold FPlus
  rw [← hshift]
  congr 2
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  simp [G]

/-- Right boundary identity (eq. (61) before normalization): `Re F_σ(1 + iy) = -1`. -/
lemma re_FPlus_right {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ ≤ 1) (y : ℝ) :
    (FPlus σ (1 + (y : ℂ) * I)).re = -1 := by
  have hc14 : cTilt σ ≤ 1 / 4 := cTilt_le_quarter σ
  have h1_re : (1 + (y : ℂ) * I).re = 1 := by simp
  rw [FPlus_eq_unshifted hσ0 hσ1 (by rw [h1_re]; norm_num) (by rw [h1_re]; linarith)]
  have hre_int : (∫ t : ℝ, cotT ((1 + (y : ℂ) * I) - I * (t : ℂ)) * hTiltC σ (t : ℂ)).re = 0 := by
    have hint : Integrable (fun t : ℝ => cotT ((1 + (y : ℂ) * I) - I * (t : ℂ)) * hTiltC σ (t : ℂ)) volume := by
      rcases norm_hTiltC_le hσ0 hσ1 with ⟨Mh, _, hh_bd⟩
      have hsin1 : Real.sin (T * 1) = 1 := by unfold T; rw [mul_one, Real.sin_pi_div_two]
      have hcont : Continuous (fun t : ℝ => cotT ((1 + (y : ℂ) * I) - I * (t : ℂ)) * hTiltC σ (t : ℂ)) := by
        refine Continuous.mul ?_ ?_
        · refine continuous_iff_continuousAt.mpr fun t => ?_
          have hsin : Complex.sin ((T : ℂ) * ((1 + (y : ℂ) * I) - I * (t : ℂ))) ≠ 0 :=
            sin_T_ne_zero_of_re (by simp) (by simp)
          exact (hasDerivAt_cotT hsin).continuousAt.comp
            (f := fun x : ℝ => (1 + (y : ℂ) * I) - I * (x : ℂ))
            (continuous_const.sub (continuous_const.mul Complex.continuous_ofReal)).continuousAt
        · refine continuous_iff_continuousAt.mpr fun t => ?_
          have him : |((t : ℂ)).im| ≤ cTilt σ := by simp [(cTilt_pos hσ0).le]
          exact (differentiableAt_hTiltC hσ0 hσ1 him).continuousAt.comp
            (f := fun x : ℝ => (x : ℂ)) Complex.continuous_ofReal.continuousAt
      refine ((integrable_inv_one_add_sq.const_mul Mh).const_mul (1 / Real.sin (T * 1))).mono'
        hcont.aestronglyMeasurable (Eventually.of_forall fun t => ?_)
      rw [norm_mul]
      have hre1 : ((1 + (y : ℂ) * I) - I * (t : ℂ)).re = 1 := by simp
      have hcot := norm_cotT_le_of_re (δ := 1) one_pos le_rfl (by linarith) (by linarith)
      have hh := hh_bd (t : ℂ) (by simp [(cTilt_pos hσ0).le])
      simp only [ofReal_re, div_eq_mul_inv] at hh
      exact mul_le_mul hcot hh (norm_nonneg _) (by rw [hsin1]; norm_num)
    rw [← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hint]
    have hzero : ∀ t : ℝ, Complex.reCLM (cotT ((1 + (y : ℂ) * I) - I * (t : ℂ)) * hTiltC σ (t : ℂ)) = 0 := by
      intro t
      rw [Complex.reCLM_apply, hTiltC_ofReal,
        show (1 + (y : ℂ) * I) - I * (t : ℂ) = 1 + ((y - t : ℝ) : ℂ) * I by push_cast; ring]
      rw [Complex.mul_re, cotT_one_add_im_re (y - t), Complex.ofReal_im]; ring
    simp [hzero]
  have hhalf : ((1 / 2 : ℂ) * ∫ t : ℝ, cotT ((1 + (y : ℂ) * I) - I * (t : ℂ)) * hTiltC σ (t : ℂ)).re = 0 := by
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, hre_int]; ring
  simp only [add_re, neg_re, one_re, hhalf, add_zero]

/-- Conjugation symmetry on the full open strip `-c_σ < Re w < 2 - c_σ`:
`F_σ(conj w) = conj(F_σ(w))`. -/
lemma FPlus_conj {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ ≤ 1) {w : ℂ}
    (hlo : -cTilt σ < w.re) (hhi : w.re < 2 - cTilt σ) :
    FPlus σ (starRingEnd ℂ w) = starRingEnd ℂ (FPlus σ w) := by
  let U : Set ℂ := {z : ℂ | -cTilt σ < z.re ∧ z.re < 2 - cTilt σ}
  have hU_open : IsOpen U :=
    (isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt Complex.continuous_re continuous_const)
  have hU_conv : Convex ℝ U := by
    intro x hx y hy a b ha hb hab
    have hre : (a • x + b • y).re = a * x.re + b * y.re := by simp [Complex.real_smul]
    rcases eq_or_lt_of_le ha with rfl | ha'
    · have hb1 : b = 1 := by linarith
      subst hb1
      exact ⟨by show -cTilt σ < _; rw [hre]; linarith [hy.1], by show _ < 2 - cTilt σ; rw [hre]; linarith [hy.2]⟩
    · exact ⟨by show -cTilt σ < _; rw [hre]
                have h1 := mul_lt_mul_of_pos_left hx.1 ha'
                have h2 := mul_le_mul_of_nonneg_left hy.1.le hb
                have h12 : (a + b) * (-cTilt σ) < a * x.re + b * y.re := by linarith
                rwa [hab, one_mul] at h12,
             by show _ < 2 - cTilt σ; rw [hre]
                have h1 := mul_lt_mul_of_pos_left hx.2 ha'
                have h2 := mul_le_mul_of_nonneg_left hy.2.le hb
                have h12 : a * x.re + b * y.re < (a + b) * (2 - cTilt σ) := by linarith
                rwa [hab, one_mul] at h12⟩
  let G : ℂ → ℂ := fun z => starRingEnd ℂ (FPlus σ (starRingEnd ℂ z))
  -- First show `G` is holomorphic on `U` (and `FPlus σ` is holomorphic on `U`):
  have hF_diff : DifferentiableOn ℂ (FPlus σ) U := fun z hz =>
    (FPlus_hasDerivAt_all hσ0 hσ1 hz.1 hz.2).1.differentiableAt.differentiableWithinAt
  have hG_diff : DifferentiableOn ℂ G U := by
    intro z hz
    have hcz : starRingEnd ℂ z ∈ U := by simpa [U] using hz
    have hderiv := (FPlus_hasDerivAt_all hσ0 hσ1 hcz.1 hcz.2).1
    have hhas : HasDerivAt G (starRingEnd ℂ (FPlus1 σ (starRingEnd ℂ z))) z := by
      rw [hasDerivAt_iff_tendsto_slope_zero] at hderiv ⊢
      have hconj0 : Tendsto (starRingEnd ℂ) (𝓝[≠] (0 : ℂ)) (𝓝 (0 : ℂ)) := by
        simpa only [map_zero] using (Complex.continuous_conj.tendsto (0 : ℂ)).mono_left nhdsWithin_le_nhds
      have hconj_within : Tendsto (starRingEnd ℂ) (𝓝[≠] (0 : ℂ)) (𝓝[≠] (0 : ℂ)) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hconj0
          (eventually_nhdsWithin_of_forall fun t ht => by simpa using ht)
      have hcomp := (Complex.continuous_conj.tendsto _).comp (hderiv.comp hconj_within)
      refine hcomp.congr fun t => ?_
      dsimp only [Function.comp_def, G]
      rw [smul_eq_mul, smul_eq_mul, map_mul, map_inv₀, map_sub, map_add, starRingEnd_self_apply]
    exact hhas.differentiableAt.differentiableWithinAt
  -- Next show `G = FPlus σ` on the open right sub-strip `V = {0 < Re z < 2 - c_σ}`:
  have hV_eq : ∀ z : ℂ, 0 < z.re → z.re < 2 - cTilt σ → G z = FPlus σ z := by
    intro z hz0 hz2
    dsimp only [G]
    rw [FPlus_eq_unshifted hσ0 hσ1 (by simpa using hz0) (by simpa using hz2),
      FPlus_eq_unshifted hσ0 hσ1 hz0 hz2]
    rw [map_add, map_neg, map_one, map_mul,
      show starRingEnd ℂ (1 / 2 : ℂ) = (1 / 2 : ℂ) by simp only [map_div₀, map_one, map_ofNat]]
    congr 2
    have hconj_int : starRingEnd ℂ (∫ t : ℝ, cotT (starRingEnd ℂ z - I * (t : ℂ)) * hTiltC σ (t : ℂ)) =
        ∫ t : ℝ, starRingEnd ℂ (cotT (starRingEnd ℂ z - I * (t : ℂ)) * hTiltC σ (t : ℂ)) := by
      have hint_conj : Integrable (fun t : ℝ => cotT (starRingEnd ℂ z - I * (t : ℂ)) * hTiltC σ (t : ℂ)) volume := by
        rcases norm_hTiltC_le hσ0 hσ1 with ⟨Mh, _, hh_bd⟩
        let δ : ℝ := min (min z.re (2 - (z.re + cTilt σ))) 1
        have hδ0 : 0 < δ := lt_min (lt_min hz0 (by linarith)) one_pos
        have hδ1 : δ ≤ 1 := min_le_right _ _
        have hsin_pos : 0 < Real.sin (T * δ) :=
          Real.sin_pos_of_pos_of_lt_pi (mul_pos T_pos hδ0) (by unfold T; nlinarith [Real.pi_pos])
        have hcont : Continuous (fun t : ℝ => cotT (starRingEnd ℂ z - I * (t : ℂ)) * hTiltC σ (t : ℂ)) := by
          refine Continuous.mul ?_ ?_
          · refine continuous_iff_continuousAt.mpr fun t => ?_
            have hsin : Complex.sin ((T : ℂ) * (starRingEnd ℂ z - I * (t : ℂ))) ≠ 0 :=
              sin_T_ne_zero_of_re (by simpa using hz0) (by simp; linarith [cTilt_pos hσ0])
            exact (hasDerivAt_cotT hsin).continuousAt.comp
              (f := fun x : ℝ => starRingEnd ℂ z - I * (x : ℂ))
              (continuous_const.sub (continuous_const.mul Complex.continuous_ofReal)).continuousAt
          · refine continuous_iff_continuousAt.mpr fun t => ?_
            have him : |((t : ℂ)).im| ≤ cTilt σ := by simp [(cTilt_pos hσ0).le]
            exact (differentiableAt_hTiltC hσ0 hσ1 him).continuousAt.comp
              (f := fun x : ℝ => (x : ℂ)) Complex.continuous_ofReal.continuousAt
        refine ((integrable_inv_one_add_sq.const_mul Mh).const_mul (1 / Real.sin (T * δ))).mono'
          hcont.aestronglyMeasurable (Eventually.of_forall fun t => ?_)
        rw [norm_mul]
        have hre : (starRingEnd ℂ z - I * (t : ℂ)).re = z.re := by simp
        have hlo_d : δ ≤ z.re := le_trans (min_le_left _ _) (min_le_left _ _)
        have hhi_d : z.re ≤ 2 - δ := by
          have hle : δ ≤ 2 - (z.re + cTilt σ) := le_trans (min_le_left _ _) (min_le_right _ _)
          linarith [cTilt_pos hσ0]
        have hh := hh_bd (t : ℂ) (by simp [(cTilt_pos hσ0).le])
        simp only [ofReal_re, div_eq_mul_inv] at hh
        exact mul_le_mul (norm_cotT_le_of_re hδ0 hδ1 (by linarith) (by linarith)) hh
          (norm_nonneg _) (div_nonneg zero_le_one hsin_pos.le)
      exact (Complex.conjCLE.toContinuousLinearMap.integral_comp_comm hint_conj).symm
    have hneg_sub : (∫ t : ℝ, cotT (z - I * ((-t : ℝ) : ℂ)) * hTiltC σ ((-t : ℝ) : ℂ)) =
        ∫ t : ℝ, cotT (z - I * (t : ℂ)) * hTiltC σ (t : ℂ) := by
      simpa using Measure.integral_comp_mul_left
        (g := fun t : ℝ => cotT (z - I * (t : ℂ)) * hTiltC σ (t : ℂ)) (-1 : ℝ)
    rw [hconj_int, ← hneg_sub]
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    dsimp only
    rw [map_mul, ← cotT_conj, ← hTiltC_conj, map_sub, starRingEnd_self_apply, map_mul,
      Complex.conj_I, Complex.conj_ofReal, Complex.ofReal_neg, hTiltC_even]
    congr 1; congr 1; ring
  -- Apply identity theorem on the open convex (hence preconnected) strip `U` at base point `1`:
  have h1_mem : (1 : ℂ) ∈ U := by
    have hc14 : cTilt σ ≤ 1 / 4 := cTilt_le_quarter σ
    exact ⟨by simp; linarith [cTilt_pos hσ0], by simp; linarith⟩
  have hev : G =ᶠ[𝓝 (1 : ℂ)] FPlus σ := by
    have hV_open : IsOpen {z : ℂ | 0 < z.re ∧ z.re < 2 - cTilt σ} :=
      (isOpen_lt continuous_const Complex.continuous_re).inter
        (isOpen_lt Complex.continuous_re continuous_const)
    have h1_V : (1 : ℂ) ∈ {z : ℂ | 0 < z.re ∧ z.re < 2 - cTilt σ} :=
      ⟨by simp, by simp; linarith [cTilt_le_quarter σ]⟩
    filter_upwards [hV_open.mem_nhds h1_V] with z hz
    exact hV_eq z hz.1 hz.2
  have heqOn := (hG_diff.analyticOnNhd hU_open).eqOn_of_preconnected_of_eventuallyEq
    (hF_diff.analyticOnNhd hU_open) hU_conv.isPreconnected h1_mem hev
  have hres := heqOn ⟨hlo, hhi⟩
  dsimp only [G] at hres
  have := congrArg (starRingEnd ℂ) hres
  simpa using this

/-- Left boundary identity (eq. (62) before normalization): `Re F_σ(iy) = g_σ(y)`. -/
lemma re_FPlus_left {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ ≤ 1) (y : ℝ) :
    (FPlus σ ((y : ℂ) * I)).re = gTiltR σ y := by
  set c := cTilt σ
  have hc0 : 0 < c := cTilt_pos hσ0
  have hc14 : c ≤ 1 / 4 := cTilt_le_quarter σ
  -- Step 1: Conjugate `FPlus σ (y * I)` to express `2 Re FPlus σ (y * I)` as a horizontal strip difference:
  have hsin_c : 0 < Real.sin (T * c) :=
    Real.sin_pos_of_pos_of_lt_pi (mul_pos T_pos hc0) (by unfold T; nlinarith [Real.pi_pos])
  have hint_pos : Integrable (fun u : ℝ =>
      cotT ((y : ℂ) * I - I * ((u : ℂ) + (c : ℂ) * I)) * hTiltC σ ((u : ℂ) + (c : ℂ) * I)) volume := by
    rcases norm_hTiltC_le hσ0 hσ1 with ⟨Mh, _, hh_bd⟩
    have hcont : Continuous (fun u : ℝ =>
        cotT ((y : ℂ) * I - I * ((u : ℂ) + (c : ℂ) * I)) * hTiltC σ ((u : ℂ) + (c : ℂ) * I)) := by
      refine Continuous.mul ?_ ?_
      · refine continuous_iff_continuousAt.mpr fun u => ?_
        have hre : ((y : ℂ) * I - I * ((u : ℂ) + (c : ℂ) * I)).re = c := by simp [mul_add, mul_re]
        have hsin := sin_T_ne_zero_of_re (by linarith) (by linarith)
        exact (hasDerivAt_cotT hsin).continuousAt.comp
          (f := fun x : ℝ => (y : ℂ) * I - I * ((x : ℂ) + (c : ℂ) * I))
          (continuous_const.sub (continuous_const.mul (Complex.continuous_ofReal.add continuous_const))).continuousAt
      · refine continuous_iff_continuousAt.mpr fun u => ?_
        have him : |((u : ℂ) + (c : ℂ) * I).im| ≤ c := by simp [abs_of_pos hc0]
        exact (differentiableAt_hTiltC hσ0 hσ1 him).continuousAt.comp
          (f := fun x : ℝ => (x : ℂ) + (c : ℂ) * I)
          (Complex.continuous_ofReal.add continuous_const).continuousAt
    refine ((integrable_inv_one_add_sq.const_mul Mh).const_mul (1 / Real.sin (T * c))).mono'
      hcont.aestronglyMeasurable (Eventually.of_forall fun u => ?_)
    rw [norm_mul]
    have hre : ((y : ℂ) * I - I * ((u : ℂ) + (c : ℂ) * I)).re = c := by simp [mul_add, mul_re]
    have hh := hh_bd ((u : ℂ) + (c : ℂ) * I) (by simp [abs_of_pos hc0]; exact le_rfl)
    have hre2 : ((u : ℂ) + (c : ℂ) * I).re = u := by simp
    rw [hre2, div_eq_mul_inv] at hh
    exact mul_le_mul (norm_cotT_le_of_re hc0 (by linarith) (by linarith) (by linarith)) hh
      (norm_nonneg _) (div_nonneg zero_le_one hsin_c.le)
  have hconj_eq : starRingEnd ℂ (FPlus σ ((y : ℂ) * I)) =
      -1 - (1 / 2 : ℂ) * ∫ u : ℝ,
        cotT ((y : ℂ) * I - I * ((u : ℂ) + ((-c : ℝ) : ℂ) * I)) *
          hTiltC σ ((u : ℂ) + ((-c : ℝ) : ℂ) * I) := by
    unfold FPlus
    rw [map_add, map_neg, map_one, map_mul,
      show starRingEnd ℂ (1 / 2 : ℂ) = (1 / 2 : ℂ) by simp only [map_div₀, map_one, map_ofNat]]
    have hcomm : starRingEnd ℂ (∫ u : ℝ, cotT ((y : ℂ) * I - I * ((u : ℂ) + (c : ℂ) * I)) *
          hTiltC σ ((u : ℂ) + (c : ℂ) * I)) =
        ∫ u : ℝ, starRingEnd ℂ (cotT ((y : ℂ) * I - I * ((u : ℂ) + (c : ℂ) * I)) *
          hTiltC σ ((u : ℂ) + (c : ℂ) * I)) :=
      (Complex.conjCLE.toContinuousLinearMap.integral_comp_comm hint_pos).symm
    change -1 + (1 / 2 : ℂ) * starRingEnd ℂ (∫ u : ℝ, cotT ((y : ℂ) * I - I * ((u : ℂ) + (c : ℂ) * I)) *
          hTiltC σ ((u : ℂ) + (c : ℂ) * I)) = _
    rw [hcomm]
    have hint_neg : (∫ u : ℝ, starRingEnd ℂ (cotT ((y : ℂ) * I - I * ((u : ℂ) + (c : ℂ) * I)) *
          hTiltC σ ((u : ℂ) + (c : ℂ) * I))) =
        -(∫ u : ℝ, cotT ((y : ℂ) * I - I * ((u : ℂ) + ((-c : ℝ) : ℂ) * I)) *
          hTiltC σ ((u : ℂ) + ((-c : ℝ) : ℂ) * I)) := by
      rw [← integral_neg]
      refine integral_congr_ae (Eventually.of_forall fun u => ?_)
      dsimp only
      rw [map_mul, ← cotT_conj, ← hTiltC_conj]
      have harg_c : starRingEnd ℂ ((y : ℂ) * I - I * ((u : ℂ) + (c : ℂ) * I)) =
          -((y : ℂ) * I - I * ((u : ℂ) + ((-c : ℝ) : ℂ) * I)) := by
        simp [map_sub, map_mul, map_add, Complex.conj_I, Complex.conj_ofReal]; ring
      have ht_c : starRingEnd ℂ ((u : ℂ) + (c : ℂ) * I) = (u : ℂ) + ((-c : ℝ) : ℂ) * I := by
        simp [map_add, map_mul, Complex.conj_I, Complex.conj_ofReal]
      rw [harg_c, cotT_neg, ht_c, neg_mul]
    rw [hint_neg]; ring
  -- Step 2: Apply `horizontal_shift_strip_pole` on `[-c, c]` with simple pole `z₀ = y`:
  let Q : ℂ → ℂ := fun t =>
    (I / (Real.pi : ℂ)) * (Complex.cos ((T : ℂ) * (I * ((y : ℂ) - t))) / sincPi2 (I * ((y : ℂ) - t))) *
      hTiltC σ t
  have hQ_div : ∀ t : ℂ, t ≠ (y : ℂ) →
      Q t / (t - (y : ℂ)) = (1 / 2 : ℂ) * cotT ((y : ℂ) * I - I * t) * hTiltC σ t := by
    intro t ht
    have harg_eq : (y : ℂ) * I - I * t = I * ((y : ℂ) - t) := by ring
    have hne : I * ((y : ℂ) - t) ≠ 0 := mul_ne_zero I_ne_zero (sub_ne_zero.mpr ht.symm)
    have hsub_ne : t - (y : ℂ) ≠ 0 := sub_ne_zero.mpr ht
    have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    dsimp only [Q]; unfold cotT
    rw [harg_eq, sincPi2_of_ne hne]
    have hT_eq : (T : ℂ) = (Real.pi : ℂ) / 2 := by unfold T; push_cast; rfl
    have hsimp : (I / (Real.pi : ℂ)) * ((T : ℂ) * (I * ((y : ℂ) - t))) / (t - (y : ℂ)) = (1 / 2 : ℂ) := by
      rw [hT_eq]
      have hrew : (I / (Real.pi : ℂ)) * (((Real.pi : ℂ) / 2) * (I * ((y : ℂ) - t))) / (t - (y : ℂ)) =
          (I * I) * ((Real.pi : ℂ) / (Real.pi : ℂ)) * (((y : ℂ) - t) / (t - (y : ℂ))) / 2 := by ring
      rw [hrew, Complex.I_mul_I, div_self hpi_ne,
        show ((y : ℂ) - t) / (t - (y : ℂ)) = -1 by field_simp [hsub_ne]; ring]
      ring
    calc (I / (Real.pi : ℂ)) * (Complex.cos ((T : ℂ) * (I * ((y : ℂ) - t))) /
          (Complex.sin ((T : ℂ) * (I * ((y : ℂ) - t))) / ((T : ℂ) * (I * ((y : ℂ) - t))))) *
          hTiltC σ t / (t - (y : ℂ))
        = ((I / (Real.pi : ℂ)) * ((T : ℂ) * (I * ((y : ℂ) - t))) / (t - (y : ℂ))) *
          (Complex.cos ((T : ℂ) * (I * ((y : ℂ) - t))) / Complex.sin ((T : ℂ) * (I * ((y : ℂ) - t)))) *
          hTiltC σ t := by rw [div_div_eq_mul_div]; ring
      _ = (1 / 2 : ℂ) * (Complex.cos ((T : ℂ) * (I * ((y : ℂ) - t))) /
            Complex.sin ((T : ℂ) * (I * ((y : ℂ) - t)))) * hTiltC σ t := by rw [hsimp]
  have hQ_diff : DifferentiableOn ℂ Q (Set.univ ×ℂ Set.Icc (-c) c) := by
    intro t ht
    have him : |t.im| ≤ c := abs_le.mpr ht.2
    have hre_arg : (I * ((y : ℂ) - t)).re = t.im := by simp [mul_re]
    have hsinc_ne : sincPi2 (I * ((y : ℂ) - t)) ≠ 0 :=
      sincPi2_ne_zero (by rw [hre_arg]; linarith [ht.2.1]) (by rw [hre_arg]; linarith [ht.2.2])
    have hlin : DifferentiableAt ℂ (fun z : ℂ => I * ((y : ℂ) - z)) t :=
      (differentiableAt_const I).mul ((differentiableAt_const (y : ℂ)).sub differentiableAt_id)
    have hcos_d : DifferentiableAt ℂ (fun z : ℂ => Complex.cos ((T : ℂ) * (I * ((y : ℂ) - z)))) t :=
      Complex.differentiable_cos.differentiableAt.comp _ (hlin.const_mul (T : ℂ))
    have hsinc_d : DifferentiableAt ℂ (fun z : ℂ => sincPi2 (I * ((y : ℂ) - z))) t :=
      differentiable_sincPi2.differentiableAt.comp _ hlin
    exact (((differentiableAt_const _).mul (hcos_d.div hsinc_d hsinc_ne)).mul
      (differentiableAt_hTiltC hσ0 hσ1 him)).differentiableWithinAt
  have hne_c : ∀ u : ℝ, ((u : ℂ) + (c : ℂ) * I) ≠ (y : ℂ) := fun u h => by
    have := congrArg Complex.im h; simp at this; linarith
  have hne_negc : ∀ u : ℝ, ((u : ℂ) + ((-c : ℝ) : ℂ) * I) ≠ (y : ℂ) := fun u h => by
    have := congrArg Complex.im h; simp at this; linarith
  have hint_d : Integrable (fun u : ℝ =>
      Q ((u : ℂ) + (c : ℂ) * I) / ((u : ℂ) + (c : ℂ) * I - (y : ℂ))) volume := by
    have heq : (fun u : ℝ => Q ((u : ℂ) + (c : ℂ) * I) / ((u : ℂ) + (c : ℂ) * I - (y : ℂ))) =
        fun u : ℝ => (1 / 2 : ℂ) * (cotT ((y : ℂ) * I - I * ((u : ℂ) + (c : ℂ) * I)) *
          hTiltC σ ((u : ℂ) + (c : ℂ) * I)) := by
      ext u; rw [hQ_div _ (hne_c u)]; ring
    rw [heq]; exact hint_pos.const_mul (1 / 2 : ℂ)
  have hint_c : Integrable (fun u : ℝ =>
      Q ((u : ℂ) + ((-c : ℝ) : ℂ) * I) / ((u : ℂ) + ((-c : ℝ) : ℂ) * I - (y : ℂ))) volume := by
    have heq : (fun u : ℝ => Q ((u : ℂ) + ((-c : ℝ) : ℂ) * I) / ((u : ℂ) + ((-c : ℝ) : ℂ) * I - (y : ℂ))) =
        fun u : ℝ => -(1 / 2 : ℂ) * starRingEnd ℂ (cotT ((y : ℂ) * I - I * ((u : ℂ) + (c : ℂ) * I)) *
          hTiltC σ ((u : ℂ) + (c : ℂ) * I)) := by
      ext u
      rw [hQ_div _ (hne_negc u), map_mul, ← cotT_conj, ← hTiltC_conj]
      have harg_c : starRingEnd ℂ ((y : ℂ) * I - I * ((u : ℂ) + (c : ℂ) * I)) =
          -((y : ℂ) * I - I * ((u : ℂ) + ((-c : ℝ) : ℂ) * I)) := by
        simp [map_sub, map_mul, map_add, Complex.conj_I, Complex.conj_ofReal]; ring
      have ht_c : starRingEnd ℂ ((u : ℂ) + (c : ℂ) * I) = (u : ℂ) + ((-c : ℝ) : ℂ) * I := by
        simp [map_add, map_mul, Complex.conj_I, Complex.conj_ofReal]
      rw [harg_c, cotT_neg, ht_c]; ring
    rw [heq]
    exact (Complex.conjCLE.toContinuousLinearMap.integrable_comp hint_pos).const_mul (-(1 / 2 : ℂ))
  -- Vertical caps vanish as `R → ∞` using `norm_cotT_le_of_im`:
  rcases norm_hTiltC_le hσ0 hσ1 with ⟨Mh, hMh, hh_bd⟩
  have hcap : ∀ sgn : ℝ, |sgn| = 1 →
      Tendsto (fun R : ℝ => ∫ v : ℝ in (-c)..c,
        Q (((sgn * R : ℝ) : ℂ) + (v : ℂ) * I) / ((((sgn * R : ℝ) : ℂ) + (v : ℂ) * I) - (y : ℂ)))
        atTop (𝓝 0) := by
    intro sgn hsgn
    refine squeeze_zero_norm' (a := fun R : ℝ =>
        (2 * c) * ((1 / 2) * (Real.cosh T / Real.sinh T) * (Mh / (1 + R ^ 2)))) ?_ ?_
    · filter_upwards [eventually_ge_atTop (|y| + 1)] with R hR
      have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := -c) (b := c)
        (f := fun v : ℝ => Q (((sgn * R : ℝ) : ℂ) + (v : ℂ) * I) / ((((sgn * R : ℝ) : ℂ) + (v : ℂ) * I) - (y : ℂ)))
        (C := (1 / 2) * (Real.cosh T / Real.sinh T) * (Mh / (1 + R ^ 2))) (fun v hv => by
          rw [Set.uIoc_of_le (by linarith : -c ≤ c)] at hv
          have hne_y : (((sgn * R : ℝ) : ℂ) + (v : ℂ) * I) ≠ (y : ℂ) := by
            intro h
            have hre := congrArg Complex.re h; simp at hre
            have hbig : |sgn * R| = R := by
              rw [abs_mul, hsgn, one_mul, abs_of_nonneg (by linarith [abs_nonneg y])]
            have habs_eq : |y| = R := by rw [← hre, hbig]
            linarith
          rw [hQ_div _ hne_y, norm_mul, norm_mul, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num]
          have him_arg : 1 ≤ |((y : ℂ) * I - I * (((sgn * R : ℝ) : ℂ) + (v : ℂ) * I)).im| := by
            have him_eq : ((y : ℂ) * I - I * (((sgn * R : ℝ) : ℂ) + (v : ℂ) * I)).im = y - sgn * R := by
              simp [mul_add, mul_im]
            rw [him_eq]
            have hbig : |sgn * R| = R := by
              rw [abs_mul, hsgn, one_mul, abs_of_nonneg (by linarith [abs_nonneg y])]
            have htri := abs_sub_abs_le_abs_sub (sgn * R) y
            rw [abs_sub_comm, hbig] at htri
            linarith
          have hh := hh_bd (((sgn * R : ℝ) : ℂ) + (v : ℂ) * I)
            (by simpa using abs_le.mpr ⟨hv.1.le, hv.2⟩)
          have hre_sq : (((sgn * R : ℝ) : ℂ) + (v : ℂ) * I).re ^ 2 = R ^ 2 := by
            simp [mul_pow, show sgn ^ 2 = 1 by rw [← sq_abs, hsgn, one_pow]]
          rw [hre_sq] at hh
          have hsh_pos : 0 < Real.sinh T := Real.sinh_pos_iff.mpr T_pos
          have hch_pos : 0 < Real.cosh T := Real.cosh_pos T
          exact mul_le_mul (mul_le_mul_of_nonneg_left (norm_cotT_le_of_im him_arg) (by norm_num))
            hh (norm_nonneg _) (by positivity))
      rw [show c - -c = 2 * c by ring, abs_of_pos (by positivity)] at h1
      linarith
    · have hinv : Tendsto (fun R : ℝ => (1 + R ^ 2)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_left _ 1 (tendsto_pow_atTop two_ne_zero))
      simpa [div_eq_mul_inv, mul_assoc] using
        (hinv.const_mul (2 * c * ((1 / 2) * (Real.cosh T / Real.sinh T) * Mh)))
  have hres := horizontal_shift_strip_pole (c := -c) (d := c) (z₀ := (y : ℂ)) (F := Q)
    (by simp; exact hc0) (by simp; exact hc0) hQ_diff hint_c hint_d
    (by simpa using hcap 1 (by norm_num)) (by simpa using hcap (-1) (by norm_num))
  -- Rewrite the pole identity back in terms of `FPlus σ (y * I) + starRingEnd ℂ (FPlus σ (y * I))`:
  have hQ_y : 2 * (Real.pi : ℂ) * I * Q (y : ℂ) = -2 * (hTiltR σ y : ℂ) := by
    dsimp only [Q]
    rw [sub_self, mul_zero, mul_zero, Complex.cos_zero, sincPi2_zero, div_one, mul_one, hTiltC_ofReal]
    have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hrew : 2 * (Real.pi : ℂ) * I * (I / (Real.pi : ℂ) * (hTiltR σ y : ℂ)) =
        2 * (I * I) * ((Real.pi : ℂ) / (Real.pi : ℂ)) * (hTiltR σ y : ℂ) := by ring
    rw [hrew, Complex.I_mul_I, div_self hpi_ne]; ring
  have hsum : FPlus σ ((y : ℂ) * I) + starRingEnd ℂ (FPlus σ ((y : ℂ) * I)) =
      ((2 * gTiltR σ y : ℝ) : ℂ) := by
    have h1 : (∫ u : ℝ, Q ((u : ℂ) + (c : ℂ) * I) / ((u : ℂ) + (c : ℂ) * I - (y : ℂ))) =
        (1 / 2 : ℂ) * ∫ u : ℝ, cotT ((y : ℂ) * I - I * ((u : ℂ) + (c : ℂ) * I)) *
          hTiltC σ ((u : ℂ) + (c : ℂ) * I) := by
      rw [← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun u => ?_)
      dsimp only; rw [hQ_div _ (hne_c u)]; ring
    have h2 : (∫ u : ℝ, Q ((u : ℂ) + ((-c : ℝ) : ℂ) * I) / ((u : ℂ) + ((-c : ℝ) : ℂ) * I - (y : ℂ))) =
        (1 / 2 : ℂ) * ∫ u : ℝ, cotT ((y : ℂ) * I - I * ((u : ℂ) + ((-c : ℝ) : ℂ) * I)) *
          hTiltC σ ((u : ℂ) + ((-c : ℝ) : ℂ) * I) := by
      rw [← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun u => ?_)
      dsimp only; rw [hQ_div _ (hne_negc u)]; ring
    rw [h1, h2, hQ_y] at hres
    rw [hconj_eq]
    unfold FPlus
    unfold hTiltR at hres
    push_cast at hres ⊢
    linear_combination -hres
  have h2re : ((2 * (FPlus σ ((y : ℂ) * I)).re : ℝ) : ℂ) = ((2 * gTiltR σ y : ℝ) : ℂ) := by
    rw [← hsum, Complex.add_conj]
  have hre_eq := Complex.ofReal_injective h2re
  linarith

lemma FPlus_zero {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ ≤ 1) : FPlus σ 0 = 0 := by
  have hconj := FPlus_conj hσ0 hσ1 (w := 0) (by simp [cTilt_pos hσ0])
    (by simp; linarith [cTilt_le_quarter σ])
  have him : (FPlus σ 0).im = 0 := by
    have h1 := congrArg Complex.im hconj
    simp at h1; linarith
  have hre : (FPlus σ 0).re = 0 := by
    have h2 := re_FPlus_left hσ0 hσ1 0
    simpa [gTiltR_zero] using h2
  exact Complex.ext hre him

/-! ### 6. Strip Poisson integral and the derivative `d_*(σ) = F_σ'(0)` -/

/-- Elementary lower bound `x² / 2 + x⁴ / 24 ≤ cosh x - 1` for all `x : ℝ`
(immediate by integrating `x + x³ / 6 < sinh x` from `StripSigns.lean`). -/
lemma cosh_sub_one_ge_poly4 (x : ℝ) : x ^ 2 / 2 + x ^ 4 / 24 ≤ Real.cosh x - 1 := by
  suffices h : ∀ u : ℝ, 0 ≤ u → u ^ 2 / 2 + u ^ 4 / 24 ≤ Real.cosh u - 1 by
    rcases le_total 0 x with hx | hx
    · exact h x hx
    · have := h (-x) (neg_nonneg.mpr hx)
      rwa [Real.cosh_neg, neg_sq, show (-x) ^ 4 = x ^ 4 by ring] at this
  intro u hu
  let g : ℝ → ℝ := fun t => Real.cosh t - 1 - t ^ 2 / 2 - t ^ 4 / 24
  have hmono : MonotoneOn g (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ ?_
    · exact (((Real.continuous_cosh.sub continuous_const).sub ((continuous_id.pow 2).div_const 2)).sub
        ((continuous_id.pow 4).div_const 24)).continuousOn
    · exact (((Real.differentiable_cosh.sub (differentiable_const _)).sub
        ((differentiable_id.pow 2).div_const 2)).sub ((differentiable_id.pow 4).div_const 24)).differentiableOn
    · intro t ht
      have ht' : 0 < t := by simpa [interior_Ici] using ht
      have hd : HasDerivAt g (Real.sinh t - t - t ^ 3 / 6) t := by
        have h1 := (((Real.hasDerivAt_cosh t).sub_const 1).sub (((hasDerivAt_id' t).pow 2).div_const 2)).sub
          (((hasDerivAt_id' t).pow 4).div_const 24)
        convert h1 using 1; ring
      rw [hd.deriv]; linarith [real_sinh_gt_cubic ht']
  have hle := hmono (le_rfl : (0 : ℝ) ∈ Set.Ici 0) hu hu
  simp only [g, Real.cosh_zero, zero_pow two_ne_zero, zero_pow (by norm_num : 4 ≠ 0),
    zero_div, sub_self] at hle
  linarith

lemma integrable_sq_div_cosh_sub_one :
    Integrable (fun t : ℝ => t ^ 2 / (Real.cosh (Real.pi * t) - 1)) volume := by
  have hmeas : AEStronglyMeasurable (fun t : ℝ => t ^ 2 / (Real.cosh (Real.pi * t) - 1)) volume :=
    ((continuous_id.pow 2).measurable.div
      ((Real.continuous_cosh.comp (continuous_const.mul continuous_id)).sub continuous_const).measurable).aestronglyMeasurable
  have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  refine (integrable_inv_one_add_sq.const_mul (4 / Real.pi ^ 2)).mono' hmeas
    (Eventually.of_forall fun t => ?_)
  by_cases ht : t = 0
  · subst ht; simp; positivity
  · have ht2_pos : 0 < t ^ 2 := sq_pos_of_ne_zero ht
    have hpoly := cosh_sub_one_ge_poly4 (Real.pi * t)
    have hlb : (Real.pi ^ 2 / 4) * t ^ 2 * (1 + t ^ 2) ≤ Real.cosh (Real.pi * t) - 1 := by
      have h1 : (Real.pi * t) ^ 2 / 2 + (Real.pi * t) ^ 4 / 24 =
          (Real.pi ^ 2 / 2) * t ^ 2 * (1 + (Real.pi ^ 2 / 12) * t ^ 2) := by ring
      have h2 : (1 / 2 : ℝ) ≤ Real.pi ^ 2 / 12 := by nlinarith
      have h3 : (1 / 2 : ℝ) * (1 + t ^ 2) ≤ 1 + (Real.pi ^ 2 / 12) * t ^ 2 := by nlinarith
      have h4 := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ (Real.pi ^ 2 / 2) * t ^ 2)
      linarith
    have hden_pos : 0 < Real.cosh (Real.pi * t) - 1 := lt_of_lt_of_le (by positivity) hlb
    rw [Real.norm_of_nonneg (div_nonneg ht2_pos.le hden_pos.le),
      ← div_eq_mul_inv, div_le_div_iff₀ hden_pos (by positivity)]
    have hmul := mul_le_mul_of_nonneg_left hlb (show 0 ≤ 4 / Real.pi ^ 2 by positivity)
    have hrew : (4 / Real.pi ^ 2) * ((Real.pi ^ 2 / 4) * t ^ 2 * (1 + t ^ 2)) = t ^ 2 * (1 + t ^ 2) := by
      field_simp [Real.pi_ne_zero]
    linarith

/-- Exact strip Poisson integral: for `0 < s < 1`,
`∫_ℝ sin(π s) / (2 (cosh(π t) - cos(π s))) dt = 1 - s`. -/
lemma integral_poisson_strip {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    ∫ t : ℝ, Real.sin (Real.pi * s) / (2 * (Real.cosh (Real.pi * t) - Real.cos (Real.pi * s))) =
      1 - s := by
  have hsin_pos : 0 < Real.sin (Real.pi * s) :=
    Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hs0) (by nlinarith [Real.pi_pos])
  let Φ : ℝ → ℝ := fun t =>
    (1 / Real.pi) * Real.arctan ((Real.exp (Real.pi * t) - Real.cos (Real.pi * s)) / Real.sin (Real.pi * s))
  let f : ℝ → ℝ := fun t =>
    Real.sin (Real.pi * s) / (2 * (Real.cosh (Real.pi * t) - Real.cos (Real.pi * s)))
  have hcos_lt1 : Real.cos (Real.pi * s) < 1 := by
    have hne : Real.cos (Real.pi * s) ≠ 1 := by
      intro hc
      have := Real.sin_sq_add_cos_sq (Real.pi * s); rw [hc] at this; nlinarith
    exact lt_of_le_of_ne (Real.cos_le_one _) hne
  have hden_pos : ∀ t : ℝ, 0 < Real.cosh (Real.pi * t) - Real.cos (Real.pi * s) := fun t => by
    linarith [Real.one_le_cosh (Real.pi * t)]
  have hderiv : ∀ t : ℝ, HasDerivAt Φ (f t) t := by
    intro t
    have h1 : HasDerivAt (fun x : ℝ => (Real.exp (Real.pi * x) - Real.cos (Real.pi * s)) / Real.sin (Real.pi * s))
        (Real.pi * Real.exp (Real.pi * t) / Real.sin (Real.pi * s)) t := by
      have he : HasDerivAt (fun x : ℝ => Real.exp (Real.pi * x)) (Real.exp (Real.pi * t) * Real.pi) t := by
        have hl : HasDerivAt (fun x : ℝ => Real.pi * x) Real.pi t := by
          simpa using (hasDerivAt_id t).const_mul Real.pi
        exact hl.exp
      convert (he.sub_const _).div_const _ using 1; ring
    have h2 : HasDerivAt Φ ((1 / Real.pi) *
        ((1 / (1 + ((Real.exp (Real.pi * t) - Real.cos (Real.pi * s)) / Real.sin (Real.pi * s)) ^ 2)) *
          (Real.pi * Real.exp (Real.pi * t) / Real.sin (Real.pi * s)))) t :=
      ((Real.hasDerivAt_arctan _).comp t h1).const_mul (1 / Real.pi)
    convert h2 using 1
    dsimp only [f]
    rw [Real.cosh_eq]
    have hexp_pos : 0 < Real.exp (Real.pi * t) := Real.exp_pos _
    have hneg_e : Real.exp (-(Real.pi * t)) = (Real.exp (Real.pi * t))⁻¹ := Real.exp_neg _
    have hpyth := Real.sin_sq_add_cos_sq (Real.pi * s)
    have hden1 : 1 + ((Real.exp (Real.pi * t) - Real.cos (Real.pi * s)) / Real.sin (Real.pi * s)) ^ 2 ≠ 0 := by
      positivity
    have hden2 : 2 * ((Real.exp (Real.pi * t) + Real.exp (-(Real.pi * t))) / 2 - Real.cos (Real.pi * s)) ≠ 0 := by
      rw [← Real.cosh_eq]; exact mul_ne_zero two_ne_zero (hden_pos t).ne'
    rw [hneg_e] at hden2 ⊢
    have hquad : Real.sin (Real.pi * s) ^ 2 + (Real.exp (Real.pi * t) - Real.cos (Real.pi * s)) ^ 2 =
        Real.exp (Real.pi * t) ^ 2 - 2 * Real.exp (Real.pi * t) * Real.cos (Real.pi * s) + 1 := by
      linear_combination hpyth
    have hrhs_eq : (1 / Real.pi) *
        ((1 / (1 + ((Real.exp (Real.pi * t) - Real.cos (Real.pi * s)) / Real.sin (Real.pi * s)) ^ 2)) *
          (Real.pi * Real.exp (Real.pi * t) / Real.sin (Real.pi * s))) =
        Real.exp (Real.pi * t) * Real.sin (Real.pi * s) /
          (Real.sin (Real.pi * s) ^ 2 + (Real.exp (Real.pi * t) - Real.cos (Real.pi * s)) ^ 2) := by
      have hq_ne : Real.sin (Real.pi * s) ^ 2 + (Real.exp (Real.pi * t) - Real.cos (Real.pi * s)) ^ 2 ≠ 0 := by
        positivity
      field_simp [Real.pi_ne_zero, hsin_pos.ne', hden1, hq_ne]
    rw [hrhs_eq, hquad]
    have hq2_ne : Real.exp (Real.pi * t) ^ 2 - 2 * Real.exp (Real.pi * t) * Real.cos (Real.pi * s) + 1 ≠ 0 := by
      rw [← hquad]; positivity
    field_simp [hexp_pos.ne', hden2, hq2_ne]; ring
  have hlim_top : Tendsto Φ atTop (𝓝 (1 / 2 : ℝ)) := by
    have harg : Tendsto (fun t : ℝ => (Real.exp (Real.pi * t) - Real.cos (Real.pi * s)) / Real.sin (Real.pi * s))
        atTop atTop := by
      have he : Tendsto (fun t : ℝ => Real.exp (Real.pi * t)) atTop atTop :=
        Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop Real.pi_pos)
      exact (he.atTop_add tendsto_const_nhds).atTop_div_const hsin_pos
    have h1 := ((Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp harg).const_mul (1 / Real.pi)
    have hval : (1 / Real.pi) * (Real.pi / 2) = 1 / 2 := by field_simp [Real.pi_ne_zero]
    rwa [hval] at h1
  have hlim_bot : Tendsto Φ atBot (𝓝 (s - 1 / 2 : ℝ)) := by
    have harg : Tendsto (fun t : ℝ => (Real.exp (Real.pi * t) - Real.cos (Real.pi * s)) / Real.sin (Real.pi * s))
        atBot (𝓝 (-Real.cos (Real.pi * s) / Real.sin (Real.pi * s))) := by
      have he : Tendsto (fun t : ℝ => Real.exp (Real.pi * t)) atBot (𝓝 0) :=
        Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atBot Real.pi_pos)
      simpa using (he.sub_const _).div_const _
    have htan : -Real.cos (Real.pi * s) / Real.sin (Real.pi * s) = Real.tan (Real.pi * s - Real.pi / 2) := by
      rw [Real.tan_eq_sin_div_cos, Real.sin_sub_pi_div_two, Real.cos_sub_pi_div_two]
    have hlo : -(Real.pi / 2) < Real.pi * s - Real.pi / 2 := by nlinarith [Real.pi_pos]
    have hhi : Real.pi * s - Real.pi / 2 < Real.pi / 2 := by nlinarith [Real.pi_pos]
    have harc : Real.arctan (-Real.cos (Real.pi * s) / Real.sin (Real.pi * s)) = Real.pi * s - Real.pi / 2 := by
      rw [htan, Real.arctan_tan hlo hhi]
    have h1 := ((Real.continuous_arctan.tendsto _).comp harg).const_mul (1 / Real.pi)
    rw [harc] at h1
    have hval : (1 / Real.pi) * (Real.pi * s - Real.pi / 2) = s - 1 / 2 := by
      field_simp [Real.pi_ne_zero]
    rwa [hval] at h1
  have hint_f : Integrable f volume := by
    have hcont : Continuous f := by
      exact continuous_const.div
        (continuous_const.mul ((Real.continuous_cosh.comp (continuous_const.mul continuous_id)).sub continuous_const))
        (fun t => mul_ne_zero two_ne_zero (hden_pos t).ne')
    let c0 : ℝ := min (1 - Real.cos (Real.pi * s)) (Real.pi ^ 2 / 2)
    have hc0 : 0 < c0 := lt_min (by linarith) (by positivity)
    refine (integrable_inv_one_add_sq.const_mul (Real.sin (Real.pi * s) / (2 * c0))).mono'
      hcont.aestronglyMeasurable (Eventually.of_forall fun t => ?_)
    rw [Real.norm_of_nonneg (div_nonneg hsin_pos.le (mul_nonneg two_pos.le (hden_pos t).le))]
    have hlb : c0 * (1 + t ^ 2) ≤ Real.cosh (Real.pi * t) - Real.cos (Real.pi * s) := by
      have hpoly := cosh_sub_one_ge_poly4 (Real.pi * t)
      have h1 : c0 ≤ 1 - Real.cos (Real.pi * s) := min_le_left _ _
      have h2 : c0 ≤ Real.pi ^ 2 / 2 := min_le_right _ _
      have h4 : 0 ≤ (Real.pi * t) ^ 4 / 24 := by positivity
      nlinarith [sq_nonneg t]
    rw [← div_eq_mul_inv, div_div]
    exact div_le_div_of_nonneg_left hsin_pos.le (by positivity) (by nlinarith)
  have hftc := MeasureTheory.integral_of_hasDerivAt_of_tendsto (fun t => hderiv t) hint_f hlim_bot hlim_top
  linarith

/-- Uniform bound `|g_σ(t)| ≤ C_σ * t²` for all `t : ℝ`. -/
lemma abs_gTiltR_le_mul_sq {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, |gTiltR σ t| ≤ C * t ^ 2 := by
  let C : ℝ := 1 + (20 / σ ^ 2) ^ 2
  refine ⟨C, by dsimp only [C]; positivity, fun t => ?_⟩
  unfold gTiltR
  have h1 : |-t ^ 2 / (1 + t ^ 2)| ≤ t ^ 2 := by
    rw [abs_div, abs_neg, abs_of_nonneg (sq_nonneg t), abs_of_pos (by positivity : 0 < 1 + t ^ 2)]
    exact div_le_self (sq_nonneg t) (by linarith [sq_nonneg t])
  have h2 : |t ^ 2 * (t ^ 2 - aTilt ^ 2) * (bTilt ^ 2 - t ^ 2) /
      ((t ^ 2 - yTilt ^ 2) ^ 2 + σ ^ 2) ^ 2| ≤ (20 / σ ^ 2) ^ 2 * t ^ 2 := by
    have hden_pos : 0 < ((t ^ 2 - yTilt ^ 2) ^ 2 + σ ^ 2) ^ 2 := by positivity
    rw [abs_div, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg t), abs_of_pos hden_pos]
    by_cases ht : t ^ 2 ≤ 16
    · have ha : |t ^ 2 - aTilt ^ 2| ≤ 16 := by
        unfold aTilt; rw [abs_le]; constructor <;> nlinarith [sq_nonneg t]
      have hb : |bTilt ^ 2 - t ^ 2| ≤ 16 := by
        unfold bTilt; rw [abs_le]; constructor <;> nlinarith [sq_nonneg t]
      have hden_ge : σ ^ 4 ≤ ((t ^ 2 - yTilt ^ 2) ^ 2 + σ ^ 2) ^ 2 := by
        have : σ ^ 2 ≤ (t ^ 2 - yTilt ^ 2) ^ 2 + σ ^ 2 := by linarith [sq_nonneg (t ^ 2 - yTilt ^ 2)]
        have hsq := pow_le_pow_left₀ (sq_nonneg σ) this 2
        have h4 : (σ ^ 2) ^ 2 = σ ^ 4 := by ring
        rwa [h4] at hsq
      have hnum : t ^ 2 * |t ^ 2 - aTilt ^ 2| * |bTilt ^ 2 - t ^ 2| ≤ 256 * t ^ 2 := by
        have hmul := mul_le_mul ha hb (abs_nonneg _) (by norm_num)
        nlinarith [sq_nonneg t]
      calc t ^ 2 * |t ^ 2 - aTilt ^ 2| * |bTilt ^ 2 - t ^ 2| / ((t ^ 2 - yTilt ^ 2) ^ 2 + σ ^ 2) ^ 2
          ≤ (256 * t ^ 2) / σ ^ 4 := div_le_div₀ (by positivity) hnum (by positivity) hden_ge
        _ ≤ (20 / σ ^ 2) ^ 2 * t ^ 2 := by
            have : (20 / σ ^ 2) ^ 2 * t ^ 2 = (400 * t ^ 2) / σ ^ 4 := by ring
            rw [this]; exact div_le_div_of_nonneg_right (by nlinarith [sq_nonneg t]) (by positivity)
    · push Not at ht
      have hdiff_ge : (1 / 2 : ℝ) * t ^ 2 ≤ t ^ 2 - yTilt ^ 2 := by unfold yTilt; linarith
      have hden_ge : ((1 / 4 : ℝ) * t ^ 4) ^ 2 ≤ ((t ^ 2 - yTilt ^ 2) ^ 2 + σ ^ 2) ^ 2 := by
        have h1 : (1 / 4 : ℝ) * t ^ 4 ≤ (t ^ 2 - yTilt ^ 2) ^ 2 := by
          have := pow_le_pow_left₀ (by positivity) hdiff_ge 2; linarith
        exact pow_le_pow_left₀ (by positivity) (by linarith [sq_nonneg σ]) 2
      have ha : |t ^ 2 - aTilt ^ 2| ≤ t ^ 2 := by
        unfold aTilt; rw [abs_of_nonneg (by linarith)]; linarith
      have hb : |bTilt ^ 2 - t ^ 2| ≤ t ^ 2 := by
        unfold bTilt; rw [abs_of_nonpos (by linarith)]; linarith
      have hnum : t ^ 2 * |t ^ 2 - aTilt ^ 2| * |bTilt ^ 2 - t ^ 2| ≤ t ^ 6 := by
        have hmul := mul_le_mul ha hb (abs_nonneg _) (sq_nonneg t)
        have := mul_le_mul_of_nonneg_left hmul (sq_nonneg t)
        linarith
      have ht2_pos : 0 < t ^ 2 := by linarith
      have ht4_pos : 0 < ((1 / 4 : ℝ) * t ^ 4) ^ 2 := by
        have h4 : 0 < t ^ 4 := by rw [show t ^ 4 = (t ^ 2) ^ 2 by ring]; exact sq_pos_of_pos ht2_pos
        positivity
      calc t ^ 2 * |t ^ 2 - aTilt ^ 2| * |bTilt ^ 2 - t ^ 2| / ((t ^ 2 - yTilt ^ 2) ^ 2 + σ ^ 2) ^ 2
          ≤ t ^ 6 / ((1 / 4 : ℝ) * t ^ 4) ^ 2 := div_le_div₀ (by positivity) hnum ht4_pos hden_ge
        _ = 16 / t ^ 2 := by field_simp [show t ≠ 0 by intro h; subst h; norm_num at ht]; ring
        _ ≤ 1 * t ^ 2 := by
            rw [div_le_iff₀ (by linarith)]; nlinarith
        _ ≤ (20 / σ ^ 2) ^ 2 * t ^ 2 := by
            have hσ2 : σ ^ 2 ≤ 1 := by nlinarith
            have h20 : (1 : ℝ) ≤ 20 / σ ^ 2 := by rw [le_div_iff₀ (sq_pos_of_pos hσ0)]; linarith
            have hsq : (1 : ℝ) ≤ (20 / σ ^ 2) ^ 2 := by nlinarith
            nlinarith [sq_nonneg t]
  calc |-t ^ 2 / (1 + t ^ 2) + t ^ 2 * (t ^ 2 - aTilt ^ 2) * (bTilt ^ 2 - t ^ 2) /
        ((t ^ 2 - yTilt ^ 2) ^ 2 + σ ^ 2) ^ 2|
      ≤ |-t ^ 2 / (1 + t ^ 2)| +
        |t ^ 2 * (t ^ 2 - aTilt ^ 2) * (bTilt ^ 2 - t ^ 2) / ((t ^ 2 - yTilt ^ 2) ^ 2 + σ ^ 2) ^ 2| :=
          abs_add_le _ _
    _ ≤ t ^ 2 + (20 / σ ^ 2) ^ 2 * t ^ 2 := add_le_add h1 h2
    _ = C * t ^ 2 := by dsimp only [C]; ring

/-- On the real segment `0 < s < 1`, `Re F_σ(s)` equals the Poisson integral of `g_σ` minus `s`. -/
lemma re_FPlus_real {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ ≤ 1) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    (FPlus σ (s : ℂ)).re =
      (∫ t : ℝ, (Real.sin (Real.pi * s) / (2 * (Real.cosh (Real.pi * t) - Real.cos (Real.pi * s)))) *
        gTiltR σ t) - s := by
  have hc14 : cTilt σ ≤ 1 / 4 := cTilt_le_quarter σ
  rw [FPlus_eq_unshifted hσ0 hσ1 (by simpa using hs0) (by simp; linarith)]
  have hint_c : Integrable (fun t : ℝ => ((1 / 2 : ℂ) * cotT ((s : ℂ) - I * (t : ℂ))) * hTiltC σ (t : ℂ)) volume := by
    rcases norm_hTiltC_le hσ0 hσ1 with ⟨Mh, _, hh_bd⟩
    let δ := min s (1 - s)
    have hδ0 : 0 < δ := lt_min hs0 (sub_pos.mpr hs1)
    have hδ1 : δ ≤ 1 := (min_le_left _ _).trans hs1.le
    have hcont : Continuous (fun t : ℝ => ((1 / 2 : ℂ) * cotT ((s : ℂ) - I * (t : ℂ))) * hTiltC σ (t : ℂ)) := by
      refine (continuous_const.mul ?_).mul ?_
      · refine continuous_iff_continuousAt.mpr fun t => ?_
        have hsin := sin_T_ne_zero_of_re (ζ := (s : ℂ) - I * (t : ℂ)) (by simpa using hs0) (by simp; linarith)
        exact (hasDerivAt_cotT hsin).continuousAt.comp
          (f := fun x : ℝ => (s : ℂ) - I * (x : ℂ))
          (continuous_const.sub (continuous_const.mul Complex.continuous_ofReal)).continuousAt
      · refine continuous_iff_continuousAt.mpr fun t => ?_
        have him : |((t : ℂ)).im| ≤ cTilt σ := by simp [(cTilt_pos hσ0).le]
        exact (differentiableAt_hTiltC hσ0 hσ1 him).continuousAt.comp
          (f := fun x : ℝ => (x : ℂ)) Complex.continuous_ofReal.continuousAt
    refine ((integrable_inv_one_add_sq.const_mul Mh).const_mul ((1 / 2) * (1 / Real.sin (T * δ)))).mono'
      hcont.aestronglyMeasurable (Eventually.of_forall fun t => ?_)
    rw [norm_mul, norm_mul, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num]
    have hre : ((s : ℂ) - I * (t : ℂ)).re = s := by simp
    have hlo : δ ≤ s := min_le_left _ _
    have hhi : s ≤ 2 - δ := by have := min_le_right s (1 - s); linarith
    have hh := hh_bd (t : ℂ) (by simp [(cTilt_pos hσ0).le])
    simp only [ofReal_re, div_eq_mul_inv] at hh
    have hcot := norm_cotT_le_of_re hδ0 hδ1 (by linarith) (by linarith)
    have hsin_pos : 0 < Real.sin (T * δ) :=
      Real.sin_pos_of_pos_of_lt_pi (mul_pos T_pos hδ0) (by unfold T; nlinarith [Real.pi_pos])
    exact mul_le_mul (mul_le_mul_of_nonneg_left hcot (by norm_num)) hh (norm_nonneg _) (by positivity)
  have hrew : -1 + (1 / 2 : ℂ) * ∫ t : ℝ, cotT ((s : ℂ) - I * (t : ℂ)) * hTiltC σ (t : ℂ) =
      -1 + ∫ t : ℝ, ((1 / 2 : ℂ) * cotT ((s : ℂ) - I * (t : ℂ))) * hTiltC σ (t : ℂ) := by
    rw [← integral_const_mul]; congr 2; ext t; ring
  rw [hrew, Complex.add_re, Complex.neg_re, Complex.one_re,
    ← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hint_c]
  have hpoint : ∀ t : ℝ,
      Complex.reCLM (((1 / 2 : ℂ) * cotT ((s : ℂ) - I * (t : ℂ))) * hTiltC σ (t : ℂ)) =
        (Real.sin (Real.pi * s) / (2 * (Real.cosh (Real.pi * t) - Real.cos (Real.pi * s)))) * (1 + gTiltR σ t) := by
    intro t
    rw [Complex.reCLM_apply, hTiltC_ofReal, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      mul_zero, sub_zero, show (s : ℂ) - I * (t : ℂ) = (s : ℂ) + ((-t : ℝ) : ℂ) * I by push_cast; ring,
      re_half_cotT hs0 hs1 (-t), mul_neg, Real.cosh_neg]
    rfl
  simp_rw [hpoint, mul_add, mul_one]
  -- Split `∫ (K + K * g)` using integrability of both pieces:
  have hK_int : Integrable (fun t : ℝ =>
      Real.sin (Real.pi * s) / (2 * (Real.cosh (Real.pi * t) - Real.cos (Real.pi * s)))) volume := by
    have hsin_pos : 0 < Real.sin (Real.pi * s) :=
      Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hs0) (by nlinarith [Real.pi_pos])
    have hcos_lt1 : Real.cos (Real.pi * s) < 1 := by
      have hne : Real.cos (Real.pi * s) ≠ 1 := by
        intro hc; have := Real.sin_sq_add_cos_sq (Real.pi * s); rw [hc] at this; nlinarith
      exact lt_of_le_of_ne (Real.cos_le_one _) hne
    have hden_pos : ∀ t : ℝ, 0 < Real.cosh (Real.pi * t) - Real.cos (Real.pi * s) := fun t => by
      linarith [Real.one_le_cosh (Real.pi * t)]
    have hcont : Continuous (fun t : ℝ =>
        Real.sin (Real.pi * s) / (2 * (Real.cosh (Real.pi * t) - Real.cos (Real.pi * s)))) :=
      continuous_const.div
        (continuous_const.mul ((Real.continuous_cosh.comp (continuous_const.mul continuous_id)).sub continuous_const))
        (fun t => mul_ne_zero two_ne_zero (hden_pos t).ne')
    let c0 : ℝ := min (1 - Real.cos (Real.pi * s)) (Real.pi ^ 2 / 2)
    have hc0 : 0 < c0 := lt_min (by linarith) (by positivity)
    refine (integrable_inv_one_add_sq.const_mul (Real.sin (Real.pi * s) / (2 * c0))).mono'
      hcont.aestronglyMeasurable (Eventually.of_forall fun t => ?_)
    rw [Real.norm_of_nonneg (div_nonneg hsin_pos.le (mul_nonneg two_pos.le (hden_pos t).le))]
    have hpoly := cosh_sub_one_ge_poly4 (Real.pi * t)
    have h1 : c0 ≤ 1 - Real.cos (Real.pi * s) := min_le_left _ _
    have h2 : c0 ≤ Real.pi ^ 2 / 2 := min_le_right _ _
    have h4 : 0 ≤ (Real.pi * t) ^ 4 / 24 := by positivity
    rw [← div_eq_mul_inv, div_div]
    exact div_le_div_of_nonneg_left hsin_pos.le (by positivity) (by nlinarith [sq_nonneg t])
  have hKg_int : Integrable (fun t : ℝ =>
      (Real.sin (Real.pi * s) / (2 * (Real.cosh (Real.pi * t) - Real.cos (Real.pi * s)))) * gTiltR σ t) volume := by
    have hsum_int : Integrable (fun t : ℝ =>
        (Real.sin (Real.pi * s) / (2 * (Real.cosh (Real.pi * t) - Real.cos (Real.pi * s)))) +
        (Real.sin (Real.pi * s) / (2 * (Real.cosh (Real.pi * t) - Real.cos (Real.pi * s)))) * gTiltR σ t) volume := by
      have := Complex.reCLM.integrable_comp hint_c
      refine this.congr (Eventually.of_forall fun t => ?_)
      dsimp only; rw [hpoint t, mul_add, mul_one]
    exact (hsum_int.sub hK_int).congr (Eventually.of_forall fun t => by dsimp only [Pi.sub_apply]; ring)
  rw [integral_add hK_int hKg_int, integral_poisson_strip hs0 hs1]
  linarith

/-- Formula for `d_*(σ) = Re F_σ'(0)` via dominated convergence as `s ↓ 0`. -/
lemma deriv_FPlus_zero {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ ≤ 1) :
    (deriv (FPlus σ) 0).re =
      (Real.pi / 2) * (∫ t : ℝ, gTiltR σ t / (Real.cosh (Real.pi * t) - 1)) - 1 := by
  -- Real derivative along `s → 0+` equals `(deriv (FPlus σ) 0).re`:
  have hhd_c : HasDerivAt (FPlus σ) (deriv (FPlus σ) 0) 0 := by
    have h1 := (FPlus_hasDerivAt_all hσ0 hσ1 (w₀ := 0) (by simp [cTilt_pos hσ0])
      (by simp; linarith [cTilt_le_quarter σ])).1
    rw [h1.deriv]; exact h1
  have hhd_r : HasDerivAt (fun s : ℝ => (FPlus σ (s : ℂ)).re) (deriv (FPlus σ) 0).re 0 := by
    have hcomp : HasDerivAt (fun s : ℝ => FPlus σ (s : ℂ)) (deriv (FPlus σ) 0) 0 := by
      simpa using hhd_c.comp_ofReal
    exact (Complex.reCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hcomp)
  have hslope : Tendsto (fun k : ℕ => (FPlus σ (((1 / ((k : ℝ) + 4) : ℝ) : ℂ))).re / (1 / ((k : ℝ) + 4)))
      atTop (𝓝 (deriv (FPlus σ) 0).re) := by
    have hseq : Tendsto (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 4)) atTop (𝓝[≠] 0) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, Eventually.of_forall fun k => ne_of_gt (by positivity : (0 : ℝ) < 1 / ((k : ℝ) + 4))⟩
      have h1 : Tendsto (fun k : ℕ => ((k : ℝ) + 4)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ 4 tendsto_natCast_atTop_atTop)
      simpa [one_div] using h1
    have hlim := (hasDerivAt_iff_tendsto_slope_zero.mp hhd_r).comp hseq
    refine hlim.congr fun k => ?_
    dsimp only [Function.comp_def]
    simp [FPlus_zero hσ0 hσ1, smul_eq_mul, div_eq_inv_mul]
  -- Now compute the same limit via DCT on the Poisson integral representation:
  have hae0 : ∀ᵐ t : ℝ ∂volume, t ≠ 0 := by
    rw [ae_iff]; simp
  rcases abs_gTiltR_le_mul_sq hσ0 hσ1 with ⟨Cg, hCg, hg_bd⟩
  have hbound_int : Integrable (fun t : ℝ => (Real.pi / 2) * (Cg * (t ^ 2 / (Real.cosh (Real.pi * t) - 1)))) volume :=
    (integrable_sq_div_cosh_sub_one.const_mul Cg).const_mul (Real.pi / 2)
  have hdct : Tendsto (fun k : ℕ =>
      ∫ t : ℝ, (Real.sin (Real.pi * (1 / ((k : ℝ) + 4))) /
        (2 * (1 / ((k : ℝ) + 4)) * (Real.cosh (Real.pi * t) - Real.cos (Real.pi * (1 / ((k : ℝ) + 4)))))) *
        gTiltR σ t)
      atTop (𝓝 (∫ t : ℝ, (Real.pi / 2) * (gTiltR σ t / (Real.cosh (Real.pi * t) - 1)))) := by
    refine MeasureTheory.tendsto_integral_of_dominated_convergence
      (bound := fun t : ℝ => (Real.pi / 2) * (Cg * (t ^ 2 / (Real.cosh (Real.pi * t) - 1)))) ?_ hbound_int ?_ ?_
    · intro k
      set s := (1 : ℝ) / ((k : ℝ) + 4)
      have hs0 : 0 < s := by positivity
      have hs1 : s < 1 := by dsimp only [s]; rw [div_lt_one (by positivity)]; linarith
      have hden_pos : ∀ t : ℝ, 0 < Real.cosh (Real.pi * t) - Real.cos (Real.pi * s) := fun t => by
        have hsin_pos := Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hs0) (by nlinarith [Real.pi_pos])
        have hne : Real.cos (Real.pi * s) ≠ 1 := by
          intro hc; have := Real.sin_sq_add_cos_sq (Real.pi * s); rw [hc] at this; nlinarith
        linarith [lt_of_le_of_ne (Real.cos_le_one _) hne, Real.one_le_cosh (Real.pi * t)]
      have hg_cont : Continuous (gTiltR σ) := by
        unfold gTiltR
        exact ((continuous_id.pow 2).neg.div (continuous_const.add (continuous_id.pow 2))
            (fun t => ne_of_gt (by positivity : (0 : ℝ) < 1 + t ^ 2))).add
          ((((continuous_id.pow 2).mul ((continuous_id.pow 2).sub continuous_const)).mul
            (continuous_const.sub (continuous_id.pow 2))).div
            ((((continuous_id.pow 2).sub continuous_const).pow 2 |>.add continuous_const).pow 2)
            (fun t => ne_of_gt (by positivity : (0 : ℝ) < ((t ^ 2 - yTilt ^ 2) ^ 2 + σ ^ 2) ^ 2)))
      have hcont : Continuous (fun t : ℝ =>
          (Real.sin (Real.pi * s) / (2 * s * (Real.cosh (Real.pi * t) - Real.cos (Real.pi * s)))) * gTiltR σ t) :=
        (continuous_const.div (continuous_const.mul
          ((Real.continuous_cosh.comp (continuous_const.mul continuous_id)).sub continuous_const))
          (fun t => mul_ne_zero (by positivity) (hden_pos t).ne')).mul hg_cont
      exact hcont.aestronglyMeasurable
    · intro k
      filter_upwards [hae0] with t ht
      set s := (1 : ℝ) / ((k : ℝ) + 4)
      have hs0 : 0 < s := by positivity
      have hs1 : s < 1 := by dsimp only [s]; rw [div_lt_one (by positivity)]; linarith
      have hch_gt1 : 0 < Real.cosh (Real.pi * t) - 1 := by
        have := cosh_sub_one_ge_poly4 (Real.pi * t)
        have ht2 : 0 < (Real.pi * t) ^ 2 / 2 :=
          div_pos (sq_pos_of_ne_zero (mul_ne_zero Real.pi_ne_zero ht)) two_pos
        have ht4 : 0 ≤ (Real.pi * t) ^ 4 / 24 := by positivity
        linarith
      have hden_ge : Real.cosh (Real.pi * t) - 1 ≤ Real.cosh (Real.pi * t) - Real.cos (Real.pi * s) := by
        linarith [Real.cos_le_one (Real.pi * s)]
      have hsin_pos : 0 < Real.sin (Real.pi * s) :=
        Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hs0) (by nlinarith [Real.pi_pos])
      have hsin_le : Real.sin (Real.pi * s) ≤ Real.pi * s := Real.sin_le (mul_pos Real.pi_pos hs0).le
      have hcoef : Real.sin (Real.pi * s) / (2 * s * (Real.cosh (Real.pi * t) - Real.cos (Real.pi * s))) ≤
          (Real.pi / 2) / (Real.cosh (Real.pi * t) - 1) := by
        calc Real.sin (Real.pi * s) / (2 * s * (Real.cosh (Real.pi * t) - Real.cos (Real.pi * s)))
            ≤ (Real.pi * s) / (2 * s * (Real.cosh (Real.pi * t) - 1)) :=
              div_le_div₀ (by positivity) hsin_le (by positivity)
                (mul_le_mul_of_nonneg_left hden_ge (by positivity))
          _ = (Real.pi / 2) / (Real.cosh (Real.pi * t) - 1) := by field_simp [hs0.ne', hch_gt1.ne']
      rw [Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (div_nonneg hsin_pos.le (mul_nonneg (by positivity) (lt_of_lt_of_le hch_gt1 hden_ge).le))]
      calc (Real.sin (Real.pi * s) / (2 * s * (Real.cosh (Real.pi * t) - Real.cos (Real.pi * s)))) * |gTiltR σ t|
          ≤ ((Real.pi / 2) / (Real.cosh (Real.pi * t) - 1)) * (Cg * t ^ 2) :=
            mul_le_mul hcoef (hg_bd t) (abs_nonneg _) (by positivity)
        _ = (Real.pi / 2) * (Cg * (t ^ 2 / (Real.cosh (Real.pi * t) - 1))) := by ring
    · filter_upwards [hae0] with t ht
      have hs_lim : Tendsto (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 4)) atTop (𝓝 0) := by
        have h1 : Tendsto (fun k : ℕ => ((k : ℝ) + 4)⁻¹) atTop (𝓝 0) :=
          tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ 4 tendsto_natCast_atTop_atTop)
        simpa [one_div] using h1
      have hsin_lim : Tendsto (fun k : ℕ => Real.sin (Real.pi * (1 / ((k : ℝ) + 4))) / (2 * (1 / ((k : ℝ) + 4))))
          atTop (𝓝 (Real.pi / 2)) := by
        have hhd_sin : HasDerivAt (fun x : ℝ => Real.sin (Real.pi * x)) Real.pi 0 := by
          have hl : HasDerivAt (fun x : ℝ => Real.pi * x) Real.pi 0 := by
            simpa using (hasDerivAt_id (0 : ℝ)).const_mul Real.pi
          have hs := hl.sin
          simpa using hs
        have hseq_ne : Tendsto (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 4)) atTop (𝓝[≠] 0) :=
          tendsto_nhdsWithin_iff.mpr ⟨hs_lim, Eventually.of_forall fun k => ne_of_gt (by positivity : (0 : ℝ) < 1 / ((k : ℝ) + 4))⟩
        have h1 := ((hasDerivAt_iff_tendsto_slope_zero.mp hhd_sin).comp hseq_ne).div_const 2
        refine h1.congr fun k => ?_
        dsimp only [Function.comp_def]
        rw [zero_add, mul_zero, Real.sin_zero, sub_zero, smul_eq_mul, inv_mul_eq_div, div_div, mul_comm 2]
      have hden_lim : Tendsto (fun k : ℕ => Real.cosh (Real.pi * t) - Real.cos (Real.pi * (1 / ((k : ℝ) + 4))))
          atTop (𝓝 (Real.cosh (Real.pi * t) - 1)) := by
        have hc := (Real.continuous_cos.tendsto 0).comp (by simpa using hs_lim.const_mul Real.pi)
        simpa [Real.cos_zero] using tendsto_const_nhds.sub hc
      have hch_ne : Real.cosh (Real.pi * t) - 1 ≠ 0 := by
        have := cosh_sub_one_ge_poly4 (Real.pi * t)
        have ht2 : 0 < (Real.pi * t) ^ 2 / 2 :=
          div_pos (sq_pos_of_ne_zero (mul_ne_zero Real.pi_ne_zero ht)) two_pos
        have ht4 : 0 ≤ (Real.pi * t) ^ 4 / 24 := by positivity
        linarith
      have hq := (hsin_lim.div hden_lim hch_ne).mul_const (gTiltR σ t)
      have hval : Real.pi / 2 / (Real.cosh (Real.pi * t) - 1) * gTiltR σ t =
          (Real.pi / 2) * (gTiltR σ t / (Real.cosh (Real.pi * t) - 1)) := by ring
      rw [hval] at hq
      refine hq.congr fun k => ?_
      dsimp only [Pi.div_apply]
      rw [div_div]
  have hslope2 : Tendsto (fun k : ℕ => (FPlus σ (((1 / ((k : ℝ) + 4) : ℝ) : ℂ))).re / (1 / ((k : ℝ) + 4)))
      atTop (𝓝 ((Real.pi / 2) * (∫ t : ℝ, gTiltR σ t / (Real.cosh (Real.pi * t) - 1)) - 1)) := by
    have hlim := hdct.sub_const 1
    rw [integral_const_mul] at hlim
    refine hlim.congr fun k => ?_
    set s := (1 : ℝ) / ((k : ℝ) + 4)
    have hs0 : 0 < s := by positivity
    have hs1 : s < 1 := by dsimp only [s]; rw [div_lt_one (by positivity)]; linarith
    rw [re_FPlus_real hσ0 hσ1 hs0 hs1, sub_div, div_self hs0.ne', ← integral_div]
    congr 1; congr 1; ext t; field_simp [hs0.ne']
  exact tendsto_nhds_unique hslope hslope2

/-! ### 7. Selecting `σ ∈ (0, 1/8]` with `d_*(σ) > 0` and defining `ψ`, `κ`, `δ_ψ` -/

/-- For sufficiently small `σ ∈ (0, 1/8]`, the derivative `d_*(σ) = Re F_σ'(0)` is strictly positive. -/
lemma exists_sigma_deriv_pos :
    ∃ σ : ℝ, 0 < σ ∧ σ ≤ 1 / 8 ∧ 0 < (deriv (FPlus σ) 0).re := by
  let Mneg : ℝ := (Real.pi / 2) * ∫ t : ℝ, 7 * (t ^ 2 / (Real.cosh (Real.pi * t) - 1))
  have hMneg_nn : 0 ≤ Mneg := by
    dsimp only [Mneg]
    refine mul_nonneg (by positivity) (integral_nonneg fun t => ?_)
    have hch : 0 ≤ Real.cosh (Real.pi * t) - 1 := by linarith [Real.one_le_cosh (Real.pi * t)]
    exact mul_nonneg (by norm_num) (div_nonneg (sq_nonneg t) hch)
  let c1 : ℝ := (25 / 64 : ℝ) / (37 ^ 2 * Real.cosh (3 * Real.pi))
  have hc1_pos : 0 < c1 := by dsimp only [c1]; exact div_pos (by norm_num) (mul_pos (by norm_num) (Real.cosh_pos _))
  let σ : ℝ := min (1 / 8) (Real.pi * c1 / (Mneg + 2))
  have hσ0 : 0 < σ := lt_min (by norm_num) (by positivity)
  have hσ18 : σ ≤ 1 / 8 := min_le_left _ _
  have hσ1 : σ ≤ 1 := by linarith
  refine ⟨σ, hσ0, hσ18, ?_⟩
  rw [deriv_FPlus_zero hσ0 hσ1]
  -- Pointwise lower bound: for all `t ≠ 0`, `gTiltR σ t / (cosh(π t) - 1) ≥ -7 t²/(cosh(π t) - 1) + 1_[y*-σ, y*+σ] * c1 / σ⁴`!
  let Ipeak : Set ℝ := Set.Icc (yTilt - σ) (yTilt + σ)
  have hlow_pt : ∀ t : ℝ, t ≠ 0 →
      -(7 * (t ^ 2 / (Real.cosh (Real.pi * t) - 1))) + Ipeak.indicator (fun _ => c1 / σ ^ 4) t ≤
        gTiltR σ t / (Real.cosh (Real.pi * t) - 1) := by
    intro t ht
    have hch_pos : 0 < Real.cosh (Real.pi * t) - 1 := by
      have := cosh_sub_one_ge_poly4 (Real.pi * t)
      have ht2 : 0 < (Real.pi * t) ^ 2 / 2 := by positivity
      have ht4 : 0 ≤ (Real.pi * t) ^ 4 / 24 := by positivity
      linarith
    have hbase : -t ^ 2 / (1 + t ^ 2) ≥ -t ^ 2 := by
      rw [ge_iff_le, neg_div, neg_le_neg_iff]
      exact div_le_self (sq_nonneg t) (by linarith [sq_nonneg t])
    by_cases hmem : t ∈ Ipeak
    · -- Inside `[y_* - σ, y_* + σ] ⊂ [21/8, 23/8] ⊂ [5/2, 3]`:
      rw [Set.indicator_of_mem hmem]
      have ht_lo : 21 / 8 ≤ t := by have := hmem.1; unfold yTilt at this; linarith
      have ht_hi : t ≤ 23 / 8 := by have := hmem.2; unfold yTilt at this; linarith
      have ht2_ge : (1 : ℝ) ≤ t ^ 2 := by nlinarith
      have hfa : (5 / 8 : ℝ) ≤ t ^ 2 - aTilt ^ 2 := by unfold aTilt; nlinarith
      have hfb : (5 / 8 : ℝ) ≤ bTilt ^ 2 - t ^ 2 := by unfold bTilt; nlinarith
      have hnum : (25 / 64 : ℝ) ≤ t ^ 2 * (t ^ 2 - aTilt ^ 2) * (bTilt ^ 2 - t ^ 2) := by
        have h12 : (5 / 8 : ℝ) ≤ t ^ 2 * (t ^ 2 - aTilt ^ 2) := by nlinarith
        have h123 : (5 / 8 : ℝ) * (5 / 8 : ℝ) ≤ (t ^ 2 * (t ^ 2 - aTilt ^ 2)) * (bTilt ^ 2 - t ^ 2) :=
          mul_le_mul h12 hfb (by norm_num) (by linarith)
        linarith
      have hdiff : |t ^ 2 - yTilt ^ 2| ≤ 6 * σ := by
        have heq : t ^ 2 - yTilt ^ 2 = (t - yTilt) * (t + yTilt) := by ring
        rw [heq, abs_mul]
        have h1 : |t - yTilt| ≤ σ := abs_le.mpr ⟨by linarith [hmem.1], by linarith [hmem.2]⟩
        have h2 : |t + yTilt| ≤ 6 := by
          rw [abs_of_pos (by unfold yTilt; linarith)]; unfold yTilt; linarith
        exact (mul_le_mul h1 h2 (abs_nonneg _) hσ0.le).trans (by linarith)
      have hdiff_sq : (t ^ 2 - yTilt ^ 2) ^ 2 ≤ 36 * σ ^ 2 := by
        rw [← sq_abs]
        have := pow_le_pow_left₀ (abs_nonneg _) hdiff 2
        linarith
      have hden_le : ((t ^ 2 - yTilt ^ 2) ^ 2 + σ ^ 2) ^ 2 ≤ 37 ^ 2 * σ ^ 4 := by
        have h1 : (t ^ 2 - yTilt ^ 2) ^ 2 + σ ^ 2 ≤ 37 * σ ^ 2 := by linarith
        have h2 := pow_le_pow_left₀ (by positivity) h1 2
        linarith
      have hbump : (25 / 64 : ℝ) / (37 ^ 2 * σ ^ 4) ≤
          t ^ 2 * (t ^ 2 - aTilt ^ 2) * (bTilt ^ 2 - t ^ 2) / ((t ^ 2 - yTilt ^ 2) ^ 2 + σ ^ 2) ^ 2 :=
        div_le_div₀ (by linarith) hnum (by positivity) hden_le
      have hch_le : Real.cosh (Real.pi * t) - 1 ≤ Real.cosh (3 * Real.pi) := by
        have hmono : MonotoneOn Real.cosh (Set.Ici 0) := by
          refine monotoneOn_of_deriv_nonneg (convex_Ici 0) Real.continuous_cosh.continuousOn
            Real.differentiable_cosh.differentiableOn fun x hx => ?_
          rw [(Real.hasDerivAt_cosh x).deriv]
          exact Real.sinh_nonneg_iff.mpr (interior_subset hx)
        have hle := hmono (by positivity : (0 : ℝ) ≤ Real.pi * t) (by positivity : (0 : ℝ) ≤ 3 * Real.pi)
          (by nlinarith [Real.pi_pos])
        linarith
      have hpeak_div : c1 / σ ^ 4 ≤
          (t ^ 2 * (t ^ 2 - aTilt ^ 2) * (bTilt ^ 2 - t ^ 2) / ((t ^ 2 - yTilt ^ 2) ^ 2 + σ ^ 2) ^ 2) /
            (Real.cosh (Real.pi * t) - 1) := by
        dsimp only [c1]
        have heq : (25 / 64 : ℝ) / (37 ^ 2 * Real.cosh (3 * Real.pi)) / σ ^ 4 =
            ((25 / 64 : ℝ) / (37 ^ 2 * σ ^ 4)) / Real.cosh (3 * Real.pi) := by ring
        rw [heq]
        exact div_le_div₀ (by positivity) hbump hch_pos hch_le
      have hneg_div : -(7 * (t ^ 2 / (Real.cosh (Real.pi * t) - 1))) ≤
          (-t ^ 2 / (1 + t ^ 2)) / (Real.cosh (Real.pi * t) - 1) := by
        have : -(7 * t ^ 2) ≤ -t ^ 2 / (1 + t ^ 2) := by nlinarith [sq_nonneg t]
        have h1 := div_le_div_of_nonneg_right this hch_pos.le
        have hrew : -(7 * t ^ 2) / (Real.cosh (Real.pi * t) - 1) =
            -(7 * (t ^ 2 / (Real.cosh (Real.pi * t) - 1))) := by ring
        rwa [hrew] at h1
      unfold gTiltR; rw [add_div]
      exact add_le_add hneg_div hpeak_div
    · -- Outside `Ipeak`: show `gTiltR σ t ≥ -7 t²` uniformly in `σ`:
      rw [Set.indicator_of_notMem hmem, add_zero]
      have hg_ge : -(7 * t ^ 2) ≤ gTiltR σ t := by
        unfold gTiltR
        by_cases harc : t ∈ arcI
        · have hbump_nn : 0 ≤ t ^ 2 * (t ^ 2 - aTilt ^ 2) * (bTilt ^ 2 - t ^ 2) /
              ((t ^ 2 - yTilt ^ 2) ^ 2 + σ ^ 2) ^ 2 := by
            refine div_nonneg ?_ (sq_nonneg _)
            unfold aTilt bTilt
            have h1 : (5 / 2 : ℝ) ^ 2 ≤ t ^ 2 := by
              rw [← sq_abs t]; exact pow_le_pow_left₀ (by norm_num) harc.1 2
            have h2 : t ^ 2 ≤ 3 ^ 2 := by
              rw [← sq_abs t]; exact pow_le_pow_left₀ (abs_nonneg t) harc.2 2
            exact mul_nonneg (mul_nonneg (sq_nonneg t) (by linarith)) (by linarith)
          nlinarith [sq_nonneg t]
        · -- Off `arcI`, `|t² - y_*²| ≥ 21/16 ≥ 1`:
          have hdist : (1 : ℝ) ≤ |t ^ 2 - yTilt ^ 2| := by
            unfold yTilt
            by_cases hlt : |t| < 5 / 2
            · have hsq : t ^ 2 < (5 / 2) ^ 2 := by
                rw [← sq_abs t]; exact pow_lt_pow_left₀ hlt (abs_nonneg t) two_ne_zero
              rw [abs_of_neg (by linarith)]; linarith
            · push Not at hlt
              have hgt : 3 < |t| := lt_of_not_ge fun hle => harc ⟨hlt, hle⟩
              have hsq : 3 ^ 2 < t ^ 2 := by
                rw [← sq_abs t]; exact pow_lt_pow_left₀ hgt (by norm_num) two_ne_zero
              rw [abs_of_pos (by linarith)]; linarith
          have ha_le : |t ^ 2 - aTilt ^ 2| ≤ 3 * |t ^ 2 - yTilt ^ 2| := by
            have h1 : t ^ 2 - aTilt ^ 2 = (t ^ 2 - yTilt ^ 2) + (yTilt ^ 2 - aTilt ^ 2) := by ring
            have h2 : |yTilt ^ 2 - aTilt ^ 2| ≤ 2 := by unfold yTilt aTilt; norm_num
            calc |t ^ 2 - aTilt ^ 2| ≤ |t ^ 2 - yTilt ^ 2| + |yTilt ^ 2 - aTilt ^ 2| := by
                  rw [h1]; exact abs_add_le _ _
              _ ≤ |t ^ 2 - yTilt ^ 2| + 2 := by linarith
              _ ≤ 3 * |t ^ 2 - yTilt ^ 2| := by linarith
          have hb_le : |bTilt ^ 2 - t ^ 2| ≤ 3 * |t ^ 2 - yTilt ^ 2| := by
            have h1 : bTilt ^ 2 - t ^ 2 = -(t ^ 2 - yTilt ^ 2) + (bTilt ^ 2 - yTilt ^ 2) := by ring
            have h2 : |bTilt ^ 2 - yTilt ^ 2| ≤ 2 := by unfold bTilt yTilt; norm_num
            calc |bTilt ^ 2 - t ^ 2| ≤ |-(t ^ 2 - yTilt ^ 2)| + |bTilt ^ 2 - yTilt ^ 2| := by
                  rw [h1]; exact abs_add_le _ _
              _ ≤ |t ^ 2 - yTilt ^ 2| + 2 := by rw [abs_neg]; linarith
              _ ≤ 3 * |t ^ 2 - yTilt ^ 2| := by linarith
          have hdist2 : (21 / 16 : ℝ) ≤ |t ^ 2 - yTilt ^ 2| := by
            unfold yTilt
            by_cases hlt : |t| < 5 / 2
            · have hsq : t ^ 2 < (5 / 2) ^ 2 := by
                rw [← sq_abs t]; exact pow_lt_pow_left₀ hlt (abs_nonneg t) two_ne_zero
              rw [abs_of_neg (by linarith)]; linarith
            · push Not at hlt
              have hgt : 3 < |t| := lt_of_not_ge fun hle => harc ⟨hlt, hle⟩
              have hsq : 3 ^ 2 < t ^ 2 := by
                rw [← sq_abs t]; exact pow_lt_pow_left₀ hgt (by norm_num) two_ne_zero
              rw [abs_of_pos (by linarith)]; linarith
          have ha2 : |t ^ 2 - aTilt ^ 2| ≤ 2 * |t ^ 2 - yTilt ^ 2| := by
            have h1 : t ^ 2 - aTilt ^ 2 = (t ^ 2 - yTilt ^ 2) + (yTilt ^ 2 - aTilt ^ 2) := by ring
            have h2 : |yTilt ^ 2 - aTilt ^ 2| = 21 / 16 := by unfold yTilt aTilt; norm_num
            calc |t ^ 2 - aTilt ^ 2| ≤ |t ^ 2 - yTilt ^ 2| + |yTilt ^ 2 - aTilt ^ 2| := by
                  rw [h1]; exact abs_add_le _ _
              _ = |t ^ 2 - yTilt ^ 2| + 21 / 16 := by rw [h2]
              _ ≤ 2 * |t ^ 2 - yTilt ^ 2| := by linarith
          have hprod : |(t ^ 2 - aTilt ^ 2) * (bTilt ^ 2 - t ^ 2)| ≤ 6 * (t ^ 2 - yTilt ^ 2) ^ 2 := by
            rw [abs_mul, ← sq_abs (t ^ 2 - yTilt ^ 2)]
            have := mul_le_mul ha2 hb_le (abs_nonneg _) (by positivity)
            linarith
          have hden_ge : (t ^ 2 - yTilt ^ 2) ^ 2 ≤ ((t ^ 2 - yTilt ^ 2) ^ 2 + σ ^ 2) ^ 2 := by
            have hsq1 : (1 : ℝ) ≤ (t ^ 2 - yTilt ^ 2) ^ 2 := by
              rw [← sq_abs]; nlinarith [abs_nonneg (t ^ 2 - yTilt ^ 2)]
            nlinarith [sq_nonneg σ]
          have hbump_abs : |t ^ 2 * (t ^ 2 - aTilt ^ 2) * (bTilt ^ 2 - t ^ 2) /
              ((t ^ 2 - yTilt ^ 2) ^ 2 + σ ^ 2) ^ 2| ≤ 6 * t ^ 2 := by
            rw [abs_div, mul_assoc, abs_mul, abs_of_nonneg (sq_nonneg t),
              abs_of_pos (by positivity : 0 < ((t ^ 2 - yTilt ^ 2) ^ 2 + σ ^ 2) ^ 2)]
            rw [div_le_iff₀ (by positivity)]
            have hmul := mul_le_mul_of_nonneg_left hprod (sq_nonneg t)
            nlinarith [sq_nonneg t]
          linarith [(abs_le.mp hbump_abs).1]
      have h1 := div_le_div_of_nonneg_right hg_ge hch_pos.le
      have hrew : -(7 * t ^ 2) / (Real.cosh (Real.pi * t) - 1) =
          -(7 * (t ^ 2 / (Real.cosh (Real.pi * t) - 1))) := by ring
      rwa [hrew] at h1
  -- Integrate the lower bound:
  have hint_rhs : Integrable (fun t : ℝ => gTiltR σ t / (Real.cosh (Real.pi * t) - 1)) volume := by
    rcases abs_gTiltR_le_mul_sq hσ0 hσ1 with ⟨Cg, _, hg_bd⟩
    have hg_cont : Continuous (gTiltR σ) := by
      unfold gTiltR
      exact ((continuous_id.pow 2).neg.div (continuous_const.add (continuous_id.pow 2))
          (fun t => ne_of_gt (by positivity : (0 : ℝ) < 1 + t ^ 2))).add
        ((((continuous_id.pow 2).mul ((continuous_id.pow 2).sub continuous_const)).mul
          (continuous_const.sub (continuous_id.pow 2))).div
          ((((continuous_id.pow 2).sub continuous_const).pow 2 |>.add continuous_const).pow 2)
          (fun t => ne_of_gt (by positivity : (0 : ℝ) < ((t ^ 2 - yTilt ^ 2) ^ 2 + σ ^ 2) ^ 2)))
    have hmeas : AEStronglyMeasurable (fun t : ℝ => gTiltR σ t / (Real.cosh (Real.pi * t) - 1)) volume :=
      (hg_cont.measurable.div
        ((Real.continuous_cosh.comp (continuous_const.mul continuous_id)).sub continuous_const).measurable).aestronglyMeasurable
    refine (integrable_sq_div_cosh_sub_one.const_mul Cg).mono' hmeas (Eventually.of_forall fun t => ?_)
    by_cases ht : t = 0
    · subst ht; simp [gTiltR_zero]
    · have hch_pos : 0 < Real.cosh (Real.pi * t) - 1 := by
        have := cosh_sub_one_ge_poly4 (Real.pi * t)
        have ht2 : 0 < (Real.pi * t) ^ 2 / 2 :=
          div_pos (sq_pos_of_ne_zero (mul_ne_zero Real.pi_ne_zero ht)) two_pos
        have ht4 : 0 ≤ (Real.pi * t) ^ 4 / 24 := by positivity
        linarith
      rw [Real.norm_eq_abs, abs_div, abs_of_pos hch_pos, ← mul_div_assoc]
      exact div_le_div_of_nonneg_right (hg_bd t) hch_pos.le
  have hint_neg : Integrable (fun t : ℝ => -(7 * (t ^ 2 / (Real.cosh (Real.pi * t) - 1)))) volume :=
    (integrable_sq_div_cosh_sub_one.const_mul 7).neg
  have hint_peak : Integrable (Ipeak.indicator (fun _ : ℝ => c1 / σ ^ 4)) volume :=
    (integrableOn_const (hs := measure_Icc_lt_top.ne)).integrable_indicator measurableSet_Icc
  have hae0 : ∀ᵐ t : ℝ ∂volume, t ≠ 0 := by rw [ae_iff]; simp
  have hint_lhs : Integrable (fun t : ℝ => -(7 * (t ^ 2 / (Real.cosh (Real.pi * t) - 1))) +
      Ipeak.indicator (fun _ : ℝ => c1 / σ ^ 4) t) volume := hint_neg.add hint_peak
  have hint_le := integral_mono_ae hint_lhs hint_rhs
    (by filter_upwards [hae0] with t ht; exact hlow_pt t ht)
  rw [integral_add hint_neg hint_peak, integral_neg, integral_indicator measurableSet_Icc,
    setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le (by linarith)] at hint_le
  have hlen : yTilt + σ - (yTilt - σ) = 2 * σ := by ring
  rw [hlen] at hint_le
  have hmain := mul_le_mul_of_nonneg_left hint_le (by positivity : 0 ≤ Real.pi / 2)
  have hterm_eq : (Real.pi / 2) * (-(∫ t : ℝ, 7 * (t ^ 2 / (Real.cosh (Real.pi * t) - 1))) +
      2 * σ * (c1 / σ ^ 4)) = Real.pi * c1 / σ ^ 3 - Mneg := by
    dsimp only [Mneg]; field_simp [hσ0.ne']; ring
  rw [hterm_eq] at hmain
  have hσ_le2 : σ ≤ Real.pi * c1 / (Mneg + 2) := min_le_right _ _
  have hσ_le_cube : σ ^ 3 ≤ σ := by
    have : σ ^ 2 ≤ 1 := by nlinarith
    nlinarith
  have hbig : Mneg + 2 ≤ Real.pi * c1 / σ ^ 3 := by
    rw [le_div_iff₀ (by positivity)]
    have h1 : σ * (Mneg + 2) ≤ Real.pi * c1 := (le_div_iff₀ (by positivity)).mp hσ_le2
    nlinarith
  linarith

/-- Fixed parameter `σ ∈ (0, 1/8]` achieving `d_*(σ) > 0`. -/
def sigmaTilt : ℝ := exists_sigma_deriv_pos.choose

lemma sigmaTilt_pos : 0 < sigmaTilt := exists_sigma_deriv_pos.choose_spec.1
lemma sigmaTilt_le_eighth : sigmaTilt ≤ 1 / 8 := exists_sigma_deriv_pos.choose_spec.2.1
lemma sigmaTilt_le_one : sigmaTilt ≤ 1 := by linarith [sigmaTilt_le_eighth]

/-- Positive normalization constant `d_* = Re F_{σ}'(0) > 0`. -/
def dStarTilt : ℝ := (deriv (FPlus sigmaTilt) 0).re

lemma dStarTilt_pos : 0 < dStarTilt := exists_sigma_deriv_pos.choose_spec.2.2

/-- Tilt constant `κ = 1 / d_* > 0` (Section 12). -/
def kappaTilt : ℝ := 1 / dStarTilt

lemma kappaTilt_pos : 0 < kappaTilt := one_div_pos.mpr dStarTilt_pos

/-- Enlarged strip margin `δ_ψ = c_{σ} / 2 ∈ (0, 1/8]`. -/
def deltaTilt : ℝ := cTilt sigmaTilt / 2

lemma deltaTilt_pos : 0 < deltaTilt := half_pos (cTilt_pos sigmaTilt_pos)
lemma deltaTilt_le_eighth : deltaTilt ≤ 1 / 8 := by
  unfold deltaTilt; linarith [cTilt_le_quarter sigmaTilt]

/-- The analytic tilt `ψ(w) = F_{σ}(w) / d_*` (Section 12). -/
def psiTilt (w : ℂ) : ℂ := FPlus sigmaTilt w / (dStarTilt : ℂ)

/-! ### 8. Exported Section 12 theorems (eqs. (60)–(62) and uniform strip regularity) -/

lemma psiTilt_differentiableOn :
    DifferentiableOn ℂ psiTilt {w : ℂ | -2 * deltaTilt < w.re ∧ w.re < 2 - 2 * deltaTilt} := by
  intro w hw
  have hlo : -cTilt sigmaTilt < w.re := by unfold deltaTilt at hw; linarith [hw.1]
  have hhi : w.re < 2 - cTilt sigmaTilt := by unfold deltaTilt at hw; linarith [hw.2]
  exact ((FPlus_hasDerivAt_all sigmaTilt_pos sigmaTilt_le_one hlo hhi).1.differentiableAt.div_const _).differentiableWithinAt

lemma psiTilt_conj {w : ℂ} (hlo : -2 * deltaTilt < w.re) (hhi : w.re < 2 - 2 * deltaTilt) :
    psiTilt (starRingEnd ℂ w) = starRingEnd ℂ (psiTilt w) := by
  unfold psiTilt
  have hlo' : -cTilt sigmaTilt < w.re := by unfold deltaTilt at hlo; linarith
  have hhi' : w.re < 2 - cTilt sigmaTilt := by unfold deltaTilt at hhi; linarith
  rw [FPlus_conj sigmaTilt_pos sigmaTilt_le_one hlo' hhi', map_div₀, Complex.conj_ofReal]

lemma psiTilt_real_im {s : ℝ} (hlo : -2 * deltaTilt < s) (hhi : s < 2 - 2 * deltaTilt) :
    (psiTilt (s : ℂ)).im = 0 := by
  have hc := psiTilt_conj (w := (s : ℂ)) (by simpa using hlo) (by simpa using hhi)
  have him := congrArg Complex.im hc
  simp at him; linarith

/-- Eq. (60a): `ψ(0) = 0`. -/
lemma psiTilt_zero : psiTilt 0 = 0 := by
  unfold psiTilt; rw [FPlus_zero sigmaTilt_pos sigmaTilt_le_one, zero_div]

/-- Eq. (60b): `ψ'(0) = 1`. -/
lemma deriv_psiTilt_zero : deriv psiTilt 0 = 1 := by
  have hd_F : HasDerivAt (FPlus sigmaTilt) (deriv (FPlus sigmaTilt) 0) 0 := by
    have h1 := (FPlus_hasDerivAt_all sigmaTilt_pos sigmaTilt_le_one (w₀ := 0)
      (by simp [cTilt_pos sigmaTilt_pos]) (by simp; linarith [cTilt_le_quarter sigmaTilt])).1
    rw [h1.deriv]; exact h1
  have hd_psi : HasDerivAt psiTilt (deriv (FPlus sigmaTilt) 0 / (dStarTilt : ℂ)) 0 := by
    unfold psiTilt; exact hd_F.div_const _
  rw [hd_psi.deriv]
  -- Show `(deriv (FPlus sigmaTilt) 0).im = 0` from realness on `(-c, 2 - c)`:
  have him0 : (deriv (FPlus sigmaTilt) 0).im = 0 := by
    have hcomp : HasDerivAt (fun s : ℝ => FPlus sigmaTilt (s : ℂ)) (deriv (FPlus sigmaTilt) 0) 0 := by
      simpa using hd_F.comp_ofReal
    have him_d : HasDerivAt (fun s : ℝ => (FPlus sigmaTilt (s : ℂ)).im) (deriv (FPlus sigmaTilt) 0).im 0 :=
      Complex.imCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hcomp
    have hzero_ev : (fun s : ℝ => (FPlus sigmaTilt (s : ℂ)).im) =ᶠ[𝓝 (0 : ℝ)] 0 := by
      have hopen : IsOpen (Set.Ioo (-2 * deltaTilt) (2 - 2 * deltaTilt)) := isOpen_Ioo
      have h0mem : (0 : ℝ) ∈ Set.Ioo (-2 * deltaTilt) (2 - 2 * deltaTilt) :=
        ⟨by linarith [deltaTilt_pos], by linarith [deltaTilt_le_eighth]⟩
      filter_upwards [hopen.mem_nhds h0mem] with s hs
      have hpsi_im := psiTilt_real_im hs.1 hs.2
      unfold psiTilt at hpsi_im
      rw [div_ofReal_im] at hpsi_im
      exact (div_eq_zero_iff.mp hpsi_im).resolve_right dStarTilt_pos.ne'
    have hderiv0 : HasDerivAt (fun s : ℝ => (FPlus sigmaTilt (s : ℂ)).im) 0 0 :=
      (hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq hzero_ev
    exact him_d.unique hderiv0
  have heq : deriv (FPlus sigmaTilt) 0 = (dStarTilt : ℂ) := by
    apply Complex.ext
    · rfl
    · simpa using him0
  rw [heq, div_self (Complex.ofReal_ne_zero.mpr dStarTilt_pos.ne')]

/-- Eq. (61): `Re ψ(1 + iy) = -κ` for all `y : ℝ`. -/
lemma re_psiTilt_right (y : ℝ) : (psiTilt (1 + (y : ℂ) * I)).re = -kappaTilt := by
  unfold psiTilt kappaTilt
  rw [div_ofReal_re, re_FPlus_right sigmaTilt_pos sigmaTilt_le_one y]; ring

/-- Exact left boundary value: `Re ψ(iy) = κ g_σ(y)` for all `y : ℝ`. -/
lemma re_psiTilt_left (y : ℝ) : (psiTilt ((y : ℂ) * I)).re = kappaTilt * gTiltR sigmaTilt y := by
  unfold psiTilt kappaTilt
  rw [div_ofReal_re, re_FPlus_left sigmaTilt_pos sigmaTilt_le_one y]; ring

/-- Eq. (62): `Re ψ(iy) ≤ -κ y² / (1 + y²)` for all `y ∉ arcI`. -/
lemma re_psiTilt_left_off_arc {y : ℝ} (hy : y ∉ arcI) :
    (psiTilt ((y : ℂ) * I)).re ≤ -kappaTilt * (y ^ 2 / (1 + y ^ 2)) := by
  rw [re_psiTilt_left]
  have hle := gTiltR_le_off_arc (σ := sigmaTilt) hy
  have hmul := mul_le_mul_of_nonneg_left hle kappaTilt_pos.le
  have hrew : kappaTilt * (-y ^ 2 / (1 + y ^ 2)) = -kappaTilt * (y ^ 2 / (1 + y ^ 2)) := by ring
  linarith

/-- Uniform bounds on `‖ψ‖`, `‖ψ'‖`, `‖ψ''‖`, `‖ψ'''‖` on the enlarged closed strip
`[-δ_ψ, 1 + δ_ψ] × ℝ`. -/
lemma psiTilt_uniform_bounds :
    ∃ M : ℝ, 0 < M ∧ ∀ w : ℂ, -deltaTilt ≤ w.re → w.re ≤ 1 + deltaTilt →
      ‖psiTilt w‖ ≤ M ∧ ‖deriv psiTilt w‖ ≤ M ∧
      ‖deriv (deriv psiTilt) w‖ ≤ M ∧ ‖deriv (deriv (deriv psiTilt)) w‖ ≤ M := by
  rcases FPlus_uniform_bounds sigmaTilt_pos sigmaTilt_le_one with ⟨MF, hMF, hbd⟩
  refine ⟨MF / dStarTilt, div_pos hMF dStarTilt_pos, fun w hlo hhi => ?_⟩
  have hlo' : -cTilt sigmaTilt / 2 ≤ w.re := by unfold deltaTilt at hlo; linarith
  have hhi' : w.re ≤ 1 + cTilt sigmaTilt / 2 := by unfold deltaTilt at hhi; linarith
  have hb := hbd w hlo' hhi'
  have hd_norm : ‖(dStarTilt : ℂ)‖ = dStarTilt := by
    rw [Complex.norm_real, Real.norm_of_nonneg dStarTilt_pos.le]
  have hd1 : deriv psiTilt = fun z => deriv (FPlus sigmaTilt) z / (dStarTilt : ℂ) := by
    ext z; unfold psiTilt; simp [div_eq_mul_inv, deriv_mul_const_field']
  have hd2 : deriv (deriv psiTilt) = fun z => deriv (deriv (FPlus sigmaTilt)) z / (dStarTilt : ℂ) := by
    rw [hd1]; ext z; simp [div_eq_mul_inv, deriv_mul_const_field']
  have hd3 : deriv (deriv (deriv psiTilt)) = fun z => deriv (deriv (deriv (FPlus sigmaTilt))) z / (dStarTilt : ℂ) := by
    rw [hd2]; ext z; simp [div_eq_mul_inv, deriv_mul_const_field']
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold psiTilt; rw [norm_div, hd_norm]; exact div_le_div_of_nonneg_right hb.1 dStarTilt_pos.le
  · rw [hd1]; simp only [norm_div, hd_norm]; exact div_le_div_of_nonneg_right hb.2.1 dStarTilt_pos.le
  · rw [hd2]; simp only [norm_div, hd_norm]; exact div_le_div_of_nonneg_right hb.2.2.1 dStarTilt_pos.le
  · rw [hd3]; simp only [norm_div, hd_norm]; exact div_le_div_of_nonneg_right hb.2.2.2 dStarTilt_pos.le

end HermiteBeyondPiSq

