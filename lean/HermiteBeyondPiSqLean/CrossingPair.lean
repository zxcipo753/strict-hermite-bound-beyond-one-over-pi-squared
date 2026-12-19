module

public import HermiteBeyondPiSqLean.SaddlePoint
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section

/-!
# Sections 1–2: Positive-Measure Crossing Pairs, Analytic Continuation, and Supremum Normalization

Formalizes:
- Nonnegativity, strict positivity, monotonicity, and exponential gap decay of Laplace transforms.
- Holomorphy of `f(z)` and `G(z)` on `{z : ℂ | 0 < z.re}` and analytic continuation of the
  crossing identity `G(z) = z^{-m} (1 + f(1 / z))` from `(0, ∞)` to the right half-plane.
- Supremum normalization `M = sup_{t > 0} t^m f(t) ∈ (0, ∞)` with `ν({0}) ≤ M`, dilation
  normalization `CrossingPair.normalize`, and normalized bounds (7)–(9) including
  `R(t) ≤ exp(-m I_+(q t))`.
-/

noncomputable section

open Set Filter MeasureTheory Topology Complex
open scoped Real

namespace HermiteBeyondPiSq

namespace CrossingPair

variable {m q : ℝ}

/-- Helper: `μ`-almost every point satisfies `q ≤ x`. -/
lemma ae_ge_q (P : CrossingPair m q) : ∀ᵐ x ∂P.μ, q ≤ x := by
  rw [ae_iff]
  convert P.hμ_supp using 2
  ext x; simp

/-- Helper: `ν`-almost every point satisfies `0 ≤ x`. -/
lemma ae_nonneg_ν (P : CrossingPair m q) : ∀ᵐ x ∂P.ν, 0 ≤ x := by
  rw [ae_iff]
  convert P.hν_supp using 2
  ext x; simp

lemma laplaceReal_μ_nonneg (P : CrossingPair m q) (t : ℝ) :
    0 ≤ laplaceReal m P.μ t :=
  integral_nonneg fun _ => (Real.exp_pos _).le

lemma laplaceReal_ν_nonneg (P : CrossingPair m q) (t : ℝ) :
    0 ≤ laplaceReal m P.ν t :=
  integral_nonneg fun _ => (Real.exp_pos _).le

lemma laplaceReal_μ_pos (P : CrossingPair m q) {t : ℝ} (ht : 0 < t) :
    0 < laplaceReal m P.μ t := by
  unfold laplaceReal
  have hint := P.hμ_int t ht
  have hnn : 0 ≤ᵐ[P.μ] (fun x : ℝ => Real.exp (-(m * t * x))) :=
    Eventually.of_forall fun _ => (Real.exp_pos _).le
  rcases eq_or_lt_of_le (integral_nonneg fun _ => (Real.exp_pos _).le) with hzero | hpos
  · exfalso
    have hae := (integral_eq_zero_iff_of_nonneg_ae hnn hint).mp hzero.symm
    have hcontra : ∀ᵐ x ∂P.μ, False := by
      filter_upwards [hae] with x hx
      exact (Real.exp_pos _).ne' hx
    rw [ae_iff] at hcontra
    have huniv : {x : ℝ | ¬False} = Set.univ := by ext; simp
    rw [huniv] at hcontra
    exact P.hμ_ne (Measure.measure_univ_eq_zero.mp hcontra)
  · exact hpos

lemma laplaceReal_μ_antitone (P : CrossingPair m q) {t₁ t₂ : ℝ} (ht₁ : 0 < t₁) (hle : t₁ ≤ t₂) :
    laplaceReal m P.μ t₂ ≤ laplaceReal m P.μ t₁ := by
  refine integral_mono_ae (P.hμ_int t₂ (lt_of_lt_of_le ht₁ hle)) (P.hμ_int t₁ ht₁) ?_
  filter_upwards [P.ae_ge_q] with x hx
  have hx0 : 0 ≤ x := le_trans P.hq.le hx
  refine Real.exp_le_exp.mpr (neg_le_neg ?_)
  have hmx : 0 ≤ m * x := mul_nonneg P.hm.le hx0
  calc m * t₁ * x = (m * x) * t₁ := by ring
    _ ≤ (m * x) * t₂ := mul_le_mul_of_nonneg_left hle hmx
    _ = m * t₂ * x := by ring

lemma laplaceReal_ν_antitone (P : CrossingPair m q) {t₁ t₂ : ℝ} (ht₁ : 0 < t₁) (hle : t₁ ≤ t₂) :
    laplaceReal m P.ν t₂ ≤ laplaceReal m P.ν t₁ := by
  refine integral_mono_ae (P.hν_int t₂ (lt_of_lt_of_le ht₁ hle)) (P.hν_int t₁ ht₁) ?_
  filter_upwards [P.ae_nonneg_ν] with x hx
  refine Real.exp_le_exp.mpr (neg_le_neg ?_)
  have hmx : 0 ≤ m * x := mul_nonneg P.hm.le hx
  calc m * t₁ * x = (m * x) * t₁ := by ring
    _ ≤ (m * x) * t₂ := mul_le_mul_of_nonneg_left hle hmx
    _ = m * t₂ * x := by ring

lemma laplaceReal_μ_le_exp_gap (P : CrossingPair m q) {t₀ t : ℝ} (ht₀ : 0 < t₀) (hle : t₀ ≤ t) :
    laplaceReal m P.μ t ≤ Real.exp (-(m * q * (t - t₀))) * laplaceReal m P.μ t₀ := by
  unfold laplaceReal
  rw [← integral_const_mul]
  refine integral_mono_ae (P.hμ_int t (lt_of_lt_of_le ht₀ hle)) ((P.hμ_int t₀ ht₀).const_mul _) ?_
  filter_upwards [P.ae_ge_q] with x hx
  rw [← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  have h1 : 0 ≤ m * (t - t₀) := mul_nonneg P.hm.le (sub_nonneg.mpr hle)
  have h2 : m * (t - t₀) * q ≤ m * (t - t₀) * x := mul_le_mul_of_nonneg_left hx h1
  linarith

lemma ν_zero_le_laplaceReal (P : CrossingPair m q) {t : ℝ} (ht : 0 < t) :
    P.ν.real {0} ≤ laplaceReal m P.ν t := by
  unfold laplaceReal
  have hmeas : MeasurableSet ({0} : Set ℝ) := measurableSet_singleton 0
  have h1 : P.ν.real {0} = ∫ x in ({0} : Set ℝ), Real.exp (-(m * t * x)) ∂P.ν := by
    rw [setIntegral_congr_fun hmeas (g := fun _ : ℝ => (1 : ℝ))
        (fun x hx => by simp [Set.mem_singleton_iff.mp hx]),
        setIntegral_const, smul_eq_mul, mul_one]
  rw [h1]
  exact setIntegral_le_integral (P.hν_int t ht) (Eventually.of_forall fun _ => (Real.exp_pos _).le)

lemma ν_singleton_zero_lt_top (P : CrossingPair m q) : P.ν {0} ≠ ⊤ := by
  have hint := P.hν_int 1 one_pos
  have h1 : ∫⁻ x in ({0} : Set ℝ), ‖Real.exp (-(m * 1 * x))‖ₑ ∂P.ν < ⊤ :=
    lt_of_le_of_lt (setLIntegral_le_lintegral _ _) hint.2
  have h2 : ∫⁻ x in ({0} : Set ℝ), ‖Real.exp (-(m * 1 * x))‖ₑ ∂P.ν = P.ν {0} := by
    have hcongr : ∀ x ∈ ({0} : Set ℝ), ‖Real.exp (-(m * 1 * x))‖ₑ = 1 := by
      intro x hx; simp [Set.mem_singleton_iff.mp hx]
    rw [setLIntegral_congr_fun (measurableSet_singleton 0) hcongr, lintegral_const,
        Measure.restrict_apply_univ, one_mul]
  rw [h2] at h1
  exact h1.ne

lemma laplaceComplex_ofReal_μ (P : CrossingPair m q) {t : ℝ} (ht : 0 < t) :
    laplaceComplex m P.μ (t : ℂ) = (laplaceReal m P.μ t : ℂ) := by
  unfold laplaceComplex laplaceReal
  have heq : (fun x : ℝ => Complex.exp (-(m : ℂ) * (t : ℂ) * (x : ℂ))) =
      (fun x : ℝ => ((Real.exp (-(m * t * x)) : ℝ) : ℂ)) := by
    ext x; rw [Complex.ofReal_exp]; congr 1; push_cast; ring
  rw [heq]
  exact Complex.ofRealCLM.integral_comp_comm (P.hμ_int t ht)

lemma laplaceComplex_ofReal_ν (P : CrossingPair m q) {t : ℝ} (ht : 0 < t) :
    laplaceComplex m P.ν (t : ℂ) = (laplaceReal m P.ν t : ℂ) := by
  unfold laplaceComplex laplaceReal
  have heq : (fun x : ℝ => Complex.exp (-(m : ℂ) * (t : ℂ) * (x : ℂ))) =
      (fun x : ℝ => ((Real.exp (-(m * t * x)) : ℝ) : ℂ)) := by
    ext x; rw [Complex.ofReal_exp]; congr 1; push_cast; ring
  rw [heq]
  exact Complex.ofRealCLM.integral_comp_comm (P.hν_int t ht)

lemma integrable_complex_μ (P : CrossingPair m q) {z : ℂ} (hz : 0 < z.re) :
    Integrable (fun x : ℝ => Complex.exp (-(m : ℂ) * z * (x : ℂ))) P.μ := by
  refine (P.hμ_int z.re hz).mono' ?_ ?_
  · exact (Complex.continuous_exp.comp
      ((continuous_const.mul Complex.continuous_ofReal))).aestronglyMeasurable
  · refine Eventually.of_forall fun x => ?_
    rw [Complex.norm_exp]
    have hre : (-(m : ℂ) * z * (x : ℂ)).re = -(m * z.re * x) := by
      simp [mul_re, ofReal_re, ofReal_im]
    rw [hre]

lemma integrable_complex_ν (P : CrossingPair m q) {z : ℂ} (hz : 0 < z.re) :
    Integrable (fun x : ℝ => Complex.exp (-(m : ℂ) * z * (x : ℂ))) P.ν := by
  refine (P.hν_int z.re hz).mono' ?_ ?_
  · exact (Complex.continuous_exp.comp
      ((continuous_const.mul Complex.continuous_ofReal))).aestronglyMeasurable
  · refine Eventually.of_forall fun x => ?_
    rw [Complex.norm_exp]
    have hre : (-(m : ℂ) * z * (x : ℂ)).re = -(m * z.re * x) := by
      simp [mul_re, ofReal_re, ofReal_im]
    rw [hre]

/-- Eq. (8a): `|f(z)| ≤ f(Re z)` for `Re z > 0`. -/
lemma norm_laplaceComplex_μ_le (P : CrossingPair m q) {z : ℂ} (_hz : 0 < z.re) :
    ‖laplaceComplex m P.μ z‖ ≤ laplaceReal m P.μ z.re := by
  unfold laplaceComplex laplaceReal
  calc
    ‖∫ x : ℝ, Complex.exp (-(m : ℂ) * z * (x : ℂ)) ∂P.μ‖
        ≤ ∫ x : ℝ, ‖Complex.exp (-(m : ℂ) * z * (x : ℂ))‖ ∂P.μ := norm_integral_le_integral_norm _
    _ = ∫ x : ℝ, Real.exp (-(m * z.re * x)) ∂P.μ := by
        congr 1; ext x
        rw [Complex.norm_exp]
        have hre : (-(m : ℂ) * z * (x : ℂ)).re = -(m * z.re * x) := by
          simp [mul_re, ofReal_re, ofReal_im]
        rw [hre]

/-- Eq. (8b): `|G(z)| ≤ G(Re z)` for `Re z > 0`. -/
lemma norm_laplaceComplex_ν_le (P : CrossingPair m q) {z : ℂ} (_hz : 0 < z.re) :
    ‖laplaceComplex m P.ν z‖ ≤ laplaceReal m P.ν z.re := by
  unfold laplaceComplex laplaceReal
  calc
    ‖∫ x : ℝ, Complex.exp (-(m : ℂ) * z * (x : ℂ)) ∂P.ν‖
        ≤ ∫ x : ℝ, ‖Complex.exp (-(m : ℂ) * z * (x : ℂ))‖ ∂P.ν := norm_integral_le_integral_norm _
    _ = ∫ x : ℝ, Real.exp (-(m * z.re * x)) ∂P.ν := by
        congr 1; ext x
        rw [Complex.norm_exp]
        have hre : (-(m : ℂ) * z * (x : ℂ)).re = -(m * z.re * x) := by
          simp [mul_re, ofReal_re, ofReal_im]
        rw [hre]

/-- General holomorphy of Laplace transform on `{z : ℂ | 0 < z.re}` for any positive measure
supported on `[0, ∞)` with finite positive-real Laplace transforms. -/
lemma differentiableOn_laplaceComplex_of_measure {μ : Measure ℝ} (hm : 0 < m)
    (hsupp : ∀ᵐ x ∂μ, 0 ≤ x)
    (hint : ∀ t : ℝ, 0 < t → Integrable (fun x : ℝ => Real.exp (-(m * t * x))) μ) :
    DifferentiableOn ℂ (laplaceComplex m μ) {z : ℂ | 0 < z.re} := by
  intro z₀ hz₀
  refine DifferentiableAt.differentiableWithinAt ?_
  set r := z₀.re / 3 with hr_def
  have hr : 0 < r := by linarith [show 0 < z₀.re from hz₀]
  have hball : Metric.ball z₀ r ∈ 𝓝 z₀ := Metric.ball_mem_nhds z₀ hr
  let bound : ℝ → ℝ := fun x => (1 / r) * Real.exp (-(m * r * x))
  have hbound_int : Integrable bound μ := (hint r hr).const_mul (1 / r)
  have hhas : HasDerivAt (laplaceComplex m μ)
      (∫ x : ℝ, (-(m : ℂ) * (x : ℂ)) * Complex.exp (-(m : ℂ) * z₀ * (x : ℂ)) ∂μ) z₀ := by
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (𝕜 := ℂ)
      (F := fun z (x : ℝ) => Complex.exp (-(m : ℂ) * z * (x : ℂ)))
      (F' := fun z (x : ℝ) => (-(m : ℂ) * (x : ℂ)) * Complex.exp (-(m : ℂ) * z * (x : ℂ)))
      (bound := bound) hball ?_ ?_ ?_ ?_ hbound_int ?_).2
    · filter_upwards [hball] with z _
      exact (Complex.continuous_exp.comp
        ((continuous_const.mul Complex.continuous_ofReal))).aestronglyMeasurable
    · refine (hint z₀.re hz₀).mono'
        (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).aestronglyMeasurable ?_
      refine Eventually.of_forall fun x => ?_
      rw [Complex.norm_exp]
      have : (-(m : ℂ) * z₀ * (x : ℂ)).re = -(m * z₀.re * x) := by
        simp [mul_re, ofReal_re, ofReal_im]
      rw [this]
    · exact ((continuous_const.mul Complex.continuous_ofReal).mul
        (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))).aestronglyMeasurable
    · filter_upwards [hsupp] with x hx z hz
      have hzre : 2 * r ≤ z.re := by
        have h1 : |z.re - z₀.re| ≤ ‖z - z₀‖ := by
          rw [← Complex.sub_re]; exact Complex.abs_re_le_norm (z - z₀)
        have h2 : ‖z - z₀‖ < r := by rw [← dist_eq_norm]; exact Metric.mem_ball.mp hz
        linarith [(abs_lt.mp (lt_of_le_of_lt h1 h2)).1]
      rw [norm_mul, norm_mul, norm_neg, Complex.norm_real, Complex.norm_real,
          Real.norm_of_nonneg hm.le, Real.norm_of_nonneg hx, Complex.norm_exp]
      have hre : (-(m : ℂ) * z * (x : ℂ)).re = -(m * z.re * x) := by
        simp [mul_re, ofReal_re, ofReal_im]
      rw [hre]
      have h1 : Real.exp (-(m * z.re * x)) ≤ Real.exp (-(m * r * x)) * Real.exp (-(m * r * x)) := by
        rw [← Real.exp_add]
        refine Real.exp_le_exp.mpr ?_
        have hmx : 0 ≤ m * x := mul_nonneg hm.le hx
        have := mul_le_mul_of_nonneg_left hzre hmx
        linarith
      have h2 : m * r * x * Real.exp (-(m * r * x)) ≤ 1 := by
        have hadd := Real.add_one_le_exp (m * r * x)
        have hpos : 0 < Real.exp (m * r * x) := Real.exp_pos _
        rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one hpos]
        linarith
      calc
        m * x * Real.exp (-(m * z.re * x))
            ≤ m * x * (Real.exp (-(m * r * x)) * Real.exp (-(m * r * x))) :=
              mul_le_mul_of_nonneg_left h1 (mul_nonneg hm.le hx)
        _ = (1 / r) * (m * r * x * Real.exp (-(m * r * x))) * Real.exp (-(m * r * x)) := by
              field_simp [hr.ne']
        _ ≤ (1 / r) * 1 * Real.exp (-(m * r * x)) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 (by positivity)) (Real.exp_pos _).le
        _ = bound x := by simp [bound]
    · filter_upwards with x z _
      have hd1 : HasDerivAt (fun w : ℂ => -(m : ℂ) * w * (x : ℂ)) (-(m : ℂ) * (x : ℂ)) z := by
        have := ((hasDerivAt_id' z).const_mul (-(m : ℂ))).mul_const (x : ℂ)
        convert this using 1; ring
      have hd2 := hd1.cexp
      convert hd2 using 1; ring
  exact hhas.differentiableAt

lemma differentiableOn_laplaceComplex_μ (P : CrossingPair m q) :
    DifferentiableOn ℂ (laplaceComplex m P.μ) {z : ℂ | 0 < z.re} :=
  differentiableOn_laplaceComplex_of_measure P.hm
    (by filter_upwards [P.ae_ge_q] with x hx; exact le_trans P.hq.le hx) P.hμ_int

lemma differentiableOn_laplaceComplex_ν (P : CrossingPair m q) :
    DifferentiableOn ℂ (laplaceComplex m P.ν) {z : ℂ | 0 < z.re} :=
  differentiableOn_laplaceComplex_of_measure P.hm P.ae_nonneg_ν P.hν_int

/-- Complex crossing relation (Section 1, eq. (3)):
`G(z) = z^(-m) * (1 + f(1 / z))` for all `z : ℂ` with `0 < z.re`. -/
theorem laplaceComplex_cross (P : CrossingPair m q) {z : ℂ} (hz : 0 < z.re) :
    laplaceComplex m P.ν z =
      z ^ (-(m : ℂ)) * (1 + laplaceComplex m P.μ (1 / z)) := by
  let U : Set ℂ := {w : ℂ | 0 < w.re}
  have hU_open : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hU_conv : Convex ℝ U := by
    intro x hx y hy a b ha hb hab
    show 0 < (a • x + b • y).re
    simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
    rcases eq_or_lt_of_le ha with rfl | ha'
    · have hb1 : b = 1 := by linarith
      subst hb1; simpa using (show 0 < y.re from hy)
    · nlinarith [show 0 < x.re from hx, show 0 < y.re from hy]
  have hU_conn : IsPreconnected U := hU_conv.isPreconnected
  have hinv_mem : ∀ w ∈ U, 1 / w ∈ U := by
    intro w hw
    show 0 < (1 / w).re
    rw [one_div, Complex.inv_re]
    exact div_pos hw (Complex.normSq_pos.mpr (fun h => by
      have hw' : 0 < w.re := hw
      rw [h, zero_re] at hw'; exact lt_irrefl 0 hw'))
  have h1 : AnalyticOnNhd ℂ (laplaceComplex m P.ν) U :=
    P.differentiableOn_laplaceComplex_ν.analyticOnNhd hU_open
  have h2_diff : DifferentiableOn ℂ
      (fun w : ℂ => w ^ (-(m : ℂ)) * (1 + laplaceComplex m P.μ (1 / w))) U := by
    intro w hw
    have hw_slit : w ∈ Complex.slitPlane := Or.inl hw
    have hw_ne : w ≠ 0 := Complex.slitPlane_ne_zero hw_slit
    have hd_pow : DifferentiableAt ℂ (fun ζ : ℂ => ζ ^ (-(m : ℂ))) w :=
      (differentiableAt_id.cpow_const hw_slit)
    have hd_inv : DifferentiableAt ℂ (fun ζ : ℂ => 1 / ζ) w :=
      (differentiableAt_const (1 : ℂ)).div differentiableAt_id hw_ne
    have hd_f : DifferentiableAt ℂ (laplaceComplex m P.μ) (1 / w) :=
      P.differentiableOn_laplaceComplex_μ.differentiableAt (hU_open.mem_nhds (hinv_mem w hw))
    have hd_comp : DifferentiableAt ℂ (fun ζ : ℂ => 1 + laplaceComplex m P.μ (1 / ζ)) w :=
      (differentiableAt_const (1 : ℂ)).add (hd_f.comp w hd_inv)
    exact (hd_pow.mul hd_comp).differentiableWithinAt
  have h2 : AnalyticOnNhd ℂ
      (fun w : ℂ => w ^ (-(m : ℂ)) * (1 + laplaceComplex m P.μ (1 / w))) U :=
    h2_diff.analyticOnNhd hU_open
  -- Agreement along positive reals near `1`
  have hfreq : ∃ᶠ w in 𝓝[≠] (1 : ℂ),
      laplaceComplex m P.ν w = w ^ (-(m : ℂ)) * (1 + laplaceComplex m P.μ (1 / w)) := by
    rw [Filter.frequently_iff]
    intro s hs
    rw [Metric.mem_nhdsWithin_iff] at hs
    rcases hs with ⟨ε, hε, hsub⟩
    set t : ℝ := 1 + min (ε / 2) (1 / 2)
    have ht_pos : 0 < t := by
      have : 0 ≤ min (ε / 2) (1 / 2) := le_min (by linarith) (by norm_num)
      linarith
    have ht_ne : (t : ℂ) ≠ 1 := by
      intro h
      have hre := congrArg Complex.re h
      simp only [ofReal_re, one_re, t] at hre
      have : 0 < min (ε / 2) (1 / 2) := lt_min (by linarith) (by norm_num)
      linarith
    have ht_ball : (t : ℂ) ∈ Metric.ball (1 : ℂ) ε := by
      rw [Metric.mem_ball, Complex.dist_eq, show (t : ℂ) - 1 = ((min (ε / 2) (1 / 2) : ℝ) : ℂ) by
        simp [t], Complex.norm_real, Real.norm_of_nonneg (le_min (by linarith) (by norm_num))]
      exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
    refine ⟨(t : ℂ), hsub ⟨ht_ball, ht_ne⟩, ?_⟩
    rw [P.laplaceComplex_ofReal_ν ht_pos,
        show (1 : ℂ) / (t : ℂ) = ((1 / t : ℝ) : ℂ) by push_cast; ring,
        P.laplaceComplex_ofReal_μ (one_div_pos.mpr ht_pos)]
    have hpow : (t : ℂ) ^ (-(m : ℂ)) = ((t ^ (-m) : ℝ) : ℂ) := by
      rw [Complex.ofReal_cpow ht_pos.le, Complex.ofReal_neg]
    rw [hpow, P.hcross t ht_pos]
    push_cast
    rfl
  have h1_mem : (1 : ℂ) ∈ U := by show (0 : ℝ) < (1 : ℂ).re; norm_num
  exact h1.eqOn_of_preconnected_of_frequently_eq h2 hU_conn h1_mem hfreq hz

/-! ### Section 2: Supremum normalization -/

/-- `R(t) = t^m f(t)` (eq. (5)). -/
def R (P : CrossingPair m q) (t : ℝ) : ℝ :=
  t ^ m * laplaceReal m P.μ t

lemma R_eq_dual (P : CrossingPair m q) {t : ℝ} (ht : 0 < t) :
    P.R t = laplaceReal m P.ν (1 / t) - t ^ m := by
  have hcross := P.hcross (1 / t) (one_div_pos.mpr ht)
  rw [one_div_one_div, one_div, Real.inv_rpow ht.le, Real.rpow_neg ht.le, inv_inv] at hcross
  unfold R
  rw [one_div]
  linarith

lemma R_pos (P : CrossingPair m q) {t : ℝ} (ht : 0 < t) : 0 < P.R t :=
  mul_pos (Real.rpow_pos_of_pos ht m) (P.laplaceReal_μ_pos ht)

/-- Explicit uniform upper bound on `R(t)` over all `t > 0`, proving boundedness of `M`. -/
lemma R_bddAbove (P : CrossingPair m q) :
    BddAbove (Set.range (fun t : Set.Ioi (0 : ℝ) => P.R (t : ℝ))) := by
  refine ⟨max (laplaceReal m P.ν 1)
      (Real.exp (m * q) * (2 / q) ^ m * laplaceReal m P.μ 1), ?_⟩
  rintro _ ⟨⟨t, ht⟩, rfl⟩
  have ht_pos : 0 < t := ht
  change P.R t ≤ _
  by_cases ht1 : t ≤ 1
  · refine le_trans ?_ (le_max_left _ _)
    rw [P.R_eq_dual ht_pos]
    have h1t : 1 ≤ 1 / t := (one_le_div ht_pos).mpr ht1
    have hG : laplaceReal m P.ν (1 / t) ≤ laplaceReal m P.ν 1 :=
      P.laplaceReal_ν_antitone one_pos h1t
    have htm : 0 ≤ t ^ m := (Real.rpow_pos_of_pos ht_pos m).le
    linarith
  · push Not at ht1
    refine le_trans ?_ (le_max_right _ _)
    unfold R
    have hgap := P.laplaceReal_μ_le_exp_gap one_pos ht1.le
    have htm_bd : t ^ m * Real.exp (-(m * q * (t - 1))) ≤
        Real.exp (m * q) * (2 / q) ^ m := by
      -- Since `q * t / 2 ≤ exp(q * t / 2)`, `(q * t / 2)^m ≤ exp(m * q * t / 2)`.
      have hqt : q * t / 2 ≤ Real.exp (q * t / 2) := by linarith [Real.add_one_le_exp (q * t / 2)]
      have hpow : (q * t / 2) ^ m ≤ Real.exp (m * (q * t / 2)) := by
        calc
          (q * t / 2) ^ m ≤ (Real.exp (q * t / 2)) ^ m :=
            Real.rpow_le_rpow (by positivity [P.hq]) hqt P.hm.le
          _ = Real.exp (q * t / 2 * m) := (Real.exp_mul _ _).symm
          _ = Real.exp (m * (q * t / 2)) := by ring_nf
      have hsplit : t ^ m = (2 / q) ^ m * (q * t / 2) ^ m := by
        rw [← Real.mul_rpow (by positivity [P.hq]) (by positivity [P.hq])]
        congr 1; field_simp [P.hq.ne']
      rw [hsplit, show -(m * q * (t - 1)) = m * q - m * q * t by ring, Real.exp_sub]
      have hmul : (q * t / 2) ^ m * (Real.exp (m * q) / Real.exp (m * q * t)) ≤ Real.exp (m * q) := by
        rw [mul_div_assoc', div_le_iff₀ (Real.exp_pos _)]
        have hexp_le : Real.exp (m * (q * t / 2)) ≤ Real.exp (m * q * t) := by
          refine Real.exp_le_exp.mpr ?_
          have hpos : 0 < m * (q * t) := mul_pos P.hm (mul_pos P.hq ht_pos)
          linarith
        have : (q * t / 2) ^ m ≤ Real.exp (m * q * t) := hpow.trans hexp_le
        calc
          (q * t / 2) ^ m * Real.exp (m * q) ≤ Real.exp (m * q * t) * Real.exp (m * q) :=
            mul_le_mul_of_nonneg_right this (Real.exp_pos _).le
          _ = Real.exp (m * q) * Real.exp (m * q * t) := mul_comm _ _
      calc
        (2 / q) ^ m * (q * t / 2) ^ m * (Real.exp (m * q) / Real.exp (m * q * t))
            = (2 / q) ^ m * ((q * t / 2) ^ m * (Real.exp (m * q) / Real.exp (m * q * t))) := by ring
        _ ≤ (2 / q) ^ m * Real.exp (m * q) :=
            mul_le_mul_of_nonneg_left hmul (Real.rpow_pos_of_pos (by positivity [P.hq]) m).le
        _ = Real.exp (m * q) * (2 / q) ^ m := mul_comm _ _
    calc
      t ^ m * laplaceReal m P.μ t
          ≤ t ^ m * (Real.exp (-(m * q * (t - 1))) * laplaceReal m P.μ 1) :=
            mul_le_mul_of_nonneg_left hgap (Real.rpow_pos_of_pos ht_pos m).le
      _ = (t ^ m * Real.exp (-(m * q * (t - 1)))) * laplaceReal m P.μ 1 := by ring
      _ ≤ Real.exp (m * q) * (2 / q) ^ m * laplaceReal m P.μ 1 :=
            mul_le_mul_of_nonneg_right htm_bd (P.laplaceReal_μ_nonneg 1)

/-- Normalization supremum `M = sup_{t > 0} t^m f(t)`. -/
def supM (P : CrossingPair m q) : ℝ :=
  ⨆ t : Set.Ioi (0 : ℝ), P.R (t : ℝ)

lemma supM_pos (P : CrossingPair m q) : 0 < P.supM :=
  lt_of_lt_of_le (P.R_pos one_pos)
    (le_ciSup P.R_bddAbove ⟨1, one_pos⟩)

lemma R_le_supM (P : CrossingPair m q) {t : ℝ} (ht : 0 < t) : P.R t ≤ P.supM :=
  le_ciSup P.R_bddAbove ⟨t, ht⟩

/-- `ν({0}) ≤ M` (Section 2): follows from `R(t) = G(1/t) - t^m ≥ ν({0}) - t^m` as `t ↓ 0`. -/
lemma ν_zero_le_supM (P : CrossingPair m q) : P.ν.real {0} ≤ P.supM := by
  by_contra hlt
  push Not at hlt
  set δ := (P.ν.real {0} - P.supM) / 2 with hδ_def
  have hδ : 0 < δ := by linarith
  -- Choose `t > 0` with `t^m < δ`, namely `t = (δ / 2)^(1/m)`.
  set t := (δ / 2) ^ (1 / m)
  have ht_pos : 0 < t := Real.rpow_pos_of_pos (by linarith) _
  have htm : t ^ m = δ / 2 := by
    rw [← Real.rpow_mul (by linarith), one_div_mul_cancel P.hm.ne', Real.rpow_one]
  have h1 := P.R_le_supM ht_pos
  rw [P.R_eq_dual ht_pos, htm] at h1
  have h2 := P.ν_zero_le_laplaceReal (one_div_pos.mpr ht_pos)
  linarith

/-- Dilation normalization (Section 2): given any `P : CrossingPair m q`, dilate by
`u = M^(1/m)` to obtain a `NormalizedCrossingPair m (u * q)` with `ν_norm({0}) = ν({0}) / M`. -/
def normalize (P : CrossingPair m q) :
    NormalizedCrossingPair m (P.supM ^ (1 / m) * q) :=
  let M := P.supM
  let u := M ^ (1 / m)
  have hM : 0 < M := P.supM_pos
  have hu : 0 < u := Real.rpow_pos_of_pos hM _
  have hum : u ^ m = M := by
    show (M ^ (1 / m)) ^ m = M
    rw [← Real.rpow_mul hM.le, one_div_mul_cancel P.hm.ne', Real.rpow_one]
  let μ' : Measure ℝ := P.μ.map (fun x : ℝ => u * x)
  let ν' : Measure ℝ := ENNReal.ofReal (1 / M) • P.ν.map (fun x : ℝ => x / u)
  have hmul_meas : Measurable (fun x : ℝ => u * x) := measurable_const.mul measurable_id
  have hdiv_meas : Measurable (fun x : ℝ => x / u) := measurable_id.div_const u
  have hexp_cont : ∀ t : ℝ, Continuous (fun x : ℝ => Real.exp (-(m * t * x))) := fun t =>
    Real.continuous_exp.comp ((continuous_const.mul continuous_id).neg)
  have hμ'_int : ∀ t : ℝ, 0 < t → Integrable (fun x : ℝ => Real.exp (-(m * t * x))) μ' := by
    intro t ht
    rw [integrable_map_measure (hexp_cont t).aestronglyMeasurable hmul_meas.aemeasurable]
    have heq : (fun x : ℝ => Real.exp (-(m * t * x))) ∘ (fun x : ℝ => u * x) =
        (fun x : ℝ => Real.exp (-(m * (u * t) * x))) := by ext x; simp; ring_nf
    rw [heq]
    exact P.hμ_int (u * t) (mul_pos hu ht)
  have hν'_int : ∀ t : ℝ, 0 < t → Integrable (fun x : ℝ => Real.exp (-(m * t * x))) ν' := by
    intro t ht
    refine Integrable.smul_measure ?_ ENNReal.ofReal_ne_top
    rw [integrable_map_measure (hexp_cont t).aestronglyMeasurable hdiv_meas.aemeasurable]
    have heq : (fun x : ℝ => Real.exp (-(m * t * x))) ∘ (fun x : ℝ => x / u) =
        (fun x : ℝ => Real.exp (-(m * (t / u) * x))) := by ext x; simp; ring_nf
    rw [heq]
    exact P.hν_int (t / u) (div_pos ht hu)
  have hlap_μ' : ∀ t : ℝ, 0 < t → laplaceReal m μ' t = laplaceReal m P.μ (u * t) := by
    intro t _
    unfold laplaceReal
    rw [integral_map hmul_meas.aemeasurable (hexp_cont t).aestronglyMeasurable]
    congr 1; ext x; ring_nf
  have hlap_ν' : ∀ t : ℝ, 0 < t → laplaceReal m ν' t = M⁻¹ * laplaceReal m P.ν (t / u) := by
    intro t _
    unfold laplaceReal
    rw [integral_smul_measure, ENNReal.toReal_ofReal (by positivity), one_div, smul_eq_mul]
    congr 1
    rw [integral_map hdiv_meas.aemeasurable (hexp_cont t).aestronglyMeasurable]
    congr 1; ext x; ring_nf
  { μ := μ'
    ν := ν'
    hm := P.hm
    hq := mul_pos hu P.hq
    hμ_ne := by
      intro h0
      have hu_univ : μ' Set.univ = 0 := by rw [h0]; rfl
      rw [Measure.map_apply hmul_meas MeasurableSet.univ, Set.preimage_univ] at hu_univ
      exact P.hμ_ne (Measure.measure_univ_eq_zero.mp hu_univ)
    hμ_supp := by
      rw [Measure.map_apply hmul_meas measurableSet_Iio]
      have hpre : (fun x : ℝ => u * x) ⁻¹' Set.Iio (u * q) = Set.Iio q := by
        ext x; simp [mul_lt_mul_iff_right₀ hu]
      rw [hpre, P.hμ_supp]
    hν_supp := by
      simp only [ν', Measure.smul_apply, smul_eq_mul]
      rw [Measure.map_apply hdiv_meas measurableSet_Iio]
      have hpre : (fun x : ℝ => x / u) ⁻¹' Set.Iio 0 = Set.Iio 0 := by
        ext x; simp [div_lt_iff₀ hu]
      rw [hpre, P.hν_supp, mul_zero]
    hμ_int := hμ'_int
    hν_int := hν'_int
    hcross := by
      intro t ht
      rw [hlap_ν' t ht, hlap_μ' (1 / t) (one_div_pos.mpr ht)]
      have hcr := P.hcross (t / u) (div_pos ht hu)
      rw [hcr, show 1 / (t / u) = u * (1 / t) by field_simp [ht.ne', hu.ne']]
      rw [Real.div_rpow ht.le hu.le, Real.rpow_neg ht.le, Real.rpow_neg hu.le, hum]
      field_simp [hM.ne', (Real.rpow_pos_of_pos ht m).ne']
    hnorm := by
      -- `t^m * laplaceReal m μ' t = M⁻¹ * P.R (u * t)`, whose supremum over `t > 0` is `M⁻¹ * M = 1`.
      have hR_eq : ∀ t : Set.Ioi (0 : ℝ),
          (t : ℝ) ^ m * laplaceReal m μ' (t : ℝ) = M⁻¹ * P.R (u * (t : ℝ)) := by
        rintro ⟨t, ht⟩
        rw [hlap_μ' t ht]
        unfold R
        rw [Real.mul_rpow hu.le ht.le, hum]
        field_simp [hM.ne']
      simp_rw [hR_eq]
      have hbij : Set.range (fun t : Set.Ioi (0 : ℝ) => P.R (u * (t : ℝ))) =
          Set.range (fun s : Set.Ioi (0 : ℝ) => P.R (s : ℝ)) := by
        ext y; simp only [Set.mem_range]
        constructor
        · rintro ⟨⟨t, ht⟩, rfl⟩; exact ⟨⟨u * t, mul_pos hu ht⟩, rfl⟩
        · rintro ⟨⟨s, hs⟩, rfl⟩; refine ⟨⟨s / u, div_pos hs hu⟩, ?_⟩
          congr 1; field_simp [hu.ne']
      have hbdd : BddAbove (Set.range (fun t : Set.Ioi (0 : ℝ) => P.R (u * (t : ℝ)))) := by
        rw [hbij]; exact P.R_bddAbove
      have hsup_eq : (⨆ t : Set.Ioi (0 : ℝ), P.R (u * (t : ℝ))) = M := by
        change sSup (Set.range (fun t : Set.Ioi (0 : ℝ) => P.R (u * (t : ℝ)))) = M
        rw [hbij]; rfl
      have hmul_sup : (⨆ t : Set.Ioi (0 : ℝ), M⁻¹ * P.R (u * (t : ℝ))) =
          M⁻¹ * (⨆ t : Set.Ioi (0 : ℝ), P.R (u * (t : ℝ))) := by
        apply le_antisymm
        · refine ciSup_le fun t => mul_le_mul_of_nonneg_left (le_ciSup hbdd t) (inv_nonneg.mpr hM.le)
        · have hbdd' : BddAbove (Set.range (fun s : Set.Ioi (0 : ℝ) => M⁻¹ * P.R (u * (s : ℝ)))) := by
            rcases hbdd with ⟨B, hB⟩
            refine ⟨M⁻¹ * B, ?_⟩
            rintro _ ⟨s, rfl⟩
            exact mul_le_mul_of_nonneg_left (hB ⟨s, rfl⟩) (inv_nonneg.mpr hM.le)
          rw [mul_comm, ← le_div_iff₀ (inv_pos.mpr hM)]
          refine ciSup_le fun t => ?_
          rw [le_div_iff₀ (inv_pos.mpr hM), mul_comm]
          exact le_ciSup hbdd' t
      rw [hmul_sup, hsup_eq, inv_mul_cancel₀ hM.ne'] }

lemma normalize_ν_zero (P : CrossingPair m q) :
    (P.normalize).ν.real {0} = P.ν.real {0} / P.supM := by
  have hM : 0 < P.supM := P.supM_pos
  have hu : 0 < P.supM ^ (1 / m) := Real.rpow_pos_of_pos hM _
  have hdiv_meas : Measurable (fun x : ℝ => x / P.supM ^ (1 / m)) := measurable_id.div_const _
  simp only [normalize, Measure.real, Measure.smul_apply, smul_eq_mul]
  rw [Measure.map_apply hdiv_meas (measurableSet_singleton 0)]
  have hpre : (fun x : ℝ => x / P.supM ^ (1 / m)) ⁻¹' {0} = {0} := by
    have hu' : P.supM ^ m⁻¹ ≠ 0 := by simpa [one_div] using hu.ne'
    ext x; simp [div_eq_zero_iff, hu']
  rw [hpre, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), one_div, div_eq_inv_mul]

end CrossingPair

namespace NormalizedCrossingPair

variable {m q : ℝ}

lemma R_le_one (P : NormalizedCrossingPair m q) {t : ℝ} (ht : 0 < t) :
    t ^ m * laplaceReal m P.μ t ≤ 1 := by
  rw [← P.hnorm]
  exact P.toCrossingPair.R_le_supM ht

/-- Eq. (7a): `f(t) ≤ t^(-m)` for `t > 0`. -/
lemma f_le_rpow (P : NormalizedCrossingPair m q) {t : ℝ} (ht : 0 < t) :
    laplaceReal m P.μ t ≤ t ^ (-m) := by
  have h := P.R_le_one ht
  rw [Real.rpow_neg ht.le, ← one_div, le_div_iff₀ (Real.rpow_pos_of_pos ht m)]
  rwa [mul_comm]

/-- Eq. (7b): `G(t) ≤ 1 + t^(-m)` for `t > 0`. -/
lemma G_le_one_add_rpow (P : NormalizedCrossingPair m q) {t : ℝ} (ht : 0 < t) :
    laplaceReal m P.ν t ≤ 1 + t ^ (-m) := by
  rw [P.hcross t ht]
  have hf := P.f_le_rpow (one_div_pos.mpr ht)
  rw [one_div, Real.inv_rpow ht.le, Real.rpow_neg ht.le, inv_inv] at hf
  rw [one_div]
  have htm : 0 < t ^ (-m) := Real.rpow_pos_of_pos ht (-m)
  calc
    t ^ (-m) * (1 + laplaceReal m P.μ t⁻¹)
        ≤ t ^ (-m) * (1 + t ^ m) := mul_le_mul_of_nonneg_left (add_le_add le_rfl hf) htm.le
    _ = t ^ (-m) + t ^ (-m) * t ^ m := by ring
    _ = t ^ (-m) + 1 := by
        rw [← Real.rpow_add ht, neg_add_cancel, Real.rpow_zero]
    _ = 1 + t ^ (-m) := add_comm _ _

/-- Eq. (9): `R(t) = t^m f(t) ≤ exp(-m * I_+(q * t))` for all `t > 0`. -/
theorem R_le_exp_neg_rateIPlus (P : NormalizedCrossingPair m q) {t : ℝ} (ht : 0 < t) :
    t ^ m * laplaceReal m P.μ t ≤ Real.exp (-(m * rateIPlus (q * t))) := by
  by_cases hqt : q * t ≤ 1
  · rw [rateIPlus_of_le_one hqt, mul_zero, neg_zero, Real.exp_zero]
    exact P.R_le_one ht
  · push Not at hqt
    rw [rateIPlus_of_ge_one hqt.le]
    have h1q : 0 < 1 / q := one_div_pos.mpr P.hq
    have hle : 1 / q ≤ t := by rw [div_le_iff₀ P.hq]; linarith
    have hgap := P.toCrossingPair.laplaceReal_μ_le_exp_gap h1q hle
    have hf1q : laplaceReal m P.μ (1 / q) ≤ q ^ m := by
      have h := P.f_le_rpow h1q
      rwa [one_div, Real.inv_rpow P.hq.le, Real.rpow_neg P.hq.le, inv_inv, ← one_div] at h
    have htm_pos : 0 < t ^ m := Real.rpow_pos_of_pos ht m
    have hcalc : t ^ m * (Real.exp (-(m * q * (t - 1 / q))) * q ^ m) =
        Real.exp (-(m * rateI (q * t))) := by
      have hqt_pos : 0 < q * t := mul_pos P.hq ht
      rw [show t ^ m * (Real.exp (-(m * q * (t - 1 / q))) * q ^ m) =
          (q * t) ^ m * Real.exp (-(m * (q * t - 1))) by
            rw [Real.mul_rpow P.hq.le ht.le]
            have : m * q * (t - 1 / q) = m * (q * t - 1) := by field_simp [P.hq.ne']
            rw [this]; ring]
      rw [Real.rpow_def_of_pos hqt_pos, ← Real.exp_add]
      congr 1
      unfold rateI
      ring
    calc
      t ^ m * laplaceReal m P.μ t
          ≤ t ^ m * (Real.exp (-(m * q * (t - 1 / q))) * laplaceReal m P.μ (1 / q)) :=
            mul_le_mul_of_nonneg_left hgap htm_pos.le
      _ ≤ t ^ m * (Real.exp (-(m * q * (t - 1 / q))) * q ^ m) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hf1q (Real.exp_pos _).le) htm_pos.le
      _ = Real.exp (-(m * rateI (q * t))) := hcalc

/-- Eq. (32) (Uniform dual tail estimate): `b^m ∫_{[1, ∞)} exp(-m b x) dν(x) ≤ 2` for `b > 0`. -/
theorem dual_tail_bound (P : NormalizedCrossingPair m q) {b : ℝ} (hb : 0 < b) :
    b ^ m * (∫ x in Set.Ici (1 : ℝ), Real.exp (-(m * b * x)) ∂P.ν) ≤ 2 := by
  by_cases hb1 : b ≤ 1
  · have h1 : (∫ x in Set.Ici (1 : ℝ), Real.exp (-(m * b * x)) ∂P.ν) ≤ laplaceReal m P.ν b :=
      setIntegral_le_integral (P.hν_int b hb) (Eventually.of_forall fun _ => (Real.exp_pos _).le)
    have hG := P.G_le_one_add_rpow hb
    have hbm : b ^ m ≤ 1 := Real.rpow_le_one hb.le hb1 P.hm.le
    calc
      b ^ m * (∫ x in Set.Ici (1 : ℝ), Real.exp (-(m * b * x)) ∂P.ν)
          ≤ b ^ m * (1 + b ^ (-m)) :=
            mul_le_mul_of_nonneg_left (h1.trans hG) (Real.rpow_pos_of_pos hb m).le
      _ = b ^ m + b ^ m * b ^ (-m) := by ring
      _ = b ^ m + 1 := by rw [← Real.rpow_add hb, add_neg_cancel, Real.rpow_zero]
      _ ≤ 2 := by linarith
  · push Not at hb1
    have hpt : ∀ x ∈ Set.Ici (1 : ℝ),
        Real.exp (-(m * b * x)) ≤ Real.exp (-(m * (b - 1))) * Real.exp (-(m * 1 * x)) := by
      intro x hx
      rw [← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have hx1 : 1 ≤ x := hx
      have hmb : 0 ≤ m * (b - 1) := mul_nonneg P.hm.le (sub_nonneg.mpr hb1.le)
      have := mul_le_mul_of_nonneg_left hx1 hmb
      linarith
    have h1 : (∫ x in Set.Ici (1 : ℝ), Real.exp (-(m * b * x)) ∂P.ν) ≤
        Real.exp (-(m * (b - 1))) * laplaceReal m P.ν 1 := by
      calc
        (∫ x in Set.Ici (1 : ℝ), Real.exp (-(m * b * x)) ∂P.ν)
            ≤ ∫ x in Set.Ici (1 : ℝ), Real.exp (-(m * (b - 1))) * Real.exp (-(m * 1 * x)) ∂P.ν :=
              setIntegral_mono_on (P.hν_int b hb).integrableOn
                ((P.hν_int 1 one_pos).const_mul _).integrableOn measurableSet_Ici hpt
        _ ≤ ∫ x : ℝ, Real.exp (-(m * (b - 1))) * Real.exp (-(m * 1 * x)) ∂P.ν :=
              setIntegral_le_integral ((P.hν_int 1 one_pos).const_mul _)
                (Eventually.of_forall fun _ => mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
        _ = Real.exp (-(m * (b - 1))) * laplaceReal m P.ν 1 := integral_const_mul _ _
    have hG1 : laplaceReal m P.ν 1 ≤ 2 := by
      have h := P.G_le_one_add_rpow one_pos
      rw [Real.one_rpow] at h
      linarith
    have hbe : b ^ m * Real.exp (-(m * (b - 1))) ≤ 1 := by
      have hlog : Real.log b ≤ b - 1 := Real.log_le_sub_one_of_pos hb
      rw [Real.rpow_def_of_pos hb, ← Real.exp_add, Real.exp_le_one_iff]
      nlinarith [P.hm]
    calc
      b ^ m * (∫ x in Set.Ici (1 : ℝ), Real.exp (-(m * b * x)) ∂P.ν)
          ≤ b ^ m * (Real.exp (-(m * (b - 1))) * laplaceReal m P.ν 1) :=
            mul_le_mul_of_nonneg_left h1 (Real.rpow_pos_of_pos hb m).le
      _ = (b ^ m * Real.exp (-(m * (b - 1)))) * laplaceReal m P.ν 1 := by ring
      _ ≤ 1 * 2 := mul_le_mul hbe hG1 (P.toCrossingPair.laplaceReal_ν_nonneg 1) zero_le_one
      _ = 2 := one_mul 2

end NormalizedCrossingPair

end HermiteBeyondPiSq
