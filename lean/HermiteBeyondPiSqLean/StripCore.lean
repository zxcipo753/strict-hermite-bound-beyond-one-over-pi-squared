module

public import HermiteBeyondPiSqLean.Spec
public import HermiteBeyondPiSqLean.ComplexTools
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ComplexDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.Analysis.Calculus.MeanValue

@[expose] public section

/-!
# Section 3 (Part 1): The Strip Map `Z`, Saddle Function `P`, Primitive `D`, and Boundary Moduli

Uses the entire function `sincPi2(z) = sin(T z) / (T z)` (defined via `dslope` so it is globally
differentiable with zero removable singularities!) to define:
- `Z(w) = sincPi2(1 - w) / sincPi2(w)` (holomorphic and zero-free on `-1 < Re w < 2`),
- `P(w) = w * sincPi2(w) / sincPi2(1 - w) = w / Z(w)`,
- `ellDeriv(w) = Z'(w) / Z(w)` (with `ellDeriv(1 - w) = ellDeriv(w)` and `ellDeriv(0) = 1`),
- `D(w) = ∫_0^1 (t w) ellDeriv(t w) w dt` (satisfying `D'(w) = w ellDeriv(w) = P(w) Z'(w)` and
  `exp(D(w) - D(1 - w)) = Z(w)` on `-1 < Re w < 2`, `D(0) = 0`, `D(1) = log T`),
- Exact boundary moduli `A_edge(y) = tanh(T y) / y`, `Z(1 + iy) = A_edge(y) (1 + iy)`,
  `Z(iy) = (1 / (A_edge(y) (1 + y^2))) (1 + iy)`, `Re D(1 + iy) = log A_edge(y)`,
  `Re D(iy) = -(1/2) log(1 + y^2)`,
- Exponential asymptotics at vertical infinity.
-/

noncomputable section

open Set Filter MeasureTheory Topology Complex
open scoped Real

namespace HermiteBeyondPiSq

/-- Open enlarged strip `U_strip = {w : ℂ | -1 < w.re < 2}`. -/
def U_strip : Set ℂ := {w : ℂ | -1 < w.re ∧ w.re < 2}

lemma isOpen_U_strip : IsOpen U_strip :=
  (isOpen_lt continuous_const Complex.continuous_re).inter
    (isOpen_lt Complex.continuous_re continuous_const)

lemma convex_U_strip : Convex ℝ U_strip := by
  intro x hx y hy a b ha hb hab
  have hx1 : -1 < x.re := hx.1
  have hx2 : x.re < 2 := hx.2
  have hy1 : -1 < y.re := hy.1
  have hy2 : y.re < 2 := hy.2
  have hre : (a • x + b • y).re = a * x.re + b * y.re := by
    simp [Complex.real_smul]
  rcases eq_or_lt_of_le ha with rfl | ha'
  · have hb1 : b = 1 := by linarith
    subst hb1
    constructor
    · show -1 < (0 • x + 1 • y).re; rw [hre]; linarith
    · show (0 • x + 1 • y).re < 2; rw [hre]; linarith
  · constructor
    · show -1 < (a • x + b • y).re; rw [hre]
      have h1 : a * (-1) < a * x.re := mul_lt_mul_of_pos_left hx1 ha'
      have h2 : b * (-1) ≤ b * y.re := mul_le_mul_of_nonneg_left hy1.le hb
      linarith
    · show (a • x + b • y).re < 2; rw [hre]
      have h1 : a * x.re < a * 2 := mul_lt_mul_of_pos_left hx2 ha'
      have h2 : b * y.re ≤ b * 2 := mul_le_mul_of_nonneg_left hy2.le hb
      linarith

lemma U_strip_one_sub {w : ℂ} (hw : w ∈ U_strip) : (1 - w) ∈ U_strip := by
  constructor
  · show -1 < (1 - w).re; simp only [sub_re, one_re]; linarith [hw.2]
  · show (1 - w).re < 2; simp only [sub_re, one_re]; linarith [hw.1]

lemma T_pos : 0 < T := by unfold T; positivity
lemma T_ne_zero : T ≠ 0 := T_pos.ne'
lemma pCrit_pos : 0 < pCrit := by unfold pCrit; positivity
lemma pCrit_ne_zero : pCrit ≠ 0 := pCrit_pos.ne'
lemma T_mul_pCrit : T * pCrit = 1 := by unfold T pCrit; field_simp [Real.pi_ne_zero]
lemma pCrit_mul_T : pCrit * T = 1 := by rw [mul_comm, T_mul_pCrit]

/-! ### 1. Entire function `sincPi2(z) = sin(T z) / (T z)` -/

/-- The globally entire function `sincPi2(z) = sin((π/2) z) / ((π/2) z)`, defined via `dslope`
so it has no removable singularity at `0`. -/
def sincPi2 (z : ℂ) : ℂ :=
  ((T : ℂ)⁻¹) * dslope (fun ζ : ℂ => Complex.sin ((T : ℂ) * ζ)) 0 z

lemma differentiable_sincPi2 : Differentiable ℂ sincPi2 := by
  unfold sincPi2
  have hsin : DifferentiableOn ℂ (fun ζ : ℂ => Complex.sin ((T : ℂ) * ζ)) Set.univ :=
    (Complex.differentiable_sin.comp (differentiable_const _ |>.mul differentiable_id)).differentiableOn
  have hd : DifferentiableOn ℂ (dslope (fun ζ : ℂ => Complex.sin ((T : ℂ) * ζ)) 0) Set.univ :=
    (Complex.differentiableOn_dslope Filter.univ_mem).mpr hsin
  exact (differentiable_const _).mul (differentiableOn_univ.mp hd)

lemma sincPi2_zero : sincPi2 0 = 1 := by
  unfold sincPi2
  rw [dslope_same]
  have hd : HasDerivAt (fun ζ : ℂ => Complex.sin ((T : ℂ) * ζ)) (T : ℂ) 0 := by
    have h1 : HasDerivAt (fun ζ : ℂ => (T : ℂ) * ζ) (T : ℂ) 0 := by
      simpa using (hasDerivAt_id (0 : ℂ)).const_mul (T : ℂ)
    have h2 := h1.csin
    simpa using h2
  rw [hd.deriv, inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr T_ne_zero)]

lemma sincPi2_of_ne {z : ℂ} (hz : z ≠ 0) :
    sincPi2 z = Complex.sin ((T : ℂ) * z) / ((T : ℂ) * z) := by
  unfold sincPi2
  rw [dslope_of_ne _ hz, slope_def_field]
  simp only [mul_zero, Complex.sin_zero, sub_zero]
  have hT : (T : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr T_ne_zero
  field_simp [hT, hz]

lemma sincPi2_one : sincPi2 1 = (pCrit : ℂ) := by
  rw [sincPi2_of_ne one_ne_zero, mul_one, show (T : ℂ) = ((Real.pi / 2 : ℝ) : ℂ) from rfl]
  rw [show ((Real.pi / 2 : ℝ) : ℂ) = (Real.pi : ℂ) / 2 by push_cast; rfl, Complex.sin_pi_div_two]
  unfold pCrit
  push_cast
  field_simp [Real.pi_ne_zero]

lemma sincPi2_neg (z : ℂ) : sincPi2 (-z) = sincPi2 z := by
  by_cases hz : z = 0
  · subst hz; simp
  · rw [sincPi2_of_ne (neg_ne_zero.mpr hz), sincPi2_of_ne hz, mul_neg, Complex.sin_neg, neg_div_neg_eq]

lemma sincPi2_conj (z : ℂ) : sincPi2 (starRingEnd ℂ z) = starRingEnd ℂ (sincPi2 z) := by
  by_cases hz : z = 0
  · subst hz; simp [sincPi2_zero]
  · have hcz : starRingEnd ℂ z ≠ 0 := fun h => hz ((map_eq_zero _).mp h)
    rw [sincPi2_of_ne hcz, sincPi2_of_ne hz, map_div₀, map_mul, Complex.conj_ofReal]
    congr 1
    rw [← Complex.conj_ofReal T, ← map_mul, Complex.sin_conj, Complex.conj_ofReal]

lemma sincPi2_ne_zero {z : ℂ} (hlo : -2 < z.re) (hhi : z.re < 2) : sincPi2 z ≠ 0 := by
  by_cases hz : z = 0
  · subst hz; rw [sincPi2_zero]; exact one_ne_zero
  · rw [sincPi2_of_ne hz]
    have hden : (T : ℂ) * z ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr T_ne_zero) hz
    refine div_ne_zero ?_ hden
    intro hsin
    rw [Complex.sin_eq_zero_iff] at hsin
    rcases hsin with ⟨k, hk⟩
    have hre := congrArg Complex.re hk
    simp only [mul_re, ofReal_re, ofReal_im, intCast_re, intCast_im, mul_zero, zero_mul, sub_zero] at hre
    have hT_eq : T = Real.pi / 2 := rfl
    rw [hT_eq] at hre
    have hzr : z.re = 2 * (k : ℝ) := by
      apply mul_left_cancel₀ Real.pi_ne_zero
      linarith
    have hk_int : k = 0 := by
      have hk_lo : (-1 : ℝ) < (k : ℝ) := by linarith
      have hk_hi : (k : ℝ) < 1 := by linarith
      have h1 : (-1 : ℤ) < k := by exact_mod_cast hk_lo
      have h2 : k < (1 : ℤ) := by exact_mod_cast hk_hi
      omega
    subst hk_int
    simp only [Int.cast_zero, zero_mul] at hk
    exact hden hk

lemma sincPi2_ofReal_pos {x : ℝ} (hlo : -2 < x) (hhi : x < 2) :
    0 < (sincPi2 (x : ℂ)).re ∧ (sincPi2 (x : ℂ)).im = 0 := by
  by_cases hx : x = 0
  · subst hx; simp [sincPi2_zero]
  · rw [sincPi2_of_ne (Complex.ofReal_ne_zero.mpr hx)]
    have heq : Complex.sin ((T : ℂ) * (x : ℂ)) / ((T : ℂ) * (x : ℂ)) =
        ((Real.sin (T * x) / (T * x) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, ← Complex.ofReal_sin, Complex.ofReal_div]
    rw [heq]
    simp only [ofReal_re, ofReal_im, and_true]
    rcases lt_or_gt_of_ne hx with hneg | hpos
    · have h1 : -Real.pi < T * x := by unfold T; nlinarith [Real.pi_pos]
      have h2 : T * x < 0 := mul_neg_of_pos_of_neg T_pos hneg
      have hsin : Real.sin (T * x) < 0 := by
        have := Real.sin_pos_of_pos_of_lt_pi (by linarith : 0 < -(T * x)) (by linarith)
        rw [Real.sin_neg] at this; linarith
      exact div_pos_of_neg_of_neg hsin h2
    · have h1 : 0 < T * x := mul_pos T_pos hpos
      have h2 : T * x < Real.pi := by unfold T; nlinarith [Real.pi_pos]
      exact div_pos (Real.sin_pos_of_pos_of_lt_pi h1 h2) h1

/-! ### 2. The strip map `Z`, saddle function `P`, logarithmic derivative `ellDeriv`, and primitive `D` -/

/-- The strip map `Z(w) = (w / (1 - w)) cot(T w) = sincPi2(1 - w) / sincPi2(w)` (eq. (11)). -/
def Z (w : ℂ) : ℂ := sincPi2 (1 - w) / sincPi2 w

/-- The saddle function `P(w) = w / Z(w) = w * sincPi2(w) / sincPi2(1 - w)` (eq. (21)). -/
def P (w : ℂ) : ℂ := w * (sincPi2 w / sincPi2 (1 - w))

/-- The logarithmic derivative `ℓ'(w) = Z'(w) / Z(w)` (eq. (13)). -/
def ellDeriv (w : ℂ) : ℂ := deriv Z w / Z w

/-- The primitive `D(w) = ∫_0^w v ℓ'(v) dv` parameterized along the radial ray `[0, w]` (eq. (13)). -/
def D (w : ℂ) : ℂ :=
  ∫ t : ℝ in (0 : ℝ)..1, ((t : ℂ) * w) * ellDeriv ((t : ℂ) * w) * w

lemma Z_zero : Z 0 = (pCrit : ℂ) := by simp [Z, sincPi2_zero, sincPi2_one]
lemma Z_one : Z 1 = (T : ℂ) := by
  simp only [Z, sub_self, sincPi2_zero, sincPi2_one]
  unfold pCrit T; push_cast; field_simp [Real.pi_ne_zero]
lemma Z_half : Z ((1 / 2 : ℝ) : ℂ) = 1 := by
  unfold Z
  have h : (1 : ℂ) - ((1 / 2 : ℝ) : ℂ) = ((1 / 2 : ℝ) : ℂ) := by push_cast; ring
  rw [h, div_self (sincPi2_ne_zero (by norm_num) (by norm_num))]

lemma Z_recip (w : ℂ) : Z (1 - w) = (Z w)⁻¹ := by
  simp only [Z, sub_sub_cancel, inv_div]

lemma Z_conj (w : ℂ) : Z (starRingEnd ℂ w) = starRingEnd ℂ (Z w) := by
  simp only [Z, map_div₀, ← sincPi2_conj, map_sub, map_one]

lemma Z_ne_zero {w : ℂ} (hw : w ∈ U_strip) : Z w ≠ 0 := by
  have hw1 := U_strip_one_sub hw
  exact div_ne_zero
    (sincPi2_ne_zero (by linarith [hw1.1]) (by linarith [hw1.2]))
    (sincPi2_ne_zero (by linarith [hw.1]) (by linarith [hw.2]))

lemma Z_differentiableOn : DifferentiableOn ℂ Z U_strip := by
  intro w hw
  have h1 : DifferentiableAt ℂ (fun ζ : ℂ => sincPi2 (1 - ζ)) w :=
    differentiable_sincPi2.differentiableAt.comp w ((differentiableAt_const (1 : ℂ)).sub differentiableAt_id)
  have h2 : DifferentiableAt ℂ sincPi2 w := differentiable_sincPi2.differentiableAt
  exact (h1.div h2 (sincPi2_ne_zero (by linarith [hw.1]) (by linarith [hw.2]))).differentiableWithinAt

lemma Z_differentiableAt {w : ℂ} (hw : w ∈ U_strip) : DifferentiableAt ℂ Z w :=
  Z_differentiableOn.differentiableAt (isOpen_U_strip.mem_nhds hw)

lemma Z_eq_cot {w : ℂ} (h0 : w ≠ 0) (h1 : w ≠ 1) :
    Z w = w / (1 - w) * (Complex.cos ((T : ℂ) * w) / Complex.sin ((T : ℂ) * w)) := by
  have h1w : (1 - w) ≠ 0 := sub_ne_zero.mpr h1.symm
  unfold Z
  rw [sincPi2_of_ne h1w, sincPi2_of_ne h0]
  have hsin : Complex.sin ((T : ℂ) * (1 - w)) = Complex.cos ((T : ℂ) * w) := by
    have : (T : ℂ) * (1 - w) = (Real.pi : ℂ) / 2 - (T : ℂ) * w := by
      unfold T; push_cast; ring
    rw [this, Complex.sin_pi_div_two_sub]
  rw [hsin]
  have hT : (T : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr T_ne_zero
  field_simp [hT, h0, h1w]

lemma P_zero : P 0 = 0 := by simp [P]
lemma P_one : P 1 = (pCrit : ℂ) := by
  simp only [P, one_mul, sub_self, sincPi2_zero, sincPi2_one, div_one]

lemma P_mul_Z {w : ℂ} (hw : w ∈ U_strip) : P w * Z w = w := by
  unfold P Z
  have h1 : sincPi2 w ≠ 0 := sincPi2_ne_zero (by linarith [hw.1]) (by linarith [hw.2])
  have hw1 := U_strip_one_sub hw
  have h2 : sincPi2 (1 - w) ≠ 0 := sincPi2_ne_zero (by linarith [hw1.1]) (by linarith [hw1.2])
  field_simp [h1, h2]

lemma P_eq_div_Z {w : ℂ} (hw : w ∈ U_strip) : P w = w / Z w :=
  eq_div_of_mul_eq (Z_ne_zero hw) (P_mul_Z hw)

lemma P_conj (w : ℂ) : P (starRingEnd ℂ w) = starRingEnd ℂ (P w) := by
  simp only [P, map_mul, map_div₀, ← sincPi2_conj, map_sub, map_one]

lemma P_differentiableOn : DifferentiableOn ℂ P U_strip := by
  intro w hw
  have hZ := Z_differentiableAt hw
  have heq : P =ᶠ[𝓝 w] fun ζ => ζ / Z ζ := by
    filter_upwards [isOpen_U_strip.mem_nhds hw] with ζ hζ
    exact P_eq_div_Z hζ
  exact ((differentiableAt_id.div hZ (Z_ne_zero hw)).congr_of_eventuallyEq heq).differentiableWithinAt

lemma P_eq_tan {w : ℂ} (h1 : w ≠ 1) (hw : w ∈ U_strip) :
    P w = (1 - w) * (Complex.sin ((T : ℂ) * w) / Complex.cos ((T : ℂ) * w)) := by
  by_cases h0 : w = 0
  · subst h0; simp [P_zero]
  · rw [P_eq_div_Z hw, Z_eq_cot h0 h1]
    have h1w : (1 - w) ≠ 0 := sub_ne_zero.mpr h1.symm
    have hcos : Complex.cos ((T : ℂ) * w) ≠ 0 := by
      have hsin : Complex.sin ((T : ℂ) * (1 - w)) = Complex.cos ((T : ℂ) * w) := by
        have : (T : ℂ) * (1 - w) = (Real.pi : ℂ) / 2 - (T : ℂ) * w := by unfold T; push_cast; ring
        rw [this, Complex.sin_pi_div_two_sub]
      rw [← hsin]
      have hw1 := U_strip_one_sub hw
      have hne := sincPi2_ne_zero (by linarith [hw1.1]) (by linarith [hw1.2])
      rw [sincPi2_of_ne h1w] at hne
      exact left_ne_zero_of_mul (by rwa [div_eq_mul_inv] at hne)
    have hsin_ne : Complex.sin ((T : ℂ) * w) ≠ 0 := by
      have hne := sincPi2_ne_zero (by linarith [hw.1]) (by linarith [hw.2])
      rw [sincPi2_of_ne h0] at hne
      exact left_ne_zero_of_mul (by rwa [div_eq_mul_inv] at hne)
    field_simp [h0, h1w, hcos, hsin_ne]

lemma ellDeriv_differentiableOn : DifferentiableOn ℂ ellDeriv U_strip := by
  have hdZ : DifferentiableOn ℂ (deriv Z) U_strip := Z_differentiableOn.deriv isOpen_U_strip
  exact hdZ.div Z_differentiableOn (fun w hw => Z_ne_zero hw)

lemma ellDeriv_differentiableAt {w : ℂ} (hw : w ∈ U_strip) : DifferentiableAt ℂ ellDeriv w :=
  ellDeriv_differentiableOn.differentiableAt (isOpen_U_strip.mem_nhds hw)

lemma ellDeriv_reflect {w : ℂ} (hw : w ∈ U_strip) : ellDeriv (1 - w) = ellDeriv w := by
  have hZ := Z_differentiableAt hw
  have hZ1 := Z_differentiableAt (U_strip_one_sub hw)
  have hne := Z_ne_zero hw
  -- Differentiate `Z (1 - ζ) = (Z ζ)⁻¹` at `ζ = w`.
  have h1 : HasDerivAt (fun ζ : ℂ => Z (1 - ζ)) (-deriv Z (1 - w)) w := by
    have hsub : HasDerivAt (fun ζ : ℂ => (1 : ℂ) - ζ) (-1) w := by
      simpa using (hasDerivAt_id' w).const_sub (1 : ℂ)
    have hc : HasDerivAt (fun ζ : ℂ => Z (1 - ζ)) (deriv Z (1 - w) * (-1)) w :=
      hZ1.hasDerivAt.comp w hsub
    convert hc using 1; ring
  have h2 : HasDerivAt (fun ζ : ℂ => (Z ζ)⁻¹) (-(deriv Z w / (Z w) ^ 2)) w := by
    have := hZ.hasDerivAt.inv hne
    convert this using 1; ring
  have heq : (fun ζ : ℂ => Z (1 - ζ)) = (fun ζ : ℂ => (Z ζ)⁻¹) := funext Z_recip
  rw [heq] at h1
  have hder := h1.unique h2
  unfold ellDeriv
  rw [Z_recip w]
  have hder' : deriv Z (1 - w) = deriv Z w / (Z w) ^ 2 := by linear_combination -hder
  rw [hder']
  field_simp [hne]

lemma ellDeriv_conj {w : ℂ} (hw : w ∈ U_strip) :
    ellDeriv (starRingEnd ℂ w) = starRingEnd ℂ (ellDeriv w) := by
  have hZ := Z_differentiableAt hw
  have hw_conj : starRingEnd ℂ w ∈ U_strip := by
    simpa [U_strip] using hw
  have hZc := Z_differentiableAt hw_conj
  -- For `w ∈ U_strip`, `deriv Z (conj w) = conj (deriv Z w)` from `Z (conj ζ) = conj (Z ζ)`.
  have hderiv_conj : deriv Z (starRingEnd ℂ w) = starRingEnd ℂ (deriv Z w) := by
    have h1 : HasDerivAt Z (deriv Z w) w := hZ.hasDerivAt
    rw [hasDerivAt_iff_tendsto_slope_zero] at h1
    have h2 : HasDerivAt Z (starRingEnd ℂ (deriv Z w)) (starRingEnd ℂ w) := by
      rw [hasDerivAt_iff_tendsto_slope_zero]
      have hconj_cont := Complex.continuous_conj.tendsto (deriv Z w)
      have hconj0 : Tendsto (fun t : ℂ => starRingEnd ℂ t) (𝓝[≠] 0) (𝓝[≠] 0) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨?_, ?_⟩
        · have := (Complex.continuous_conj.tendsto (0 : ℂ)).mono_left (nhdsWithin_le_nhds (s := {(0 : ℂ)}ᶜ))
          simpa using this
        · filter_upwards [self_mem_nhdsWithin] with t ht
          exact fun h => ht ((map_eq_zero _).mp h)
      have hcomp := (hconj_cont.comp h1).comp hconj0
      refine hcomp.congr fun t => ?_
      simp only [Function.comp_def, smul_eq_mul, map_mul, map_inv₀, map_sub, ← Z_conj,
        map_add, Complex.conj_conj]
    exact h2.deriv
  unfold ellDeriv
  rw [hderiv_conj, Z_conj, map_div₀]

/-- Explicit formula for `ℓ'(w)` off `{0, 1}` (eq. (13)):
`ℓ'(w) = 1 / w + 1 / (1 - w) - π / sin(π w)`. -/
lemma ellDeriv_eq {w : ℂ} (hw : w ∈ U_strip) (h0 : w ≠ 0) (h1 : w ≠ 1) :
    ellDeriv w = 1 / w + 1 / (1 - w) - (Real.pi : ℂ) / Complex.sin ((Real.pi : ℂ) * w) := by
  have h1w : (1 - w) ≠ 0 := sub_ne_zero.mpr h1.symm
  have hsin_ne : Complex.sin ((T : ℂ) * w) ≠ 0 := by
    have hne := sincPi2_ne_zero (by linarith [hw.1]) (by linarith [hw.2])
    rw [sincPi2_of_ne h0] at hne
    exact left_ne_zero_of_mul (by rwa [div_eq_mul_inv] at hne)
  have hcos_ne : Complex.cos ((T : ℂ) * w) ≠ 0 := by
    have hsin : Complex.sin ((T : ℂ) * (1 - w)) = Complex.cos ((T : ℂ) * w) := by
      have : (T : ℂ) * (1 - w) = (Real.pi : ℂ) / 2 - (T : ℂ) * w := by unfold T; push_cast; ring
      rw [this, Complex.sin_pi_div_two_sub]
    rw [← hsin]
    have hw1 := U_strip_one_sub hw
    have hne := sincPi2_ne_zero (by linarith [hw1.1]) (by linarith [hw1.2])
    rw [sincPi2_of_ne h1w] at hne
    exact left_ne_zero_of_mul (by rwa [div_eq_mul_inv] at hne)
  have hZeq : Z =ᶠ[𝓝 w] fun ζ =>
      ζ / (1 - ζ) * (Complex.cos ((T : ℂ) * ζ) / Complex.sin ((T : ℂ) * ζ)) := by
    have hopen : IsOpen ({(0 : ℂ), 1}ᶜ) := (isClosed_singleton.union isClosed_singleton).isOpen_compl
    filter_upwards [hopen.mem_nhds (by simp [h0, h1])] with ζ hζ
    simp only [mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or] at hζ
    exact Z_eq_cot hζ.1 hζ.2
  have hd_frac : HasDerivAt (fun ζ : ℂ => ζ / (1 - ζ)) (1 / (1 - w) ^ 2) w := by
    have hd1 : HasDerivAt (fun ζ : ℂ => (1 : ℂ) - ζ) (-1) w := by
      simpa using (hasDerivAt_id' w).const_sub (1 : ℂ)
    have h : HasDerivAt (fun ζ : ℂ => ζ / (1 - ζ)) ((1 * (1 - w) - w * (-1)) / (1 - w) ^ 2) w :=
      (hasDerivAt_id' w).div hd1 h1w
    convert h using 1; ring
  have hd_cot : HasDerivAt (fun ζ : ℂ => Complex.cos ((T : ℂ) * ζ) / Complex.sin ((T : ℂ) * ζ))
      (-(T : ℂ) / Complex.sin ((T : ℂ) * w) ^ 2) w := by
    have hTmul : HasDerivAt (fun ζ : ℂ => (T : ℂ) * ζ) (T : ℂ) w := by
      simpa using (hasDerivAt_id' w).const_mul (T : ℂ)
    have h := hTmul.ccos.div hTmul.csin hsin_ne
    convert h using 1
    have hsc := Complex.sin_sq_add_cos_sq ((T : ℂ) * w)
    linear_combination (T : ℂ) * hsc / Complex.sin ((T : ℂ) * w) ^ 2
  have hdZ : HasDerivAt Z
      (1 / (1 - w) ^ 2 * (Complex.cos ((T : ℂ) * w) / Complex.sin ((T : ℂ) * w)) +
       w / (1 - w) * (-(T : ℂ) / Complex.sin ((T : ℂ) * w) ^ 2)) w :=
    (hd_frac.mul hd_cot).congr_of_eventuallyEq hZeq
  unfold ellDeriv
  rw [hdZ.deriv, Z_eq_cot h0 h1]
  have h2sin : Complex.sin ((Real.pi : ℂ) * w) =
      2 * Complex.sin ((T : ℂ) * w) * Complex.cos ((T : ℂ) * w) := by
    have : (Real.pi : ℂ) * w = 2 * ((T : ℂ) * w) := by unfold T; push_cast; ring
    rw [this, Complex.sin_two_mul]
  have hpi_T : (Real.pi : ℂ) = 2 * (T : ℂ) := by unfold T; push_cast; ring
  rw [h2sin, hpi_T]
  set s := Complex.sin ((T : ℂ) * w)
  set c := Complex.cos ((T : ℂ) * w)
  field_simp [h0, h1w, hsin_ne, hcos_ne]
  ring

lemma ellDeriv_zero : ellDeriv 0 = 1 := by
  have hcont : ContinuousAt ellDeriv 0 :=
    (ellDeriv_differentiableAt (by simp [U_strip])).continuousAt
  have hlim_sin : Tendsto (fun t : ℝ => (1 : ℂ) / (t : ℂ) - (Real.pi : ℂ) / Complex.sin ((Real.pi : ℂ) * (t : ℂ)))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    -- Real calculation: `(sin(π t) - π t) / (t * sin(π t)) → 0` as `t → 0^+` since `|sin u - u| ≤ u^3 / 6`!
    have hreal : Tendsto (fun t : ℝ => 1 / t - Real.pi / Real.sin (Real.pi * t)) (𝓝[>] 0) (𝓝 0) := by
      have hbound : ∀ t ∈ Set.Ioo (0 : ℝ) (1 / 2),
          |1 / t - Real.pi / Real.sin (Real.pi * t)| ≤ Real.pi ^ 2 * t := by
        intro t ht
        have ht_pos : 0 < t := ht.1
        have hu_pos : 0 < Real.pi * t := mul_pos Real.pi_pos ht_pos
        have hu_lt : Real.pi * t < Real.pi / 2 := by nlinarith [ht.2, Real.pi_pos]
        have hsin_pos : 0 < Real.sin (Real.pi * t) := Real.sin_pos_of_pos_of_lt_pi hu_pos (by linarith)
        -- `Real.sin u ≤ u` and `u - u^3/6 ≤ Real.sin u` and `(2/π) u ≤ Real.sin u` on `(0, π/2)`.
        have hsin_le : Real.sin (Real.pi * t) ≤ Real.pi * t := Real.sin_le hu_pos.le
        have hsin_ge : Real.pi * t - (Real.pi * t) ^ 3 / 6 ≤ Real.sin (Real.pi * t) := by
          -- Elementary: `f(u) = sin u - u + u^3 / 6` has `f(0) = 0`, `f'(u) = cos u - 1 + u^2 / 2 ≥ 0`.
          have hcos_ge : ∀ u : ℝ, 0 ≤ u → 1 - u ^ 2 / 2 ≤ Real.cos u := by
            intro u hu
            -- `g(u) = cos u - 1 + u^2/2` has `g'(u) = -sin u + u ≥ 0`.
            let g : ℝ → ℝ := fun x => Real.cos x - 1 + x ^ 2 / 2
            have hg : MonotoneOn g (Set.Ici 0) := by
              refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ ?_
              · exact (Real.continuous_cos.sub continuous_const |>.add ((continuous_id.pow 2).div_const 2)).continuousOn
              · exact ((Real.differentiable_cos.sub (differentiable_const 1)).add
                  ((differentiable_id.pow 2).div_const 2)).differentiableOn
              · intro x hx
                have hd : HasDerivAt g (-Real.sin x + x) x := by
                  have h1 := ((Real.hasDerivAt_cos x).sub_const 1).add
                    (((hasDerivAt_id' x).pow 2).div_const 2)
                  convert h1 using 1; ring
                rw [hd.deriv]
                linarith [Real.sin_le (interior_subset hx)]
            have := hg (le_rfl : (0 : ℝ) ∈ Set.Ici 0) hu hu
            simp only [g, Real.cos_zero] at this; linarith
          let f : ℝ → ℝ := fun x => Real.sin x - x + x ^ 3 / 6
          have hf : MonotoneOn f (Set.Ici 0) := by
            refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ ?_
            · exact ((Real.continuous_sin.sub continuous_id).add ((continuous_id.pow 3).div_const 6)).continuousOn
            · exact (((Real.differentiable_sin.sub differentiable_id).add
                ((differentiable_id.pow 3).div_const 6))).differentiableOn
            · intro x hx
              have hd : HasDerivAt f (Real.cos x - 1 + x ^ 2 / 2) x := by
                have h1 := ((Real.hasDerivAt_sin x).sub (hasDerivAt_id' x)).add
                  (((hasDerivAt_id' x).pow 3).div_const 6)
                convert h1 using 1; ring
              rw [hd.deriv]
              linarith [hcos_ge x (interior_subset hx)]
          have := hf (le_rfl : (0 : ℝ) ∈ Set.Ici 0) hu_pos.le hu_pos.le
          simp only [f, Real.sin_zero] at this; linarith
        have hsin_half : Real.pi * t / 2 ≤ Real.sin (Real.pi * t) := by
          have hpi_sq : (Real.pi * t) ^ 2 ≤ 3 := by
            have hpi_lt : Real.pi < 3.2 := lt_trans Real.pi_lt_d2 (by norm_num)
            have h1 : Real.pi * t < 1.6 := by nlinarith [ht.2]
            nlinarith [hu_pos]
          nlinarith
        have hdiff_eq : 1 / t - Real.pi / Real.sin (Real.pi * t) =
            -(Real.pi * t - Real.sin (Real.pi * t)) / (t * Real.sin (Real.pi * t)) := by
          set sn := Real.sin (Real.pi * t)
          field_simp [ht_pos.ne', hsin_pos.ne']; ring
        rw [hdiff_eq, abs_div, abs_neg, abs_of_nonneg (by linarith),
            abs_of_pos (mul_pos ht_pos hsin_pos), div_le_iff₀ (mul_pos ht_pos hsin_pos)]
        have h1 : Real.pi * t - Real.sin (Real.pi * t) ≤ (Real.pi * t) ^ 3 / 6 := by linarith
        have h2 : Real.pi ^ 2 * t * (t * (Real.pi * t / 2)) ≤ Real.pi ^ 2 * t * (t * Real.sin (Real.pi * t)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsin_half ht_pos.le) (by positivity)
        nlinarith [pow_pos Real.pi_pos 3, pow_pos ht_pos 3]
      refine squeeze_zero_norm' ?_ (show Tendsto (fun t : ℝ => Real.pi ^ 2 * t) (𝓝[>] 0) (𝓝 0) by
        have h0 : Tendsto (fun t : ℝ => t) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
          (tendsto_id (x := 𝓝 (0 : ℝ))).mono_left nhdsWithin_le_nhds
        simpa using h0.const_mul (Real.pi ^ 2))
      filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with t ht
      exact hbound t ht
    have hcomp := (Complex.continuous_ofReal.tendsto 0).comp hreal
    rw [Complex.ofReal_zero] at hcomp
    refine hcomp.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t _
    simp [Complex.ofReal_sin]
  have h1 : Tendsto (fun t : ℝ => ellDeriv (t : ℂ)) (𝓝[>] (0 : ℝ)) (𝓝 (ellDeriv 0)) :=
    hcont.tendsto.comp (by simpa using (Complex.continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds)
  have h2 : Tendsto (fun t : ℝ => ellDeriv (t : ℂ)) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    have hinv : Tendsto (fun t : ℝ => (1 : ℂ) / (1 - (t : ℂ))) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
      have hc : ContinuousAt (fun t : ℝ => (1 : ℂ) / (1 - (t : ℂ))) 0 :=
        continuousAt_const.div (continuousAt_const.sub Complex.continuous_ofReal.continuousAt) (by norm_num)
      simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
    have hsum := hlim_sin.add hinv
    rw [zero_add] at hsum
    refine hsum.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with t ht
    have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.1.ne'
    have ht1 : (t : ℂ) ≠ 1 := by intro h; have := congrArg Complex.re h; simp at this; linarith [ht.2]
    have htu : (t : ℂ) ∈ U_strip := by
      constructor <;> simp <;> linarith [ht.1, ht.2]
    rw [ellDeriv_eq htu ht0 ht1]
    ring
  exact tendsto_nhds_unique h1 h2

lemma ellDeriv_one : ellDeriv 1 = 1 := by
  have h := ellDeriv_reflect (w := 0) (by simp [U_strip])
  simpa [ellDeriv_zero] using h

lemma deriv_Z_zero : deriv Z 0 = (pCrit : ℂ) := by
  have h : deriv Z 0 / Z 0 = 1 := ellDeriv_zero
  rw [Z_zero] at h
  have hp : (pCrit : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr pCrit_ne_zero
  rwa [div_eq_one_iff_eq hp] at h

lemma deriv_Z_one : deriv Z 1 = (T : ℂ) := by
  have h : deriv Z 1 / Z 1 = 1 := ellDeriv_one
  rw [Z_one] at h
  have hT : (T : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr T_ne_zero
  rwa [div_eq_one_iff_eq hT] at h

/-! ### 3. Holomorphicity of `D`, `D'(w) = w ℓ'(w) = P(w) Z'(w)`, and `exp(D(w) - D(1 - w)) = Z(w)` -/

lemma D_zero : D 0 = 0 := by simp [D]

lemma ray_mem_U_strip {w : ℂ} (hw : w ∈ U_strip) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (t : ℂ) * w ∈ U_strip := by
  have h0 : (0 : ℂ) ∈ U_strip := by simp [U_strip]
  have hconv := convex_U_strip h0 hw (sub_nonneg.mpr ht1) ht0 (by ring)
  simpa [Complex.real_smul] using hconv

lemma D_conj {w : ℂ} (hw : w ∈ U_strip) : D (starRingEnd ℂ w) = starRingEnd ℂ (D w) := by
  unfold D
  have hcont : ContinuousOn (fun t : ℝ => ((t : ℂ) * w) * ellDeriv ((t : ℂ) * w) * w) (Set.Icc 0 1) := by
    refine (((Complex.continuous_ofReal.mul continuous_const).continuousOn).mul ?_).mul continuousOn_const
    refine ellDeriv_differentiableOn.continuousOn.comp
      (Complex.continuous_ofReal.mul continuous_const).continuousOn ?_
    intro t ht; exact ray_mem_U_strip hw ht.1 ht.2
  have hint : IntervalIntegrable (fun t : ℝ => ((t : ℂ) * w) * ellDeriv ((t : ℂ) * w) * w) volume 0 1 := by
    rw [← Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] at hcont
    exact hcont.intervalIntegrable
  have hcomm := Complex.conjCLE.toContinuousLinearMap.intervalIntegral_comp_comm hint
  change (∫ t : ℝ in (0 : ℝ)..1, ((t : ℂ) * starRingEnd ℂ w) *
      ellDeriv ((t : ℂ) * starRingEnd ℂ w) * starRingEnd ℂ w) =
    Complex.conjCLE.toContinuousLinearMap (∫ t : ℝ in (0 : ℝ)..1, ((t : ℂ) * w) * ellDeriv ((t : ℂ) * w) * w)
  rw [← hcomm]
  refine intervalIntegral.integral_congr fun t ht => ?_
  rw [Set.uIcc_of_le zero_le_one] at ht
  have htw : (t : ℂ) * w ∈ U_strip := ray_mem_U_strip hw ht.1 ht.2
  change ((t : ℂ) * starRingEnd ℂ w) * ellDeriv ((t : ℂ) * starRingEnd ℂ w) * starRingEnd ℂ w =
    starRingEnd ℂ (((t : ℂ) * w) * ellDeriv ((t : ℂ) * w) * w)
  rw [map_mul, map_mul, map_mul, Complex.conj_ofReal, ← ellDeriv_conj htw, map_mul, Complex.conj_ofReal]

/-- Fundamental derivative identity `D'(w) = w * ℓ'(w)` for all `w ∈ U_strip` (eq. (13)),
proved via differentiation under the integral sign along `[0, 1]` and FTC (`∂_w (g(tw) w) = ∂_t (t g(tw))`). -/
theorem hasDerivAt_D {w : ℂ} (hw : w ∈ U_strip) :
    HasDerivAt D (w * ellDeriv w) w := by
  let g : ℂ → ℂ := fun v => v * ellDeriv v
  have hg_diff : DifferentiableOn ℂ g U_strip :=
    differentiableOn_id.mul ellDeriv_differentiableOn
  have hg'_diff : DifferentiableOn ℂ (deriv g) U_strip :=
    hg_diff.deriv isOpen_U_strip
  -- Choose `ε > 0` so that the closed tube `{t * ζ | t ∈ [0, 1], ζ ∈ closedBall w ε}` lies inside `U_strip`.
  set ε : ℝ := min ((w.re + 1) / 3) ((2 - w.re) / 3)
  have hε : 0 < ε := lt_min (by linarith [hw.1]) (by linarith [hw.2])
  have htube : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ ζ ∈ Metric.closedBall w ε, (t : ℂ) * ζ ∈ U_strip := by
    intro t ht ζ hζ
    have hre : |ζ.re - w.re| ≤ ε := by
      calc |ζ.re - w.re| = |(ζ - w).re| := by rw [Complex.sub_re]
        _ ≤ ‖ζ - w‖ := Complex.abs_re_le_norm _
        _ ≤ ε := by rw [← dist_eq_norm]; exact Metric.mem_closedBall.mp hζ
    have hζ_mem : ζ ∈ U_strip := by
      have hlo : -1 < ζ.re := by linarith [(abs_le.mp hre).1, min_le_left ((w.re + 1) / 3) ((2 - w.re) / 3)]
      have hhi : ζ.re < 2 := by linarith [(abs_le.mp hre).2, min_le_right ((w.re + 1) / 3) ((2 - w.re) / 3)]
      exact ⟨hlo, hhi⟩
    exact ray_mem_U_strip hζ_mem ht.1 ht.2
  -- Uniform bound `M` on `‖deriv g (t * ζ) * (t * ζ) + g (t * ζ)‖` over compact `[0, 1] × closedBall w ε`.
  have hcomp_prod : IsCompact ((Set.Icc (0 : ℝ) 1) ×ˢ Metric.closedBall w ε) :=
    isCompact_Icc.prod (isCompact_closedBall w ε)
  let F' : ℝ × ℂ → ℂ := fun p => deriv g ((p.1 : ℂ) * p.2) * ((p.1 : ℂ) * p.2) + g ((p.1 : ℂ) * p.2)
  have hF'_cont : ContinuousOn F' ((Set.Icc (0 : ℝ) 1) ×ˢ Metric.closedBall w ε) := by
    have hmul : ContinuousOn (fun p : ℝ × ℂ => (p.1 : ℂ) * p.2)
        ((Set.Icc (0 : ℝ) 1) ×ˢ Metric.closedBall w ε) :=
      ((Complex.continuous_ofReal.comp continuous_fst).mul continuous_snd).continuousOn
    have hmaps : MapsTo (fun p : ℝ × ℂ => (p.1 : ℂ) * p.2)
        ((Set.Icc (0 : ℝ) 1) ×ˢ Metric.closedBall w ε) U_strip :=
      fun p hp => htube p.1 hp.1 p.2 hp.2
    exact ((hg'_diff.continuousOn.comp hmul hmaps).mul hmul).add
      (hg_diff.continuousOn.comp hmul hmaps)
  rcases hcomp_prod.exists_bound_of_continuousOn hF'_cont with ⟨M, hM⟩
  -- Differentiate `D(ζ) = ∫ t in 0..1, g(t * ζ) * ζ` at `ζ = w`.
  have hhas_int : HasDerivAt D (∫ t : ℝ in (0 : ℝ)..1,
      (deriv g ((t : ℂ) * w) * ((t : ℂ) * w) + g ((t : ℂ) * w))) w := by
    have hball : Metric.ball w ε ∈ 𝓝 w := Metric.ball_mem_nhds w hε
    refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (𝕜 := ℂ)
      (F := fun ζ (t : ℝ) => g ((t : ℂ) * ζ) * ζ)
      (F' := fun ζ (t : ℝ) => deriv g ((t : ℂ) * ζ) * ((t : ℂ) * ζ) + g ((t : ℂ) * ζ))
      (bound := fun _ => max M 0) hball ?_ ?_ ?_ ?_ ?_ ?_).2
    · filter_upwards [hball] with ζ hζ
      refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_uIoc
      have hcont : ContinuousOn (fun t : ℝ => g ((t : ℂ) * ζ) * ζ) (Set.Icc 0 1) := by
        refine (hg_diff.continuousOn.comp (Complex.continuous_ofReal.mul continuous_const).continuousOn ?_).mul
          continuousOn_const
        intro t ht; exact htube t ht ζ (Metric.ball_subset_closedBall hζ)
      exact hcont.mono (by rw [Set.uIoc_of_le zero_le_one]; exact Set.Ioc_subset_Icc_self)
    · refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le zero_le_one]
      refine (hg_diff.continuousOn.comp (Complex.continuous_ofReal.mul continuous_const).continuousOn ?_).mul
        continuousOn_const
      intro t ht; exact htube t ht w (Metric.mem_closedBall_self hε.le)
    · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_uIoc
      have hcont : ContinuousOn (fun t : ℝ => deriv g ((t : ℂ) * w) * ((t : ℂ) * w) + g ((t : ℂ) * w))
          (Set.Icc 0 1) := by
        have hmaps : MapsTo (fun t : ℝ => (t : ℂ) * w) (Set.Icc 0 1) U_strip :=
          fun t ht => htube t ht w (Metric.mem_closedBall_self hε.le)
        exact ((hg'_diff.continuousOn.comp (Complex.continuous_ofReal.mul continuous_const).continuousOn hmaps).mul
          (Complex.continuous_ofReal.mul continuous_const).continuousOn).add
          (hg_diff.continuousOn.comp (Complex.continuous_ofReal.mul continuous_const).continuousOn hmaps)
      exact hcont.mono (by rw [Set.uIoc_of_le zero_le_one]; exact Set.Ioc_subset_Icc_self)
    · refine Eventually.of_forall fun t ht ζ hζ => ?_
      rw [Set.uIoc_of_le zero_le_one] at ht
      exact le_trans (hM (t, ζ) ⟨Set.Ioc_subset_Icc_self ht, Metric.ball_subset_closedBall hζ⟩)
        (le_max_left M 0)
    · exact intervalIntegrable_const
    · refine Eventually.of_forall fun t ht ζ hζ => ?_
      rw [Set.uIoc_of_le zero_le_one] at ht
      have hmem : (t : ℂ) * ζ ∈ U_strip := htube t (Set.Ioc_subset_Icc_self ht) ζ (Metric.ball_subset_closedBall hζ)
      have hgd : HasDerivAt g (deriv g ((t : ℂ) * ζ)) ((t : ℂ) * ζ) :=
        (hg_diff.differentiableAt (isOpen_U_strip.mem_nhds hmem)).hasDerivAt
      have hcomp : HasDerivAt (fun z : ℂ => g ((t : ℂ) * z)) (deriv g ((t : ℂ) * ζ) * (t : ℂ)) ζ := by
        have hm : HasDerivAt (fun z : ℂ => (t : ℂ) * z) (t : ℂ) ζ := by
          simpa using (hasDerivAt_id' ζ).const_mul (t : ℂ)
        exact hgd.comp ζ hm
      have hprod : HasDerivAt (fun z : ℂ => g ((t : ℂ) * z) * z)
          (deriv g ((t : ℂ) * ζ) * (t : ℂ) * ζ + g ((t : ℂ) * ζ) * 1) ζ :=
        hcomp.mul (hasDerivAt_id' ζ)
      convert hprod using 1
      ring
  -- Evaluate the integral by FTC using antiderivative `t ↦ t * g(t * w)`!
  have hftc : (∫ t : ℝ in (0 : ℝ)..1,
      (deriv g ((t : ℂ) * w) * ((t : ℂ) * w) + g ((t : ℂ) * w))) = g w := by
    have hder : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun s : ℝ => (s : ℂ) * g ((s : ℂ) * w))
          (deriv g ((t : ℂ) * w) * ((t : ℂ) * w) + g ((t : ℂ) * w)) t := by
      intro t ht
      rw [Set.uIcc_of_le zero_le_one] at ht
      have hmem : (t : ℂ) * w ∈ U_strip := ray_mem_U_strip hw ht.1 ht.2
      have hgd : HasDerivAt g (deriv g ((t : ℂ) * w)) ((t : ℂ) * w) :=
        (hg_diff.differentiableAt (isOpen_U_strip.mem_nhds hmem)).hasDerivAt
      have h1 : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 t := Complex.ofRealCLM.hasDerivAt
      have h2 : HasDerivAt (fun s : ℝ => (s : ℂ) * w) w t := by
        simpa using h1.mul_const w
      have h3 : HasDerivAt (fun s : ℝ => g ((s : ℂ) * w)) (deriv g ((t : ℂ) * w) * w) t := by
        have hs := hgd.scomp t h2
        rw [smul_eq_mul, mul_comm] at hs
        exact hs
      have hprod : HasDerivAt (fun s : ℝ => (s : ℂ) * g ((s : ℂ) * w))
          (1 * g ((t : ℂ) * w) + (t : ℂ) * (deriv g ((t : ℂ) * w) * w)) t :=
        h1.mul h3
      convert hprod using 1
      ring
    have hint_ftc : IntervalIntegrable (fun t : ℝ =>
        deriv g ((t : ℂ) * w) * ((t : ℂ) * w) + g ((t : ℂ) * w)) volume 0 1 := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le zero_le_one]
      have hmaps : MapsTo (fun t : ℝ => (t : ℂ) * w) (Set.Icc 0 1) U_strip :=
        fun t ht => ray_mem_U_strip hw ht.1 ht.2
      exact ((hg'_diff.continuousOn.comp (Complex.continuous_ofReal.mul continuous_const).continuousOn hmaps).mul
        (Complex.continuous_ofReal.mul continuous_const).continuousOn).add
        (hg_diff.continuousOn.comp (Complex.continuous_ofReal.mul continuous_const).continuousOn hmaps)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder hint_ftc]
    simp
  rwa [hftc] at hhas_int

lemma hasDerivAt_D_eq_P_mul_derivZ {w : ℂ} (hw : w ∈ U_strip) :
    HasDerivAt D (P w * deriv Z w) w := by
  have h := hasDerivAt_D hw
  convert h using 1
  unfold ellDeriv
  rw [P_eq_div_Z hw]
  ring

lemma D_differentiableOn : DifferentiableOn ℂ D U_strip :=
  fun _ hw => (hasDerivAt_D hw).differentiableAt.differentiableWithinAt

lemma D_differentiableAt {w : ℂ} (hw : w ∈ U_strip) : DifferentiableAt ℂ D w :=
  (hasDerivAt_D hw).differentiableAt

/-- Reflection identity (eq. (14) in exponential form, avoiding all branch cuts!):
`exp(D(w) - D(1 - w)) = Z(w)` for all `w ∈ U_strip`. -/
theorem exp_D_sub_D_one_sub {w : ℂ} (hw : w ∈ U_strip) :
    Complex.exp (D w - D (1 - w)) = Z w := by
  let H : ℂ → ℂ := fun ζ => Z ζ * Complex.exp (-(D ζ - D (1 - ζ)))
  have hH_deriv : ∀ ζ ∈ U_strip, HasDerivAt H 0 ζ := by
    intro ζ hζ
    have hZ := (Z_differentiableAt hζ).hasDerivAt
    have hD1 := hasDerivAt_D hζ
    have hD2 : HasDerivAt (fun z : ℂ => D (1 - z)) (-(1 - ζ) * ellDeriv (1 - ζ)) ζ := by
      have hsub : HasDerivAt (fun z : ℂ => (1 : ℂ) - z) (-1) ζ := by
        simpa using (hasDerivAt_id' ζ).const_sub (1 : ℂ)
      have hc : HasDerivAt (fun z : ℂ => D (1 - z)) ((1 - ζ) * ellDeriv (1 - ζ) * (-1)) ζ :=
        (hasDerivAt_D (U_strip_one_sub hζ)).comp ζ hsub
      convert hc using 1; ring
    have hdiff : HasDerivAt (fun z : ℂ => D z - D (1 - z)) (ellDeriv ζ) ζ := by
      have h := hD1.sub hD2
      convert h using 1
      rw [ellDeriv_reflect hζ]; ring
    have hexp : HasDerivAt (fun z : ℂ => Complex.exp (-(D z - D (1 - z))))
        (Complex.exp (-(D ζ - D (1 - ζ))) * (-ellDeriv ζ)) ζ := by
      simpa using hdiff.neg.cexp
    have hmul := hZ.mul hexp
    convert hmul using 1
    unfold ellDeriv
    have hne := Z_ne_zero hζ
    field_simp [hne]
    ring
  have hH_const : H w = H ((1 / 2 : ℝ) : ℂ) := by
    have hhalf : ((1 / 2 : ℝ) : ℂ) ∈ U_strip := by simp [U_strip]; norm_num
    exact convex_U_strip.is_const_of_fderivWithin_eq_zero
      (fun ζ hζ => (hH_deriv ζ hζ).differentiableAt.differentiableWithinAt)
      (fun ζ hζ => by
        rw [fderivWithin_of_isOpen isOpen_U_strip hζ, (hH_deriv ζ hζ).hasFDerivAt.fderiv]
        ext; simp)
      hw hhalf
  have hH_half : H ((1 / 2 : ℝ) : ℂ) = 1 := by
    simp only [H, Z_half, one_mul]
    have hsub : (1 : ℂ) - ((1 / 2 : ℝ) : ℂ) = ((1 / 2 : ℝ) : ℂ) := by push_cast; ring
    rw [hsub, sub_self, neg_zero, Complex.exp_zero]
  rw [hH_half] at hH_const
  simp only [H] at hH_const
  have hexp_ne : Complex.exp (-(D w - D (1 - w))) ≠ 0 := Complex.exp_ne_zero _
  calc
    Complex.exp (D w - D (1 - w))
        = (Z w * Complex.exp (-(D w - D (1 - w)))) * Complex.exp (D w - D (1 - w)) := by
          rw [hH_const, one_mul]
    _ = Z w * (Complex.exp (-(D w - D (1 - w))) * Complex.exp (D w - D (1 - w))) := by ring
    _ = Z w := by rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]

lemma D_ofReal_im {x : ℝ} (hx1 : -1 < x) (hx2 : x < 2) : (D (x : ℂ)).im = 0 := by
  have hx : (x : ℂ) ∈ U_strip := ⟨by simpa using hx1, by simpa using hx2⟩
  have hc := D_conj hx
  rw [Complex.conj_ofReal] at hc
  have him := congrArg Complex.im hc
  simp only [Complex.conj_im] at him
  linarith

lemma D_one : D 1 = (Real.log T : ℂ) := by
  have h1 : (1 : ℂ) ∈ U_strip := by simp [U_strip]
  have hexp := exp_D_sub_D_one_sub h1
  rw [sub_self, D_zero, sub_zero, Z_one] at hexp
  have him : (D 1).im = 0 := by
    have := D_ofReal_im (x := 1) (by norm_num) (by norm_num)
    simpa using this
  have hD1_eq : D 1 = ((D 1).re : ℂ) := by
    apply Complex.ext <;> simp [him]
  rw [hD1_eq, ← Complex.ofReal_exp] at hexp
  have hre := congrArg Complex.re hexp
  simp only [ofReal_re] at hre
  have hlog : (D 1).re = Real.log T := by
    rw [← hre, Real.log_exp]
  rw [hD1_eq, hlog]

/-! ### 4. Boundary moduli (Section 3.1) -/

/-- Right-edge modulus function `A(y) = tanh(T y) / y` with `A(0) = T`. -/
def A_edge (y : ℝ) : ℝ :=
  if y = 0 then T else Real.tanh (T * y) / y

lemma A_edge_zero : A_edge 0 = T := by simp [A_edge]

lemma A_edge_neg (y : ℝ) : A_edge (-y) = A_edge y := by
  unfold A_edge
  by_cases hy : y = 0
  · subst hy; simp
  · simp [hy, Real.tanh_neg, neg_div_neg_eq]

private lemma real_sinh_pos_of_pos {x : ℝ} (hx : 0 < x) : 0 < Real.sinh x := by
  rw [Real.sinh_eq]
  have : Real.exp (-x) < Real.exp x := Real.exp_lt_exp.mpr (by linarith)
  linarith

private lemma real_sinh_neg_of_neg {x : ℝ} (hx : x < 0) : Real.sinh x < 0 := by
  have h := real_sinh_pos_of_pos (neg_pos.mpr hx)
  rw [Real.sinh_neg] at h; linarith

private lemma real_sinh_nonneg_of_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ Real.sinh x := by
  rcases eq_or_lt_of_le hx with rfl | hp
  · simp
  · exact (real_sinh_pos_of_pos hp).le

lemma A_edge_pos (y : ℝ) : 0 < A_edge y := by
  unfold A_edge
  split_ifs with hy
  · exact T_pos
  · rcases lt_or_gt_of_ne hy with hneg | hpos
    · have ht : Real.tanh (T * y) < 0 := by
        rw [Real.tanh_eq_sinh_div_cosh]
        exact div_neg_of_neg_of_pos (real_sinh_neg_of_neg (mul_neg_of_pos_of_neg T_pos hneg))
          (Real.cosh_pos _)
      exact div_pos_of_neg_of_neg ht hneg
    · have ht : 0 < Real.tanh (T * y) := by
        rw [Real.tanh_eq_sinh_div_cosh]
        exact div_pos (real_sinh_pos_of_pos (mul_pos T_pos hpos)) (Real.cosh_pos _)
      exact div_pos ht hpos

lemma A_edge_le_T (y : ℝ) : A_edge y ≤ T := by
  unfold A_edge
  split_ifs with hy
  · exact le_rfl
  · wlog hy_pos : 0 < y generalizing y
    · have hy_neg : y < 0 := lt_of_le_of_ne (le_of_not_gt hy_pos) hy
      have h := this (-y) (neg_ne_zero.mpr hy) (neg_pos.mpr hy_neg)
      simpa [Real.tanh_neg, neg_div_neg_eq] using h
    · rw [div_le_iff₀ hy_pos]
      -- `tanh u ≤ u` for `u ≥ 0` since `sinh u ≤ u * cosh u` (`f(u) = u cosh u - sinh u`, `f'(u) = u sinh u ≥ 0`).
      have htanh_le : ∀ u : ℝ, 0 ≤ u → Real.tanh u ≤ u := by
        intro u hu
        rw [Real.tanh_eq_sinh_div_cosh, div_le_iff₀ (Real.cosh_pos u)]
        let f : ℝ → ℝ := fun x => x * Real.cosh x - Real.sinh x
        have hf : MonotoneOn f (Set.Ici 0) := by
          refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ ?_
          · exact ((continuous_id.mul Real.continuous_cosh).sub Real.continuous_sinh).continuousOn
          · exact ((differentiable_id.mul Real.differentiable_cosh).sub Real.differentiable_sinh).differentiableOn
          · intro x hx
            have hd : HasDerivAt f (x * Real.sinh x) x := by
              have h1 := ((hasDerivAt_id' x).mul (Real.hasDerivAt_cosh x)).sub (Real.hasDerivAt_sinh x)
              convert h1 using 1; ring
            rw [hd.deriv]
            exact mul_nonneg (interior_subset hx) (real_sinh_nonneg_of_nonneg (interior_subset hx))
        have := hf (le_rfl : (0 : ℝ) ∈ Set.Ici 0) hu hu
        simp only [f, zero_mul, Real.sinh_zero, sub_zero] at this
        linarith
      exact htanh_le (T * y) (mul_nonneg T_pos.le hy_pos.le)

/-- Right-edge formula (eq. (15)): `Z(1 + iy) = A(y) * (1 + iy)`. -/
theorem Z_right (y : ℝ) : Z (1 + (y : ℂ) * I) = (A_edge y : ℂ) * (1 + (y : ℂ) * I) := by
  by_cases hy : y = 0
  · subst hy; simp [Z_one, A_edge_zero]
  · have hw0 : (1 : ℂ) + (y : ℂ) * I ≠ 0 := by
      intro h; have := congrArg Complex.re h; simp at this
    have hw1 : (1 : ℂ) + (y : ℂ) * I ≠ 1 := by
      intro h; have := congrArg Complex.im h; simp at this; exact hy this
    rw [Z_eq_cot hw0 hw1]
    have hcos : Complex.cos ((T : ℂ) * (1 + (y : ℂ) * I)) = -Complex.sin ((T : ℂ) * ((y : ℂ) * I)) := by
      have : (T : ℂ) * (1 + (y : ℂ) * I) = (T : ℂ) * ((y : ℂ) * I) + (Real.pi : ℂ) / 2 := by
        unfold T; push_cast; ring
      rw [this, Complex.cos_add_pi_div_two]
    have hsin : Complex.sin ((T : ℂ) * (1 + (y : ℂ) * I)) = Complex.cos ((T : ℂ) * ((y : ℂ) * I)) := by
      have : (T : ℂ) * (1 + (y : ℂ) * I) = (T : ℂ) * ((y : ℂ) * I) + (Real.pi : ℂ) / 2 := by
        unfold T; push_cast; ring
      rw [this, Complex.sin_add_pi_div_two]
    rw [hcos, hsin, show (T : ℂ) * ((y : ℂ) * I) = ((T * y : ℝ) : ℂ) * I by push_cast; ring]
    rw [Complex.sin_mul_I, Complex.cos_mul_I, ← Complex.ofReal_sinh, ← Complex.ofReal_cosh]
    unfold A_edge
    rw [ite_eq_right (fun h => absurd h hy), Real.tanh_eq_sinh_div_cosh]
    have hcosh : (Real.cosh (T * y) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.cosh_pos _).ne'
    have hyc : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy
    have hsub : (1 : ℂ) - (1 + (y : ℂ) * I) = -((y : ℂ) * I) := by ring
    rw [hsub]
    push_cast
    field_simp [hcosh, hyc, I_ne_zero]

/-- Left-edge formula (eq. (16)): `Z(iy) = (1 / (A(y) (1 + y^2))) * (1 + iy)`. -/
theorem Z_left (y : ℝ) :
    Z ((y : ℂ) * I) = ((1 / (A_edge y * (1 + y ^ 2)) : ℝ) : ℂ) * (1 + (y : ℂ) * I) := by
  have hrec := Z_recip ((y : ℂ) * I)
  have h1 : (1 : ℂ) - (y : ℂ) * I = 1 + ((-y : ℝ) : ℂ) * I := by push_cast; ring
  rw [h1, Z_right (-y), A_edge_neg] at hrec
  have hA : (A_edge y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (A_edge_pos y).ne'
  have h1my : (1 : ℂ) - (y : ℂ) * I ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this
  have hsq : (1 + (y : ℂ) * I) * (1 - (y : ℂ) * I) = 1 + (y : ℂ) ^ 2 := by
    ring_nf; simp [I_sq]
  have hinv := congrArg Inv.inv hrec
  rw [inv_inv] at hinv
  rw [← hinv]
  have h1m : (1 : ℂ) + ((-y : ℝ) : ℂ) * I = 1 - (y : ℂ) * I := by push_cast; ring
  rw [h1m]
  push_cast
  have h1y2 : (1 + (y : ℂ) ^ 2) ≠ 0 := by
    exact_mod_cast (by positivity : (0 : ℝ) < 1 + y ^ 2).ne'
  field_simp [hA, h1my, h1y2]
  linear_combination -hsq

/-- Right-edge real part of `D` (eq. (17a)): `Re D(1 + iy) = log A(y)`. -/
theorem re_D_right (y : ℝ) : (D (1 + (y : ℂ) * I)).re = Real.log (A_edge y) := by
  let f : ℝ → ℝ := fun t => (D (1 + (t : ℂ) * I)).re - Real.log (A_edge t)
  have hf0 : f 0 = 0 := by
    simp only [f, ofReal_zero, zero_mul, add_zero, D_one, ofReal_re, A_edge_zero, sub_self]
  have hf_even : ∀ t : ℝ, f (-t) = f t := by
    intro t
    simp only [f, A_edge_neg]
    have hconj : (1 : ℂ) + ((-t : ℝ) : ℂ) * I = starRingEnd ℂ (1 + (t : ℂ) * I) := by
      apply Complex.ext <;> simp
    rw [hconj, D_conj (by simp [U_strip]), Complex.conj_re]
  have hpos_zero : ∀ t : ℝ, 0 ≤ t → f t = 0 := by
    intro t ht
    have hline_cont : Continuous (fun s : ℝ => (1 : ℂ) + (s : ℂ) * I) :=
      continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
    have hcont_A : Continuous A_edge := by
      have hA_eq : A_edge = fun s : ℝ => (Z (1 + (s : ℂ) * I)).re := by
        ext s; rw [Z_right s]; simp
      rw [hA_eq]
      refine Complex.continuous_re.comp (continuous_iff_continuousAt.mpr fun s => ?_)
      have hs : (1 : ℂ) + (s : ℂ) * I ∈ U_strip := by simp [U_strip]
      exact ContinuousAt.comp (g := Z) (f := fun u : ℝ => (1 : ℂ) + (u : ℂ) * I)
        (Z_differentiableAt hs).continuousAt hline_cont.continuousAt
    have hf_cont : Continuous f := by
      have hD_cont : Continuous (fun s : ℝ => (D (1 + (s : ℂ) * I)).re) := by
        refine Complex.continuous_re.comp (continuous_iff_continuousAt.mpr fun s => ?_)
        have hs : (1 : ℂ) + (s : ℂ) * I ∈ U_strip := by simp [U_strip]
        exact ContinuousAt.comp (g := D) (f := fun u : ℝ => (1 : ℂ) + (u : ℂ) * I)
          (D_differentiableAt hs).continuousAt hline_cont.continuousAt
      exact hD_cont.sub (hcont_A.log fun s => (A_edge_pos s).ne')
    have hf_deriv : ∀ s ∈ Set.Ioi (0 : ℝ), HasDerivAt f 0 s := by
      intro s hs
      have hs_ne : s ≠ 0 := ne_of_gt hs
      have hmem : (1 : ℂ) + (s : ℂ) * I ∈ U_strip := by simp [U_strip]
      have hA_deriv : HasDerivAt A_edge
          ((T * s / Real.cosh (T * s) ^ 2 - Real.tanh (T * s)) / s ^ 2) s := by
        have heq : A_edge =ᶠ[𝓝 s] fun u : ℝ => Real.tanh (T * u) / u := by
          filter_upwards [isOpen_Ioi.mem_nhds hs] with u hu
          unfold A_edge; rw [ite_eq_right (fun h => absurd h (ne_of_gt hu))]
        have htanh : HasDerivAt (fun u : ℝ => Real.tanh (T * u)) (T / Real.cosh (T * s) ^ 2) s := by
          have h1 : HasDerivAt (fun u : ℝ => T * u) T s := by
            simpa using (hasDerivAt_id' s).const_mul T
          have h2 : HasDerivAt Real.tanh (1 / Real.cosh (T * s) ^ 2) (T * s) := by
            have hsinh := Real.hasDerivAt_sinh (T * s)
            have hcosh := Real.hasDerivAt_cosh (T * s)
            have hd := hsinh.div hcosh (Real.cosh_pos _).ne'
            have hfun : Real.sinh / Real.cosh = Real.tanh :=
              funext fun x => (Real.tanh_eq_sinh_div_cosh x).symm
            rw [hfun] at hd
            convert hd using 1
            have hcs := Real.cosh_sq_sub_sinh_sq (T * s)
            linear_combination -hcs / Real.cosh (T * s) ^ 2
          have hc : HasDerivAt (fun u : ℝ => Real.tanh (T * u)) (1 / Real.cosh (T * s) ^ 2 * T) s :=
            h2.comp s h1
          convert hc using 1; ring
        have hd := (htanh.div (hasDerivAt_id' s) hs_ne).congr_of_eventuallyEq heq
        convert hd using 1; ring
      set A' := (T * s / Real.cosh (T * s) ^ 2 - Real.tanh (T * s)) / s ^ 2
      have hZ_line1 : HasDerivAt (fun u : ℝ => Z (1 + (u : ℂ) * I)) (deriv Z (1 + (s : ℂ) * I) * I) s := by
        have h1 : HasDerivAt (fun u : ℝ => (1 : ℂ) + (u : ℂ) * I) I s := by
          have := (Complex.ofRealCLM.hasDerivAt (x := s)).mul_const I
          simpa using this.const_add (1 : ℂ)
        have hsc := (Z_differentiableAt hmem).hasDerivAt.scomp s h1
        rw [smul_eq_mul, mul_comm] at hsc
        exact hsc
      have hZ_line2 : HasDerivAt (fun u : ℝ => (A_edge u : ℂ) * (1 + (u : ℂ) * I))
          ((A' : ℂ) * (1 + (s : ℂ) * I) + (A_edge s : ℂ) * I) s := by
        have h1 : HasDerivAt (fun u : ℝ => (A_edge u : ℂ)) (A' : ℂ) s := hA_deriv.ofReal_comp
        have h2 : HasDerivAt (fun u : ℝ => (1 : ℂ) + (u : ℂ) * I) I s := by
          have := (Complex.ofRealCLM.hasDerivAt (x := s)).mul_const I
          simpa using this.const_add (1 : ℂ)
        exact h1.mul h2
      have hZ_fun : (fun u : ℝ => Z (1 + (u : ℂ) * I)) = (fun u : ℝ => (A_edge u : ℂ) * (1 + (u : ℂ) * I)) :=
        funext Z_right
      rw [hZ_fun] at hZ_line1
      have hZ' : deriv Z (1 + (s : ℂ) * I) * I = (A' : ℂ) * (1 + (s : ℂ) * I) + (A_edge s : ℂ) * I :=
        hZ_line1.unique hZ_line2
      have hD_line : HasDerivAt (fun u : ℝ => D (1 + (u : ℂ) * I))
          (((1 : ℂ) + (s : ℂ) * I) * ellDeriv (1 + (s : ℂ) * I) * I) s := by
        have h1 : HasDerivAt (fun u : ℝ => (1 : ℂ) + (u : ℂ) * I) I s := by
          have := (Complex.ofRealCLM.hasDerivAt (x := s)).mul_const I
          simpa using this.const_add (1 : ℂ)
        have hsc := (hasDerivAt_D hmem).scomp s h1
        rw [smul_eq_mul, mul_comm] at hsc
        exact hsc
      have hD_re : HasDerivAt (fun u : ℝ => (D (1 + (u : ℂ) * I)).re)
          ((((1 : ℂ) + (s : ℂ) * I) * ellDeriv (1 + (s : ℂ) * I) * I).re) s :=
        Complex.reCLM.hasFDerivAt.comp_hasDerivAt s hD_line
      have hval : (((1 : ℂ) + (s : ℂ) * I) * ellDeriv (1 + (s : ℂ) * I) * I).re = A' / A_edge s := by
        have hA_ne : (A_edge s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (A_edge_pos s).ne'
        have h1s : (1 : ℂ) + (s : ℂ) * I ≠ 0 := by
          intro h; have := congrArg Complex.re h; simp at this
        have halg : ((1 : ℂ) + (s : ℂ) * I) * ellDeriv (1 + (s : ℂ) * I) * I =
            ((A' / A_edge s : ℝ) : ℂ) * (1 + (s : ℂ) * I) + I := by
          unfold ellDeriv
          rw [Z_right s]
          have h1 : ((1 : ℂ) + (s : ℂ) * I) * (deriv Z (1 + (s : ℂ) * I) / ((A_edge s : ℂ) * (1 + (s : ℂ) * I))) * I =
              (deriv Z (1 + (s : ℂ) * I) * I) / (A_edge s : ℂ) := by
            field_simp [hA_ne, h1s]
          rw [h1, hZ']
          push_cast
          field_simp [hA_ne]
        rw [halg]
        simp
      rw [hval] at hD_re
      have hlog_d : HasDerivAt (fun u : ℝ => Real.log (A_edge u)) (A' / A_edge s) s :=
        hA_deriv.log (A_edge_pos s).ne'
      have hsub := hD_re.sub hlog_d
      convert hsub using 1; ring
    rcases eq_or_lt_of_le ht with rfl | ht_pos
    · exact hf0
    · rcases exists_hasDerivAt_eq_slope f (fun _ => 0) ht_pos hf_cont.continuousOn
        (fun s hs => hf_deriv s hs.1) with ⟨c, _, hc⟩
      rw [hf0, sub_zero, sub_zero, eq_comm, div_eq_zero_iff] at hc
      exact hc.resolve_right ht_pos.ne'
  rcases le_total 0 y with hy | hy
  · exact sub_eq_zero.mp (hpos_zero y hy)
  · have := hpos_zero (-y) (neg_nonneg.mpr hy)
    rw [hf_even] at this
    exact sub_eq_zero.mp this

/-- Left-edge real part of `D` (eq. (17b)): `Re D(iy) = -(1/2) log(1 + y^2)`. -/
theorem re_D_left (y : ℝ) : (D ((y : ℂ) * I)).re = -(1 / 2 : ℝ) * Real.log (1 + y ^ 2) := by
  have hw : (y : ℂ) * I ∈ U_strip := by simp [U_strip]
  have hexp := exp_D_sub_D_one_sub hw
  have hnorm := congrArg norm hexp
  rw [Complex.norm_exp, Complex.sub_re] at hnorm
  have h1my : (1 : ℂ) - (y : ℂ) * I = 1 + ((-y : ℝ) : ℂ) * I := by push_cast; ring
  rw [h1my, re_D_right (-y), A_edge_neg] at hnorm
  rw [Z_left y, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (by positivity [A_edge_pos y])] at hnorm
  have hnorm1y : ‖(1 : ℂ) + (y : ℂ) * I‖ = Real.sqrt (1 + y ^ 2) := by
    rw [Complex.norm_def, Complex.normSq_apply]
    simp; ring_nf
  rw [hnorm1y] at hnorm
  have hlog := congrArg Real.log hnorm
  rw [Real.log_exp, Real.log_mul (by positivity [A_edge_pos y]) (Real.sqrt_pos.mpr (by positivity)).ne',
      one_div, Real.log_inv, Real.log_mul (A_edge_pos y).ne' (by positivity),
      Real.log_sqrt (by positivity)] at hlog
  linarith

/-! ### 5. Exponential asymptotics at vertical infinity -/

/-- Exact exponential identity for `Z(w)` when `w.im ≠ 0`:
`Z(w) = I * (1 + 1 / (w - 1)) * (1 + 2 * exp(I * π * w) / (1 - exp(I * π * w)))`
(with `‖exp(I * π * w)‖ = exp(-π * w.im)`). -/
lemma Z_exp_formula {w : ℂ} (h0 : w ≠ 0) (h1 : w ≠ 1) (him : 0 < w.im) :
    Z w = I * (1 + 1 / (w - 1)) *
      (1 + 2 * Complex.exp (I * (Real.pi : ℂ) * w) / (1 - Complex.exp (I * (Real.pi : ℂ) * w))) := by
  rw [Z_eq_cot h0 h1]
  set q := Complex.exp (I * (Real.pi : ℂ) * w)
  have hq_norm : ‖q‖ < 1 := by
    rw [Complex.norm_exp]
    have hre : (I * (Real.pi : ℂ) * w).re = -(Real.pi * w.im) := by
      simp [mul_re, I_re, I_im, ofReal_re, ofReal_im]
    rw [hre, Real.exp_lt_one_iff]
    nlinarith [Real.pi_pos]
  have h1mq : 1 - q ≠ 0 := by
    intro h; have : q = 1 := by linear_combination -h
    rw [this, norm_one] at hq_norm; exact lt_irrefl 1 hq_norm
  have hcot : Complex.cos ((T : ℂ) * w) / Complex.sin ((T : ℂ) * w) =
      -I * ((1 + q) / (1 - q)) := by
    rw [Complex.cos, Complex.sin]
    set z := (T : ℂ) * w * I
    have hz2 : Complex.exp (2 * z) = q := by
      simp only [q, z, T]; congr 1; push_cast; ring
    have hene : Complex.exp (-z) ≠ 0 := Complex.exp_ne_zero _
    have hnum : (Complex.exp z + Complex.exp (-z)) / 2 =
        Complex.exp (-z) * (q + 1) / 2 := by
      rw [← hz2, mul_add, ← Complex.exp_add, mul_one]
      congr 2; congr 1; ring
    have hden : (Complex.exp (-z) - Complex.exp z) * I / 2 =
        Complex.exp (-z) * (1 - q) * I / 2 := by
      rw [← hz2, mul_sub, mul_one, ← Complex.exp_add]
      congr 3; congr 1; ring
    have hnegz : -((T : ℂ) * w) * I = -z := by simp only [z]; ring
    rw [hnegz, hnum, hden]
    have hI2 : I * I = -1 := I_mul_I
    field_simp [hene, h1mq, I_ne_zero]
    linear_combination (q + 1) * hI2
  rw [hcot]
  have hw1 : w - 1 ≠ 0 := sub_ne_zero.mpr h1
  have h1w : 1 - w ≠ 0 := sub_ne_zero.mpr h1.symm
  field_simp [hw1, h1w, h1mq]
  ring

/-- Uniform vertical-infinity asymptotic for `Z(s + iy)` on `s ∈ [-1/4, 5/4], y ≥ 1`:
`‖Z(s + iy) - I * (1 + 1 / (s + iy - 1))‖ ≤ 10 * exp(-π y)`. -/
lemma Z_vert_asymp {s y : ℝ} (_hs1 : -1 / 4 ≤ s) (_hs2 : s ≤ 5 / 4) (hy : 1 ≤ y) :
    ‖Z ((s : ℂ) + (y : ℂ) * I) - I * (1 + 1 / ((s : ℂ) + (y : ℂ) * I - 1))‖ ≤
      10 * Real.exp (-(Real.pi * y)) := by
  set w : ℂ := (s : ℂ) + (y : ℂ) * I
  have hw_im : w.im = y := by simp [w]
  have hw_re : w.re = s := by simp [w]
  have h0 : w ≠ 0 := by intro h; have := congrArg Complex.im h; simp [w] at this; linarith
  have h1 : w ≠ 1 := by intro h; have := congrArg Complex.im h; simp [w] at this; linarith
  rw [Z_exp_formula h0 h1 (by linarith)]
  set q := Complex.exp (I * (Real.pi : ℂ) * w)
  have hq_norm : ‖q‖ = Real.exp (-(Real.pi * y)) := by
    rw [Complex.norm_exp]
    have hre : (I * (Real.pi : ℂ) * w).re = -(Real.pi * y) := by
      simp [w, mul_re, I_re, I_im, ofReal_re, ofReal_im]
    rw [hre]
  have hq_le : ‖q‖ ≤ 1 / 10 := by
    rw [hq_norm]
    have hpi : 3 < Real.pi * y := by nlinarith [Real.pi_gt_three]
    have h1 : Real.exp (Real.pi * y) ≥ Real.exp 3 := Real.exp_le_exp.mpr hpi.le
    have h2 : (10 : ℝ) ≤ Real.exp 3 := by
      have he : (2.7 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      calc (10 : ℝ) ≤ 2.7 ^ 3 := by norm_num
        _ ≤ Real.exp 1 ^ 3 := pow_le_pow_left₀ (by norm_num) he 3
        _ = Real.exp 3 := by rw [← Real.exp_nat_mul]; norm_num
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
    linarith
  have h1mq : 9 / 10 ≤ ‖1 - q‖ := by
    have := norm_sub_norm_le (1 : ℂ) q
    rw [norm_one] at this; linarith
  have hfac : ‖1 + 1 / (w - 1)‖ ≤ 2 := by
    have hden : 1 ≤ ‖w - 1‖ := by
      have : y ≤ ‖w - 1‖ := by
        have := Complex.abs_im_le_norm (w - 1)
        simp [w, abs_of_pos (by linarith : 0 < y)] at this; exact this
      linarith
    calc
      ‖1 + 1 / (w - 1)‖ ≤ ‖(1 : ℂ)‖ + ‖1 / (w - 1)‖ := norm_add_le _ _
      _ = 1 + ‖w - 1‖⁻¹ := by simp
      _ ≤ 1 + 1 := by gcongr; exact inv_le_one_of_one_le₀ hden
      _ = 2 := by norm_num
  have hdiff : I * (1 + 1 / (w - 1)) * (1 + 2 * q / (1 - q)) - I * (1 + 1 / (w - 1)) =
      I * (1 + 1 / (w - 1)) * (2 * q / (1 - q)) := by ring
  rw [hdiff, norm_mul, norm_mul, Complex.norm_I, one_mul, norm_div, norm_mul, Complex.norm_ofNat]
  calc
    ‖1 + 1 / (w - 1)‖ * (2 * ‖q‖ / ‖1 - q‖)
        ≤ 2 * (2 * ‖q‖ / (9 / 10)) := by
          refine mul_le_mul hfac ?_ (by positivity) zero_le_two
          exact div_le_div_of_nonneg_left (by positivity) (by norm_num) h1mq
    _ ≤ 10 * ‖q‖ := by linarith [norm_nonneg q]
    _ = 10 * Real.exp (-(Real.pi * y)) := by rw [hq_norm]

/-- Uniform vertical-infinity bound on `ℓ'(s + iy)` for `s ∈ [-1/4, 5/4], |y| ≥ 1`:
`‖ellDeriv (s + iy)‖ ≤ 20 / y^2`. -/
lemma norm_ellDeriv_vert_le {s y : ℝ} (hs1 : -1 / 4 ≤ s) (hs2 : s ≤ 5 / 4) (hy : 1 ≤ |y|) :
    ‖ellDeriv ((s : ℂ) + (y : ℂ) * I)‖ ≤ 20 / y ^ 2 := by
  wlog hy_pos : 1 ≤ y generalizing y
  · have hy_neg : 1 ≤ -y := by
      rcases lt_or_ge y 0 with hlt | hge
      · rw [abs_of_neg hlt] at hy; exact hy
      · rw [abs_of_nonneg hge] at hy; exact absurd hy hy_pos
    have hconj : (s : ℂ) + (y : ℂ) * I = starRingEnd ℂ ((s : ℂ) + ((-y : ℝ) : ℂ) * I) := by
      apply Complex.ext <;> simp
    have hmem : (s : ℂ) + ((-y : ℝ) : ℂ) * I ∈ U_strip := by
      constructor <;> simp <;> linarith
    rw [hconj, ellDeriv_conj hmem, Complex.norm_conj]
    have h := this (by simpa [abs_neg] using hy) hy_neg
    simpa [neg_sq] using h
  set w : ℂ := (s : ℂ) + (y : ℂ) * I
  have hmem : w ∈ U_strip := by constructor <;> simp [w] <;> linarith
  have h0 : w ≠ 0 := by intro h; have := congrArg Complex.im h; simp [w] at this; linarith
  have h1 : w ≠ 1 := by intro h; have := congrArg Complex.im h; simp [w] at this; linarith
  rw [ellDeriv_eq hmem h0 h1]
  have hsum_eq : 1 / w + 1 / (1 - w) = 1 / (w * (1 - w)) := by
    have h1w : 1 - w ≠ 0 := sub_ne_zero.mpr h1.symm
    field_simp [h0, h1w]; ring
  rw [hsum_eq]
  have hnw : y ≤ ‖w‖ := by
    have := Complex.abs_im_le_norm w
    simpa [w, abs_of_pos (by linarith : 0 < y)] using this
  have hn1w : y ≤ ‖1 - w‖ := by
    have := Complex.abs_im_le_norm (1 - w)
    simpa [w, abs_neg, abs_of_pos (by linarith : 0 < y)] using this
  have ht1 : ‖1 / (w * (1 - w))‖ ≤ 1 / y ^ 2 := by
    rw [norm_div, norm_one, norm_mul]
    exact div_le_div_of_nonneg_left zero_le_one (by positivity) (by nlinarith)
  -- `‖sin(π w)‖ ≥ sinh(π y) ≥ (1/3) exp(π y)` for `y ≥ 1`.
  have hsin_lb : Real.exp (Real.pi * y) / 3 ≤ ‖Complex.sin ((Real.pi : ℂ) * w)‖ := by
    rw [Complex.sin]
    set z := (Real.pi : ℂ) * w * I
    have hz_neg : ‖Complex.exp (-z)‖ = Real.exp (Real.pi * y) := by
      rw [Complex.norm_exp]
      have hre : (-z).re = Real.pi * y := by
        simp [z, w, mul_re, I_re, I_im, ofReal_re, ofReal_im]
      rw [hre]
    have hz_pos : ‖Complex.exp z‖ = Real.exp (-(Real.pi * y)) := by
      rw [Complex.norm_exp]
      have hre : z.re = -(Real.pi * y) := by
        simp [z, w, mul_re, I_re, I_im, ofReal_re, ofReal_im]
      rw [hre]
    have hsub := norm_sub_norm_le (Complex.exp (-z)) (Complex.exp z)
    rw [norm_div, norm_mul, Complex.norm_I, mul_one, Complex.norm_ofNat]
    have hpi3 : 3 ≤ Real.pi * y := by nlinarith [Real.pi_gt_three]
    have hexp_ge : 10 ≤ Real.exp (Real.pi * y) := by
      have he : (2.7 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      calc (10 : ℝ) ≤ 2.7 ^ 3 := by norm_num
        _ ≤ Real.exp 1 ^ 3 := pow_le_pow_left₀ (by norm_num) he 3
        _ = Real.exp 3 := by rw [← Real.exp_nat_mul]; norm_num
        _ ≤ Real.exp (Real.pi * y) := Real.exp_le_exp.mpr hpi3
    have hinv_le : Real.exp (-(Real.pi * y)) ≤ Real.exp (Real.pi * y) / 100 := by
      rw [Real.exp_neg, le_div_iff₀ (by norm_num : (0 : ℝ) < 100), inv_mul_le_iff₀ (Real.exp_pos _)]
      nlinarith
    have hnegz : -((Real.pi : ℂ) * w) * I = -z := by simp only [z]; ring
    rw [hz_neg, hz_pos] at hsub
    rw [hnegz]
    linarith
  have ht2 : ‖(Real.pi : ℂ) / Complex.sin ((Real.pi : ℂ) * w)‖ ≤ 19 / y ^ 2 := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
    have h1 : Real.pi / ‖Complex.sin ((Real.pi : ℂ) * w)‖ ≤ 3 * Real.pi / Real.exp (Real.pi * y) := by
      calc Real.pi / ‖Complex.sin ((Real.pi : ℂ) * w)‖
          ≤ Real.pi / (Real.exp (Real.pi * y) / 3) :=
            div_le_div_of_nonneg_left Real.pi_pos.le (by positivity) hsin_lb
        _ = 3 * Real.pi / Real.exp (Real.pi * y) := by ring
    -- `exp(π y) ≥ (π y)^2 / 2`!
    have hexp_sq : (Real.pi * y) ^ 2 / 2 ≤ Real.exp (Real.pi * y) := by
      have h := Real.sum_le_exp_of_nonneg (by positivity : 0 ≤ Real.pi * y) 3
      simp [Finset.sum_range_succ, Nat.factorial] at h
      have hpy : 0 < Real.pi * y := by positivity
      linarith
    have h2 : 3 * Real.pi / Real.exp (Real.pi * y) ≤ 6 / (Real.pi * y ^ 2) := by
      calc 3 * Real.pi / Real.exp (Real.pi * y)
          ≤ 3 * Real.pi / ((Real.pi * y) ^ 2 / 2) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hexp_sq
        _ = 6 / (Real.pi * y ^ 2) := by field_simp [Real.pi_ne_zero]; ring
    have h3 : 6 / (Real.pi * y ^ 2) ≤ 19 / y ^ 2 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [Real.pi_gt_three, sq_nonneg y]
    exact h1.trans (h2.trans h3)
  calc
    ‖1 / (w * (1 - w)) - (Real.pi : ℂ) / Complex.sin ((Real.pi : ℂ) * w)‖
        ≤ ‖1 / (w * (1 - w))‖ + ‖(Real.pi : ℂ) / Complex.sin ((Real.pi : ℂ) * w)‖ := norm_sub_le _ _
    _ ≤ 1 / y ^ 2 + 19 / y ^ 2 := add_le_add ht1 ht2
    _ = 20 / y ^ 2 := by ring

/-- Uniform vertical-infinity decay of `Z'(s + iy)` on `s ∈ [-1/4, 5/4], |y| ≥ 1`:
`‖deriv Z (s + iy)‖ ≤ 60 / y^2`. -/
lemma norm_deriv_Z_vert_le {s y : ℝ} (hs1 : -1 / 4 ≤ s) (hs2 : s ≤ 5 / 4) (hy : 1 ≤ |y|) :
    ‖deriv Z ((s : ℂ) + (y : ℂ) * I)‖ ≤ 60 / y ^ 2 := by
  set w : ℂ := (s : ℂ) + (y : ℂ) * I
  have hmem : w ∈ U_strip := by constructor <;> simp [w] <;> linarith
  have hZ_bd : ‖Z w‖ ≤ 3 := by
    wlog hy_pos : 1 ≤ y generalizing y w
    · have hy_neg : 1 ≤ -y := by
        rcases lt_or_ge y 0 with hlt | hge
        · rw [abs_of_neg hlt] at hy; exact hy
        · rw [abs_of_nonneg hge] at hy; exact absurd hy hy_pos
      have hconj : w = starRingEnd ℂ ((s : ℂ) + ((-y : ℝ) : ℂ) * I) := by
        apply Complex.ext <;> simp [w]
      rw [hconj, Z_conj, Complex.norm_conj]
      exact this (by simpa [abs_neg] using hy) (by constructor <;> simp <;> linarith) hy_neg
    have hasymp := Z_vert_asymp hs1 hs2 hy_pos
    have hlead : ‖I * (1 + 1 / (w - 1))‖ ≤ 2 := by
      rw [norm_mul, Complex.norm_I, one_mul]
      have hden : 1 ≤ ‖w - 1‖ := by
        have := Complex.abs_im_le_norm (w - 1)
        simp [w, abs_of_pos (by linarith : 0 < y)] at this; linarith
      calc ‖1 + 1 / (w - 1)‖ ≤ 1 + ‖1 / (w - 1)‖ := by simpa using norm_add_le (1 : ℂ) (1 / (w - 1))
        _ = 1 + ‖w - 1‖⁻¹ := by simp
        _ ≤ 2 := by linarith [inv_le_one_of_one_le₀ hden]
    have hexp : 10 * Real.exp (-(Real.pi * y)) ≤ 1 := by
      have hpi : 3 ≤ Real.pi * y := by nlinarith [Real.pi_gt_three]
      have h2 : (10 : ℝ) ≤ Real.exp (Real.pi * y) := by
        have he : (2.7 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
        calc (10 : ℝ) ≤ 2.7 ^ 3 := by norm_num
          _ ≤ Real.exp 1 ^ 3 := pow_le_pow_left₀ (by norm_num) he 3
          _ = Real.exp 3 := by rw [← Real.exp_nat_mul]; norm_num
          _ ≤ Real.exp (Real.pi * y) := Real.exp_le_exp.mpr hpi
      rw [Real.exp_neg, mul_inv_le_iff₀ (Real.exp_pos _)]; linarith
    have htri := norm_sub_norm_le (Z w) (I * (1 + 1 / (w - 1)))
    linarith
  have hd_eq : deriv Z w = Z w * ellDeriv w := by
    unfold ellDeriv
    exact (mul_div_cancel₀ _ (Z_ne_zero hmem)).symm
  rw [hd_eq, norm_mul]
  have hell := norm_ellDeriv_vert_le hs1 hs2 hy
  calc
    ‖Z w‖ * ‖ellDeriv w‖ ≤ 3 * (20 / y ^ 2) := mul_le_mul hZ_bd hell (norm_nonneg _) zero_le_three
    _ = 60 / y ^ 2 := by ring

end HermiteBeyondPiSq

