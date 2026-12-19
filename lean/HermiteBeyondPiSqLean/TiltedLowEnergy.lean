module

public import HermiteBeyondPiSqLean.TiltedHighEnergy

@[expose] public section

/-!
# Section 15: Positivity on the Low Interval & Zero-Energy Saddle Asymptotic

Proves eqs. (76) and (82):
- For every sufficiently small fixed `ε > 0`, the tilted saddle map
  `P_ε(s) = P(s) + ε ψ'(s) / Z'(s)` is strictly increasing on `[-2ε, 1 - (1/2) ε^(3/8)]`,
  mapping it across `[0, xCutoff ε]` with positive curvature `F_{ε,x}''(s_{ε,x}) = P_ε'(s) Z'(s) ≫ ε^(3/8)`.
- Section 15.1: Quantitative vertical slope (`Im P(s + iy) ≫ (1 - s) y` on `[0, 1] × (0, 1]`,
  exact FTC factorization on `[-δ_neg, 0] × [0, 1]`, and `O(ε y)` tilt perturbation) preserves strict
  vertical decrease on `[0, 1]`, while uniform strip bounds preserve the positive vertical drop on `[1, ∞)`.
- Uniform saddle-point asymptotic on `x ∈ [0, xCutoff ε]` via `uniform_saddle_point` yields:
  - **`tilted_low_energy_pos`** (eq. (76)): `0 < K_tilt m ε x` for all `x ∈ [0, xCutoff ε]` and large `m`.
  - **`tilted_zero_lower`** (eq. (82)): `exp(-m (1/2 + τ/2) ε²) ≤ K_tilt m ε 0` for small `ε` and large `m`.
-/

noncomputable section

open Set Filter MeasureTheory Topology Complex
open scoped Real

namespace HermiteBeyondPiSq

/-! ### 1. Real derivative helpers and enlarged positivity on `[-2 δ₀, 1]` -/

lemma real_sub_sin_ge_cubic {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ Real.pi) :
    (2 / (3 * Real.pi ^ 2)) * u ^ 3 ≤ u - Real.sin u := by
  let g : ℝ → ℝ := fun t => t - Real.sin t - (2 / (3 * Real.pi ^ 2)) * t ^ 3
  have hg_mono : MonotoneOn g (Set.Icc 0 Real.pi) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 Real.pi) ?_ ?_ ?_
    · exact ((continuous_id.sub Real.continuous_sin).sub
        (continuous_const.mul (continuous_id.pow 3))).continuousOn
    · exact ((differentiable_id.sub Real.differentiable_sin).sub
        ((differentiable_const _).mul (differentiable_id.pow 3))).differentiableOn
    · intro t ht
      rw [interior_Icc] at ht
      have hd : HasDerivAt g (1 - Real.cos t - (2 / Real.pi ^ 2) * t ^ 2) t := by
        have h := ((hasDerivAt_id' t).sub (Real.hasDerivAt_sin t)).sub
          (((hasDerivAt_id' t).pow 3).const_mul (2 / (3 * Real.pi ^ 2)))
        convert h using 1; ring
      rw [hd.deriv]
      have hcos : 1 - Real.cos t = 2 * Real.sin (t / 2) ^ 2 := by
        have h2 : t = 2 * (t / 2) := by ring
        conv_lhs => rw [h2, Real.cos_two_mul']
        have := Real.sin_sq_add_cos_sq (t / 2); linarith
      have hjor : (2 / Real.pi) * (t / 2) ≤ Real.sin (t / 2) :=
        jordan_sin_ge (by linarith [ht.1]) (by linarith [ht.2])
      have hsq : ((2 / Real.pi) * (t / 2)) ^ 2 ≤ Real.sin (t / 2) ^ 2 :=
        pow_le_pow_left₀ (mul_nonneg (div_nonneg (by norm_num) Real.pi_pos.le) (by linarith [ht.1])) hjor 2
      have hrew : 2 * ((2 / Real.pi) * (t / 2)) ^ 2 = (2 / Real.pi ^ 2) * t ^ 2 := by
        field_simp [Real.pi_ne_zero]
      linarith
  have := hg_mono ⟨le_rfl, Real.pi_pos.le⟩ ⟨hu0, hu1⟩ hu0
  simp only [g, Real.sin_zero, sub_zero, zero_pow (by norm_num : 3 ≠ 0), mul_zero] at this
  linarith

/-- Quantitative derivative lower bound `P'(s) ≥ (4 / (3π)) (1 - s) ≥ (1/3) (1 - s)` on `[0, 1]`. -/
lemma deriv_P_ofReal_ge_one_sub {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    (1 / 3 : ℝ) * (1 - s) ≤ (deriv P (s : ℂ)).re := by
  rcases eq_or_lt_of_le hs1 with rfl | hs_lt
  · simp [deriv_P_one]
  · have heq : Preal =ᶠ[𝓝 s] fun u : ℝ => (1 - u) * (Real.sin (T * u) / Real.cos (T * u)) := by
      filter_upwards [Ioo_mem_nhds (by linarith : (-1 : ℝ) < s) hs_lt] with u hu
      exact Preal_eq_tan hu.1 hu.2
    have hcos_pos : 0 < Real.cos (T * s) := by
      refine Real.cos_pos_of_mem_Ioo ⟨?_, ?_⟩
      · unfold T; nlinarith [Real.pi_pos]
      · unfold T; nlinarith [Real.pi_pos]
    have hd_tan : HasDerivAt (fun u : ℝ => Real.sin (T * u) / Real.cos (T * u))
        (T / Real.cos (T * s) ^ 2) s := by
      have hT : HasDerivAt (fun u : ℝ => T * u) T s := by simpa using (hasDerivAt_id' s).const_mul T
      have h := (hT.sin).div (hT.cos) hcos_pos.ne'
      convert h using 1
      field_simp [hcos_pos.ne']
      linear_combination -T * Real.sin_sq_add_cos_sq (T * s)
    have hd_prod : HasDerivAt (fun u : ℝ => (1 - u) * (Real.sin (T * u) / Real.cos (T * u)))
        ((-1) * (Real.sin (T * s) / Real.cos (T * s)) + (1 - s) * (T / Real.cos (T * s) ^ 2)) s := by
      have h1 : HasDerivAt (fun u : ℝ => 1 - u) (-1) s := by simpa using (hasDerivAt_id' s).const_sub 1
      exact h1.mul hd_tan
    have heq_d := (hd_prod.congr_of_eventuallyEq heq).unique (hasDerivAt_Preal (by linarith) (by linarith))
    rw [← heq_d]
    set v : ℝ := 1 - s
    have hv0 : 0 < v := by linarith
    have hv1 : v ≤ 1 := by linarith
    have hval : (-1) * (Real.sin (T * s) / Real.cos (T * s)) + (1 - s) * (T / Real.cos (T * s) ^ 2) =
        (Real.pi * v - Real.sin (Real.pi * v)) / (2 * Real.cos (T * s) ^ 2) := by
      have hsin2 : Real.sin (Real.pi * v) = 2 * Real.sin (T * s) * Real.cos (T * s) := by
        have h1 : Real.pi * v = Real.pi - 2 * (T * s) := by dsimp only [v]; unfold T; ring
        rw [h1, Real.sin_pi_sub, Real.sin_two_mul]
      have hpi : Real.pi = 2 * T := by unfold T; ring
      rw [hsin2, hpi]; dsimp only [v]
      field_simp [hcos_pos.ne']; ring
    rw [hval]
    have hnum : (2 * Real.pi / 3) * v ^ 3 ≤ Real.pi * v - Real.sin (Real.pi * v) := by
      have h := real_sub_sin_ge_cubic (u := Real.pi * v) (mul_nonneg Real.pi_pos.le hv0.le)
        (by nlinarith [Real.pi_pos])
      have hrew : (2 / (3 * Real.pi ^ 2)) * (Real.pi * v) ^ 3 = (2 * Real.pi / 3) * v ^ 3 := by
        field_simp [Real.pi_ne_zero]
      linarith
    have hcos_le : Real.cos (T * s) ≤ (Real.pi / 2) * v := by
      have h1 : T * s = Real.pi / 2 - (Real.pi / 2) * v := by dsimp only [v]; unfold T; ring
      rw [h1, Real.cos_pi_div_two_sub]
      exact Real.sin_le (by positivity)
    have hden_le : 2 * Real.cos (T * s) ^ 2 ≤ (Real.pi ^ 2 / 2) * v ^ 2 := by
      have hsq := pow_le_pow_left₀ hcos_pos.le hcos_le 2
      linarith [show 2 * ((Real.pi / 2) * v) ^ 2 = (Real.pi ^ 2 / 2) * v ^ 2 by ring]
    have hquot : (4 / (3 * Real.pi)) * v ≤ (Real.pi * v - Real.sin (Real.pi * v)) / (2 * Real.cos (T * s) ^ 2) := by
      rw [le_div_iff₀ (by positivity)]
      have h1 : (4 / (3 * Real.pi)) * v * (2 * Real.cos (T * s) ^ 2) ≤
          (4 / (3 * Real.pi)) * v * ((Real.pi ^ 2 / 2) * v ^ 2) :=
        mul_le_mul_of_nonneg_left hden_le (by positivity)
      have h2 : (4 / (3 * Real.pi)) * v * ((Real.pi ^ 2 / 2) * v ^ 2) = (2 * Real.pi / 3) * v ^ 3 := by
        field_simp [Real.pi_ne_zero]; ring
      linarith
    have h43 : (1 / 3 : ℝ) ≤ 4 / (3 * Real.pi) := by
      rw [le_div_iff₀ (by positivity)]
      linarith [Real.pi_lt_four]
    exact (mul_le_mul_of_nonneg_right h43 hv0.le).trans hquot

/-- If `f : ℂ → ℂ` is complex-differentiable at real `s` and maps a real neighborhood of `s` into `ℝ`,
then `(deriv f (s : ℂ)).im = 0`. -/
lemma deriv_ofReal_im_zero {f : ℂ → ℂ} {s : ℝ}
    (hf : DifferentiableAt ℂ f (s : ℂ))
    (hreal : ∀ᶠ t : ℝ in 𝓝 s, (f (t : ℂ)).im = 0) :
    (deriv f (s : ℂ)).im = 0 := by
  have h1 := Complex.imCLM.hasFDerivAt.comp_hasDerivAt s hf.hasDerivAt.comp_ofReal
  have h0 : HasDerivAt (fun t : ℝ => (f (t : ℂ)).im) 0 s :=
    (hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq hreal
  simpa only [Complex.imCLM_apply] using h1.unique h0

lemma deriv_P_ofReal_im {s : ℝ} (h1 : -1 < s) (h2 : s < 2) : (deriv P (s : ℂ)).im = 0 := by
  have hmem : (s : ℂ) ∈ U_strip := ⟨by simpa using h1, by simpa using h2⟩
  refine deriv_ofReal_im_zero (P_differentiableOn.differentiableAt (isOpen_U_strip.mem_nhds hmem)) ?_
  exact Eventually.of_forall fun t => P_ofReal_im t

lemma deriv_psiTilt_ofReal_im {s : ℝ} (h1 : -2 * deltaTilt < s) (h2 : s < 2 - 2 * deltaTilt) :
    (deriv psiTilt (s : ℂ)).im = 0 := by
  have hopen : IsOpen {w : ℂ | -2 * deltaTilt < w.re ∧ w.re < 2 - 2 * deltaTilt} :=
    (isOpen_lt continuous_const Complex.continuous_re).inter (isOpen_lt Complex.continuous_re continuous_const)
  have hmem : (s : ℂ) ∈ {w : ℂ | -2 * deltaTilt < w.re ∧ w.re < 2 - 2 * deltaTilt} :=
    ⟨by simpa using h1, by simpa using h2⟩
  refine deriv_ofReal_im_zero (psiTilt_differentiableOn.differentiableAt (hopen.mem_nhds hmem)) ?_
  filter_upwards [Ioo_mem_nhds h1 h2] with t ht
  exact psiTilt_real_im ht.1 ht.2

lemma deriv_P_zero : (deriv P 0).re = T := by
  have hprod : HasDerivAt (fun u : ℝ => Preal u * Zreal u)
      ((deriv P 0).re * Zreal 0 + Preal 0 * (deriv Z 0).re) 0 := by
    have h1 := hasDerivAt_Preal (s := 0) (by norm_num) (by norm_num)
    have h2 := hasDerivAt_Zreal (s := 0) (by norm_num) (by norm_num)
    exact h1.mul h2
  have hev : (fun u : ℝ => Preal u * Zreal u) =ᶠ[𝓝 (0 : ℝ)] id := by
    filter_upwards [Ioo_mem_nhds (by norm_num : (-1 : ℝ) < 0) (by norm_num : (0 : ℝ) < 2)] with u hu
    exact Preal_mul_Zreal hu.1 hu.2
  have h1 := (hprod.congr_of_eventuallyEq hev.symm).unique (hasDerivAt_id (0 : ℝ))
  rw [Zreal_zero, Preal_zero, zero_mul, add_zero] at h1
  have hTp : T * pCrit = 1 := T_mul_pCrit
  have hp_ne : pCrit ≠ 0 := pCrit_pos.ne'
  apply mul_right_cancel₀ hp_ne
  linarith

lemma deriv_D_zero : deriv D 0 = 0 := by
  have h := (hasDerivAt_D (w := 0) (by simp [U_strip])).deriv
  simpa using h

lemma deriv2_D_zero : deriv (deriv D) 0 = 1 := by
  have h0U : (0 : ℂ) ∈ U_strip := by simp [U_strip]
  have hev : deriv D =ᶠ[𝓝 (0 : ℂ)] fun w : ℂ => w * ellDeriv w := by
    filter_upwards [isOpen_U_strip.mem_nhds h0U] with w hw
    exact (hasDerivAt_D hw).deriv
  have hprod : HasDerivAt (fun w : ℂ => w * ellDeriv w)
      (1 * ellDeriv 0 + 0 * deriv ellDeriv 0) 0 :=
    (hasDerivAt_id (0 : ℂ)).mul
      (ellDeriv_differentiableOn.differentiableAt (isOpen_U_strip.mem_nhds h0U)).hasDerivAt
  have h2 := (hprod.congr_of_eventuallyEq hev).deriv
  simpa [ellDeriv_zero] using h2

/-- Enlarged real interval `[-2 δ₀, 1]` on which `Z'(s) ≥ c_Z > 0` and `P'(s) ≥ (1/3) (1 - s)`. -/
lemma enlarged_real_deriv_bounds :
    ∃ (δ₀ c_Z : ℝ), 0 < δ₀ ∧ δ₀ ≤ min (epsMax / 4) (1 / 16) ∧ 0 < c_Z ∧
      ∀ s : ℝ, -2 * δ₀ ≤ s → s ≤ 1 →
        c_Z ≤ (deriv Z (s : ℂ)).re ∧ (1 / 3 : ℝ) * (1 - s) ≤ (deriv P (s : ℂ)).re := by
  -- Positive minimum of `s ↦ (deriv Z s).re` on `[0, 1]`:
  have hZ1_cont : ContinuousOn (fun s : ℝ => (deriv Z (s : ℂ)).re) (Set.Icc (-1 / 2) 1) := by
    have hmaps : MapsTo (fun s : ℝ => (s : ℂ)) (Set.Icc (-1 / 2 : ℝ) 1) U_strip := fun s hs =>
      ⟨by simp; linarith [hs.1], by simp; linarith [hs.2]⟩
    exact Complex.continuous_re.continuousOn.comp
      ((Z_differentiableOn.deriv isOpen_U_strip).continuousOn.comp
        Complex.continuous_ofReal.continuousOn hmaps) (mapsTo_univ _ _)
  rcases isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr zero_le_one)
      (hZ1_cont.mono fun s hs => ⟨by linarith [hs.1], hs.2⟩) with ⟨s_m, hsm_mem, hsm_min⟩
  set c0 : ℝ := (deriv Z (s_m : ℂ)).re
  have hc0 : 0 < c0 := re_deriv_Z_pos (by simpa using hsm_mem.1) (by simpa using hsm_mem.2)
  have hZ1_at0 : ContinuousAt (fun s : ℝ => (deriv Z (s : ℂ)).re) 0 :=
    hZ1_cont.continuousAt (Icc_mem_nhds (by norm_num) one_pos)
  rcases Metric.continuousAt_iff.mp hZ1_at0 (c0 / 2) (half_pos hc0) with ⟨rZ, hrZ, hclZ⟩
  -- Continuity of `s ↦ (deriv P s).re` at `0` with value `T > 1`:
  have hP1_at0 : ContinuousAt (fun s : ℝ => (deriv P (s : ℂ)).re) 0 := by
    have h0U : (0 : ℂ) ∈ U_strip := by simp [U_strip]
    have h1 := ((P_differentiableOn.deriv isOpen_U_strip).differentiableAt (isOpen_U_strip.mem_nhds h0U)).continuousAt
    exact Complex.continuous_re.continuousAt.comp (f := fun s : ℝ => deriv P (s : ℂ))
      (h1.comp (f := fun s : ℝ => (s : ℂ)) Complex.continuous_ofReal.continuousAt)
  rcases Metric.continuousAt_iff.mp hP1_at0 (T / 2) (half_pos T_pos) with ⟨rP, hrP, hclP⟩
  let δ₀ : ℝ := min (min (epsMax / 4) (1 / 16)) (min (rZ / 4) (rP / 4))
  have hδ₀ : 0 < δ₀ := lt_min (lt_min (by linarith [epsMax_pos]) (by norm_num)) (lt_min (by positivity) (by positivity))
  refine ⟨δ₀, c0 / 2, hδ₀, min_le_left _ _, half_pos hc0, fun s hs1 hs2 => ?_⟩
  have hδ_16 : δ₀ ≤ 1 / 16 := (min_le_left _ _).trans (min_le_right _ _)
  have hδ_rZ : δ₀ ≤ rZ / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have hδ_rP : δ₀ ≤ rP / 4 := (min_le_right _ _).trans (min_le_right _ _)
  by_cases hs0 : 0 ≤ s
  · refine ⟨?_, deriv_P_ofReal_ge_one_sub hs0 hs2⟩
    have hge : c0 ≤ (deriv Z (s : ℂ)).re := hsm_min ⟨hs0, hs2⟩
    linarith
  · push Not at hs0
    have hdistZ : dist s 0 < rZ := by
      rw [Real.dist_eq, sub_zero, abs_of_neg hs0]; linarith
    have hdistP : dist s 0 < rP := by
      rw [Real.dist_eq, sub_zero, abs_of_neg hs0]; linarith
    have hZ_cl := hclZ hdistZ
    rw [Real.dist_eq] at hZ_cl
    have hZ0_ge : c0 ≤ (deriv Z ((0 : ℝ) : ℂ)).re := hsm_min ⟨le_rfl, zero_le_one⟩
    have hP_cl := hclP hdistP
    rw [Real.dist_eq, Complex.ofReal_zero, deriv_P_zero] at hP_cl
    have hT_big : (1 / 3 : ℝ) * (1 - s) ≤ T / 2 := by
      unfold T
      have hpi : 3 < Real.pi := Real.pi_gt_three
      linarith
    exact ⟨by linarith [(abs_lt.mp hZ_cl).1], by linarith [(abs_lt.mp hP_cl).1]⟩

/-! ### 2. Tilted saddle equation `P_tilt ε s = x` and unique saddle `s_tilt ε x` -/

/-- Real perturbation `g_pert s = Re ψ'(s) / Re Z'(s)`. -/
def g_pert (s : ℝ) : ℝ := (deriv psiTilt (s : ℂ)).re / (deriv Z (s : ℂ)).re

def g_pert_deriv (s : ℝ) : ℝ :=
  ((deriv (deriv psiTilt) (s : ℂ)).re * (deriv Z (s : ℂ)).re -
    (deriv psiTilt (s : ℂ)).re * (deriv (deriv Z) (s : ℂ)).re) / ((deriv Z (s : ℂ)).re) ^ 2

/-- Real tilted saddle function `P_ε(s) = P(s) + ε ψ'(s) / Z'(s)`. -/
def P_tilt (ε s : ℝ) : ℝ := Preal s + ε * g_pert s

def P_tilt_deriv (ε s : ℝ) : ℝ := (deriv P (s : ℂ)).re + ε * g_pert_deriv s

/-- Right endpoint of the tilted saddle interval: `1 - (1/2) ε^(3/8)` (with `d₀ = 1/2`). -/
def r_end (ε : ℝ) : ℝ := 1 - (1 / 2 : ℝ) * ε ^ (3 / 8 : ℝ)

lemma g_pert_zero : g_pert 0 = T := by
  unfold g_pert
  rw [Complex.ofReal_zero, deriv_psiTilt_zero, deriv_Z_zero, Complex.one_re, Complex.ofReal_re]
  have hTp : T * pCrit = 1 := T_mul_pCrit
  exact (div_eq_iff pCrit_pos.ne').mpr hTp.symm

lemma hasDerivAt_g_pert {s : ℝ} (h1 : -epsMax < s) (h2 : s < 1 + epsMax)
    (hZne : (deriv Z (s : ℂ)).re ≠ 0) :
    HasDerivAt g_pert (g_pert_deriv s) s := by
  have hopenPsi : IsOpen {w : ℂ | -2 * deltaTilt < w.re ∧ w.re < 2 - 2 * deltaTilt} :=
    (isOpen_lt continuous_const Complex.continuous_re).inter (isOpen_lt Complex.continuous_re continuous_const)
  have hsU : (s : ℂ) ∈ U_strip := ⟨by simp; linarith [epsMax_le_eighth], by simp; linarith [epsMax_le_eighth]⟩
  have hsPsi : (s : ℂ) ∈ {w : ℂ | -2 * deltaTilt < w.re ∧ w.re < 2 - 2 * deltaTilt} :=
    ⟨by simp; linarith [epsMax_le_deltaTilt, deltaTilt_pos],
     by simp; linarith [epsMax_le_deltaTilt, deltaTilt_le_eighth]⟩
  have hpsi1 : HasDerivAt (fun t : ℝ => (deriv psiTilt (t : ℂ)).re) (deriv (deriv psiTilt) (s : ℂ)).re s := by
    have h := ((psiTilt_differentiableOn.deriv hopenPsi).differentiableAt (hopenPsi.mem_nhds hsPsi)).hasDerivAt.comp_ofReal
    simpa only [Function.comp_def, Complex.reCLM_apply] using Complex.reCLM.hasFDerivAt.comp_hasDerivAt s h
  have hZ1 : HasDerivAt (fun t : ℝ => (deriv Z (t : ℂ)).re) (deriv (deriv Z) (s : ℂ)).re s := by
    have h := ((Z_differentiableOn.deriv isOpen_U_strip).differentiableAt (isOpen_U_strip.mem_nhds hsU)).hasDerivAt.comp_ofReal
    simpa only [Function.comp_def, Complex.reCLM_apply] using Complex.reCLM.hasFDerivAt.comp_hasDerivAt s h
  exact hpsi1.div hZ1 hZne

lemma hasDerivAt_P_tilt {ε s : ℝ} (h1 : -epsMax < s) (h2 : s < 1 + epsMax)
    (hZne : (deriv Z (s : ℂ)).re ≠ 0) :
    HasDerivAt (P_tilt ε) (P_tilt_deriv ε s) s :=
  (hasDerivAt_Preal (by linarith [epsMax_le_eighth]) (by linarith [epsMax_le_eighth])).add
    ((hasDerivAt_g_pert h1 h2 hZne).const_mul ε)

/-- Existence, uniqueness, bounds, and curvature of the tilted saddle on `[0, xCutoff ε]` (eq. (77)). -/
theorem tilted_saddle_properties :
    ∃ (δ₀ c_Z M_g ε_sad : ℝ), 0 < δ₀ ∧ δ₀ ≤ min (epsMax / 4) (1 / 16) ∧ 0 < c_Z ∧ 0 < M_g ∧
      0 < ε_sad ∧ ε_sad ≤ min δ₀ (1 / 16) ∧
      (∀ s ∈ Set.Icc (-2 * δ₀) 1, c_Z ≤ (deriv Z (s : ℂ)).re ∧
        (1 / 3 : ℝ) * (1 - s) ≤ (deriv P (s : ℂ)).re ∧
        |g_pert s| ≤ M_g ∧ |g_pert_deriv s| ≤ M_g) ∧
      (∀ ε : ℝ, 0 < ε → ε ≤ ε_sad →
        -2 * ε < r_end ε ∧ r_end ε ≤ 1 ∧
        P_tilt ε (-2 * ε) < 0 ∧ xCutoff ε < P_tilt ε (r_end ε) ∧
        (∀ s ∈ Set.Icc (-2 * ε) (r_end ε), (1 / 12 : ℝ) * ε ^ (3 / 8 : ℝ) ≤ P_tilt_deriv ε s) ∧
        StrictMonoOn (P_tilt ε) (Set.Icc (-2 * ε) (r_end ε)) ∧
        (∀ x ∈ Set.Icc (0 : ℝ) (xCutoff ε),
          ∃! s : ℝ, s ∈ Set.Icc (-2 * ε) (r_end ε) ∧ P_tilt ε s = x)) := by
  rcases enlarged_real_deriv_bounds with ⟨δ₀, c_Z, hδ₀, hδ₀_le, hc_Z, hbd⟩
  have hδ₀_eps : δ₀ ≤ epsMax / 4 := hδ₀_le.trans (min_le_left _ _)
  have hδ₀_16 : δ₀ ≤ 1 / 16 := hδ₀_le.trans (min_le_right _ _)
  have hopenPsi : IsOpen {w : ℂ | -2 * deltaTilt < w.re ∧ w.re < 2 - 2 * deltaTilt} :=
    (isOpen_lt continuous_const Complex.continuous_re).inter (isOpen_lt Complex.continuous_re continuous_const)
  have hmapsU : MapsTo (fun s : ℝ => (s : ℂ)) (Set.Icc (-2 * δ₀) 1) U_strip := fun s hs =>
    ⟨by simp; linarith [hs.1, hδ₀_16], by simp; linarith [hs.2]⟩
  have hmapsPsi : MapsTo (fun s : ℝ => (s : ℂ)) (Set.Icc (-2 * δ₀) 1)
      {w : ℂ | -2 * deltaTilt < w.re ∧ w.re < 2 - 2 * deltaTilt} := fun s hs =>
    ⟨by simp; linarith [hs.1, hδ₀_eps, epsMax_le_deltaTilt, deltaTilt_pos],
     by simp; linarith [hs.2, deltaTilt_le_eighth]⟩
  -- Continuity of `g_pert`, `g_pert_deriv`, and `P''` on `[-2 δ₀, 1]`:
  have hg_cont : ContinuousOn g_pert (Set.Icc (-2 * δ₀) 1) := by
    have hnum := Complex.continuous_re.continuousOn.comp
      ((psiTilt_differentiableOn.deriv hopenPsi).continuousOn.comp Complex.continuous_ofReal.continuousOn hmapsPsi)
      (mapsTo_univ _ _)
    have hden := Complex.continuous_re.continuousOn.comp
      ((Z_differentiableOn.deriv isOpen_U_strip).continuousOn.comp Complex.continuous_ofReal.continuousOn hmapsU)
      (mapsTo_univ _ _)
    exact hnum.div hden fun s hs => (lt_of_lt_of_le hc_Z (hbd s hs.1 hs.2).1).ne'
  have hg1_cont : ContinuousOn g_pert_deriv (Set.Icc (-2 * δ₀) 1) := by
    have hpsi2 := Complex.continuous_re.continuousOn.comp
      (((psiTilt_differentiableOn.deriv hopenPsi).deriv hopenPsi).continuousOn.comp
        Complex.continuous_ofReal.continuousOn hmapsPsi) (mapsTo_univ _ _)
    have hpsi1 := Complex.continuous_re.continuousOn.comp
      ((psiTilt_differentiableOn.deriv hopenPsi).continuousOn.comp Complex.continuous_ofReal.continuousOn hmapsPsi)
      (mapsTo_univ _ _)
    have hZ2 := Complex.continuous_re.continuousOn.comp
      (((Z_differentiableOn.deriv isOpen_U_strip).deriv isOpen_U_strip).continuousOn.comp
        Complex.continuous_ofReal.continuousOn hmapsU) (mapsTo_univ _ _)
    have hZ1 := Complex.continuous_re.continuousOn.comp
      ((Z_differentiableOn.deriv isOpen_U_strip).continuousOn.comp Complex.continuous_ofReal.continuousOn hmapsU)
      (mapsTo_univ _ _)
    exact ((hpsi2.mul hZ1).sub (hpsi1.mul hZ2)).div (hZ1.pow 2) fun s hs =>
      pow_ne_zero 2 (lt_of_lt_of_le hc_Z (hbd s hs.1 hs.2).1).ne'
  have hP2_cont : ContinuousOn (fun s : ℝ => (deriv (deriv P) (s : ℂ)).re) (Set.Icc (-2 * δ₀) 1) :=
    Complex.continuous_re.continuousOn.comp
      (((P_differentiableOn.deriv isOpen_U_strip).deriv isOpen_U_strip).continuousOn.comp
        Complex.continuous_ofReal.continuousOn hmapsU) (mapsTo_univ _ _)
  rcases isCompact_Icc.exists_bound_of_continuousOn hg_cont with ⟨Mg0, hMg0⟩
  rcases isCompact_Icc.exists_bound_of_continuousOn hg1_cont with ⟨Mg1, hMg1⟩
  rcases isCompact_Icc.exists_bound_of_continuousOn hP2_cont with ⟨MP2, hMP2⟩
  let M_g : ℝ := max (max Mg0 Mg1) 1
  let M_P : ℝ := max MP2 1
  have hM_g : 0 < M_g := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hM_P : 0 < M_P := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hMg_bd : ∀ s ∈ Set.Icc (-2 * δ₀) 1, |g_pert s| ≤ M_g ∧ |g_pert_deriv s| ≤ M_g := fun s hs =>
    ⟨by have h := (hMg0 s hs).trans ((le_max_left Mg0 Mg1).trans (le_max_left _ 1)); rwa [Real.norm_eq_abs] at h,
     by have h := (hMg1 s hs).trans ((le_max_right Mg0 Mg1).trans (le_max_left _ 1)); rwa [Real.norm_eq_abs] at h⟩
  have hMP_bd : ∀ s ∈ Set.Icc (-2 * δ₀) 1, |(deriv (deriv P) (s : ℂ)).re| ≤ M_P := fun s hs => by
    have h := (hMP2 s hs).trans (le_max_left MP2 1); rwa [Real.norm_eq_abs] at h
  -- Choose `ε_sad > 0` small enough for all 3 endpoint/monotonicity inequalities!
  let e1 : ℝ := T / (4 * (M_P + M_g))
  let e2 : ℝ := (1 / (2 * M_g)) ^ (4 : ℕ)
  let e3 : ℝ := (1 / (24 * M_g)) ^ (2 : ℕ)
  let ε_sad : ℝ := min (min δ₀ (1 / 16)) (min (min e1 e2) e3)
  have hε_sad_pos : 0 < ε_sad := by
    have he1 : 0 < e1 := div_pos T_pos (by positivity)
    have he2 : 0 < e2 := pow_pos (by positivity) 4
    have he3 : 0 < e3 := pow_pos (by positivity) 2
    exact lt_min (lt_min hδ₀ (by norm_num)) (lt_min (lt_min he1 he2) he3)
  refine ⟨δ₀, c_Z, M_g, ε_sad, hδ₀, hδ₀_le, hc_Z, hM_g, hε_sad_pos, min_le_left _ _,
    fun s hs => ⟨(hbd s hs.1 hs.2).1, (hbd s hs.1 hs.2).2, (hMg_bd s hs).1, (hMg_bd s hs).2⟩,
    fun ε hε0 hε => ?_⟩
  have hε_δ : ε ≤ δ₀ := hε.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hε_16 : ε ≤ 1 / 16 := hε.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hε_e1 : ε ≤ e1 := hε.trans (((min_le_right _ _).trans (min_le_left _ _)).trans (min_le_left _ _))
  have hε_e2 : ε ≤ e2 := hε.trans (((min_le_right _ _).trans (min_le_left _ _)).trans (min_le_right _ _))
  have hε_e3 : ε ≤ e3 := hε.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hε_38_le1 : ε ^ (3 / 8 : ℝ) ≤ 1 := Real.rpow_le_one hε0.le (by linarith) (by norm_num)
  have hε_38_pos : 0 < ε ^ (3 / 8 : ℝ) := Real.rpow_pos_of_pos hε0 _
  have hrend_gt : -2 * ε < r_end ε := by unfold r_end; linarith
  have hrend_le1 : r_end ε ≤ 1 := by unfold r_end; linarith
  -- Endpoint 1: `P_tilt ε (-2ε) < 0`:
  have hlo : P_tilt ε (-2 * ε) < 0 := by
    have hP_tay := taylor2_real_bound
      (f := Preal) (f' := fun s => (deriv P (s : ℂ)).re) (f'' := fun s => (deriv (deriv P) (s : ℂ)).re)
      (a := -2 * δ₀) (b := 1) (M := M_P) (by linarith) zero_le_one hM_P.le
      (fun s hs => hasDerivAt_Preal (by linarith [hs.1, hδ₀_16]) (by linarith [hs.2]))
      (fun s hs => by
        have h := ((P_differentiableOn.deriv isOpen_U_strip).differentiableAt
          (isOpen_U_strip.mem_nhds (hmapsU hs))).hasDerivAt.comp_ofReal
        simpa only [Function.comp_def, Complex.reCLM_apply] using Complex.reCLM.hasFDerivAt.comp_hasDerivAt s h)
      hMP_bd (-2 * ε) ⟨by linarith, by linarith⟩
    rw [Preal_zero, Complex.ofReal_zero, deriv_P_zero, sub_zero] at hP_tay
    have hPreal_ub : Preal (-2 * ε) ≤ -2 * T * ε + 2 * M_P * ε ^ 2 := by
      have h1 := (abs_le.mp hP_tay).2; linarith [show (M_P / 2) * (-2 * ε) ^ 2 = 2 * M_P * ε ^ 2 by ring]
    have hg_lip : |g_pert (-2 * ε) - T| ≤ 2 * M_g * ε := by
      rw [← g_pert_zero]
      have hmv := Convex.norm_image_sub_le_of_norm_deriv_le (f := g_pert) (C := M_g)
        (x := (0 : ℝ)) (y := -2 * ε)
        (fun s hs => (hasDerivAt_g_pert (by linarith [hs.1, hδ₀_eps]) (by linarith [hs.2, epsMax_pos])
          (lt_of_lt_of_le hc_Z (hbd s hs.1 hs.2).1).ne').differentiableAt)
        (fun s hs => by
          rw [(hasDerivAt_g_pert (by linarith [hs.1, hδ₀_eps]) (by linarith [hs.2, epsMax_pos])
            (lt_of_lt_of_le hc_Z (hbd s hs.1 hs.2).1).ne').deriv, Real.norm_eq_abs]
          exact (hMg_bd s hs).2)
        (convex_Icc (-2 * δ₀) 1) ⟨by linarith, zero_le_one⟩ ⟨by linarith [hε_δ], by linarith [hε0]⟩
      have h2e : |-2 * ε| = 2 * ε := by rw [abs_mul, abs_neg, abs_of_pos two_pos, abs_of_pos hε0]
      rw [Real.norm_eq_abs, Real.norm_eq_abs, sub_zero, h2e] at hmv
      linarith
    have hg_ub : ε * g_pert (-2 * ε) ≤ T * ε + 2 * M_g * ε ^ 2 := by
      have h1 := mul_le_mul_of_nonneg_left (abs_le.mp hg_lip).2 hε0.le
      linarith
    have hquad : 2 * (M_P + M_g) * ε ^ 2 ≤ (T / 2) * ε := by
      have h1 : ε * (4 * (M_P + M_g)) ≤ T := (le_div_iff₀ (by positivity)).mp hε_e1
      have h2 := mul_le_mul_of_nonneg_left h1 hε0.le
      linarith
    unfold P_tilt
    have hT_eps : 0 < (T / 2) * ε := mul_pos (half_pos T_pos) hε0
    linarith
  -- Endpoint 2: `xCutoff ε < P_tilt ε (r_end ε)`:
  have hhi : xCutoff ε < P_tilt ε (r_end ε) := by
    set v : ℝ := (1 / 2 : ℝ) * ε ^ (3 / 8 : ℝ)
    have hv0 : 0 ≤ v := by positivity
    have hv1 : v ≤ 1 := by dsimp only [v]; linarith
    have hP_lb : pCrit - v ^ 2 ≤ Preal (r_end ε) := by
      have h := (Preal_one_sub_bounds hv0 hv1).2
      unfold r_end; linarith
    have hv2_eq : v ^ 2 = (1 / 4 : ℝ) * ε ^ (3 / 4 : ℝ) := by
      dsimp only [v]; rw [mul_pow, ← Real.rpow_natCast (ε ^ (3 / 8 : ℝ)), ← Real.rpow_mul hε0.le]
      norm_num
    have h14 : ε ^ (1 / 4 : ℝ) ≤ 1 / (2 * M_g) := by
      have h := Real.rpow_le_rpow hε0.le hε_e2 (by norm_num : (0 : ℝ) ≤ 1 / 4)
      dsimp only [e2] at h
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity : 0 ≤ 1 / (2 * M_g)),
        show ((4 : ℕ) : ℝ) * (1 / 4 : ℝ) = 1 by norm_num, Real.rpow_one] at h
      exact h
    have hMg_eps : M_g * ε ≤ (1 / 2 : ℝ) * ε ^ (3 / 4 : ℝ) := by
      have hsplit : ε = ε ^ (3 / 4 : ℝ) * ε ^ (1 / 4 : ℝ) := by
        rw [← Real.rpow_add hε0]; norm_num
      have h1 := mul_le_mul_of_nonneg_left h14 (mul_nonneg hM_g.le (Real.rpow_pos_of_pos hε0 (3 / 4 : ℝ)).le)
      have hrew : M_g * ε ^ (3 / 4 : ℝ) * (1 / (2 * M_g)) = (1 / 2 : ℝ) * ε ^ (3 / 4 : ℝ) := by
        field_simp [hM_g.ne']
      calc M_g * ε = M_g * ε ^ (3 / 4 : ℝ) * ε ^ (1 / 4 : ℝ) := by rw [mul_assoc, ← hsplit]
        _ ≤ M_g * ε ^ (3 / 4 : ℝ) * (1 / (2 * M_g)) := h1
        _ = (1 / 2 : ℝ) * ε ^ (3 / 4 : ℝ) := hrew
    have hgp_bd : -M_g ≤ g_pert (r_end ε) := (abs_le.mp (hMg_bd (r_end ε) ⟨by linarith, hrend_le1⟩).1).1
    have hgp_mul := mul_le_mul_of_nonneg_left hgp_bd hε0.le
    unfold P_tilt xCutoff
    have hpos34 : 0 < ε ^ (3 / 4 : ℝ) := Real.rpow_pos_of_pos hε0 _
    linarith
  -- Derivative lower bound on `[-2ε, r_end ε]`:
  have hderiv_lb : ∀ s ∈ Set.Icc (-2 * ε) (r_end ε), (1 / 12 : ℝ) * ε ^ (3 / 8 : ℝ) ≤ P_tilt_deriv ε s := by
    intro s hs
    have hs_big : s ∈ Set.Icc (-2 * δ₀) 1 := ⟨by linarith [hs.1], hs.2.trans hrend_le1⟩
    have hP1 : (1 / 3 : ℝ) * (1 - s) ≤ (deriv P (s : ℂ)).re := (hbd s hs_big.1 hs_big.2).2
    have h1ms : (1 / 2 : ℝ) * ε ^ (3 / 8 : ℝ) ≤ 1 - s := by unfold r_end at hs; linarith [hs.2]
    have hg1 : -M_g ≤ g_pert_deriv s := (abs_le.mp (hMg_bd s hs_big).2).1
    have hsqrt_le : ε ^ (5 / 8 : ℝ) ≤ 1 / (24 * M_g) := by
      have h58_le_12 : ε ^ (5 / 8 : ℝ) ≤ ε ^ (1 / 2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_ge hε0 (by linarith) (by norm_num)
      have h12 : ε ^ (1 / 2 : ℝ) ≤ 1 / (24 * M_g) := by
        have h := Real.rpow_le_rpow hε0.le hε_e3 (by norm_num : (0 : ℝ) ≤ 1 / 2)
        dsimp only [e3] at h
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity : 0 ≤ 1 / (24 * M_g)),
          show ((2 : ℕ) : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, Real.rpow_one] at h
        exact h
      exact h58_le_12.trans h12
    have hMg_eps : M_g * ε ≤ (1 / 24 : ℝ) * ε ^ (3 / 8 : ℝ) := by
      have hsplit : ε = ε ^ (3 / 8 : ℝ) * ε ^ (5 / 8 : ℝ) := by
        rw [← Real.rpow_add hε0]; norm_num
      have h1 := mul_le_mul_of_nonneg_left hsqrt_le (mul_nonneg hM_g.le hε_38_pos.le)
      have hrew : M_g * ε ^ (3 / 8 : ℝ) * (1 / (24 * M_g)) = (1 / 24 : ℝ) * ε ^ (3 / 8 : ℝ) := by
        field_simp [hM_g.ne']
      calc M_g * ε = M_g * ε ^ (3 / 8 : ℝ) * ε ^ (5 / 8 : ℝ) := by rw [mul_assoc, ← hsplit]
        _ ≤ M_g * ε ^ (3 / 8 : ℝ) * (1 / (24 * M_g)) := h1
        _ = (1 / 24 : ℝ) * ε ^ (3 / 8 : ℝ) := hrew
    have hg_mul := mul_le_mul_of_nonneg_left hg1 hε0.le
    unfold P_tilt_deriv; linarith
  have hcont_P : ContinuousOn (P_tilt ε) (Set.Icc (-2 * ε) (r_end ε)) := fun s hs =>
    (hasDerivAt_P_tilt (by linarith [hs.1, hε_δ, hδ₀_eps]) (by linarith [hs.2, hrend_le1, epsMax_pos])
      (lt_of_lt_of_le hc_Z (hbd s (by linarith [hs.1]) (hs.2.trans hrend_le1)).1).ne').continuousAt.continuousWithinAt
  have hmono : StrictMonoOn (P_tilt ε) (Set.Icc (-2 * ε) (r_end ε)) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc (-2 * ε) (r_end ε)) hcont_P fun s hs => ?_
    have hs' : s ∈ Set.Icc (-2 * ε) (r_end ε) := interior_subset hs
    rw [(hasDerivAt_P_tilt (by linarith [hs'.1, hε_δ, hδ₀_eps]) (by linarith [hs'.2, hrend_le1, epsMax_pos])
      (lt_of_lt_of_le hc_Z (hbd s (by linarith [hs'.1]) (hs'.2.trans hrend_le1)).1).ne').deriv]
    exact lt_of_lt_of_le (by positivity) (hderiv_lb s hs')
  refine ⟨hrend_gt, hrend_le1, hlo, hhi, hderiv_lb, hmono, fun x hx => ?_⟩
  have hsurj := intermediate_value_Icc hrend_gt.le hcont_P
    (show x ∈ Set.Icc (P_tilt ε (-2 * ε)) (P_tilt ε (r_end ε)) from ⟨by linarith [hlo, hx.1], by linarith [hhi, hx.2]⟩)
  rcases hsurj with ⟨s, hs_mem, hs_eq⟩
  exact ⟨s, ⟨hs_mem, hs_eq⟩, fun s' hs' => hmono.injOn hs'.1 hs_mem (hs'.2.trans hs_eq.symm)⟩

/-! ### 3. Section 15.1: Quantitative vertical slope and uniform vertical drop -/

/-- Unperturbed vertical phase `V0 s y = Re(D(s + iy) - Preal s * Z(s + iy))`. -/
def V0 (s y : ℝ) : ℝ :=
  (D ((s : ℂ) + (y : ℂ) * I) - (Preal s : ℂ) * Z ((s : ℂ) + (y : ℂ) * I)).re

/-- Vertical derivative `V0_y s y = -Im((P(s + iy) - Preal s) * Z'(s + iy))`. -/
def V0_y (s y : ℝ) : ℝ :=
  -((P ((s : ℂ) + (y : ℂ) * I) - (Preal s : ℂ)) * deriv Z ((s : ℂ) + (y : ℂ) * I)).im

lemma hasDerivAt_V0 {s y : ℝ} (hs1 : -1 < s) (hs2 : s < 2) :
    HasDerivAt (fun u : ℝ => V0 s u) (V0_y s y) y := by
  have hmem : (s : ℂ) + (y : ℂ) * I ∈ U_strip := ⟨by simp; linarith, by simp; linarith⟩
  have hline : HasDerivAt (fun u : ℝ => (s : ℂ) + (u : ℂ) * I) I y := by
    simpa using ((hasDerivAt_id y).ofReal_comp.mul_const I).const_add (s : ℂ)
  have hPhi : HasDerivAt (fun w : ℂ => D w - (Preal s : ℂ) * Z w)
      ((P ((s : ℂ) + (y : ℂ) * I) - (Preal s : ℂ)) * deriv Z ((s : ℂ) + (y : ℂ) * I))
      ((s : ℂ) + (y : ℂ) * I) := by
    have h1 := (hasDerivAt_D_eq_P_mul_derivZ hmem).sub
      ((Z_differentiableAt hmem).hasDerivAt.const_mul (Preal s : ℂ))
    convert h1 using 1; ring
  have hcomp := hPhi.scomp y hline
  rw [smul_eq_mul] at hcomp
  have hre := Complex.reCLM.hasFDerivAt.comp_hasDerivAt y hcomp
  simpa only [V0, V0_y, Function.comp_def, Complex.reCLM_apply, Complex.I_mul_re] using hre

/-- Eq. (78): For `s ∈ [0, 1]` and `y ∈ (0, 1]`, `Im P(s + iy) ≥ (1 / 400) * (1 - s) * y`. -/
lemma im_P_ge_linear {s y : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hy0 : 0 < y) (hy1 : y ≤ 1) :
    (1 / 400 : ℝ) * (1 - s) * y ≤ (P ((s : ℂ) + (y : ℂ) * I)).im := by
  rw [(P_vertical_im_re hs0 hs1 hy0).1]
  set v : ℝ := 1 - s
  have hv0 : 0 ≤ v := by linarith
  have hv1 : v ≤ 1 := by linarith
  have hsin_s : Real.sin (Real.pi * s) = Real.sin (Real.pi * v) := by
    rw [show Real.pi * s = Real.pi - Real.pi * v by dsimp only [v]; ring, Real.sin_pi_sub]
  have hcos_s : Real.cos (Real.pi * s) = -Real.cos (Real.pi * v) := by
    rw [show Real.pi * s = Real.pi - Real.pi * v by dsimp only [v]; ring, Real.cos_pi_sub]
  rw [hsin_s, hcos_s]
  -- Numerator `v sinh(πy) - y sin(πv) = v (sinh(πy) - πy) + y (πv - sin(πv)) ≥ 2 v y (y² + v²)`:
  have hnum : 2 * v * y * (y ^ 2 + v ^ 2) ≤ v * Real.sinh (Real.pi * y) - y * Real.sin (Real.pi * v) := by
    have hsh : (Real.pi ^ 3 / 6) * y ^ 3 ≤ Real.sinh (Real.pi * y) - Real.pi * y := by
      have h := real_sinh_gt_cubic (mul_pos Real.pi_pos hy0)
      linarith [show (Real.pi * y) ^ 3 / 6 = (Real.pi ^ 3 / 6) * y ^ 3 by ring]
    have hsn : (2 * Real.pi / 3) * v ^ 3 ≤ Real.pi * v - Real.sin (Real.pi * v) := by
      have h := real_sub_sin_ge_cubic (u := Real.pi * v) (mul_nonneg Real.pi_pos.le hv0) (by nlinarith [Real.pi_pos])
      have hrew : (2 / (3 * Real.pi ^ 2)) * (Real.pi * v) ^ 3 = (2 * Real.pi / 3) * v ^ 3 := by
        field_simp [Real.pi_ne_zero]
      linarith
    have hpi3 : (2 : ℝ) ≤ Real.pi ^ 3 / 6 := by
      have h27 : (27 : ℝ) ≤ Real.pi ^ 3 := by
        have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 3) Real.pi_gt_three.le 3
        linarith [show (3 : ℝ) ^ 3 = 27 by norm_num]
      linarith
    have h2pi3 : (2 : ℝ) ≤ 2 * Real.pi / 3 := by linarith [Real.pi_gt_three]
    have ht1 : 2 * v * y ^ 3 ≤ v * (Real.sinh (Real.pi * y) - Real.pi * y) := by
      have h1 : 2 * y ^ 3 ≤ Real.sinh (Real.pi * y) - Real.pi * y :=
        (mul_le_mul_of_nonneg_right hpi3 (pow_nonneg hy0.le 3)).trans hsh
      exact (mul_le_mul_of_nonneg_left h1 hv0).trans_eq (by ring) |> le_of_eq_of_le (by ring)
    have ht2 : 2 * v ^ 3 * y ≤ y * (Real.pi * v - Real.sin (Real.pi * v)) := by
      have h1 : 2 * v ^ 3 ≤ Real.pi * v - Real.sin (Real.pi * v) :=
        (mul_le_mul_of_nonneg_right h2pi3 (pow_nonneg hv0 3)).trans hsn
      exact (mul_le_mul_of_nonneg_left h1 hy0.le).trans_eq (by ring) |> le_of_eq_of_le (by ring)
    linarith [show v * Real.sinh (Real.pi * y) - y * Real.sin (Real.pi * v) =
      v * (Real.sinh (Real.pi * y) - Real.pi * y) + y * (Real.pi * v - Real.sin (Real.pi * v)) by ring,
      show 2 * v * y * (y ^ 2 + v ^ 2) = 2 * v * y ^ 3 + 2 * v ^ 3 * y by ring]
  -- Denominator `cosh(πy) - cos(πv) = (cosh(πy) - 1) + (1 - cos(πv)) ≤ 800 * (y² + v²)`:
  have hden_pos : 0 < Real.cosh (Real.pi * y) + -Real.cos (Real.pi * v) := by
    have hcosh : 1 < Real.cosh (Real.pi * y) := by
      have := cosh_sub_one_ge_poly4 (Real.pi * y)
      have hpy : 0 < (Real.pi * y) ^ 2 / 2 := by positivity
      have hpy4 : 0 ≤ (Real.pi * y) ^ 4 / 24 := by positivity
      linarith
    linarith [Real.cos_le_one (Real.pi * v)]
  have hden_ub : Real.cosh (Real.pi * y) + -Real.cos (Real.pi * v) ≤ 800 * (y ^ 2 + v ^ 2) := by
    have hcos_ub : 1 - Real.cos (Real.pi * v) ≤ 8 * v ^ 2 := by
      have h1 : 1 - Real.cos (Real.pi * v) = 2 * Real.sin (Real.pi * v / 2) ^ 2 := by
        conv_lhs => rw [show Real.pi * v = 2 * (Real.pi * v / 2) by ring, Real.cos_two_mul']
        have := Real.sin_sq_add_cos_sq (Real.pi * v / 2); linarith
      rw [h1]
      have h2 := pow_le_pow_left₀ (Real.sin_nonneg_of_mem_Icc ⟨by positivity, by nlinarith [Real.pi_pos]⟩)
        (Real.sin_le (by positivity : 0 ≤ Real.pi * v / 2)) 2
      have hpi2 : Real.pi ^ 2 / 2 ≤ 8 := by nlinarith [Real.pi_lt_four, Real.pi_pos]
      have h3 : 2 * (Real.pi * v / 2) ^ 2 = (Real.pi ^ 2 / 2) * v ^ 2 := by ring
      nlinarith [sq_nonneg v]
    have hch_ub : Real.cosh (Real.pi * y) - 1 ≤ 800 * y ^ 2 := by
      have hcosh_pi : Real.cosh Real.pi ≤ 81 := by
        rw [Real.cosh_eq]
        have he1 : Real.exp Real.pi ≤ 81 := by
          have h1 : Real.exp Real.pi ≤ Real.exp 4 := Real.exp_le_exp.mpr Real.pi_lt_four.le
          have h2 : Real.exp 4 = (Real.exp 1) ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
          have h3 : (Real.exp 1) ^ 4 ≤ 3 ^ 4 :=
            pow_le_pow_left₀ (Real.exp_pos 1).le (by linarith [Real.exp_one_lt_d9]) 4
          linarith [show (3 : ℝ) ^ 4 = 81 by norm_num]
        have he2 : Real.exp (-Real.pi) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [Real.pi_pos])
        linarith
      have ht := taylor2_real_bound (f := Real.cosh) (f' := Real.sinh) (f'' := Real.cosh)
        (a := 0) (b := Real.pi) (M := 81) le_rfl Real.pi_pos.le (by norm_num)
        (fun t _ => Real.hasDerivAt_cosh t) (fun t _ => Real.hasDerivAt_sinh t)
        (fun t ht => by
          rw [abs_of_pos (Real.cosh_pos t)]
          have hmono : Real.cosh t ≤ Real.cosh Real.pi := by
            rw [Real.cosh_eq, Real.cosh_eq]
            have h1 : Real.exp t ≤ Real.exp Real.pi := Real.exp_le_exp.mpr ht.2
            have h2 : Real.exp (-t) + Real.exp t ≤ Real.exp (-Real.pi) + Real.exp Real.pi := by
              have hex : 0 ≤ (Real.exp Real.pi - Real.exp t) * (1 - Real.exp (-(Real.pi + t))) :=
                mul_nonneg (by linarith) (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith [ht.1, Real.pi_pos])))
              have hid : (Real.exp Real.pi - Real.exp t) * (1 - Real.exp (-(Real.pi + t))) =
                  Real.exp Real.pi + Real.exp (-Real.pi) - (Real.exp t + Real.exp (-t)) := by
                have e1 : Real.exp Real.pi * Real.exp (-(Real.pi + t)) = Real.exp (-t) := by
                  rw [← Real.exp_add]; congr 1; ring
                have e2 : Real.exp t * Real.exp (-(Real.pi + t)) = Real.exp (-Real.pi) := by
                  rw [← Real.exp_add]; congr 1; ring
                linarith [show (Real.exp Real.pi - Real.exp t) * (1 - Real.exp (-(Real.pi + t))) =
                  Real.exp Real.pi - Real.exp Real.pi * Real.exp (-(Real.pi + t)) -
                  Real.exp t + Real.exp t * Real.exp (-(Real.pi + t)) by ring]
              linarith
            linarith
          exact hmono.trans hcosh_pi)
        (Real.pi * y) ⟨by positivity, by nlinarith [Real.pi_pos]⟩
      simp only [Real.cosh_zero, Real.sinh_zero, zero_mul, sub_zero] at ht
      have h1 := (abs_le.mp ht).2
      have hpi2 : (81 / 2 : ℝ) * (Real.pi * y) ^ 2 ≤ 800 * y ^ 2 := by
        have hp : Real.pi ^ 2 ≤ 16 := by nlinarith [Real.pi_lt_four, Real.pi_pos]
        have hrew : (81 / 2 : ℝ) * (Real.pi * y) ^ 2 = ((81 / 2) * Real.pi ^ 2) * y ^ 2 := by ring
        nlinarith [sq_nonneg y]
      linarith
    linarith [sq_nonneg v]
  rw [le_div_iff₀ hden_pos]
  have hmul := mul_le_mul_of_nonneg_left hden_ub (show 0 ≤ (1 / 400 : ℝ) * v * y by positivity)
  linarith [show (1 / 400 : ℝ) * v * y * (800 * (y ^ 2 + v ^ 2)) = 2 * v * y * (y ^ 2 + v ^ 2) by ring]

/-- Quantitative vertical slope on `[-δ_neg, 1] × [0, 1]` (eq. (79) + small negative `s`). -/
lemma V0_y_quantitative_bound :
    ∃ (δ_neg c_v : ℝ), 0 < δ_neg ∧ δ_neg ≤ min (epsMax / 4) (1 / 16) ∧ 0 < c_v ∧
      ∀ s y : ℝ, -δ_neg ≤ s → s ≤ 1 → 0 ≤ y → y ≤ 1 →
        V0_y s y ≤ -c_v * (1 - s) * y := by
  -- Step A: Positive minimum `c_Zr` of `Re Z'` on `[0, 1] × [0, 1]`:
  let Kpos : Set ℂ := Set.Icc (0 : ℝ) 1 ×ℂ Set.Icc (0 : ℝ) 1
  have hKpos_comp : IsCompact Kpos := isCompact_Icc.reProdIm isCompact_Icc
  have hKpos_sub : Kpos ⊆ U_strip := fun w hw => ⟨by linarith [hw.1.1], by linarith [hw.1.2]⟩
  have hKpos_ne : Kpos.Nonempty := ⟨(0 : ℂ), ⟨by simp, by simp⟩, ⟨by simp, by simp⟩⟩
  have hZ1_cont : ContinuousOn (fun w : ℂ => (deriv Z w).re) Kpos :=
    Complex.continuous_re.comp_continuousOn ((Z_differentiableOn.deriv isOpen_U_strip).continuousOn.mono hKpos_sub)
  rcases hKpos_comp.exists_isMinOn hKpos_ne hZ1_cont with ⟨w_m, hwm_K, hwm_min⟩
  set c_Zr : ℝ := (deriv Z w_m).re
  have hc_Zr : 0 < c_Zr := re_deriv_Z_pos hwm_K.1.1 hwm_K.1.2
  -- Step B: For `s ∈ [-1/16, 0]` and `y ∈ [0, 1]`, FTC gives `V0_y s y = -y * Q s y` with `|Q s y - Q 0 y| ≤ C_Q |s|`!
  let Kneg : Set ℂ := Set.Icc (-1 / 16 : ℝ) 0 ×ℂ Set.Icc (0 : ℝ) 1
  have hKneg_comp : IsCompact Kneg := isCompact_Icc.reProdIm isCompact_Icc
  have hKneg_sub : Kneg ⊆ U_strip := fun w hw => ⟨by linarith [hw.1.1], by linarith [hw.1.2]⟩
  rcases hKneg_comp.exists_bound_of_continuousOn
      ((P_differentiableOn.deriv isOpen_U_strip).continuousOn.mono hKneg_sub) with ⟨MP1, hMP1⟩
  rcases hKneg_comp.exists_bound_of_continuousOn
      (((P_differentiableOn.deriv isOpen_U_strip).deriv isOpen_U_strip).continuousOn.mono hKneg_sub) with ⟨MP2, hMP2⟩
  rcases hKneg_comp.exists_bound_of_continuousOn
      ((Z_differentiableOn.deriv isOpen_U_strip).continuousOn.mono hKneg_sub) with ⟨MZ1, hMZ1⟩
  rcases hKneg_comp.exists_bound_of_continuousOn
      (((Z_differentiableOn.deriv isOpen_U_strip).deriv isOpen_U_strip).continuousOn.mono hKneg_sub) with ⟨MZ2, hMZ2⟩
  set B_P1 := max MP1 1; set B_P2 := max MP2 1; set B_Z1 := max MZ1 1; set B_Z2 := max MZ2 1
  set C_Q : ℝ := B_P2 * B_Z1 + B_P1 * B_Z2
  have hCQ_pos : 0 < C_Q := by
    have : (0 : ℝ) < B_P1 := lt_of_lt_of_le one_pos (le_max_right _ _)
    have : (0 : ℝ) < B_P2 := lt_of_lt_of_le one_pos (le_max_right _ _)
    have : (0 : ℝ) < B_Z1 := lt_of_lt_of_le one_pos (le_max_right _ _)
    have : (0 : ℝ) < B_Z2 := lt_of_lt_of_le one_pos (le_max_right _ _)
    positivity
  let δ_neg : ℝ := min (min (epsMax / 4) (1 / 16)) (1 / (4 * C_Q))
  have hδ_neg : 0 < δ_neg := lt_min (lt_min (by linarith [epsMax_pos]) (by norm_num)) (by positivity)
  let c_v : ℝ := min (c_Zr / 400) (1 / 8)
  have hc_v : 0 < c_v := lt_min (by positivity) (by norm_num)
  refine ⟨δ_neg, c_v, hδ_neg, min_le_left _ _, hc_v, fun s y hs1 hs2 hy0 hy1 => ?_⟩
  rcases eq_or_lt_of_le hy0 with rfl | hy_pos
  · -- At `y = 0`, `V0_y s 0 = 0`:
    unfold V0_y
    simp only [ofReal_zero, zero_mul, add_zero, P_ofReal_eq s, sub_self, zero_mul, zero_im, neg_zero, mul_zero, le_rfl]
  · by_cases hs0 : 0 ≤ s
    · -- Region `[0, 1] × (0, 1]`:
      set w : ℂ := (s : ℂ) + (y : ℂ) * I
      have hwK : w ∈ Kpos := ⟨⟨by simp [w, hs0], by simp [w, hs2]⟩, ⟨by simp [w, hy_pos.le], by simp [w, hy1]⟩⟩
      have hP_signs := P_vertical_signs hs0 hs2 hy_pos
      have hP_im := im_P_ge_linear hs0 hs2 hy_pos hy1
      have hZ_re : c_Zr ≤ (deriv Z w).re := hwm_min hwK
      have hZ_im : 0 < (deriv Z w).im := im_deriv_Z_pos (by simp [w, hs0]) (by simp [w, hs2]) (by simp [w, hy_pos])
      have ht1 : 0 ≤ ((P w).re - Preal s) * (deriv Z w).im := mul_nonneg (sub_nonneg.mpr hP_signs.2.le) hZ_im.le
      have ht2 : (c_Zr / 400) * (1 - s) * y ≤ (P w).im * (deriv Z w).re := by
        have h1 := mul_le_mul hP_im hZ_re hc_Zr.le hP_signs.1
        linarith [show (1 / 400 : ℝ) * (1 - s) * y * c_Zr = (c_Zr / 400) * (1 - s) * y by ring]
      have hcv_le : c_v ≤ c_Zr / 400 := min_le_left _ _
      have hcv_mul : c_v * (1 - s) * y ≤ (c_Zr / 400) * (1 - s) * y :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcv_le (by linarith)) hy_pos.le
      unfold V0_y
      rw [Complex.mul_im, Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, sub_zero]
      linarith
    · -- Region `[-δ_neg, 0) × (0, 1]`: use FTC `P(s+iy) - P(s) = I * y * ∫_0^1 P'(s + i u y) du`!
      push Not at hs0
      have hs_16 : -1 / 16 ≤ s := by
        have := (min_le_left (min (epsMax / 4) (1 / 16)) (1 / (4 * C_Q))).trans (min_le_right _ _); linarith
      have hs_CQ : -s ≤ 1 / (4 * C_Q) := by
        have := min_le_right (min (epsMax / 4) (1 / 16)) (1 / (4 * C_Q)); linarith
      let Q : ℝ → ℝ := fun r =>
        ((∫ u : ℝ in (0 : ℝ)..1, deriv P ((r : ℂ) + ((u * y : ℝ) : ℂ) * I)) *
          deriv Z ((r : ℂ) + (y : ℂ) * I)).re
      have hV0_fac : ∀ r ∈ Set.Icc (-1 / 16 : ℝ) 0, V0_y r y = -y * Q r := by
        intro r hr
        have hftc : P ((r : ℂ) + (y : ℂ) * I) - (Preal r : ℂ) =
            (I * (y : ℂ)) * ∫ u : ℝ in (0 : ℝ)..1, deriv P ((r : ℂ) + ((u * y : ℝ) : ℂ) * I) := by
          have hder : ∀ u ∈ Set.uIcc (0 : ℝ) 1,
              HasDerivAt (fun t : ℝ => P ((r : ℂ) + ((t * y : ℝ) : ℂ) * I))
                ((I * (y : ℂ)) * deriv P ((r : ℂ) + ((u * y : ℝ) : ℂ) * I)) u := by
            intro u hu
            rw [Set.uIcc_of_le zero_le_one] at hu
            have hmem : (r : ℂ) + ((u * y : ℝ) : ℂ) * I ∈ U_strip := ⟨by simp; linarith [hr.1], by simp; linarith [hr.2]⟩
            have hl : HasDerivAt (fun t : ℝ => (r : ℂ) + ((t * y : ℝ) : ℂ) * I) ((y : ℂ) * I) u := by
              have h1 : HasDerivAt (fun t : ℝ => t * y) y u := by simpa using (hasDerivAt_id' u).mul_const y
              exact (h1.ofReal_comp.mul_const I).const_add (r : ℂ)
            have hc : HasDerivAt (fun t : ℝ => P ((r : ℂ) + ((t * y : ℝ) : ℂ) * I))
                (((y : ℂ) * I) * deriv P ((r : ℂ) + ((u * y : ℝ) : ℂ) * I)) u := by
              simpa only [Function.comp_def, smul_eq_mul] using
                (P_differentiableOn.differentiableAt (isOpen_U_strip.mem_nhds hmem)).hasDerivAt.scomp u hl
            convert hc using 1; ring
          have hint : IntervalIntegrable (fun u : ℝ => (I * (y : ℂ)) * deriv P ((r : ℂ) + ((u * y : ℝ) : ℂ) * I))
              volume 0 1 := by
            refine ContinuousOn.intervalIntegrable ?_
            refine continuousOn_const.mul ((P_differentiableOn.deriv isOpen_U_strip).continuousOn.comp
              (continuous_const.add ((Complex.continuous_ofReal.comp (continuous_id.mul continuous_const)).mul continuous_const)).continuousOn
              fun u hu => ⟨by simp; linarith [hr.1], by simp; linarith [hr.2]⟩)
          have heq := intervalIntegral.integral_eq_sub_of_hasDerivAt hder hint
          rw [intervalIntegral.integral_const_mul] at heq
          simpa only [one_mul, zero_mul, ofReal_zero, add_zero, P_ofReal_eq r] using heq.symm
        unfold V0_y
        rw [hftc, show (I * (y : ℂ)) * (∫ u : ℝ in (0 : ℝ)..1, deriv P ((r : ℂ) + ((u * y : ℝ) : ℂ) * I)) *
          deriv Z ((r : ℂ) + (y : ℂ) * I) =
          (y : ℂ) * (I * ((∫ u : ℝ in (0 : ℝ)..1, deriv P ((r : ℂ) + ((u * y : ℝ) : ℂ) * I)) *
            deriv Z ((r : ℂ) + (y : ℂ) * I))) by ring]
        simp only [Q, mul_im, ofReal_re, ofReal_im, Complex.I_re, Complex.I_im,
          zero_mul, one_mul, add_zero, zero_add]
        ring
      -- Compute `Q 0 = 1 / (1 + y²) ≥ 1 / 2`:
      have hQ0 : 1 / 2 ≤ Q 0 := by
        have hV0_0 : V0_y 0 y = -y / (1 + y ^ 2) := by
          have heq_f : (fun u : ℝ => V0 0 u) = fun u : ℝ => -(1 / 2 : ℝ) * Real.log (1 + u ^ 2) := by
            ext u; unfold V0; simp only [ofReal_zero, zero_add, Preal_zero, zero_mul, sub_zero]
            exact re_D_left u
          have hd_log : HasDerivAt (fun u : ℝ => -(1 / 2 : ℝ) * Real.log (1 + u ^ 2)) (-y / (1 + y ^ 2)) y := by
            have h1 : HasDerivAt (fun u : ℝ => 1 + u ^ 2) (2 * y) y := by
              have := ((hasDerivAt_id' y).pow 2).const_add (1 : ℝ)
              convert this using 1; ring
            have h2 := (h1.log (by positivity)).const_mul (-(1 / 2 : ℝ))
            convert h2 using 1; field_simp [(by positivity : (0 : ℝ) < 1 + y ^ 2).ne']
          have hd_V := hasDerivAt_V0 (s := 0) (y := y) (by norm_num) (by norm_num)
          rw [heq_f] at hd_V
          exact hd_V.unique hd_log
        have hfac0 := hV0_fac 0 ⟨by norm_num, le_rfl⟩
        rw [hV0_0] at hfac0
        have hQ0_eq : Q 0 = 1 / (1 + y ^ 2) := by
          apply mul_left_cancel₀ (neg_ne_zero.mpr hy_pos.ne')
          rw [← hfac0]; ring
        rw [hQ0_eq]
        have hy2 : y ^ 2 ≤ 1 := by nlinarith
        rw [div_le_div_iff₀ two_pos (by positivity)]; linarith
      -- Bound `|Q s - Q 0| ≤ C_Q * |s|` via MVT on `P'` and `Z'`!
      have hQ_diff : |Q s - Q 0| ≤ C_Q * (-s) := by
        set I_s : ℂ := ∫ u : ℝ in (0 : ℝ)..1, deriv P ((s : ℂ) + ((u * y : ℝ) : ℂ) * I)
        set I_0 : ℂ := ∫ u : ℝ in (0 : ℝ)..1, deriv P ((0 : ℂ) + ((u * y : ℝ) : ℂ) * I)
        set Z_s : ℂ := deriv Z ((s : ℂ) + (y : ℂ) * I)
        set Z_0 : ℂ := deriv Z ((0 : ℂ) + (y : ℂ) * I)
        have hIs_norm : ‖I_s‖ ≤ B_P1 := by
          have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1) (C := B_P1)
            (f := fun u : ℝ => deriv P ((s : ℂ) + ((u * y : ℝ) : ℂ) * I)) fun u hu => by
              rw [Set.uIoc_of_le zero_le_one] at hu
              have huK : (s : ℂ) + ((u * y : ℝ) : ℂ) * I ∈ Kneg :=
                ⟨⟨by simp; exact hs_16, by simp; exact hs0.le⟩,
                 ⟨by simp; exact mul_nonneg hu.1.le hy_pos.le, by simp; nlinarith [hu.2]⟩⟩
              exact (hMP1 _ huK).trans (le_max_left _ _)
          simpa only [I_s, sub_zero, abs_one, mul_one] using h1
        have hZ0_norm : ‖Z_0‖ ≤ B_Z1 := by
          have hK : (0 : ℂ) + (y : ℂ) * I ∈ Kneg := ⟨⟨by simp; norm_num, by simp⟩, ⟨by simp; exact hy_pos.le, by simp; exact hy1⟩⟩
          exact (hMZ1 _ hK).trans (le_max_left _ _)
        have hI_diff : ‖I_s - I_0‖ ≤ B_P2 * (-s) := by
          have hint_s : IntervalIntegrable (fun u : ℝ => deriv P ((s : ℂ) + ((u * y : ℝ) : ℂ) * I)) volume 0 1 :=
            ((P_differentiableOn.deriv isOpen_U_strip).continuousOn.comp
              (continuous_const.add ((Complex.continuous_ofReal.comp (continuous_id.mul continuous_const)).mul continuous_const)).continuousOn
              fun u _ => ⟨by simp; linarith, by simp; linarith⟩).intervalIntegrable
          have hint_0 : IntervalIntegrable (fun u : ℝ => deriv P ((0 : ℂ) + ((u * y : ℝ) : ℂ) * I)) volume 0 1 :=
            ((P_differentiableOn.deriv isOpen_U_strip).continuousOn.comp
              (continuous_const.add ((Complex.continuous_ofReal.comp (continuous_id.mul continuous_const)).mul continuous_const)).continuousOn
              fun u _ => ⟨by simp, by simp⟩).intervalIntegrable
          rw [show I_s - I_0 = ∫ u : ℝ in (0 : ℝ)..1,
            (deriv P ((s : ℂ) + ((u * y : ℝ) : ℂ) * I) - deriv P ((0 : ℂ) + ((u * y : ℝ) : ℂ) * I)) by
            exact (intervalIntegral.integral_sub hint_s hint_0).symm]
          have hpt := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1) (C := B_P2 * (-s)) fun u hu => by
            rw [Set.uIoc_of_le zero_le_one] at hu
            have hmv := Convex.norm_image_sub_le_of_norm_deriv_le
              (f := fun r : ℝ => deriv P ((r : ℂ) + ((u * y : ℝ) : ℂ) * I)) (C := B_P2)
              (fun r hr => by
                have hmem : (r : ℂ) + ((u * y : ℝ) : ℂ) * I ∈ U_strip := ⟨by simp; linarith [hr.1], by simp; linarith [hr.2]⟩
                have hl : HasDerivAt (fun t : ℝ => (t : ℂ) + ((u * y : ℝ) : ℂ) * I) (1 : ℂ) r :=
                  ((hasDerivAt_id r).ofReal_comp).add_const _
                exact (((P_differentiableOn.deriv isOpen_U_strip).differentiableAt (isOpen_U_strip.mem_nhds hmem)).hasDerivAt.scomp r hl).differentiableAt)
              (fun r hr => by
                have hmem : (r : ℂ) + ((u * y : ℝ) : ℂ) * I ∈ U_strip := ⟨by simp; linarith [hr.1], by simp; linarith [hr.2]⟩
                have hl : HasDerivAt (fun t : ℝ => (t : ℂ) + ((u * y : ℝ) : ℂ) * I) (1 : ℂ) r :=
                  ((hasDerivAt_id r).ofReal_comp).add_const _
                have hd : HasDerivAt (fun t : ℝ => deriv P ((t : ℂ) + ((u * y : ℝ) : ℂ) * I))
                    (deriv (deriv P) ((r : ℂ) + ((u * y : ℝ) : ℂ) * I)) r := by
                  simpa only [Function.comp_def, smul_eq_mul, one_mul] using
                    ((P_differentiableOn.deriv isOpen_U_strip).differentiableAt (isOpen_U_strip.mem_nhds hmem)).hasDerivAt.scomp r hl
                rw [hd.deriv]
                have hK : (r : ℂ) + ((u * y : ℝ) : ℂ) * I ∈ Kneg :=
                  ⟨⟨by simp; linarith [hr.1], by simp; exact hr.2⟩,
                   ⟨by simp; exact mul_nonneg hu.1.le hy_pos.le, by simp; nlinarith [hu.2]⟩⟩
                exact (hMP2 _ hK).trans (le_max_left _ _))
              (convex_Icc s 0) ⟨hs0.le, le_rfl⟩ ⟨le_rfl, hs0.le⟩
            simpa only [ofReal_zero, Real.norm_eq_abs, sub_zero, abs_of_neg hs0] using hmv
          simpa using hpt
        have hZ_diff : ‖Z_s - Z_0‖ ≤ B_Z2 * (-s) := by
          have hmv := Convex.norm_image_sub_le_of_norm_deriv_le
            (f := fun r : ℝ => deriv Z ((r : ℂ) + (y : ℂ) * I)) (C := B_Z2)
            (fun r hr => by
              have hmem : (r : ℂ) + (y : ℂ) * I ∈ U_strip := ⟨by simp; linarith [hr.1], by simp; linarith [hr.2]⟩
              have hl : HasDerivAt (fun t : ℝ => (t : ℂ) + (y : ℂ) * I) (1 : ℂ) r :=
                ((hasDerivAt_id r).ofReal_comp).add_const _
              exact (((Z_differentiableOn.deriv isOpen_U_strip).differentiableAt (isOpen_U_strip.mem_nhds hmem)).hasDerivAt.scomp r hl).differentiableAt)
            (fun r hr => by
              have hmem : (r : ℂ) + (y : ℂ) * I ∈ U_strip := ⟨by simp; linarith [hr.1], by simp; linarith [hr.2]⟩
              have hl : HasDerivAt (fun t : ℝ => (t : ℂ) + (y : ℂ) * I) (1 : ℂ) r :=
                ((hasDerivAt_id r).ofReal_comp).add_const _
              have hd : HasDerivAt (fun t : ℝ => deriv Z ((t : ℂ) + (y : ℂ) * I))
                  (deriv (deriv Z) ((r : ℂ) + (y : ℂ) * I)) r := by
                simpa only [Function.comp_def, smul_eq_mul, one_mul] using
                  ((Z_differentiableOn.deriv isOpen_U_strip).differentiableAt (isOpen_U_strip.mem_nhds hmem)).hasDerivAt.scomp r hl
              rw [hd.deriv]
              have hK : (r : ℂ) + (y : ℂ) * I ∈ Kneg :=
                ⟨⟨by simp; linarith [hr.1], by simp; exact hr.2⟩, ⟨by simp; exact hy_pos.le, by simp; exact hy1⟩⟩
              exact (hMZ2 _ hK).trans (le_max_left _ _))
            (convex_Icc s 0) ⟨hs0.le, le_rfl⟩ ⟨le_rfl, hs0.le⟩
          simpa only [Z_s, Z_0, ofReal_zero, Real.norm_eq_abs, sub_zero, abs_of_neg hs0] using hmv
        have hrew : I_s * Z_s - I_0 * Z_0 = (I_s - I_0) * Z_0 + I_s * (Z_s - Z_0) := by ring
        have hBP2_nn : 0 ≤ B_P2 * (-s) := mul_nonneg (le_trans zero_le_one (le_max_right _ _)) (by linarith)
        have hBP1_nn : 0 ≤ B_P1 := le_trans zero_le_one (le_max_right _ _)
        calc |Q s - Q 0| = |(I_s * Z_s - I_0 * Z_0).re| := by dsimp only [Q, I_s, I_0, Z_s, Z_0]; simp [ofReal_zero]
          _ ≤ ‖I_s * Z_s - I_0 * Z_0‖ := Complex.abs_re_le_norm _
          _ ≤ ‖(I_s - I_0) * Z_0‖ + ‖I_s * (Z_s - Z_0)‖ := by rw [hrew]; exact norm_add_le _ _
          _ = ‖I_s - I_0‖ * ‖Z_0‖ + ‖I_s‖ * ‖Z_s - Z_0‖ := by rw [norm_mul, norm_mul]
          _ ≤ (B_P2 * (-s)) * B_Z1 + B_P1 * (B_Z2 * (-s)) :=
              add_le_add (mul_le_mul hI_diff hZ0_norm (norm_nonneg _) hBP2_nn)
                (mul_le_mul hIs_norm hZ_diff (norm_nonneg _) hBP1_nn)
          _ = C_Q * (-s) := by dsimp only [C_Q]; ring
      have hCQ_s : C_Q * (-s) ≤ 1 / 4 := by
        have := mul_le_mul_of_nonneg_left hs_CQ hCQ_pos.le
        have hrew : C_Q * (1 / (4 * C_Q)) = 1 / 4 := by field_simp [hCQ_pos.ne']
        linarith
      have hQs_ge : 1 / 4 ≤ Q s := by linarith [(abs_le.mp hQ_diff).1]
      have h1ms_le2 : 1 - s ≤ 2 := by linarith
      have hcv_18 : c_v ≤ 1 / 8 := min_le_right _ _
      have hcv_prod : c_v * (1 - s) ≤ 1 / 4 := by nlinarith only [hcv_18, h1ms_le2, hc_v]
      rw [hV0_fac s ⟨hs_16, hs0.le⟩]
      nlinarith only [hQs_ge, hcv_prod, hy_pos]

/-- Compact drop of `V0` at `y = 1` on `[0, 1]`, extended to all `y ≥ 1`. -/
lemma V0_drop_ge_one :
    ∃ η₁ : ℝ, 0 < η₁ ∧ ∀ s : ℝ, 0 ≤ s → s ≤ 1 → ∀ y : ℝ, 1 ≤ y →
      V0 s y - V0 s 0 ≤ -η₁ := by
  let g : ℝ → ℝ := fun s => V0 s 1 - V0 s 0
  have hg_cont : ContinuousOn g (Set.Icc 0 1) := by
    have hline1 : Continuous (fun s : ℝ => (s : ℂ) + ((1 : ℝ) : ℂ) * I) := Complex.continuous_ofReal.add continuous_const
    have hmaps1 : MapsTo (fun s : ℝ => (s : ℂ) + ((1 : ℝ) : ℂ) * I) (Set.Icc (0 : ℝ) 1) U_strip := fun s hs =>
      ⟨by simp; linarith [hs.1], by simp; linarith [hs.2]⟩
    have hV1 : ContinuousOn (fun s : ℝ => V0 s 1) (Set.Icc 0 1) := by
      unfold V0
      refine Complex.continuous_re.continuousOn.comp ?_ (mapsTo_univ _ _)
      refine (D_differentiableOn.continuousOn.comp hline1.continuousOn hmaps1).sub ?_
      exact (Complex.continuous_ofReal.continuousOn.comp Preal_continuousOn (mapsTo_univ _ _)).mul
        (Z_differentiableOn.continuousOn.comp hline1.continuousOn hmaps1)
    have hV0c : ContinuousOn (fun s : ℝ => V0 s 0) (Set.Icc 0 1) := by
      unfold V0
      refine Complex.continuous_re.continuousOn.comp ?_ (mapsTo_univ _ _)
      have hmaps0 : MapsTo (fun s : ℝ => (s : ℂ) + ((0 : ℝ) : ℂ) * I) (Set.Icc (0 : ℝ) 1) U_strip :=
        fun s hs => ⟨by simp; linarith [hs.1], by simp; linarith [hs.2]⟩
      refine (D_differentiableOn.continuousOn.comp (Complex.continuous_ofReal.add continuous_const).continuousOn hmaps0).sub ?_
      exact (Complex.continuous_ofReal.continuousOn.comp Preal_continuousOn (mapsTo_univ _ _)).mul
        (Z_differentiableOn.continuousOn.comp (Complex.continuous_ofReal.add continuous_const).continuousOn hmaps0)
    exact hV1.sub hV0c
  rcases isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr zero_le_one) hg_cont with ⟨s_m, hsm_mem, hsm_max⟩
  have hneg : g s_m < 0 := by
    have hlt := vertical_descent_strictAnti hsm_mem.1 hsm_mem.2 (le_rfl : (0 : ℝ) ∈ Set.Ici 0)
      (zero_le_one : (1 : ℝ) ∈ Set.Ici 0) one_pos
    simpa [g, V0] using sub_neg.mpr hlt
  refine ⟨-g s_m, neg_pos.mpr hneg, fun s hs0 hs1 y hy1 => ?_⟩
  have h1 : V0 s y ≤ V0 s 1 := (vertical_descent_strictAnti hs0 hs1).antitoneOn
    (zero_le_one : (1 : ℝ) ∈ Set.Ici 0) (by linarith : (0 : ℝ) ≤ y) hy1
  have h2 : V0 s 1 - V0 s 0 ≤ g s_m := hsm_max ⟨hs0, hs1⟩
  linarith

/-! ### 4. Tilted holomorphic phase `F_tilt`, uniform saddle-point asymptotic, eqs. (76) & (82) -/

/-- Tilted holomorphic phase `F_{ε,x}(w) = D(w) + ε ψ(w) - x Z(w)`. -/
def F_tilt (ε x : ℝ) (w : ℂ) : ℂ := D w + (ε : ℂ) * psiTilt w - (x : ℂ) * Z w

lemma F_tilt_conj {ε x : ℝ} {w : ℂ} (hwU : w ∈ U_strip)
    (hw1 : -2 * deltaTilt < w.re) (hw2 : w.re < 2 - 2 * deltaTilt) :
    F_tilt ε x (starRingEnd ℂ w) = starRingEnd ℂ (F_tilt ε x w) := by
  unfold F_tilt
  rw [D_conj hwU, psiTilt_conj hw1 hw2, Z_conj]
  simp only [map_sub, map_add, map_mul, Complex.conj_ofReal]

lemma F_tilt_ofReal_im {ε x s : ℝ} (hs1 : -epsMax ≤ s) (hs2 : s ≤ 1 + epsMax) :
    (F_tilt ε x (s : ℂ)).im = 0 := by
  have hmem : (s : ℂ) ∈ U_strip := ⟨by simp; linarith [epsMax_le_eighth], by simp; linarith [epsMax_le_eighth]⟩
  have hc := F_tilt_conj (ε := ε) (x := x) hmem
    (by simp; linarith [epsMax_le_deltaTilt, deltaTilt_pos])
    (by simp; linarith [epsMax_le_deltaTilt, deltaTilt_le_eighth])
  rw [Complex.conj_ofReal] at hc
  have him := congrArg Complex.im hc
  simp only [Complex.conj_im] at him; linarith

set_option maxHeartbeats 800000 in
/-- **Master uniform saddle-point lower bound for `K_{m,ε}(x)` on `[0, xCutoff ε]`** (Section 15):
for every sufficiently small fixed `ε > 0`, there exist `c > 0`, `M₀ > 0`, and a saddle map
`s_map : ℝ → ℝ` with `s_map x ∈ [-2ε, r_end ε]`, `s_map 0 ∈ [-2ε, 0]`, and
`c * m^(-1/2) * exp(m * Re F_{ε,x}(s_map x)) ≤ K_{m,ε}(x)` for all `m ≥ M₀` and `x ∈ [0, xCutoff ε]`. -/
theorem tilted_saddle_lower_bound :
    ∃ ε_low : ℝ, 0 < ε_low ∧ ε_low ≤ epsMax ∧
      ∀ ε : ℝ, 0 < ε → ε ≤ ε_low →
        ∃ (c M₀ : ℝ) (s_map : ℝ → ℝ), 0 < c ∧ 0 < M₀ ∧
          (∀ x ∈ Set.Icc (0 : ℝ) (xCutoff ε), s_map x ∈ Set.Icc (-2 * ε) (r_end ε) ∧ P_tilt ε (s_map x) = x) ∧
          s_map 0 ∈ Set.Icc (-2 * ε) 0 ∧
          (∀ m : ℝ, M₀ ≤ m → ∀ x ∈ Set.Icc (0 : ℝ) (xCutoff ε),
            c * m ^ (-(1 / 2 : ℝ)) * Real.exp (m * (F_tilt ε x (s_map x : ℂ)).re) ≤ K_tilt m ε x) := by
  rcases tilted_saddle_properties with
    ⟨δ₀, c_Z, M_g, ε_sad, hδ₀, hδ₀_le, hc_Z, hM_g, hε_sad, hε_sad_le, hstrip_bd, hsad_prop⟩
  rcases V0_y_quantitative_bound with ⟨δ_neg, c_v, hδ_neg, hδ_neg_le, hc_v, hV0y_bd⟩
  rcases V0_drop_ge_one with ⟨η₁, hη₁, hdrop1⟩
  rcases uniform_strip_bounds with ⟨M_u, hM_u, hbd_u⟩
  have hopenPsi : IsOpen {w : ℂ | -2 * deltaTilt < w.re ∧ w.re < 2 - 2 * deltaTilt} :=
    (isOpen_lt continuous_const Complex.continuous_re).inter (isOpen_lt Complex.continuous_re continuous_const)
  -- Compact box `Kbox = [-2 δ₀, 1] × [-1, 1]` for uniform `C^3` & perturbation bounds:
  let Kbox : Set ℂ := Set.Icc (-2 * δ₀) 1 ×ℂ Set.Icc (-1 : ℝ) 1
  have hKbox_comp : IsCompact Kbox := isCompact_Icc.reProdIm isCompact_Icc
  have hδ₀_eps : δ₀ ≤ epsMax / 4 := hδ₀_le.trans (min_le_left _ _)
  have hδ₀_16 : δ₀ ≤ 1 / 16 := hδ₀_le.trans (min_le_right _ _)
  have hKbox_U : Kbox ⊆ U_strip := fun w hw => ⟨by linarith [hw.1.1, hδ₀_16], by linarith [hw.1.2]⟩
  have hKbox_Psi : Kbox ⊆ {w : ℂ | -2 * deltaTilt < w.re ∧ w.re < 2 - 2 * deltaTilt} := fun w hw =>
    ⟨by linarith [hw.1.1, hδ₀_eps, epsMax_le_deltaTilt, deltaTilt_pos],
     by linarith [hw.1.2, deltaTilt_le_eighth]⟩
  have hD1 : DifferentiableOn ℂ (deriv D) U_strip := D_differentiableOn.deriv isOpen_U_strip
  have hD2 : DifferentiableOn ℂ (deriv (deriv D)) U_strip := hD1.deriv isOpen_U_strip
  have hD3 : DifferentiableOn ℂ (deriv (deriv (deriv D))) U_strip := hD2.deriv isOpen_U_strip
  have hZ1 : DifferentiableOn ℂ (deriv Z) U_strip := Z_differentiableOn.deriv isOpen_U_strip
  have hZ2 : DifferentiableOn ℂ (deriv (deriv Z)) U_strip := hZ1.deriv isOpen_U_strip
  have hZ3 : DifferentiableOn ℂ (deriv (deriv (deriv Z))) U_strip := hZ2.deriv isOpen_U_strip
  rcases hKbox_comp.exists_bound_of_continuousOn (hD3.continuousOn.mono hKbox_U) with ⟨MD3, hMD3⟩
  rcases hKbox_comp.exists_bound_of_continuousOn (hZ3.continuousOn.mono hKbox_U) with ⟨MZ3, hMZ3⟩
  rcases hKbox_comp.exists_bound_of_continuousOn (hZ2.continuousOn.mono hKbox_U) with ⟨MZ2, hMZ2⟩
  rcases hKbox_comp.exists_bound_of_continuousOn ((P_differentiableOn.deriv isOpen_U_strip).continuousOn.mono hKbox_U)
    with ⟨MP1, hMP1⟩
  rcases hKbox_comp.exists_bound_of_continuousOn (W_win_differentiable.deriv.continuous.continuousOn) with ⟨LW0, hLW0⟩
  let B_Z2 : ℝ := max MZ2 1
  let B_P1 : ℝ := max MP1 1
  have hB_Z2 : 0 < B_Z2 := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hB_P1 : 0 < B_P1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  let C_R : ℝ := M_psi + M_g * B_Z2
  have hCR_pos : 0 < C_R := by
    have := M_psi_pos; have := mul_pos hM_g hB_Z2; linarith
  -- Global drop error constant for `y ≥ 1`:
  let C_drop : ℝ := 4 * (M_u + B_P1 * M_u) + 2 * (M_psi + M_g * M_u)
  have hCdrop_pos : 0 < C_drop := by
    have := M_psi_pos; have := mul_pos hB_P1 hM_u; have := mul_pos hM_g hM_u; linarith
  -- Choose `ε_low > 0` small enough for saddle existence, negative-`s` slope, vertical perturbation, and `y ≥ 1` drop!
  let e_v : ℝ := (c_v / (4 * C_R)) ^ (2 : ℕ)
  let e_d : ℝ := η₁ / (2 * C_drop)
  let e_cut : ℝ := (pCrit / 2) ^ (4 / 3 : ℝ)
  let ε_low : ℝ := min (min ε_sad (δ_neg / 2)) (min (min e_v e_d) e_cut)
  have hε_low_pos : 0 < ε_low := by
    have hev : 0 < e_v := pow_pos (by positivity) 2
    have hed : 0 < e_d := div_pos hη₁ (by positivity)
    have hec : 0 < e_cut := Real.rpow_pos_of_pos (half_pos pCrit_pos) _
    exact lt_min (lt_min hε_sad (half_pos hδ_neg)) (lt_min (lt_min hev hed) hec)
  have hε_low_max : ε_low ≤ epsMax :=
    ((min_le_left _ _).trans (min_le_left _ _)).trans (hε_sad_le.trans ((min_le_left _ _).trans
      (hδ₀_eps.trans (by linarith [epsMax_pos]))))
  refine ⟨ε_low, hε_low_pos, hε_low_max, fun ε hε0 hε => ?_⟩
  have hε_sad' : ε ≤ ε_sad := hε.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hε_dneg : 2 * ε ≤ δ_neg := by
    have := hε.trans ((min_le_left _ _).trans (min_le_right _ _)); linarith
  have hε_ev : ε ≤ e_v := hε.trans (((min_le_right _ _).trans (min_le_left _ _)).trans (min_le_left _ _))
  have hε_ed : ε ≤ e_d := hε.trans (((min_le_right _ _).trans (min_le_left _ _)).trans (min_le_right _ _))
  have hε_ecut : ε ≤ e_cut := hε.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hε_δ₀ : ε ≤ δ₀ := hε_sad'.trans (hε_sad_le.trans (min_le_left _ _))
  have hε_16 : ε ≤ 1 / 16 := hε_sad'.trans (hε_sad_le.trans (min_le_right _ _))
  have hε_max : ε ≤ epsMax := hε.trans hε_low_max
  have hxcut_pos : 0 < xCutoff ε := lt_of_lt_of_le (half_pos pCrit_pos) (xCutoff_ge_half_pCrit hε0.le hε_ecut)
  have hxcut_lt : xCutoff ε < pCrit := xCutoff_lt_pCrit hε0
  obtain ⟨hrend_gt, hrend_le1, hPlo, hPhi, hPderiv_lb, hPmono, hPuniq⟩ := hsad_prop ε hε0 hε_sad'
  -- Define the unique saddle map `s_map : ℝ → ℝ` on `[0, xCutoff ε]`:
  let s_map : ℝ → ℝ := fun x =>
    if h : x ∈ Set.Icc (0 : ℝ) (xCutoff ε) then Classical.choose (hPuniq x h) else 0
  have hs_spec : ∀ x ∈ Set.Icc (0 : ℝ) (xCutoff ε),
      s_map x ∈ Set.Icc (-2 * ε) (r_end ε) ∧ P_tilt ε (s_map x) = x := fun x hx => by
    simp only [s_map, hx, ↓reduceDIte]
    exact (Classical.choose_spec (hPuniq x hx)).1
  have hs_0_mem : s_map 0 ∈ Set.Icc (-2 * ε) 0 := by
    have h0 := hs_spec 0 ⟨le_rfl, hxcut_pos.le⟩
    refine ⟨h0.1.1, ?_⟩
    by_contra hpos
    push Not at hpos
    have hP0 : P_tilt ε 0 = ε * T := by unfold P_tilt; rw [Preal_zero, g_pert_zero, zero_add]
    have hrend_nn : 0 ≤ r_end ε := by
      unfold r_end
      have h1 : ε ^ (3 / 8 : ℝ) ≤ 1 := Real.rpow_le_one hε0.le (by linarith) (by norm_num)
      linarith
    have hlt := hPmono ⟨by linarith, hrend_nn⟩ h0.1 hpos
    rw [hP0, h0.2] at hlt
    linarith [mul_pos hε0 T_pos]
  -- Step 1: Curvature bounds `0 < α₀ ≤ A(x) ≤ α₁` on `x ∈ [0, xCutoff ε]`:
  let A_s : ℝ → ℝ := fun s => P_tilt_deriv ε s * (deriv Z (s : ℂ)).re
  set α₀ : ℝ := ((1 / 12 : ℝ) * ε ^ (3 / 8 : ℝ)) * c_Z
  have hα₀ : 0 < α₀ := mul_pos (mul_pos (by norm_num) (Real.rpow_pos_of_pos hε0 _)) hc_Z
  set α₁ : ℝ := (B_P1 + ε * M_g) * M_u + α₀
  have hα₁ : α₀ ≤ α₁ := by
    dsimp only [α₁]; linarith [mul_nonneg (add_nonneg hB_P1.le (mul_nonneg hε0.le hM_g.le)) hM_u.le]
  have hA_bds : ∀ s ∈ Set.Icc (-2 * ε) (r_end ε), α₀ ≤ A_s s ∧ A_s s ≤ α₁ := by
    intro s hs
    have hs_big : s ∈ Set.Icc (-2 * δ₀) 1 := ⟨by linarith [hs.1], hs.2.trans hrend_le1⟩
    have hZ_lo : c_Z ≤ (deriv Z (s : ℂ)).re := (hstrip_bd s hs_big).1
    have hZ_hi : (deriv Z (s : ℂ)).re ≤ M_u :=
      (Complex.re_le_norm _).trans (hbd_u (s : ℂ) (by simp; linarith [hs_big.1, hδ₀_16])
        (by simp; linarith [hs_big.2])).2.1
    have hP_lo : (1 / 12 : ℝ) * ε ^ (3 / 8 : ℝ) ≤ P_tilt_deriv ε s := hPderiv_lb s hs
    have hP_hi : P_tilt_deriv ε s ≤ B_P1 + ε * M_g := by
      unfold P_tilt_deriv
      have h1 : (deriv P (s : ℂ)).re ≤ B_P1 := by
        have hK : (s : ℂ) ∈ Kbox := ⟨⟨by simp; linarith [hs_big.1], by simp; exact hs_big.2⟩, ⟨by simp, by simp⟩⟩
        exact (Complex.re_le_norm _).trans ((hMP1 _ hK).trans (le_max_left _ _))
      have h2 : g_pert_deriv s ≤ M_g := (abs_le.mp (hstrip_bd s hs_big).2.2.2).2
      have h3 := mul_le_mul_of_nonneg_left h2 hε0.le
      linarith
    have hPlo_nn : 0 ≤ (1 / 12 : ℝ) * ε ^ (3 / 8 : ℝ) := mul_nonneg (by norm_num) (Real.rpow_pos_of_pos hε0 _).le
    refine ⟨mul_le_mul hP_lo hZ_lo hc_Z.le (le_trans hPlo_nn hP_lo), ?_⟩
    have hprod : A_s s ≤ (B_P1 + ε * M_g) * M_u :=
      mul_le_mul hP_hi hZ_hi (lt_of_lt_of_le hc_Z hZ_lo).le (by positivity)
    dsimp only [α₁]; linarith
  -- Step 2: Uniform 3rd-derivative bound `M3_raw` for `F_tilt ε x` on `Kbox`:
  set M3_raw : ℝ := max MD3 0 + ε * M_psi + pCrit * max MZ3 0
  have hM3_raw_nn : 0 ≤ M3_raw := by
    have := M_psi_pos; have := pCrit_pos; positivity
  set M₃ : ℝ := M3_raw / 6
  have hM₃_nn : 0 ≤ M₃ := by positivity
  set r₀ : ℝ := min 1 (α₀ / (4 * max M₃ 1))
  have hr₀ : 0 < r₀ := lt_min one_pos (by positivity)
  have hr₀_le1 : r₀ ≤ 1 := min_le_left _ _
  -- Step 3: Vertical decrease on `[0, 1]` and uniform drop on `[r₀, ∞)`!
  have hCR_small : ε * C_R ≤ (c_v / 4) * ε ^ (3 / 8 : ℝ) := by
    have h58_le_12 : ε ^ (5 / 8 : ℝ) ≤ ε ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_ge hε0 (by linarith) (by norm_num)
    have h12 : ε ^ (1 / 2 : ℝ) ≤ c_v / (4 * C_R) := by
      have h := Real.rpow_le_rpow hε0.le hε_ev (by norm_num : (0 : ℝ) ≤ 1 / 2)
      dsimp only [e_v] at h
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity : 0 ≤ c_v / (4 * C_R)),
        show ((2 : ℕ) : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, Real.rpow_one] at h
      exact h
    have hsplit : ε = ε ^ (3 / 8 : ℝ) * ε ^ (5 / 8 : ℝ) := by rw [← Real.rpow_add hε0]; norm_num
    have h1 := mul_le_mul_of_nonneg_left (h58_le_12.trans h12)
      (mul_nonneg hCR_pos.le (Real.rpow_pos_of_pos hε0 (3 / 8 : ℝ)).le)
    have hrew : C_R * ε ^ (3 / 8 : ℝ) * (c_v / (4 * C_R)) = (c_v / 4) * ε ^ (3 / 8 : ℝ) := by
      field_simp [hCR_pos.ne']
    calc ε * C_R = C_R * ε ^ (3 / 8 : ℝ) * ε ^ (5 / 8 : ℝ) := by rw [mul_comm, mul_assoc, ← hsplit]
      _ ≤ C_R * ε ^ (3 / 8 : ℝ) * (c_v / (4 * C_R)) := h1
      _ = (c_v / 4) * ε ^ (3 / 8 : ℝ) := hrew
  have hvert_anti : ∀ x ∈ Set.Icc (0 : ℝ) (xCutoff ε),
      AntitoneOn (fun y : ℝ => (F_tilt ε x ((s_map x : ℂ) + (y : ℂ) * I)).re) (Set.Icc 0 1) := by
    intro x hx
    set s := s_map x
    have hs_mem := (hs_spec x hx).1
    have hs_eq := (hs_spec x hx).2
    have hs_big : s ∈ Set.Icc (-2 * δ₀) 1 := ⟨by linarith [hs_mem.1], hs_mem.2.trans hrend_le1⟩
    let Ry : ℝ → ℝ := fun y =>
      -((deriv psiTilt ((s : ℂ) + (y : ℂ) * I) - (g_pert s : ℂ) * deriv Z ((s : ℂ) + (y : ℂ) * I))).im
    have hF_split : ∀ y : ℝ, (F_tilt ε x ((s : ℂ) + (y : ℂ) * I)).re =
        V0 s y + ε * (psiTilt ((s : ℂ) + (y : ℂ) * I) - (g_pert s : ℂ) * Z ((s : ℂ) + (y : ℂ) * I)).re := by
      intro y; unfold F_tilt V0
      rw [← hs_eq]; unfold P_tilt
      simp only [sub_re, add_re, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero]; ring
    have hd_pert : ∀ y ∈ Set.Icc (0 : ℝ) 1,
        HasDerivAt (fun u : ℝ => (psiTilt ((s : ℂ) + (u : ℂ) * I) - (g_pert s : ℂ) * Z ((s : ℂ) + (u : ℂ) * I)).re)
          (Ry y) y := by
      intro y hy
      have hK : (s : ℂ) + (y : ℂ) * I ∈ Kbox :=
        ⟨⟨by simp; linarith [hs_big.1], by simp; exact hs_big.2⟩, ⟨by simp; linarith [hy.1], by simp; exact hy.2⟩⟩
      have hl : HasDerivAt (fun u : ℝ => (s : ℂ) + (u : ℂ) * I) I y := by
        simpa using ((hasDerivAt_id y).ofReal_comp.mul_const I).const_add (s : ℂ)
      have hd_w : HasDerivAt (fun w : ℂ => psiTilt w - (g_pert s : ℂ) * Z w)
          (deriv psiTilt ((s : ℂ) + (y : ℂ) * I) - (g_pert s : ℂ) * deriv Z ((s : ℂ) + (y : ℂ) * I))
          ((s : ℂ) + (y : ℂ) * I) :=
        (psiTilt_differentiableOn.differentiableAt (hopenPsi.mem_nhds (hKbox_Psi hK))).hasDerivAt.sub
          ((Z_differentiableAt (hKbox_U hK)).hasDerivAt.const_mul (g_pert s : ℂ))
      have hc := hd_w.scomp y hl
      rw [smul_eq_mul] at hc
      have hre := Complex.reCLM.hasFDerivAt.comp_hasDerivAt y hc
      simpa only [Ry, Function.comp_def, Complex.reCLM_apply, Complex.I_mul_re] using hre
    have hRy_bd : ∀ y ∈ Set.Icc (0 : ℝ) 1, |Ry y| ≤ C_R * y := by
      have hRy0 : Ry 0 = 0 := by
        dsimp only [Ry]
        rw [ofReal_zero, zero_mul, add_zero, Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, add_zero]
        rw [deriv_psiTilt_ofReal_im (by linarith [hs_big.1, hδ₀_eps, epsMax_le_deltaTilt, deltaTilt_pos])
            (by linarith [hs_big.2, deltaTilt_le_eighth]),
          deriv_Z_ofReal_im (by linarith [hs_big.1, hδ₀_16]) (by linarith [hs_big.2])]
        ring
      have hd_Ry : ∀ u ∈ Set.Icc (0 : ℝ) 1, HasDerivAt Ry
          (-(deriv (deriv psiTilt) ((s : ℂ) + (u : ℂ) * I) -
            (g_pert s : ℂ) * deriv (deriv Z) ((s : ℂ) + (u : ℂ) * I)).re) u := by
        intro u hu
        have hK : (s : ℂ) + (u : ℂ) * I ∈ Kbox :=
          ⟨⟨by simp; linarith [hs_big.1], by simp; exact hs_big.2⟩, ⟨by simp; linarith [hu.1], by simp; exact hu.2⟩⟩
        have hl : HasDerivAt (fun t : ℝ => (s : ℂ) + (t : ℂ) * I) I u := by
          simpa using ((hasDerivAt_id u).ofReal_comp.mul_const I).const_add (s : ℂ)
        have hd_w : HasDerivAt (fun w : ℂ => deriv psiTilt w - (g_pert s : ℂ) * deriv Z w)
            (deriv (deriv psiTilt) ((s : ℂ) + (u : ℂ) * I) -
              (g_pert s : ℂ) * deriv (deriv Z) ((s : ℂ) + (u : ℂ) * I)) ((s : ℂ) + (u : ℂ) * I) :=
          ((psiTilt_differentiableOn.deriv hopenPsi).differentiableAt (hopenPsi.mem_nhds (hKbox_Psi hK))).hasDerivAt.sub
            ((hZ1.differentiableAt (isOpen_U_strip.mem_nhds (hKbox_U hK))).hasDerivAt.const_mul (g_pert s : ℂ))
        have hc := hd_w.scomp u hl
        rw [smul_eq_mul] at hc
        have him : HasDerivAt (fun t : ℝ => ((deriv psiTilt ((s : ℂ) + (t : ℂ) * I) -
            (g_pert s : ℂ) * deriv Z ((s : ℂ) + (t : ℂ) * I))).im)
            ((deriv (deriv psiTilt) ((s : ℂ) + (u : ℂ) * I) -
              (g_pert s : ℂ) * deriv (deriv Z) ((s : ℂ) + (u : ℂ) * I)).re) u := by
          simpa only [Function.comp_def, Complex.imCLM_apply, Complex.I_mul_im] using
            Complex.imCLM.hasFDerivAt.comp_hasDerivAt u hc
        exact him.neg
      intro y hy
      have hmv := Convex.norm_image_sub_le_of_norm_deriv_le (f := Ry) (C := C_R)
        (fun u hu => (hd_Ry u hu).differentiableAt)
        (fun u hu => by
          rw [(hd_Ry u hu).deriv, Real.norm_eq_abs, abs_neg]
          have hK : (s : ℂ) + (u : ℂ) * I ∈ Kbox :=
            ⟨⟨by simp; linarith [hs_big.1], by simp; exact hs_big.2⟩, ⟨by simp; linarith [hu.1], by simp; exact hu.2⟩⟩
          calc |(deriv (deriv psiTilt) ((s : ℂ) + (u : ℂ) * I) -
                  (g_pert s : ℂ) * deriv (deriv Z) ((s : ℂ) + (u : ℂ) * I)).re|
              ≤ ‖deriv (deriv psiTilt) ((s : ℂ) + (u : ℂ) * I) -
                  (g_pert s : ℂ) * deriv (deriv Z) ((s : ℂ) + (u : ℂ) * I)‖ := Complex.abs_re_le_norm _
            _ ≤ ‖deriv (deriv psiTilt) ((s : ℂ) + (u : ℂ) * I)‖ +
                  ‖(g_pert s : ℂ) * deriv (deriv Z) ((s : ℂ) + (u : ℂ) * I)‖ := norm_sub_le _ _
            _ ≤ M_psi + M_g * B_Z2 := by
                refine add_le_add (norm_psiTilt_le
                  (by simp; linarith [hs_big.1, hδ₀_eps, epsMax_le_deltaTilt])
                  (by simp; linarith [hs_big.2, deltaTilt_pos])).2.2.1 ?_
                rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
                exact mul_le_mul (hstrip_bd s hs_big).2.2.1 ((hMZ2 _ hK).trans (le_max_left _ _))
                  (norm_nonneg _) hM_g.le)
        (convex_Icc 0 1) ⟨le_rfl, zero_le_one⟩ hy
      simpa only [hRy0, Real.norm_eq_abs, sub_zero, abs_of_nonneg hy.1] using hmv
    have hF_fun : (fun u : ℝ => (F_tilt ε x ((s : ℂ) + (u : ℂ) * I)).re) =
        (fun u : ℝ => V0 s u) +
        (fun u : ℝ => ε * (psiTilt ((s : ℂ) + (u : ℂ) * I) - (g_pert s : ℂ) * Z ((s : ℂ) + (u : ℂ) * I)).re) := by
      ext u; exact hF_split u
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 1) ?_ ?_ ?_
    · intro y hy
      have hd : HasDerivAt (fun u : ℝ => (F_tilt ε x ((s : ℂ) + (u : ℂ) * I)).re) (V0_y s y + ε * Ry y) y := by
        rw [hF_fun]
        exact (hasDerivAt_V0 (s := s) (y := y) (by linarith [hs_big.1, hδ₀_16]) (by linarith [hs_big.2])).add
          ((hd_pert y hy).const_mul ε)
      exact hd.continuousAt.continuousWithinAt
    · intro y hy
      have hy' := interior_subset hy
      have hd : HasDerivAt (fun u : ℝ => (F_tilt ε x ((s : ℂ) + (u : ℂ) * I)).re) (V0_y s y + ε * Ry y) y := by
        rw [hF_fun]
        exact (hasDerivAt_V0 (s := s) (y := y) (by linarith [hs_big.1, hδ₀_16]) (by linarith [hs_big.2])).add
          ((hd_pert y hy').const_mul ε)
      exact hd.differentiableAt.differentiableWithinAt
    · intro y hy
      have hy' := interior_subset hy
      have hd : HasDerivAt (fun u : ℝ => (F_tilt ε x ((s : ℂ) + (u : ℂ) * I)).re) (V0_y s y + ε * Ry y) y := by
        rw [hF_fun]
        exact (hasDerivAt_V0 (s := s) (y := y) (by linarith [hs_big.1, hδ₀_16]) (by linarith [hs_big.2])).add
          ((hd_pert y hy').const_mul ε)
      rw [hd.deriv]
      have h1 := hV0y_bd s y (by linarith [hs_mem.1]) (hs_mem.2.trans hrend_le1) hy'.1 hy'.2
      have h1ms : (1 / 2 : ℝ) * ε ^ (3 / 8 : ℝ) ≤ 1 - s := by unfold r_end at hs_mem; linarith [hs_mem.2]
      have h2 := (abs_le.mp (hRy_bd y hy')).2
      have h3 : ε * Ry y ≤ (ε * C_R) * y := by
        have := mul_le_mul_of_nonneg_left h2 hε0.le; linarith
      have h4 : -c_v * (1 - s) * y ≤ -(c_v / 2) * ε ^ (3 / 8 : ℝ) * y := by
        have := mul_le_mul_of_nonneg_left h1ms hc_v.le
        have := mul_le_mul_of_nonneg_right this hy'.1
        linarith
      have h5 : (ε * C_R) * y ≤ (c_v / 4) * ε ^ (3 / 8 : ℝ) * y := mul_le_mul_of_nonneg_right hCR_small hy'.1
      have h6 : 0 ≤ (c_v / 4) * ε ^ (3 / 8 : ℝ) * y := mul_nonneg (mul_nonneg (by positivity) (Real.rpow_pos_of_pos hε0 _).le) hy'.1
      linarith
  -- Step 4: Drop for `y ≥ 1` (`≤ -η₁ / 2`):
  have hdrop_ge1 : ∀ x ∈ Set.Icc (0 : ℝ) (xCutoff ε), ∀ y : ℝ, 1 ≤ y →
      (F_tilt ε x ((s_map x : ℂ) + (y : ℂ) * I) - F_tilt ε x (s_map x : ℂ)).re ≤ -(η₁ / 2) := by
    intro x hx y hy1
    set s := s_map x
    have hs_mem := (hs_spec x hx).1
    have hs_eq := (hs_spec x hx).2
    have hs_big : s ∈ Set.Icc (-2 * δ₀) 1 := ⟨by linarith [hs_mem.1], hs_mem.2.trans hrend_le1⟩
    -- Unperturbed part `V0 s y - V0 s 0 ≤ -η₁ + 4 (M_u + B_P1 M_u) ε`:
    have hV0_drop : V0 s y - V0 s 0 ≤ -η₁ + 4 * (M_u + B_P1 * M_u) * ε := by
      by_cases hs0 : 0 ≤ s
      · have h := hdrop1 s hs0 (hs_mem.2.trans hrend_le1) y hy1
        have : 0 ≤ 4 * (M_u + B_P1 * M_u) * ε := mul_nonneg (by positivity) hε0.le
        linarith
      · push Not at hs0
        have h0 := hdrop1 0 le_rfl zero_le_one y hy1
        -- Horizontal comparison `|V0 s t - V0 0 t| ≤ (M_u + B_P1 * M_u) * (-s)` for any `t : ℝ`!
        have hhoriz : ∀ t : ℝ, |V0 s t - V0 0 t| ≤ (M_u + B_P1 * M_u) * (-s) := by
          intro t
          have hD_diff : |(D ((s : ℂ) + (t : ℂ) * I) - D ((0 : ℂ) + (t : ℂ) * I)).re| ≤ M_u * (-s) := by
            have hmv := Convex.norm_image_sub_le_of_norm_deriv_le
              (f := fun r : ℝ => D ((r : ℂ) + (t : ℂ) * I)) (C := M_u)
              (fun r hr => by
                have hmem : (r : ℂ) + (t : ℂ) * I ∈ U_strip := ⟨by simp; linarith [hr.1, hs_big.1, hδ₀_16], by simp; linarith [hr.2]⟩
                have hl : HasDerivAt (fun u : ℝ => (u : ℂ) + (t : ℂ) * I) (1 : ℂ) r :=
                  ((hasDerivAt_id r).ofReal_comp).add_const _
                exact ((hasDerivAt_D hmem).scomp r hl).differentiableAt)
              (fun r hr => by
                have hmem : (r : ℂ) + (t : ℂ) * I ∈ U_strip := ⟨by simp; linarith [hr.1, hs_big.1, hδ₀_16], by simp; linarith [hr.2]⟩
                have hl : HasDerivAt (fun u : ℝ => (u : ℂ) + (t : ℂ) * I) (1 : ℂ) r :=
                  ((hasDerivAt_id r).ofReal_comp).add_const _
                have hd : HasDerivAt (fun u : ℝ => D ((u : ℂ) + (t : ℂ) * I))
                    (((r : ℂ) + (t : ℂ) * I) * ellDeriv ((r : ℂ) + (t : ℂ) * I)) r := by
                  simpa only [Function.comp_def, smul_eq_mul, one_mul] using (hasDerivAt_D hmem).scomp r hl
                rw [hd.deriv]
                exact (hbd_u _ (by simp; linarith [hr.1, hs_big.1, hδ₀_16]) (by simp; linarith [hr.2])).2.2)
              (convex_Icc s 0) ⟨hs0.le, le_rfl⟩ ⟨le_rfl, hs0.le⟩
            have h1 := (Complex.abs_re_le_norm _).trans hmv
            simpa only [ofReal_zero, Real.norm_eq_abs, sub_zero, abs_of_neg hs0] using h1
          have hP_bd : |Preal s| ≤ B_P1 * (-s) := by
            have hmv := Convex.norm_image_sub_le_of_norm_deriv_le (f := Preal) (C := B_P1)
              (fun r hr => (hasDerivAt_Preal (by linarith [hr.1, hs_big.1, hδ₀_16]) (by linarith [hr.2])).differentiableAt)
              (fun r hr => by
                rw [(hasDerivAt_Preal (by linarith [hr.1, hs_big.1, hδ₀_16]) (by linarith [hr.2])).deriv, Real.norm_eq_abs]
                have hK : (r : ℂ) ∈ Kbox := ⟨⟨by simp; linarith [hr.1, hs_big.1], by simp; linarith [hr.2]⟩, ⟨by simp, by simp⟩⟩
                exact (Complex.abs_re_le_norm _).trans ((hMP1 _ hK).trans (le_max_left _ _)))
              (convex_Icc s 0) ⟨hs0.le, le_rfl⟩ ⟨le_rfl, hs0.le⟩
            simpa only [Preal_zero, Real.norm_eq_abs, sub_zero, abs_of_neg hs0] using hmv
          have hZ_bd : |(Z ((s : ℂ) + (t : ℂ) * I)).re| ≤ M_u :=
            (Complex.abs_re_le_norm _).trans (hbd_u _ (by simp; linarith [hs_big.1, hδ₀_16]) (by simp; linarith [hs_big.2])).1
          have hrew : V0 s t - V0 0 t =
              (D ((s : ℂ) + (t : ℂ) * I) - D ((0 : ℂ) + (t : ℂ) * I)).re -
                Preal s * (Z ((s : ℂ) + (t : ℂ) * I)).re := by
            unfold V0
            simp only [Preal_zero, ofReal_zero, zero_mul, sub_zero, zero_add, sub_re, mul_re, ofReal_re, ofReal_im]
            ring
          rw [hrew]
          have hBP1s_nn : 0 ≤ B_P1 * (-s) := mul_nonneg hB_P1.le (by linarith)
          calc |(D ((s : ℂ) + (t : ℂ) * I) - D ((0 : ℂ) + (t : ℂ) * I)).re -
                  Preal s * (Z ((s : ℂ) + (t : ℂ) * I)).re|
              ≤ |(D ((s : ℂ) + (t : ℂ) * I) - D ((0 : ℂ) + (t : ℂ) * I)).re| +
                  |Preal s * (Z ((s : ℂ) + (t : ℂ) * I)).re| := abs_sub _ _
            _ = |(D ((s : ℂ) + (t : ℂ) * I) - D ((0 : ℂ) + (t : ℂ) * I)).re| +
                  |Preal s| * |(Z ((s : ℂ) + (t : ℂ) * I)).re| := by rw [abs_mul]
            _ ≤ M_u * (-s) + (B_P1 * (-s)) * M_u :=
                add_le_add hD_diff (mul_le_mul hP_bd hZ_bd (abs_nonneg _) hBP1s_nn)
            _ = (M_u + B_P1 * M_u) * (-s) := by ring
        have hhy := (abs_le.mp (hhoriz y)).2
        have hh0 := (abs_le.mp (hhoriz 0)).1
        have hns : -s ≤ 2 * ε := by linarith [hs_mem.1]
        have hmul := mul_le_mul_of_nonneg_left hns (show 0 ≤ M_u + B_P1 * M_u by positivity)
        linarith
    -- Perturbation difference `≤ 2 * (M_psi + M_g * M_u) * ε`:
    have hpert_diff : ε * ((psiTilt ((s : ℂ) + (y : ℂ) * I)).re - (psiTilt (s : ℂ)).re -
        g_pert s * ((Z ((s : ℂ) + (y : ℂ) * I)).re - (Z (s : ℂ)).re)) ≤ 2 * (M_psi + M_g * M_u) * ε := by
      have hp1 : |(psiTilt ((s : ℂ) + (y : ℂ) * I)).re| ≤ M_psi :=
        (Complex.abs_re_le_norm _).trans (norm_psiTilt_le
          (by simp; linarith [hs_big.1, hδ₀_eps, epsMax_le_deltaTilt]) (by simp; linarith [hs_big.2, deltaTilt_pos])).1
      have hp0 : |(psiTilt (s : ℂ)).re| ≤ M_psi :=
        (Complex.abs_re_le_norm _).trans (norm_psiTilt_le
          (by simp; linarith [hs_big.1, hδ₀_eps, epsMax_le_deltaTilt]) (by simp; linarith [hs_big.2, deltaTilt_pos])).1
      have hz1 : |(Z ((s : ℂ) + (y : ℂ) * I)).re| ≤ M_u :=
        (Complex.abs_re_le_norm _).trans (hbd_u _ (by simp; linarith [hs_big.1, hδ₀_16]) (by simp; linarith [hs_big.2])).1
      have hz0 : |(Z (s : ℂ)).re| ≤ M_u :=
        (Complex.abs_re_le_norm _).trans (hbd_u _ (by simp; linarith [hs_big.1, hδ₀_16]) (by simp; linarith [hs_big.2])).1
      have hgp : |g_pert s| ≤ M_g := (hstrip_bd s hs_big).2.2.1
      have hgz : |g_pert s * ((Z ((s : ℂ) + (y : ℂ) * I)).re - (Z (s : ℂ)).re)| ≤ 2 * M_g * M_u := by
        rw [abs_mul]
        have hzd : |(Z ((s : ℂ) + (y : ℂ) * I)).re - (Z (s : ℂ)).re| ≤ 2 * M_u := by
          linarith [abs_sub (Z ((s : ℂ) + (y : ℂ) * I)).re (Z (s : ℂ)).re]
        exact (mul_le_mul hgp hzd (abs_nonneg _) hM_g.le).trans_eq (by ring)
      have hsum : (psiTilt ((s : ℂ) + (y : ℂ) * I)).re - (psiTilt (s : ℂ)).re -
          g_pert s * ((Z ((s : ℂ) + (y : ℂ) * I)).re - (Z (s : ℂ)).re) ≤ 2 * (M_psi + M_g * M_u) := by
        linarith [(abs_le.mp hp1).2, (abs_le.mp hp0).1, (abs_le.mp hgz).1]
      exact (mul_le_mul_of_nonneg_left hsum hε0.le).trans_eq (mul_comm _ _)
    have hsplit_eq : (F_tilt ε x ((s : ℂ) + (y : ℂ) * I) - F_tilt ε x (s : ℂ)).re =
        (V0 s y - V0 s 0) + ε * ((psiTilt ((s : ℂ) + (y : ℂ) * I)).re - (psiTilt (s : ℂ)).re -
          g_pert s * ((Z ((s : ℂ) + (y : ℂ) * I)).re - (Z (s : ℂ)).re)) := by
      unfold F_tilt V0; rw [← hs_eq]; unfold P_tilt
      simp only [sub_re, add_re, mul_re, ofReal_zero, ofReal_re, ofReal_im, zero_mul, sub_zero, add_zero]; ring
    have hCdrop_eps : C_drop * ε ≤ η₁ / 2 := by
      have h1 : ε * (2 * C_drop) ≤ η₁ := (le_div_iff₀ (by positivity)).mp hε_ed
      linarith
    rw [hsplit_eq]; dsimp only [C_drop] at hCdrop_eps; linarith
  -- Step 5: Apply `uniform_saddle_point` on `S = Set.Icc 0 (xCutoff ε)`!
  let η₀ : ℝ := min ((α₀ / 4) * r₀ ^ 2) (η₁ / 2)
  have hη₀ : 0 < η₀ := lt_min (by positivity) (half_pos hη₁)
  let Lw : ℝ := max LW0 0
  have hLw : 0 ≤ Lw := le_max_right _ _
  let wmin : ℝ := 1
  let wmax : ℝ := Real.exp 1
  have hwmin : 0 < wmin := one_pos
  have hwmax : wmin ≤ wmax := Real.one_le_exp zero_le_one
  let Mw : ℝ := Real.exp 1 * Real.sqrt Real.pi
  have hMw : 0 ≤ Mw := by positivity
  let Φ : ℝ → ℝ → ℂ := fun x y => F_tilt ε x ((s_map x : ℂ) + (y : ℂ) * I)
  let W : ℝ → ℝ → ℂ := fun x y => W_win ((s_map x : ℂ) + (y : ℂ) * I)
  let A : ℝ → ℝ := fun x => A_s (s_map x)
  have hPhi_spec : ∀ x ∈ Set.Icc (0 : ℝ) (xCutoff ε), ∀ y : ℝ, |y| ≤ r₀ →
      ‖Φ x y - Φ x 0 + (((A x * y ^ 2 / 2 : ℝ) : ℂ))‖ ≤ M₃ * |y| ^ 3 ∧
      (Φ x y - Φ x 0).re ≤ -(α₀ / 4) * y ^ 2 := by
    intro x hx
    set s := s_map x
    have hs_mem : s ∈ Set.Icc (-2 * ε) (r_end ε) := (hs_spec x hx).1
    have hs_eq : P_tilt ε s = x := (hs_spec x hx).2
    have hs_big : s ∈ Set.Icc (-2 * δ₀) 1 := ⟨by linarith [hs_mem.1], hs_mem.2.trans hrend_le1⟩
    let g : ℂ → ℂ := F_tilt ε x
    have hg_diff : DifferentiableOn ℂ g (U_strip ∩ {w : ℂ | -2 * deltaTilt < w.re ∧ w.re < 2 - 2 * deltaTilt}) :=
      ((D_differentiableOn.mono Set.inter_subset_left).add
        ((differentiableOn_const _).mul (psiTilt_differentiableOn.mono Set.inter_subset_right))).sub
        ((differentiableOn_const _).mul (Z_differentiableOn.mono Set.inter_subset_left))
    have hUopen : IsOpen (U_strip ∩ {w : ℂ | -2 * deltaTilt < w.re ∧ w.re < 2 - 2 * deltaTilt}) :=
      isOpen_U_strip.inter hopenPsi
    have hKsub : Kbox ⊆ U_strip ∩ {w : ℂ | -2 * deltaTilt < w.re ∧ w.re < 2 - 2 * deltaTilt} :=
      fun w hw => ⟨hKbox_U hw, hKbox_Psi hw⟩
    have hline_K : ∀ t ∈ Set.Icc (-r₀) r₀, (s : ℂ) + (t : ℂ) * I ∈ Kbox := fun t ht =>
      ⟨⟨by simp; linarith [hs_big.1], by simp; exact hs_big.2⟩,
       ⟨by simp; linarith [ht.1, hr₀_le1], by simp; linarith [ht.2, hr₀_le1]⟩⟩
    have hg1_eq : ∀ w ∈ U_strip ∩ {w : ℂ | -2 * deltaTilt < w.re ∧ w.re < 2 - 2 * deltaTilt},
        deriv g w = (P w - (x : ℂ)) * deriv Z w + (ε : ℂ) * deriv psiTilt w := by
      intro w hw
      have h : HasDerivAt g (P w * deriv Z w + (ε : ℂ) * deriv psiTilt w - (x : ℂ) * deriv Z w) w :=
        ((hasDerivAt_D_eq_P_mul_derivZ hw.1).add
          ((psiTilt_differentiableOn.differentiableAt (hopenPsi.mem_nhds hw.2)).hasDerivAt.const_mul (ε : ℂ))).sub
          ((Z_differentiableAt hw.1).hasDerivAt.const_mul (x : ℂ))
      rw [h.deriv]; ring
    have hg1_zero : deriv g (s : ℂ) = 0 := by
      have hsK : (s : ℂ) ∈ Kbox := ⟨⟨by simp; linarith [hs_big.1], by simp; exact hs_big.2⟩, ⟨by simp, by simp⟩⟩
      rw [hg1_eq (s : ℂ) (hKsub hsK)]
      have hZ_eq : deriv Z (s : ℂ) = (((deriv Z (s : ℂ)).re : ℝ) : ℂ) :=
        Complex.ext (by simp) (by rw [Complex.ofReal_im]; exact deriv_Z_ofReal_im (by linarith [hs_big.1, hδ₀_16]) (by linarith [hs_big.2]))
      have hpsi_eq : deriv psiTilt (s : ℂ) = (((deriv psiTilt (s : ℂ)).re : ℝ) : ℂ) :=
        Complex.ext (by simp) (by
          rw [Complex.ofReal_im]
          exact deriv_psiTilt_ofReal_im (by linarith [hs_big.1, hδ₀_eps, epsMax_le_deltaTilt, deltaTilt_pos])
            (by linarith [hs_big.2, deltaTilt_le_eighth]))
      rw [P_ofReal_eq s, hZ_eq, hpsi_eq]
      have hZne : (deriv Z (s : ℂ)).re ≠ 0 := (lt_of_lt_of_le hc_Z (hstrip_bd s hs_big).1).ne'
      have hreal : (Preal s - x) * (deriv Z (s : ℂ)).re + ε * (deriv psiTilt (s : ℂ)).re = 0 := by
        rw [← hs_eq]; unfold P_tilt g_pert; field_simp [hZne]; ring
      exact_mod_cast hreal
    have hg2_zero : deriv (deriv g) (s : ℂ) = (A x : ℂ) := by
      have hsK : (s : ℂ) ∈ Kbox := ⟨⟨by simp; linarith [hs_big.1], by simp; exact hs_big.2⟩, ⟨by simp, by simp⟩⟩
      have hev : deriv g =ᶠ[𝓝 (s : ℂ)] fun w : ℂ => (P w - (x : ℂ)) * deriv Z w + (ε : ℂ) * deriv psiTilt w := by
        filter_upwards [hUopen.mem_nhds (hKsub hsK)] with w hw; exact hg1_eq w hw
      have hdP : HasDerivAt (fun w : ℂ => P w - (x : ℂ)) (deriv P (s : ℂ)) (s : ℂ) :=
        ((P_differentiableOn.differentiableAt (isOpen_U_strip.mem_nhds (hKbox_U hsK))).hasDerivAt).sub_const _
      have hdZ1 : HasDerivAt (deriv Z) (deriv (deriv Z) (s : ℂ)) (s : ℂ) :=
        (hZ1.differentiableAt (isOpen_U_strip.mem_nhds (hKbox_U hsK))).hasDerivAt
      have hdPsi1 : HasDerivAt (deriv psiTilt) (deriv (deriv psiTilt) (s : ℂ)) (s : ℂ) :=
        ((psiTilt_differentiableOn.deriv hopenPsi).differentiableAt (hopenPsi.mem_nhds (hKbox_Psi hsK))).hasDerivAt
      have htot := ((hdP.mul hdZ1).add (hdPsi1.const_mul (ε : ℂ))).congr_of_eventuallyEq hev
      have hZ_im : (deriv Z (s : ℂ)).im = 0 :=
        deriv_Z_ofReal_im (by linarith [hs_big.1, hδ₀_16]) (by linarith [hs_big.2])
      have hP_im : (deriv P (s : ℂ)).im = 0 :=
        deriv_P_ofReal_im (by linarith [hs_big.1, hδ₀_16]) (by linarith [hs_big.2])
      have hZ2_im : (deriv (deriv Z) (s : ℂ)).im = 0 := by
        refine deriv_ofReal_im_zero (hZ1.differentiableAt (isOpen_U_strip.mem_nhds (hKbox_U hsK))) ?_
        filter_upwards [Ioo_mem_nhds (by linarith [hs_big.1, hδ₀_16] : (-1 : ℝ) < s)
          (by linarith [hs_big.2] : s < 2)] with t ht
        exact deriv_Z_ofReal_im ht.1 ht.2
      have hPsi2_im : (deriv (deriv psiTilt) (s : ℂ)).im = 0 := by
        refine deriv_ofReal_im_zero
          ((psiTilt_differentiableOn.deriv hopenPsi).differentiableAt (hopenPsi.mem_nhds (hKbox_Psi hsK))) ?_
        filter_upwards [Ioo_mem_nhds (by linarith [hs_big.1, hδ₀_eps, epsMax_le_deltaTilt, deltaTilt_pos] : -2 * deltaTilt < s)
          (by linarith [hs_big.2, deltaTilt_le_eighth] : s < 2 - 2 * deltaTilt)] with t ht
        exact deriv_psiTilt_ofReal_im ht.1 ht.2
      rw [htot.deriv]
      apply Complex.ext
      · have hAx : A x = A_s s := rfl
        rw [hAx]
        simp only [A_s, P_tilt_deriv, g_pert_deriv, add_re, mul_re, sub_re, P_ofReal_eq,
          ofReal_re, ofReal_im, hP_im, hZ_im, hZ2_im, hPsi2_im, mul_zero, sub_zero]
        have hZne : (deriv Z (s : ℂ)).re ≠ 0 := (lt_of_lt_of_le hc_Z (hstrip_bd s hs_big).1).ne'
        have hpx : Preal s - x = -(ε * ((deriv psiTilt (s : ℂ)).re / (deriv Z (s : ℂ)).re)) := by
          rw [← hs_eq]; unfold P_tilt g_pert; ring
        rw [hpx]; field_simp [hZne]; ring
      · simp only [add_im, mul_im, sub_im, P_ofReal_eq, ofReal_re, ofReal_im, hP_im, hZ_im, hZ2_im, hPsi2_im,
          mul_zero, zero_mul, sub_zero, add_zero]
    -- Apply `taylor_quad_bound` to `y ↦ Φ x y = g (s + iy)` on `[-r₀, r₀]`:
    have hg1_diff : DifferentiableOn ℂ (deriv g) (U_strip ∩ {w : ℂ | -2 * deltaTilt < w.re ∧ w.re < 2 - 2 * deltaTilt}) :=
      hg_diff.deriv hUopen
    have hg2_diff : DifferentiableOn ℂ (deriv (deriv g)) (U_strip ∩ {w : ℂ | -2 * deltaTilt < w.re ∧ w.re < 2 - 2 * deltaTilt}) :=
      hg1_diff.deriv hUopen
    have hg3_diff : DifferentiableOn ℂ (deriv (deriv (deriv g))) (U_strip ∩ {w : ℂ | -2 * deltaTilt < w.re ∧ w.re < 2 - 2 * deltaTilt}) :=
      hg2_diff.deriv hUopen
    have hderiv_line : ∀ (h : ℂ → ℂ),
        DifferentiableOn ℂ h (U_strip ∩ {w : ℂ | -2 * deltaTilt < w.re ∧ w.re < 2 - 2 * deltaTilt}) →
        ∀ t ∈ Set.Icc (-r₀) r₀,
          HasDerivAt (fun u : ℝ => h ((s : ℂ) + (u : ℂ) * I)) (I * deriv h ((s : ℂ) + (t : ℂ) * I)) t := by
      intro h hh t ht
      have hl : HasDerivAt (fun u : ℝ => (s : ℂ) + (u : ℂ) * I) I t := by
        simpa using ((hasDerivAt_id t).ofReal_comp.mul_const I).const_add (s : ℂ)
      have hc := (hh.differentiableAt (hUopen.mem_nhds (hKsub (hline_K t ht)))).hasDerivAt.scomp t hl
      rwa [smul_eq_mul] at hc
    have hpsi1_d : DifferentiableOn ℂ (deriv psiTilt) {w : ℂ | -2 * deltaTilt < w.re ∧ w.re < 2 - 2 * deltaTilt} :=
      psiTilt_differentiableOn.deriv hopenPsi
    have hpsi2_d : DifferentiableOn ℂ (deriv (deriv psiTilt)) {w : ℂ | -2 * deltaTilt < w.re ∧ w.re < 2 - 2 * deltaTilt} :=
      hpsi1_d.deriv hopenPsi
    have hg3_eq : ∀ w ∈ U_strip ∩ {w : ℂ | -2 * deltaTilt < w.re ∧ w.re < 2 - 2 * deltaTilt},
        deriv (deriv (deriv g)) w =
          deriv (deriv (deriv D)) w + (ε : ℂ) * deriv (deriv (deriv psiTilt)) w -
            (x : ℂ) * deriv (deriv (deriv Z)) w := by
      have h1 : ∀ w ∈ U_strip ∩ {w : ℂ | -2 * deltaTilt < w.re ∧ w.re < 2 - 2 * deltaTilt},
          deriv g w = deriv D w + (ε : ℂ) * deriv psiTilt w - (x : ℂ) * deriv Z w := fun w hw =>
        (((D_differentiableAt hw.1).hasDerivAt.add
          ((psiTilt_differentiableOn.differentiableAt (hopenPsi.mem_nhds hw.2)).hasDerivAt.const_mul (ε : ℂ))).sub
          ((Z_differentiableAt hw.1).hasDerivAt.const_mul (x : ℂ))).deriv
      have h2 : ∀ w ∈ U_strip ∩ {w : ℂ | -2 * deltaTilt < w.re ∧ w.re < 2 - 2 * deltaTilt},
          deriv (deriv g) w = deriv (deriv D) w + (ε : ℂ) * deriv (deriv psiTilt) w - (x : ℂ) * deriv (deriv Z) w := by
        intro w hw
        have hev : deriv g =ᶠ[𝓝 w] fun ζ => deriv D ζ + (ε : ℂ) * deriv psiTilt ζ - (x : ℂ) * deriv Z ζ := by
          filter_upwards [hUopen.mem_nhds hw] with ζ hζ; exact h1 ζ hζ
        exact ((((hD1.differentiableAt (isOpen_U_strip.mem_nhds hw.1)).hasDerivAt.add
          ((hpsi1_d.differentiableAt (hopenPsi.mem_nhds hw.2)).hasDerivAt.const_mul (ε : ℂ))).sub
          ((hZ1.differentiableAt (isOpen_U_strip.mem_nhds hw.1)).hasDerivAt.const_mul (x : ℂ))).congr_of_eventuallyEq hev).deriv
      intro w hw
      have hev : deriv (deriv g) =ᶠ[𝓝 w] fun ζ => deriv (deriv D) ζ + (ε : ℂ) * deriv (deriv psiTilt) ζ - (x : ℂ) * deriv (deriv Z) ζ := by
        filter_upwards [hUopen.mem_nhds hw] with ζ hζ; exact h2 ζ hζ
      exact ((((hD2.differentiableAt (isOpen_U_strip.mem_nhds hw.1)).hasDerivAt.add
        ((hpsi2_d.differentiableAt (hopenPsi.mem_nhds hw.2)).hasDerivAt.const_mul (ε : ℂ))).sub
        ((hZ2.differentiableAt (isOpen_U_strip.mem_nhds hw.1)).hasDerivAt.const_mul (x : ℂ))).congr_of_eventuallyEq hev).deriv
    have htay := taylor_quad_bound hr₀.le hM3_raw_nn
      (f := Φ x)
      (f1 := fun t => I * deriv g ((s : ℂ) + (t : ℂ) * I))
      (f2 := fun t => -deriv (deriv g) ((s : ℂ) + (t : ℂ) * I))
      (f3 := fun t => -I * deriv (deriv (deriv g)) ((s : ℂ) + (t : ℂ) * I))
      (fun t ht => hderiv_line g hg_diff t ht)
      (fun t ht => by
        have h := (hderiv_line (deriv g) hg1_diff t ht).const_mul I
        convert h using 1; rw [← mul_assoc, I_mul_I]; ring)
      (fun t ht => by
        have h := (hderiv_line (deriv (deriv g)) hg2_diff t ht).neg
        convert h using 1; ring)
      (continuousOn_const.mul (hg3_diff.continuousOn.comp
        (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousOn
        fun t ht => hKsub (hline_K t ht)))
      (by simp [hg1_zero])
      (fun t ht => by
        rw [norm_mul, norm_neg, Complex.norm_I, one_mul, hg3_eq _ (hKsub (hline_K t ht))]
        have htri1 := norm_sub_le (deriv (deriv (deriv D)) ((s : ℂ) + (t : ℂ) * I) +
          (ε : ℂ) * deriv (deriv (deriv psiTilt)) ((s : ℂ) + (t : ℂ) * I))
          ((x : ℂ) * deriv (deriv (deriv Z)) ((s : ℂ) + (t : ℂ) * I))
        have htri2 := norm_add_le (deriv (deriv (deriv D)) ((s : ℂ) + (t : ℂ) * I))
          ((ε : ℂ) * deriv (deriv (deriv psiTilt)) ((s : ℂ) + (t : ℂ) * I))
        have h1 : ‖deriv (deriv (deriv D)) ((s : ℂ) + (t : ℂ) * I)‖ ≤ max MD3 0 :=
          (hMD3 _ (hline_K t ht)).trans (le_max_left _ _)
        have h2 : ‖(ε : ℂ) * deriv (deriv (deriv psiTilt)) ((s : ℂ) + (t : ℂ) * I)‖ ≤ ε * M_psi := by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hε0.le]
          exact mul_le_mul_of_nonneg_left (norm_psiTilt_le
            (by simp; linarith [hs_big.1, hδ₀_eps, epsMax_le_deltaTilt])
            (by simp; linarith [hs_big.2, deltaTilt_pos])).2.2.2 hε0.le
        have h3 : ‖(x : ℂ) * deriv (deriv (deriv Z)) ((s : ℂ) + (t : ℂ) * I)‖ ≤ pCrit * max MZ3 0 := by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hx.1]
          exact mul_le_mul (hx.2.trans hxcut_lt.le) ((hMZ3 _ (hline_K t ht)).trans (le_max_left _ _))
            (norm_nonneg _) pCrit_pos.le
        linarith)
    intro y hy
    have hq := htay y hy
    simp only [ofReal_zero, zero_mul, add_zero, hg2_zero] at hq
    have hrewrite : Φ x y - Φ x 0 - -(A x : ℂ) * (((y ^ 2 / 2 : ℝ) : ℂ)) =
        Φ x y - Φ x 0 + (((A x * y ^ 2 / 2 : ℝ) : ℂ)) := by push_cast; ring
    rw [hrewrite] at hq
    refine ⟨hq, ?_⟩
    have hre_diff : |(Φ x y - Φ x 0).re + A x * y ^ 2 / 2| ≤ M₃ * |y| ^ 3 := by
      have h1 : (Φ x y - Φ x 0 + (((A x * y ^ 2 / 2 : ℝ) : ℂ))).re =
          (Φ x y - Φ x 0).re + A x * y ^ 2 / 2 := by simp only [Complex.add_re, Complex.ofReal_re]
      rw [← h1]; exact (Complex.abs_re_le_norm _).trans hq
    have hAx_ge : α₀ ≤ A x := (hA_bds s hs_mem).1
    have hM3y : M₃ * |y| ≤ α₀ / 4 := by
      have hr0_bd : r₀ ≤ α₀ / (4 * max M₃ 1) := min_le_right _ _
      have h1 : M₃ * |y| ≤ max M₃ 1 * r₀ := mul_le_mul (le_max_left _ _) hy (abs_nonneg y) (by positivity)
      have h2 : max M₃ 1 * r₀ ≤ α₀ / 4 := by
        calc max M₃ 1 * r₀ ≤ max M₃ 1 * (α₀ / (4 * max M₃ 1)) := mul_le_mul_of_nonneg_left hr0_bd (by positivity)
          _ = α₀ / 4 := by
              have hne : max M₃ 1 ≠ 0 := ne_of_gt (lt_of_lt_of_le one_pos (le_max_right _ _))
              field_simp [hne]
      exact h1.trans h2
    have hcub : M₃ * |y| ^ 3 ≤ (α₀ / 4) * y ^ 2 := by
      rw [show |y| ^ 3 = |y| * y ^ 2 by rw [pow_succ', sq_abs], ← mul_assoc]
      exact mul_le_mul_of_nonneg_right hM3y (sq_nonneg y)
    have h2 : (Φ x y - Φ x 0).re ≤ -(A x / 2) * y ^ 2 + M₃ * |y| ^ 3 := by linarith [(abs_le.mp hre_diff).2]
    have h3 : -(A x / 2) * y ^ 2 ≤ -(α₀ / 2) * y ^ 2 := mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg y)
    linarith
  -- Invoke `uniform_saddle_point` with tolerance `1 / 2`!
  have hsaddle := uniform_saddle_point (S := Set.Icc (0 : ℝ) (xCutoff ε)) Φ W A
    hα₀ hα₁ hr₀ hM₃_nn hη₀ hwmin hwmax hLw hMw
    (fun x hx => hA_bds (s_map x) (hs_spec x hx).1)
    (fun x hx y hy => (hPhi_spec x hx y hy).1)
    (fun x hx y hy => (hPhi_spec x hx y hy).2)
    (fun x hx y hy => by
      set s := s_map x
      have hs_mem := (hs_spec x hx).1
      have hs_big : s ∈ Set.Icc (-2 * δ₀) 1 := ⟨by linarith [hs_mem.1], hs_mem.2.trans hrend_le1⟩
      -- By conjugation `Re Φ(x, -y) = Re Φ(x, y)`, so `Re(Φ(x, y) - Φ(x, 0)) = Re(Φ(x, |y|) - Φ(x, 0))`!
      have heven : (Φ x y - Φ x 0).re = (Φ x |y| - Φ x 0).re := by
        rcases le_or_gt 0 y with hy0 | hy0
        · rw [abs_of_nonneg hy0]
        · rw [abs_of_neg hy0]
          have hmem : (s_map x : ℂ) + (y : ℂ) * I ∈ U_strip := ⟨by simp; linarith [hs_big.1, hδ₀_16], by simp; linarith [hs_big.2]⟩
          have hpt : (s_map x : ℂ) + ((-y : ℝ) : ℂ) * I = starRingEnd ℂ ((s_map x : ℂ) + (y : ℂ) * I) := by
            apply Complex.ext <;> simp
          have hc := F_tilt_conj (ε := ε) (x := x) hmem
            (by simp; linarith [hs_big.1, hδ₀_eps, epsMax_le_deltaTilt, deltaTilt_pos])
            (by simp; linarith [hs_big.2, deltaTilt_le_eighth])
          simp only [Φ, Complex.sub_re]
          rw [hpt, hc, Complex.conj_re]
      rw [heven]
      by_cases hy1 : |y| ≤ 1
      · have hle_r0 : (Φ x |y| - Φ x 0).re ≤ (Φ x r₀ - Φ x 0).re := by
          simp only [Complex.sub_re]
          exact sub_le_sub_right (hvert_anti x hx ⟨hr₀.le, hr₀_le1⟩ ⟨abs_nonneg y, hy1⟩ hy) _
        have hspec := (hPhi_spec x hx r₀ (by rw [abs_of_pos hr₀])).2
        have hη_le : η₀ ≤ (α₀ / 4) * r₀ ^ 2 := min_le_left _ _
        linarith
      · push Not at hy1
        have h1 := hdrop_ge1 x hx |y| hy1.le
        have hη_le : η₀ ≤ η₁ / 2 := min_le_right _ _
        simp only [Φ, ofReal_zero, zero_mul, add_zero] at h1 ⊢
        linarith)
    (fun x hx => by
      have hs_mem := (hs_spec x hx).1
      have h0 : W x 0 = ((Real.exp ((s_map x) ^ 2) : ℝ) : ℂ) := by
        simp only [W, W_win, ofReal_zero, zero_mul, add_zero, ← Complex.ofReal_pow, ← Complex.ofReal_exp]
      rw [h0]
      refine ⟨Complex.ofReal_im _, ?_, ?_⟩
      · simp only [ofReal_re, wmin]; exact Real.one_le_exp (sq_nonneg _)
      · simp only [ofReal_re, wmax]
        exact Real.exp_le_exp.mpr (by nlinarith [hs_mem.1, hs_mem.2, hrend_le1, hε_16]))
    (fun x hx y hy => by
      have hs_mem := (hs_spec x hx).1
      have hs_big : s_map x ∈ Set.Icc (-2 * δ₀) 1 := ⟨by linarith [hs_mem.1], hs_mem.2.trans hrend_le1⟩
      have hmv := Convex.norm_image_sub_le_of_norm_deriv_le (f := W x) (C := Lw)
        (fun t _ => by
          have hl : HasDerivAt (fun u : ℝ => (s_map x : ℂ) + (u : ℂ) * I) I t := by
            simpa using ((hasDerivAt_id t).ofReal_comp.mul_const I).const_add (s_map x : ℂ)
          exact ((W_win_differentiable _).hasDerivAt.scomp t hl).differentiableAt)
        (fun t ht => by
          have hl : HasDerivAt (fun u : ℝ => (s_map x : ℂ) + (u : ℂ) * I) I t := by
            simpa using ((hasDerivAt_id t).ofReal_comp.mul_const I).const_add (s_map x : ℂ)
          have hd : HasDerivAt (W x) (I • deriv W_win ((s_map x : ℂ) + (t : ℂ) * I)) t :=
            (W_win_differentiable _).hasDerivAt.scomp t hl
          rw [hd.deriv, smul_eq_mul, norm_mul, Complex.norm_I, one_mul]
          have hK : (s_map x : ℂ) + (t : ℂ) * I ∈ Kbox :=
            ⟨⟨by simp; linarith [hs_big.1], by simp; exact hs_big.2⟩,
             ⟨by simp; linarith [ht.1, hr₀_le1], by simp; linarith [ht.2, hr₀_le1]⟩⟩
          exact (hLW0 _ hK).trans (le_max_left _ _))
        (convex_Icc (-r₀) r₀) ⟨by linarith, hr₀.le⟩ (abs_le.mp hy)
      simpa [Real.norm_eq_abs] using hmv)
    (fun x hx => by
      have hs_mem := (hs_spec x hx).1
      have hnorm : (fun y : ℝ => ‖W x y‖) = fun y : ℝ => Real.exp ((s_map x) ^ 2) * Real.exp (-1 * y ^ 2) := by
        ext y; simp only [W, norm_W_win, ← Real.exp_add]; congr 1; ring
      rw [hnorm]
      refine ⟨(integrable_exp_neg_mul_sq one_pos).const_mul _, ?_⟩
      rw [integral_const_mul]
      have hg : (∫ y : ℝ, Real.exp (-1 * y ^ 2)) = Real.sqrt Real.pi := by simpa using integral_gaussian (1 : ℝ)
      rw [hg]
      exact mul_le_mul_of_nonneg_right
        (Real.exp_le_exp.mpr (by nlinarith [hs_mem.1, hs_mem.2, hrend_le1, hε_16])) (Real.sqrt_nonneg _))
    (fun x hx m hm => by
      have hs_mem := (hs_spec x hx).1
      have h1 := K_tilt_integrand_integrable (m := m) (ε := ε) (x := x) (s := s_map x) hm.le hx.1
        (by linarith [hs_mem.1, hε_δ₀, hδ₀_eps]) (by linarith [hs_mem.2, hrend_le1, epsMax_pos])
      have hfac : (fun y : ℝ => W x y * Complex.exp ((m : ℂ) * (Φ x y - Φ x 0))) =
          fun y : ℝ => Complex.exp (-(m : ℂ) * Φ x 0) *
            (W_win ((s_map x : ℂ) + (y : ℂ) * I) *
              Complex.exp ((m : ℂ) * (D ((s_map x : ℂ) + (y : ℂ) * I) +
                (ε : ℂ) * psiTilt ((s_map x : ℂ) + (y : ℂ) * I) -
                (x : ℂ) * Z ((s_map x : ℂ) + (y : ℂ) * I)))) := by
        ext y; simp only [W, Φ, F_tilt]
        rw [← mul_assoc, mul_comm (Complex.exp _) (W_win _), mul_assoc, ← Complex.exp_add]
        congr 2; ring
      rw [hfac]; exact h1.const_mul _)
    (1 / 2) (by norm_num)
  rcases hsaddle with ⟨M₀, hM₀, hbound⟩
  have hα₁_pos : 0 < α₁ := lt_of_lt_of_le hα₀ hα₁
  refine ⟨1 / (2 * Real.sqrt (2 * Real.pi * α₁)), M₀, s_map, by positivity, hM₀, hs_spec, hs_0_mem,
    fun m hm x hx => ?_⟩
  have hm_pos : 0 < m := lt_of_lt_of_le hM₀ hm
  have hs_mem := (hs_spec x hx).1
  have hPhi0_im : (Φ x 0).im = 0 := by
    simp only [Φ, ofReal_zero, zero_mul, add_zero]
    exact F_tilt_ofReal_im (by linarith [hs_mem.1, hε_δ₀, hδ₀_eps]) (by linarith [hs_mem.2, hrend_le1, epsMax_pos])
  have hPhi0_eq : Φ x 0 = (((F_tilt ε x (s_map x : ℂ)).re : ℝ) : ℂ) :=
    Complex.ext (by simp [Φ]) (by rw [Complex.ofReal_im]; exact hPhi0_im)
  have hshift := K_tilt_contour_shift (m := m) (ε := ε) (x := x) (s := s_map x) hm_pos.le hx.1
    (by linarith [hs_mem.1, hε_δ₀, hδ₀_eps]) (by linarith [hs_mem.2, hrend_le1, epsMax_pos])
  have hfactor_K : K_tilt_complex m ε x = ((Real.exp (m * (F_tilt ε x (s_map x : ℂ)).re) : ℝ) : ℂ) *
      (((1 / (2 * Real.pi) : ℝ) : ℂ) * ∫ y : ℝ, W x y * Complex.exp ((m : ℂ) * (Φ x y - Φ x 0))) := by
    rw [hshift, ← mul_assoc, mul_comm ((Real.exp _ : ℝ) : ℂ), mul_assoc]
    congr 1; rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp only [W, Φ]
    rw [show F_tilt ε x ((s_map x : ℂ) + ((0 : ℝ) : ℂ) * I) = (((F_tilt ε x (s_map x : ℂ)).re : ℝ) : ℂ) from hPhi0_eq]
    rw [Complex.ofReal_exp, ← mul_assoc, mul_comm (Complex.exp _) (W_win _), mul_assoc, ← Complex.exp_add]
    congr 2; unfold F_tilt; push_cast; ring
  have hbd := hbound m hm x hx
  have hW0_re : (W x 0).re = Real.exp ((s_map x) ^ 2) := by
    simp [W, W_win, ← Complex.ofReal_pow, ← Complex.ofReal_exp]
  have hre_bd := (Complex.abs_re_le_norm _).trans hbd
  have hsub_re : (((1 / (2 * Real.pi) : ℝ) : ℂ) *
        (∫ y : ℝ, W x y * Complex.exp ((m : ℂ) * (Φ x y - Φ x 0))) -
      W x 0 / ((Real.sqrt (2 * Real.pi * m * A x) : ℝ) : ℂ)).re =
      (((1 / (2 * Real.pi) : ℝ) : ℂ) *
        (∫ y : ℝ, W x y * Complex.exp ((m : ℂ) * (Φ x y - Φ x 0)))).re -
      (W x 0).re / Real.sqrt (2 * Real.pi * m * A x) := by
    rw [Complex.sub_re]; congr 1
    rw [div_eq_mul_inv, ← Complex.ofReal_inv, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      mul_zero, sub_zero, div_eq_mul_inv]
  rw [hsub_re] at hre_bd
  have hI_ge : (1 / 2) * (W x 0).re / Real.sqrt (2 * Real.pi * m * A x) ≤
      (((1 / (2 * Real.pi) : ℝ) : ℂ) *
        (∫ y : ℝ, W x y * Complex.exp ((m : ℂ) * (Φ x y - Φ x 0)))).re := by
    have hhalf : (1 / 2 : ℝ) * (W x 0).re / Real.sqrt (2 * Real.pi * m * A x) =
        (1 / 2) * ((W x 0).re / Real.sqrt (2 * Real.pi * m * A x)) := by ring
    linarith [(abs_le.mp hre_bd).1]
  have hK_eq_re : K_tilt m ε x = Real.exp (m * (F_tilt ε x (s_map x : ℂ)).re) *
      (((1 / (2 * Real.pi) : ℝ) : ℂ) *
        (∫ y : ℝ, W x y * Complex.exp ((m : ℂ) * (Φ x y - Φ x 0)))).re := by
    unfold K_tilt; rw [hfactor_K, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  rw [hK_eq_re]
  have hW0_ge1 : 1 ≤ (W x 0).re := by rw [hW0_re]; exact Real.one_le_exp (sq_nonneg _)
  have hAx_le : A x ≤ α₁ := (hA_bds (s_map x) hs_mem).2
  have hAx_pos : 0 < A x := lt_of_lt_of_le hα₀ (hA_bds (s_map x) hs_mem).1
  have hden_le : Real.sqrt (2 * Real.pi * m * A x) ≤ Real.sqrt (2 * Real.pi * α₁) * Real.sqrt m := by
    rw [← Real.sqrt_mul (by positivity)]
    refine Real.sqrt_le_sqrt ?_
    rw [show 2 * Real.pi * m * A x = (2 * Real.pi * m) * A x by ring,
      show 2 * Real.pi * α₁ * m = (2 * Real.pi * m) * α₁ by ring]
    exact mul_le_mul_of_nonneg_left hAx_le (by positivity)
  have hcoeff : 1 / (2 * Real.sqrt (2 * Real.pi * α₁)) * m ^ (-(1 / 2 : ℝ)) ≤
      (1 / 2) * (W x 0).re / Real.sqrt (2 * Real.pi * m * A x) := by
    rw [Real.rpow_neg hm_pos.le, ← Real.sqrt_eq_rpow]
    have hlhs : 1 / (2 * Real.sqrt (2 * Real.pi * α₁)) * (Real.sqrt m)⁻¹ =
        (1 / 2) * 1 / (Real.sqrt (2 * Real.pi * α₁) * Real.sqrt m) := by
      field_simp [(Real.sqrt_pos.mpr (by positivity : 0 < 2 * Real.pi * α₁)).ne',
                  (Real.sqrt_pos.mpr hm_pos).ne']
    rw [hlhs]
    exact div_le_div₀ (by positivity) (by linarith) (Real.sqrt_pos.mpr (by positivity)) hden_le
  calc 1 / (2 * Real.sqrt (2 * Real.pi * α₁)) * m ^ (-(1 / 2 : ℝ)) * Real.exp (m * (F_tilt ε x (s_map x : ℂ)).re)
      = Real.exp (m * (F_tilt ε x (s_map x : ℂ)).re) * (1 / (2 * Real.sqrt (2 * Real.pi * α₁)) * m ^ (-(1 / 2 : ℝ))) := by ring
    _ ≤ Real.exp (m * (F_tilt ε x (s_map x : ℂ)).re) *
          (((1 / (2 * Real.pi) : ℝ) : ℂ) * (∫ y : ℝ, W x y * Complex.exp ((m : ℂ) * (Φ x y - Φ x 0)))).re :=
        mul_le_mul_of_nonneg_left (hcoeff.trans hI_ge) (Real.exp_pos _).le

/-- **Section 15 headline theorem 1 (eq. (76))**: strict positivity of `K_{m,ε}(x)` on `[0, xCutoff ε]`. -/
theorem tilted_low_energy_pos :
    ∃ ε_low : ℝ, 0 < ε_low ∧ ε_low ≤ epsMax ∧
      ∀ ε : ℝ, 0 < ε → ε ≤ ε_low →
        ∃ M_low : ℝ, 0 < M_low ∧
          ∀ m : ℝ, M_low ≤ m → ∀ x ∈ Set.Icc (0 : ℝ) (xCutoff ε), 0 < K_tilt m ε x := by
  rcases tilted_saddle_lower_bound with ⟨ε_low, hε_low, hε_max, hlow⟩
  refine ⟨ε_low, hε_low, hε_max, fun ε hε0 hε => ?_⟩
  rcases hlow ε hε0 hε with ⟨c, M₀, s_map, hc, hM₀, _, _, hbd⟩
  refine ⟨M₀, hM₀, fun m hm x hx => ?_⟩
  have hm_pos : 0 < m := lt_of_lt_of_le hM₀ hm
  have hpos : 0 < c * m ^ (-(1 / 2 : ℝ)) * Real.exp (m * (F_tilt ε x (s_map x : ℂ)).re) :=
    mul_pos (mul_pos hc (Real.rpow_pos_of_pos hm_pos _)) (Real.exp_pos _)
  exact lt_of_lt_of_le hpos (hbd m hm x hx)

/-- **Section 15 headline theorem 2 (eq. (82))**: zero-energy saddle lower bound
`exp(-m (1/2 + τ/2) ε²) ≤ K_{m,ε}(0)` for small fixed `ε > 0` and large `m`. -/
theorem tilted_zero_lower :
    ∃ ε_zero : ℝ, 0 < ε_zero ∧ ε_zero ≤ epsMax ∧
      ∀ ε : ℝ, 0 < ε → ε ≤ ε_zero →
        ∃ M_zero : ℝ, 0 < M_zero ∧
          ∀ m : ℝ, M_zero ≤ m →
            Real.exp (-(m * (1 / 2 + tauTilt / 2) * ε ^ 2)) ≤ K_tilt m ε 0 := by
  rcases tilted_saddle_lower_bound with ⟨ε_low, hε_low, hε_max, hlow⟩
  -- Cubic Taylor lower bound for `Dreal s` on `[-1/4, 1/4]`: `Dreal s ≥ s² / 2 - C_D3 * |s|³`!
  have hD3_cont : ContinuousOn (deriv (deriv (deriv D))) (Metric.closedBall (0 : ℂ) (1 / 4)) := by
    have hsub : Metric.closedBall (0 : ℂ) (1 / 4) ⊆ U_strip := fun z hz => by
      have hre : |z.re| ≤ 1 / 4 :=
        (Complex.abs_re_le_norm z).trans (by simpa [Complex.dist_eq] using Metric.mem_closedBall.mp hz)
      exact ⟨by linarith [(abs_le.mp hre).1], by linarith [(abs_le.mp hre).2]⟩
    exact (((D_differentiableOn.deriv isOpen_U_strip).deriv isOpen_U_strip).deriv isOpen_U_strip).continuousOn.mono hsub
  rcases (isCompact_closedBall (0 : ℂ) (1 / 4)).exists_bound_of_continuousOn hD3_cont with ⟨M_D3, hMD3⟩
  let B_D3 : ℝ := max M_D3 1
  have hBD3 : 0 < B_D3 := lt_of_lt_of_le one_pos (le_max_right _ _)
  let C_3 : ℝ := 8 * B_D3 + 2 * M_psi
  have hC3 : 0 < C_3 := by have := M_psi_pos; linarith
  let ε_zero : ℝ := min (min ε_low (min (epsMax / 4) (1 / 8))) (min (tauTilt / (4 * C_3)) ((pCrit / 2) ^ (4 / 3 : ℝ)))
  have hεz_pos : 0 < ε_zero := lt_min (lt_min hε_low (lt_min (by linarith [epsMax_pos]) (by norm_num)))
    (lt_min (div_pos tauTilt_pos (by positivity)) (Real.rpow_pos_of_pos (half_pos pCrit_pos) _))
  refine ⟨ε_zero, hεz_pos, ((min_le_left _ _).trans (min_le_left _ _)).trans hε_max, fun ε hε0 hε => ?_⟩
  have hε_low' : ε ≤ ε_low := hε.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hε_eps4 : ε ≤ epsMax / 4 := hε.trans (((min_le_left _ _).trans (min_le_right _ _)).trans (min_le_left _ _))
  have hε_8 : ε ≤ 1 / 8 := hε.trans (((min_le_left _ _).trans (min_le_right _ _)).trans (min_le_right _ _))
  have hε_cut : ε ≤ (pCrit / 2) ^ (4 / 3 : ℝ) := hε.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hε_C3 : C_3 * ε ≤ tauTilt / 4 := by
    have h1 : ε ≤ tauTilt / (4 * C_3) := hε.trans ((min_le_right _ _).trans (min_le_left _ _))
    have h2 := (le_div_iff₀ (by positivity : (0 : ℝ) < 4 * C_3)).mp h1
    linarith
  rcases hlow ε hε0 hε_low' with ⟨c, M₀, s_map, hc, hM₀, hspec, hs0_mem, hbd⟩
  set s := s_map 0
  have hs_abs : |s| ≤ 2 * ε := by rw [abs_of_nonpos hs0_mem.2]; linarith [hs0_mem.1]
  have hs_14 : |s| ≤ 1 / 4 := by linarith
  -- Lower bound `Dreal s ≥ s² / 2 - B_D3 * |s|³`:
  have hD_lb : s ^ 2 / 2 - B_D3 * |s| ^ 3 ≤ Dreal s := by
    have hD1_ofR : ∀ t ∈ Set.Icc (-1 / 4 : ℝ) (1 / 4), HasDerivAt Dreal (deriv D (t : ℂ)).re t := fun t ht => by
      have hmem : (t : ℂ) ∈ U_strip := ⟨by simp; linarith [ht.1], by simp; linarith [ht.2]⟩
      have h := (D_differentiableAt hmem).hasDerivAt.comp_ofReal
      change HasDerivAt (fun x : ℝ => (D (x : ℂ)).re) (deriv D (t : ℂ)).re t
      simpa only [Function.comp_def, Complex.reCLM_apply] using Complex.reCLM.hasFDerivAt.comp_hasDerivAt t h
    have hD2_ofR : ∀ t ∈ Set.Icc (-1 / 4 : ℝ) (1 / 4),
        HasDerivAt (fun u : ℝ => (deriv D (u : ℂ)).re) (deriv (deriv D) (t : ℂ)).re t := fun t ht => by
      have hmem : (t : ℂ) ∈ U_strip := ⟨by simp; linarith [ht.1], by simp; linarith [ht.2]⟩
      have h := ((D_differentiableOn.deriv isOpen_U_strip).differentiableAt (isOpen_U_strip.mem_nhds hmem)).hasDerivAt.comp_ofReal
      simpa only [Function.comp_def, Complex.reCLM_apply] using Complex.reCLM.hasFDerivAt.comp_hasDerivAt t h
    have hD3_ofR : ∀ t ∈ Set.Icc (-1 / 4 : ℝ) (1 / 4),
        HasDerivAt (fun u : ℝ => (deriv (deriv D) (u : ℂ)).re) (deriv (deriv (deriv D)) (t : ℂ)).re t := fun t ht => by
      have hmem : (t : ℂ) ∈ U_strip := ⟨by simp; linarith [ht.1], by simp; linarith [ht.2]⟩
      have h := (((D_differentiableOn.deriv isOpen_U_strip).deriv isOpen_U_strip).differentiableAt
        (isOpen_U_strip.mem_nhds hmem)).hasDerivAt.comp_ofReal
      simpa only [Function.comp_def, Complex.reCLM_apply] using Complex.reCLM.hasFDerivAt.comp_hasDerivAt t h
    have hD2_lip : ∀ t ∈ Set.Icc (-|s|) |s|, |(deriv (deriv D) (t : ℂ)).re - 1| ≤ B_D3 * |s| := by
      intro t ht
      have hmv := Convex.norm_image_sub_le_of_norm_deriv_le (f := fun u : ℝ => (deriv (deriv D) (u : ℂ)).re) (C := B_D3)
        (fun u hu => (hD3_ofR u ⟨by linarith [hu.1], by linarith [hu.2]⟩).differentiableAt)
        (fun u hu => by
          rw [(hD3_ofR u ⟨by linarith [hu.1], by linarith [hu.2]⟩).deriv, Real.norm_eq_abs]
          have hmem : (u : ℂ) ∈ Metric.closedBall (0 : ℂ) (1 / 4) := by
            rw [Metric.mem_closedBall, Complex.dist_eq, sub_zero, Complex.norm_real, Real.norm_eq_abs, abs_le]
            exact ⟨by linarith [hu.1], by linarith [hu.2]⟩
          exact (Complex.abs_re_le_norm _).trans ((hMD3 _ hmem).trans (le_max_left _ _)))
        (convex_Icc (-|s|) |s|) ⟨by linarith [abs_nonneg s], abs_nonneg s⟩ ht
      rw [Complex.ofReal_zero, deriv2_D_zero, Complex.one_re, Real.norm_eq_abs, Real.norm_eq_abs, sub_zero] at hmv
      have ht_le : |t| ≤ |s| := abs_le.mpr ht
      exact hmv.trans (mul_le_mul_of_nonneg_left ht_le hBD3.le)
    have ht := taylor2_real_bound
      (f := fun u => Dreal u - u ^ 2 / 2)
      (f' := fun u => (deriv D (u : ℂ)).re - u)
      (f'' := fun u => (deriv (deriv D) (u : ℂ)).re - 1)
      (a := -|s|) (b := |s|) (M := B_D3 * |s|) (by linarith [abs_nonneg s]) (abs_nonneg s) (by positivity)
      (fun u hu => by
        have h := (hD1_ofR u ⟨by linarith [hu.1], by linarith [hu.2]⟩).sub (((hasDerivAt_id' u).pow 2).div_const 2)
        convert h using 1; ring)
      (fun u hu => (hD2_ofR u ⟨by linarith [hu.1], by linarith [hu.2]⟩).sub (hasDerivAt_id' u))
      hD2_lip s (abs_le.mp le_rfl)
    simp only [Dreal_zero, Complex.ofReal_zero, deriv_D_zero, Complex.zero_re, zero_pow two_ne_zero, zero_div,
      sub_zero, zero_mul] at ht
    have h1 := (abs_le.mp ht).1
    have hcub : (B_D3 * |s| / 2) * s ^ 2 ≤ B_D3 * |s| ^ 3 := by
      rw [← sq_abs s]
      have : (B_D3 * |s| / 2) * |s| ^ 2 = (1 / 2 : ℝ) * (B_D3 * |s| ^ 3) := by ring
      rw [this]; nlinarith [mul_nonneg hBD3.le (pow_nonneg (abs_nonneg s) 3)]
    linarith
  -- Lower bound `(psiTilt s).re ≥ s - (M_psi / 2) * s²`:
  have hpsi_lb : s - (M_psi / 2) * s ^ 2 ≤ (psiTilt (s : ℂ)).re := by
    have hopenPsi : IsOpen {w : ℂ | -2 * deltaTilt < w.re ∧ w.re < 2 - 2 * deltaTilt} :=
      (isOpen_lt continuous_const Complex.continuous_re).inter (isOpen_lt Complex.continuous_re continuous_const)
    have hmemPsi : ∀ u ∈ Set.Icc (-epsMax) epsMax, (u : ℂ) ∈ {w : ℂ | -2 * deltaTilt < w.re ∧ w.re < 2 - 2 * deltaTilt} :=
      fun u hu => ⟨by simp; linarith [hu.1, epsMax_le_deltaTilt, deltaTilt_pos],
                   by simp; linarith [hu.2, epsMax_le_deltaTilt, deltaTilt_le_eighth]⟩
    have ht := taylor2_real_bound
      (f := fun u : ℝ => (psiTilt (u : ℂ)).re)
      (f' := fun u : ℝ => (deriv psiTilt (u : ℂ)).re)
      (f'' := fun u : ℝ => (deriv (deriv psiTilt) (u : ℂ)).re)
      (a := -epsMax) (b := epsMax) (M := M_psi) (by linarith [epsMax_pos]) epsMax_pos.le M_psi_pos.le
      (fun u hu => by
        have h := (psiTilt_differentiableOn.differentiableAt (hopenPsi.mem_nhds (hmemPsi u hu))).hasDerivAt.comp_ofReal
        simpa only [Function.comp_def, Complex.reCLM_apply] using Complex.reCLM.hasFDerivAt.comp_hasDerivAt u h)
      (fun u hu => by
        have h := ((psiTilt_differentiableOn.deriv hopenPsi).differentiableAt
          (hopenPsi.mem_nhds (hmemPsi u hu))).hasDerivAt.comp_ofReal
        simpa only [Function.comp_def, Complex.reCLM_apply] using Complex.reCLM.hasFDerivAt.comp_hasDerivAt u h)
      (fun u hu => (Complex.abs_re_le_norm _).trans (norm_psiTilt_le
        (by simp; linarith [hu.1, epsMax_le_deltaTilt]) (by simp; linarith [hu.2, epsMax_le_deltaTilt])).2.2.1)
      s ⟨by linarith [hs0_mem.1, hε_eps4], by linarith [hs0_mem.2, epsMax_pos]⟩
    rw [Complex.ofReal_zero, psiTilt_zero, deriv_psiTilt_zero, Complex.zero_re, Complex.one_re,
      sub_zero, one_mul] at ht
    linarith [(abs_le.mp ht).1]
  -- Combine via `s² / 2 + ε * s = (s + ε)² / 2 - ε² / 2 ≥ -ε² / 2`!
  have hF0_lb : -(1 / 2 + tauTilt / 4) * ε ^ 2 ≤ (F_tilt ε 0 (s : ℂ)).re := by
    have hF_eq : (F_tilt ε 0 (s : ℂ)).re = Dreal s + ε * (psiTilt (s : ℂ)).re := by
      unfold F_tilt Dreal; simp [ofReal_re, ofReal_im]
    rw [hF_eq]
    have hpsi_mul := mul_le_mul_of_nonneg_left hpsi_lb hε0.le
    have hs3 : |s| ^ 3 ≤ 8 * ε ^ 3 := by
      have := pow_le_pow_left₀ (abs_nonneg s) hs_abs 3
      linarith [show (2 * ε) ^ 3 = 8 * ε ^ 3 by ring]
    have hs2 : s ^ 2 ≤ 4 * ε ^ 2 := by
      rw [← sq_abs s]; have := pow_le_pow_left₀ (abs_nonneg s) hs_abs 2
      linarith [show (2 * ε) ^ 2 = 4 * ε ^ 2 by ring]
    have h1 : B_D3 * |s| ^ 3 ≤ 8 * B_D3 * ε ^ 3 := by
      have := mul_le_mul_of_nonneg_left hs3 hBD3.le; linarith
    have h2 : ε * ((M_psi / 2) * s ^ 2) ≤ 2 * M_psi * ε ^ 3 := by
      have := mul_le_mul_of_nonneg_left hs2 (mul_nonneg hε0.le (half_pos M_psi_pos).le)
      linarith
    have h3 : C_3 * ε ^ 3 ≤ (tauTilt / 4) * ε ^ 2 := by
      have := mul_le_mul_of_nonneg_right hε_C3 (sq_nonneg ε)
      linarith [show C_3 * ε * ε ^ 2 = C_3 * ε ^ 3 by ring]
    have hsq : -(1 / 2 : ℝ) * ε ^ 2 ≤ s ^ 2 / 2 + ε * s := by nlinarith only [sq_nonneg (s + ε)]
    dsimp only [C_3] at h3
    linarith
  -- Choose `M_zero ≥ M₀` large enough that `c * m^(-1/2) ≥ exp(-m * (tauTilt / 4) * ε²)`!
  -- Using `exp(t) ≥ t^2 / 2` for `t ≥ 0`: with `t = m * (tauTilt / 4) * ε²`, `m^(1/2) / c ≤ m / c` when `m ≥ 1`,
  -- and `exp(t) ≥ t² / 2 ≥ m / c` as soon as `m ≥ max 1 (2 / (c * ((tauTilt / 4) * ε²)²))`!
  set a : ℝ := (tauTilt / 4) * ε ^ 2
  have ha : 0 < a := mul_pos (div_pos tauTilt_pos (by norm_num)) (sq_pos_of_pos hε0)
  let M_zero : ℝ := max (max M₀ 1) (2 / (c * a ^ 2))
  refine ⟨M_zero, lt_of_lt_of_le (lt_of_lt_of_le hM₀ (le_max_left _ _)) (le_max_left _ _), fun m hm => ?_⟩
  have hm_M0 : M₀ ≤ m := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hm
  have hm_1 : 1 ≤ m := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hm
  have hm_2 : 2 / (c * a ^ 2) ≤ m := le_trans (le_max_right _ _) hm
  have hm_pos : 0 < m := by linarith
  have hxcut_nn : 0 ≤ xCutoff ε := le_trans (half_pos pCrit_pos).le (xCutoff_ge_half_pCrit hε0.le hε_cut)
  have h0_mem : (0 : ℝ) ∈ Set.Icc (0 : ℝ) (xCutoff ε) := ⟨le_rfl, hxcut_nn⟩
  have hlow0 := hbd m hm_M0 0 h0_mem
  have hpref : Real.exp (-(m * a)) ≤ c * m ^ (-(1 / 2 : ℝ)) := by
    -- Show `m^(1/2) ≤ c * exp(m * a)`:
    have hma_pos : 0 < m * a := mul_pos hm_pos ha
    have hexp_sq : (m * a) ^ 2 / 2 ≤ Real.exp (m * a) := by
      have := Real.sum_le_exp_of_nonneg hma_pos.le 3
      simp [Finset.sum_range_succ, Nat.factorial] at this
      linarith
    have hm_le : m ≤ c * ((m * a) ^ 2 / 2) := by
      have h1 : 2 ≤ m * (c * a ^ 2) := (div_le_iff₀ (by positivity)).mp hm_2
      have h2 := mul_le_mul_of_nonneg_left h1 hm_pos.le
      linarith [show c * ((m * a) ^ 2 / 2) = m * (m * (c * a ^ 2)) / 2 by ring]
    have hsqrt_le : Real.sqrt m ≤ m := by
      rw [Real.sqrt_le_left hm_pos.le]; nlinarith only [hm_1]
    have hcexp : Real.sqrt m ≤ c * Real.exp (m * a) :=
      (hsqrt_le.trans hm_le).trans (mul_le_mul_of_nonneg_left hexp_sq hc.le)
    rw [Real.rpow_neg hm_pos.le, ← Real.sqrt_eq_rpow, Real.exp_neg, ← div_eq_mul_inv,
      inv_le_comm₀ (Real.exp_pos _) (div_pos hc (Real.sqrt_pos.mpr hm_pos)), inv_div, div_le_iff₀ hc]
    linarith
  calc Real.exp (-(m * (1 / 2 + tauTilt / 2) * ε ^ 2))
      = Real.exp (-(m * a)) * Real.exp (m * (-(1 / 2 + tauTilt / 4) * ε ^ 2)) := by
          rw [← Real.exp_add]; congr 1; dsimp only [a]; ring
    _ ≤ (c * m ^ (-(1 / 2 : ℝ))) * Real.exp (m * (F_tilt ε 0 (s : ℂ)).re) :=
        mul_le_mul hpref (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hF0_lb hm_pos.le))
          (Real.exp_pos _).le (by positivity)
    _ ≤ K_tilt m ε 0 := hlow0

end HermiteBeyondPiSq

