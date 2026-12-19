module

public import HermiteBeyondPiSqLean.StripSigns
public import HermiteBeyondPiSqLean.SaddlePoint
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

@[expose] public section

/-!
# Section 4: Saddle Function `P`, Rate `B`, Excess `E`, Vertical Descent, and Low-Energy Kernel `K_m`

Proves:
- Real restriction `Zreal`, `Preal`, `Dreal` on `(-1, 2)` and `[0, 1]`.
- Strict monotonicity of `Preal` on `[0, 1]` from `0` to `pCrit`, `deriv P 1 = 0`, and explicit
  quadratic turning-point bounds `(1/3) v^2 ≤ pCrit - Preal (1 - v) ≤ v^2` for `v ∈ [0, 1]` (eq. (22)).
- Inverse saddle `s_of_x`, Legendre rate `B_rate x = s_x - D(s_x)` (eq. (23)), `B_rate' x = Z(s_x)`
  (eq. (24)), and tangent excess `E_excess x = B_rate x - 1 - log x` with `0 < E_excess x` on `(0, p)`
  and `E_excess x ≤ (4 / pCrit) * (pCrit - x)^(3/2)` on `[p/2, p]` (eq. (25)).
- Strict vertical descent (Section 4.1, eq. (26)): for all `0 ≤ s ≤ 1`,
  `y ↦ Re(D(s + iy) - P(s) Z(s + iy))` is even and strictly decreasing on `[0, ∞)`.
- Kernel `W_win w = exp(w^2)` and `K_m m x` (eq. (27)), reality by conjugation, contour shift to any
  `Re w = s ∈ [0, 1]`, and uniform positivity `K_m m x ≥ c m^(-1/2) exp(-m B_rate x) > 0`
  on `[0, v₀]` for any `0 < v₀ < pCrit` (eqs. (29)–(30)) via `uniform_saddle_point`.
-/

noncomputable section

open Set Filter MeasureTheory Topology Complex
open scoped Real

namespace HermiteBeyondPiSq

/-! ### 1. Real restrictions `Zreal`, `Preal`, `Dreal` and turning-point bounds (eq. (22)) -/

def Zreal (s : ℝ) : ℝ := (Z (s : ℂ)).re
def Preal (s : ℝ) : ℝ := (P (s : ℂ)).re
def Dreal (s : ℝ) : ℝ := (D (s : ℂ)).re

lemma Z_ofReal_im (s : ℝ) : (Z (s : ℂ)).im = 0 := by
  have hc := Z_conj (s : ℂ)
  rw [Complex.conj_ofReal] at hc
  have him := congrArg Complex.im hc
  simp only [Complex.conj_im] at him
  linarith

lemma P_ofReal_im (s : ℝ) : (P (s : ℂ)).im = 0 := by
  have hc := P_conj (s : ℂ)
  rw [Complex.conj_ofReal] at hc
  have him := congrArg Complex.im hc
  simp only [Complex.conj_im] at him
  linarith

lemma Z_ofReal_eq (s : ℝ) : Z (s : ℂ) = (Zreal s : ℂ) := by
  apply Complex.ext
  · simp [Zreal]
  · simp [Z_ofReal_im s]

lemma P_ofReal_eq (s : ℝ) : P (s : ℂ) = (Preal s : ℂ) := by
  apply Complex.ext
  · simp [Preal]
  · simp [P_ofReal_im s]

lemma D_ofReal_eq {s : ℝ} (h1 : -1 < s) (h2 : s < 2) : D (s : ℂ) = (Dreal s : ℂ) := by
  apply Complex.ext
  · simp [Dreal]
  · have hc := D_conj (w := (s : ℂ)) ⟨by simpa using h1, by simpa using h2⟩
    rw [Complex.conj_ofReal] at hc
    have him := congrArg Complex.im hc
    simp only [Complex.conj_im] at him
    simp only [Complex.ofReal_im]
    linarith

lemma Zreal_zero : Zreal 0 = pCrit := by simp [Zreal, Z_zero]
lemma Zreal_one : Zreal 1 = T := by simp [Zreal, Z_one]
lemma Preal_zero : Preal 0 = 0 := by simp [Preal, P_zero]
lemma Preal_one : Preal 1 = pCrit := by simp [Preal, P_one]
lemma Dreal_zero : Dreal 0 = 0 := by simp [Dreal, D_zero]
lemma Dreal_one : Dreal 1 = Real.log T := by simp [Dreal, D_one]

lemma Zreal_pos {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) : 0 < Zreal s :=
  re_Z_pos_on_strip (w := (s : ℂ)) (by simpa using hs0) (by simpa using hs1)

lemma Preal_mul_Zreal {s : ℝ} (h1 : -1 < s) (h2 : s < 2) : Preal s * Zreal s = s := by
  have h := P_mul_Z (w := (s : ℂ)) ⟨by simpa using h1, by simpa using h2⟩
  rw [P_ofReal_eq s, Z_ofReal_eq s, ← Complex.ofReal_mul] at h
  exact Complex.ofReal_injective h

lemma hasDerivAt_Zreal {s : ℝ} (h1 : -1 < s) (h2 : s < 2) :
    HasDerivAt Zreal (deriv Z (s : ℂ)).re s := by
  have hmem : (s : ℂ) ∈ U_strip := ⟨by simpa using h1, by simpa using h2⟩
  have h1' := (Z_differentiableAt hmem).hasDerivAt.scomp s (Complex.ofRealCLM.hasDerivAt (x := s))
  have h2' : HasDerivAt Zreal (Complex.reCLM ((1 : ℝ) • deriv Z (s : ℂ))) s :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt s h1'
  simpa only [Complex.reCLM_apply, one_smul] using h2'

lemma hasDerivAt_Preal {s : ℝ} (h1 : -1 < s) (h2 : s < 2) :
    HasDerivAt Preal (deriv P (s : ℂ)).re s := by
  have hmem : (s : ℂ) ∈ U_strip := ⟨by simpa using h1, by simpa using h2⟩
  have hP := P_differentiableOn.differentiableAt (isOpen_U_strip.mem_nhds hmem)
  have h1' := hP.hasDerivAt.scomp s (Complex.ofRealCLM.hasDerivAt (x := s))
  have h2' : HasDerivAt Preal (Complex.reCLM ((1 : ℝ) • deriv P (s : ℂ))) s :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt s h1'
  simpa only [Complex.reCLM_apply, one_smul] using h2'

lemma hasDerivAt_Dreal {s : ℝ} (h1 : -1 < s) (h2 : s < 2) :
    HasDerivAt Dreal (Preal s * (deriv Z (s : ℂ)).re) s := by
  have hmem : (s : ℂ) ∈ U_strip := ⟨by simpa using h1, by simpa using h2⟩
  have h1' := (hasDerivAt_D_eq_P_mul_derivZ hmem).scomp s (Complex.ofRealCLM.hasDerivAt (x := s))
  have h2' : HasDerivAt Dreal (Complex.reCLM ((1 : ℝ) • (P (s : ℂ) * deriv Z (s : ℂ)))) s :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt s h1'
  simp only [Complex.reCLM_apply, one_smul, P_ofReal_eq s, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero] at h2'
  exact h2'

lemma Zreal_continuousOn : ContinuousOn Zreal (Set.Icc 0 1) :=
  fun s hs => (hasDerivAt_Zreal (by linarith [hs.1]) (by linarith [hs.2])).continuousAt.continuousWithinAt

lemma Preal_continuousOn : ContinuousOn Preal (Set.Icc 0 1) :=
  fun s hs => (hasDerivAt_Preal (by linarith [hs.1]) (by linarith [hs.2])).continuousAt.continuousWithinAt

lemma Dreal_continuousOn : ContinuousOn Dreal (Set.Icc 0 1) :=
  fun s hs => (hasDerivAt_Dreal (by linarith [hs.1]) (by linarith [hs.2])).continuousAt.continuousWithinAt

lemma Zreal_strictMono : StrictMonoOn Zreal (Set.Icc 0 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc 0 1) Zreal_continuousOn fun s hs => ?_
  rw [interior_Icc] at hs
  rw [(hasDerivAt_Zreal (by linarith [hs.1]) (by linarith [hs.2])).deriv]
  exact re_deriv_Z_pos (by simpa using hs.1.le) (by simpa using hs.2.le)

lemma Preal_eq_tan {s : ℝ} (h1 : -1 < s) (h2 : s < 1) :
    Preal s = (1 - s) * (Real.sin (T * s) / Real.cos (T * s)) := by
  have hmem : (s : ℂ) ∈ U_strip := ⟨by simpa using h1, by simpa using (by linarith : s < 2)⟩
  have hne1 : (s : ℂ) ≠ 1 := by intro h; have := congrArg Complex.re h; simp at this; linarith
  have h := P_eq_tan hne1 hmem
  rw [P_ofReal_eq s] at h
  have hrhs : (1 - (s : ℂ)) * (Complex.sin ((T : ℂ) * (s : ℂ)) / Complex.cos ((T : ℂ) * (s : ℂ))) =
      (((1 - s) * (Real.sin (T * s) / Real.cos (T * s)) : ℝ) : ℂ) := by
    push_cast
    rw [← Complex.ofReal_mul, ← Complex.ofReal_sin, ← Complex.ofReal_cos]
  rw [hrhs] at h
  exact Complex.ofReal_injective h

lemma Preal_one_sub_eq {v : ℝ} (hv0 : 0 < v) (hv2 : v < 2) :
    Preal (1 - v) = v * (Real.cos (T * v) / Real.sin (T * v)) := by
  rw [Preal_eq_tan (by linarith) (by linarith)]
  have harg : T * (1 - v) = Real.pi / 2 - T * v := by unfold T; ring
  rw [harg, Real.sin_pi_div_two_sub, Real.cos_pi_div_two_sub]
  ring

/-- `P(1 - z) = P(1 + z)` near `z = 0`, giving `deriv P 1 = 0`. -/
lemma deriv_P_one : deriv P 1 = 0 := by
  have hev : (fun z : ℂ => P (1 - z)) =ᶠ[𝓝 (0 : ℂ)] (fun z : ℂ => P (1 + z)) := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) (by norm_num : (0 : ℝ) < 1 / 2)] with z hz
    have hnorm : ‖z‖ < 1 / 2 := by simpa [Metric.mem_ball, Complex.dist_eq] using hz
    have hre : |z.re| < 1 / 2 := lt_of_le_of_lt (Complex.abs_re_le_norm z) hnorm
    have hmem1 : (1 - z) ∈ U_strip := ⟨by simp; linarith [(abs_lt.mp hre).2], by simp; linarith [(abs_lt.mp hre).1]⟩
    have hmem2 : (1 + z) ∈ U_strip := ⟨by simp; linarith [(abs_lt.mp hre).1], by simp; linarith [(abs_lt.mp hre).2]⟩
    by_cases hz0 : z = 0
    · subst hz0; simp
    · have h1m : (1 - z) ≠ 1 := by intro h; exact hz0 (by linear_combination -h)
      have h1p : (1 + z) ≠ 1 := by intro h; exact hz0 (by linear_combination h)
      rw [P_eq_tan h1m hmem1, P_eq_tan h1p hmem2]
      have ha1 : (T : ℂ) * (1 - z) = (Real.pi : ℂ) / 2 - (T : ℂ) * z := by unfold T; push_cast; ring
      have ha2 : (T : ℂ) * (1 + z) = (T : ℂ) * z + (Real.pi : ℂ) / 2 := by unfold T; push_cast; ring
      rw [ha1, ha2, Complex.sin_pi_div_two_sub, Complex.cos_pi_div_two_sub,
          Complex.sin_add_pi_div_two, Complex.cos_add_pi_div_two]
      ring
  have hP1 : DifferentiableAt ℂ P 1 :=
    P_differentiableOn.differentiableAt (isOpen_U_strip.mem_nhds (by simp [U_strip]))
  have hd1 : HasDerivAt (fun z : ℂ => P (1 - z)) (-deriv P 1) 0 := by
    have hs : HasDerivAt (fun z : ℂ => (1 : ℂ) - z) (-1) 0 := by
      simpa using (hasDerivAt_id' (0 : ℂ)).const_sub (1 : ℂ)
    have hc : HasDerivAt (fun z : ℂ => P (1 - z)) (deriv P 1 * (-1)) 0 :=
      (by simpa using hP1.hasDerivAt : HasDerivAt P (deriv P 1) ((1 : ℂ) - 0)).comp 0 hs
    simpa using hc
  have hd2 : HasDerivAt (fun z : ℂ => P (1 + z)) (deriv P 1) 0 := by
    have hs : HasDerivAt (fun z : ℂ => (1 : ℂ) + z) 1 0 := by
      simpa using (hasDerivAt_id' (0 : ℂ)).const_add (1 : ℂ)
    have hc : HasDerivAt (fun z : ℂ => P (1 + z)) (deriv P 1 * 1) 0 :=
      (by simpa using hP1.hasDerivAt : HasDerivAt P (deriv P 1) ((1 : ℂ) + 0)).comp 0 hs
    simpa using hc
  have heq := (hd1.congr_of_eventuallyEq hev.symm).unique hd2
  -- `-deriv P 1 = deriv P 1` ⇒ `deriv P 1 = 0`.
  have h2 : (2 : ℂ) * deriv P 1 = 0 := by linear_combination -heq
  exact (mul_eq_zero.mp h2).resolve_left two_ne_zero

lemma deriv_P_ofReal_pos {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1) :
    0 < (deriv P (s : ℂ)).re := by
  have heq : Preal =ᶠ[𝓝 s] fun u : ℝ => (1 - u) * (Real.sin (T * u) / Real.cos (T * u)) := by
    filter_upwards [Ioo_mem_nhds (by linarith : (-1 : ℝ) < s) hs1] with u hu
    exact Preal_eq_tan hu.1 hu.2
  have hcos_pos : 0 < Real.cos (T * s) := by
    refine Real.cos_pos_of_mem_Ioo ⟨?_, ?_⟩
    · unfold T; nlinarith [Real.pi_pos]
    · unfold T; nlinarith [Real.pi_pos]
  have hd_tan : HasDerivAt (fun u : ℝ => Real.sin (T * u) / Real.cos (T * u))
      (T / Real.cos (T * s) ^ 2) s := by
    have hT : HasDerivAt (fun u : ℝ => T * u) T s := by simpa using (hasDerivAt_id' s).const_mul T
    have h : HasDerivAt (fun u : ℝ => Real.sin (T * u) / Real.cos (T * u))
        ((Real.cos (T * s) * T * Real.cos (T * s) - Real.sin (T * s) * (-Real.sin (T * s) * T)) /
          Real.cos (T * s) ^ 2) s := (hT.sin).div (hT.cos) hcos_pos.ne'
    convert h using 1
    field_simp [hcos_pos.ne']
    linear_combination -T * Real.sin_sq_add_cos_sq (T * s)
  have hd_prod : HasDerivAt (fun u : ℝ => (1 - u) * (Real.sin (T * u) / Real.cos (T * u)))
      ((-1) * (Real.sin (T * s) / Real.cos (T * s)) + (1 - s) * (T / Real.cos (T * s) ^ 2)) s := by
    have h1 : HasDerivAt (fun u : ℝ => 1 - u) (-1) s := by simpa using (hasDerivAt_id' s).const_sub 1
    exact h1.mul hd_tan
  have hd_P := hasDerivAt_Preal (s := s) (by linarith) (by linarith)
  have heq_d := (hd_prod.congr_of_eventuallyEq heq).unique hd_P
  rw [← heq_d]
  have hval : (-1) * (Real.sin (T * s) / Real.cos (T * s)) + (1 - s) * (T / Real.cos (T * s) ^ 2) =
      (Real.pi * (1 - s) - Real.sin (Real.pi * (1 - s))) / (2 * Real.cos (T * s) ^ 2) := by
    have hsin2 : Real.sin (Real.pi * (1 - s)) = 2 * Real.sin (T * s) * Real.cos (T * s) := by
      have h1 : Real.pi * (1 - s) = Real.pi - 2 * (T * s) := by unfold T; ring
      rw [h1, Real.sin_pi_sub, Real.sin_two_mul]
    have hpi : Real.pi = 2 * T := by unfold T; ring
    rw [hsin2, hpi]
    field_simp [hcos_pos.ne']; ring
  rw [hval]
  refine div_pos ?_ (by positivity)
  have hu_pos : 0 < Real.pi * (1 - s) := mul_pos Real.pi_pos (by linarith)
  linarith [Real.sin_lt hu_pos]

lemma Preal_strictMono : StrictMonoOn Preal (Set.Icc 0 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc 0 1) Preal_continuousOn fun s hs => ?_
  rw [interior_Icc] at hs
  rw [(hasDerivAt_Preal (by linarith [hs.1]) (by linarith [hs.2])).deriv]
  exact deriv_P_ofReal_pos hs.1.le hs.2

lemma Preal_nonneg {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) : 0 ≤ Preal s := by
  rw [← Preal_zero]
  exact Preal_strictMono.monotoneOn ⟨le_rfl, zero_le_one⟩ ⟨hs0, hs1⟩ hs0

lemma Preal_pos {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1) : 0 < Preal s := by
  rw [← Preal_zero]
  exact Preal_strictMono ⟨le_rfl, zero_le_one⟩ ⟨hs0.le, hs1⟩ hs0

lemma Preal_le_pCrit {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) : Preal s ≤ pCrit := by
  rw [← Preal_one]
  exact Preal_strictMono.monotoneOn ⟨hs0, hs1⟩ ⟨zero_le_one, le_rfl⟩ hs1

lemma Dreal_strictMono : StrictMonoOn Dreal (Set.Icc 0 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc 0 1) Dreal_continuousOn fun s hs => ?_
  rw [interior_Icc] at hs
  rw [(hasDerivAt_Dreal (by linarith [hs.1]) (by linarith [hs.2])).deriv]
  exact mul_pos (Preal_pos hs.1 hs.2.le) (re_deriv_Z_pos (by simpa using hs.1.le) (by simpa using hs.2.le))

lemma Dreal_pos {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1) : 0 < Dreal s := by
  rw [← Dreal_zero]
  exact Dreal_strictMono ⟨le_rfl, zero_le_one⟩ ⟨hs0.le, hs1⟩ hs0

lemma Dreal_nonneg {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) : 0 ≤ Dreal s := by
  rw [← Dreal_zero]
  exact Dreal_strictMono.monotoneOn ⟨le_rfl, zero_le_one⟩ ⟨hs0, hs1⟩ hs0

/-- Jordan inequality `(2 / π) u ≤ sin u` on `[0, π / 2]`. -/
lemma jordan_sin_ge {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ Real.pi / 2) :
    (2 / Real.pi) * u ≤ Real.sin u := by
  rcases eq_or_lt_of_le hu0 with rfl | hu_pos
  · simp
  · -- `x ↦ sin x / x` is antitone on `(0, π/2]` because `(x cos x - sin x)' = -x sin x ≤ 0`.
    have hnum : ∀ x ∈ Set.Icc (0 : ℝ) (Real.pi / 2), x * Real.cos x ≤ Real.sin x := by
      let k : ℝ → ℝ := fun x => Real.sin x - x * Real.cos x
      have hk : MonotoneOn k (Set.Icc 0 (Real.pi / 2)) := by
        refine monotoneOn_of_deriv_nonneg (convex_Icc 0 (Real.pi / 2))
          (Real.continuous_sin.sub (continuous_id.mul Real.continuous_cos)).continuousOn
          (Real.differentiable_sin.sub (differentiable_id.mul Real.differentiable_cos)).differentiableOn ?_
        intro x hx
        rw [interior_Icc] at hx
        have hd : HasDerivAt k (x * Real.sin x) x := by
          have h1 := (Real.hasDerivAt_sin x).sub ((hasDerivAt_id' x).mul (Real.hasDerivAt_cos x))
          convert h1 using 1; ring
        rw [hd.deriv]
        exact mul_nonneg hx.1.le (Real.sin_nonneg_of_mem_Icc ⟨hx.1.le, by linarith [hx.2, Real.pi_pos]⟩)
      intro x hx
      have := hk ⟨le_rfl, by positivity⟩ hx hx.1
      simp only [k, Real.sin_zero, zero_mul, sub_zero] at this
      linarith
    let g : ℝ → ℝ := fun x => Real.sin x / x
    have hg : AntitoneOn g (Set.Ioc 0 (Real.pi / 2)) := by
      refine antitoneOn_of_deriv_nonpos (convex_Ioc 0 (Real.pi / 2)) ?_ ?_ ?_
      · exact Real.continuous_sin.continuousOn.div continuousOn_id fun x hx => ne_of_gt hx.1
      · exact Real.differentiable_sin.differentiableOn.div differentiableOn_id fun x hx =>
          ne_of_gt (interior_subset hx).1
      · intro x hx
        rw [interior_Ioc] at hx
        have hd : HasDerivAt g ((x * Real.cos x - Real.sin x) / x ^ 2) x := by
          have h1 := (Real.hasDerivAt_sin x).div (hasDerivAt_id' x) hx.1.ne'
          convert h1 using 1; ring
        rw [hd.deriv]
        exact div_nonpos_of_nonpos_of_nonneg (by linarith [hnum x ⟨hx.1.le, hx.2.le⟩]) (sq_nonneg x)
    have hle := hg ⟨hu_pos, hu1⟩ ⟨by positivity, le_rfl⟩ hu1
    simp only [g, Real.sin_pi_div_two] at hle
    rw [le_div_iff₀ hu_pos] at hle
    have hpi : 1 / (Real.pi / 2) * u = (2 / Real.pi) * u := by field_simp [Real.pi_ne_zero]
    linarith

/-- Explicit two-sided quadratic turning-point bounds (eq. (22)):
`(1/3) v^2 ≤ pCrit - Preal (1 - v) ≤ v^2` for all `v ∈ [0, 1]`. -/
theorem Preal_one_sub_bounds {v : ℝ} (hv0 : 0 ≤ v) (hv1 : v ≤ 1) :
    (1 / 3) * v ^ 2 ≤ pCrit - Preal (1 - v) ∧ pCrit - Preal (1 - v) ≤ v ^ 2 := by
  rcases eq_or_lt_of_le hv0 with rfl | hv_pos
  · simp [Preal_one]
  · set u : ℝ := T * v
    have hu_pos : 0 < u := mul_pos T_pos hv_pos
    have hu_le : u ≤ Real.pi / 2 := by unfold u T; nlinarith [Real.pi_pos]
    have hsin_pos : 0 < Real.sin u := Real.sin_pos_of_pos_of_lt_pi hu_pos (by linarith [Real.pi_pos])
    have hdiff_eq : pCrit - Preal (1 - v) = pCrit * ((Real.sin u - u * Real.cos u) / Real.sin u) := by
      have hTv : T * v = u := rfl
      rw [Preal_one_sub_eq hv_pos (by linarith), hTv]
      have hv_eq : v = pCrit * u := by
        simp only [u]; rw [← mul_assoc, pCrit_mul_T, one_mul]
      rw [hv_eq]
      field_simp [hsin_pos.ne']
    -- Bounds on `f(x) = sin x - x cos x` on `[0, π/2]`: `f'(x) = x sin x ∈ [(2/π) x^2, x^2]`.
    have hf_lo : (2 / (3 * Real.pi)) * u ^ 3 ≤ Real.sin u - u * Real.cos u := by
      let g : ℝ → ℝ := fun x => Real.sin x - x * Real.cos x - (2 / (3 * Real.pi)) * x ^ 3
      have hg : MonotoneOn g (Set.Icc 0 (Real.pi / 2)) := by
        refine monotoneOn_of_deriv_nonneg (convex_Icc 0 (Real.pi / 2)) ?_ ?_ ?_
        · exact ((Real.continuous_sin.sub (continuous_id.mul Real.continuous_cos)).sub
            (continuous_const.mul (continuous_id.pow 3))).continuousOn
        · exact ((Real.differentiable_sin.sub (differentiable_id.mul Real.differentiable_cos)).sub
            ((differentiable_const _).mul (differentiable_id.pow 3))).differentiableOn
        · intro x hx
          rw [interior_Icc] at hx
          have hd : HasDerivAt g (x * (Real.sin x - (2 / Real.pi) * x)) x := by
            have h1 := ((Real.hasDerivAt_sin x).sub ((hasDerivAt_id' x).mul (Real.hasDerivAt_cos x))).sub
              (((hasDerivAt_id' x).pow 3).const_mul (2 / (3 * Real.pi)))
            convert h1 using 1; ring
          rw [hd.deriv]
          exact mul_nonneg hx.1.le (sub_nonneg.mpr (jordan_sin_ge hx.1.le hx.2.le))
      have := hg ⟨le_rfl, by positivity⟩ ⟨hu_pos.le, hu_le⟩ hu_pos.le
      simp only [g, Real.sin_zero, zero_mul, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, mul_zero] at this
      linarith
    have hf_hi : Real.sin u - u * Real.cos u ≤ u ^ 3 / 3 := by
      let g : ℝ → ℝ := fun x => x ^ 3 / 3 - (Real.sin x - x * Real.cos x)
      have hg : MonotoneOn g (Set.Icc 0 (Real.pi / 2)) := by
        refine monotoneOn_of_deriv_nonneg (convex_Icc 0 (Real.pi / 2)) ?_ ?_ ?_
        · exact (((continuous_id.pow 3).div_const 3).sub
            (Real.continuous_sin.sub (continuous_id.mul Real.continuous_cos))).continuousOn
        · exact (((differentiable_id.pow 3).div_const 3).sub
            (Real.differentiable_sin.sub (differentiable_id.mul Real.differentiable_cos))).differentiableOn
        · intro x hx
          rw [interior_Icc] at hx
          have hd : HasDerivAt g (x * (x - Real.sin x)) x := by
            have h1 := (((hasDerivAt_id' x).pow 3).div_const 3).sub
              ((Real.hasDerivAt_sin x).sub ((hasDerivAt_id' x).mul (Real.hasDerivAt_cos x)))
            convert h1 using 1; ring
          rw [hd.deriv]
          exact mul_nonneg hx.1.le (sub_nonneg.mpr (Real.sin_le hx.1.le))
      have := hg ⟨le_rfl, by positivity⟩ ⟨hu_pos.le, hu_le⟩ hu_pos.le
      simp only [g, Real.sin_zero, zero_mul, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, zero_div] at this
      linarith
    have hsin_le : Real.sin u ≤ u := Real.sin_le hu_pos.le
    have hsin_ge : (2 / Real.pi) * u ≤ Real.sin u := jordan_sin_ge hu_pos.le hu_le
    rw [hdiff_eq]
    constructor
    · -- Lower bound: `pCrit * ((2 / (3π)) u^3 / u) = (1/3) v^2`.
      have h1 : (2 / (3 * Real.pi)) * u ^ 2 ≤ (Real.sin u - u * Real.cos u) / Real.sin u := by
        rw [le_div_iff₀ hsin_pos]
        have hstep : (2 / (3 * Real.pi)) * u ^ 2 * Real.sin u ≤ (2 / (3 * Real.pi)) * u ^ 3 := by
          have : (2 / (3 * Real.pi)) * u ^ 3 = (2 / (3 * Real.pi)) * u ^ 2 * u := by ring
          rw [this]
          exact mul_le_mul_of_nonneg_left hsin_le (by positivity)
        linarith
      have h2 : pCrit * ((2 / (3 * Real.pi)) * u ^ 2) = (1 / 3) * v ^ 2 := by
        simp only [u, pCrit, T]
        field_simp [Real.pi_ne_zero]
      rw [← h2]
      exact mul_le_mul_of_nonneg_left h1 pCrit_pos.le
    · -- Upper bound: `pCrit * ((u^3 / 3) / ((2/π) u)) = (π^2 / 12) v^2 ≤ v^2`.
      have h1 : (Real.sin u - u * Real.cos u) / Real.sin u ≤ (Real.pi / 6) * u ^ 2 := by
        rw [div_le_iff₀ hsin_pos]
        have hstep : u ^ 3 / 3 ≤ (Real.pi / 6) * u ^ 2 * Real.sin u := by
          have : u ^ 3 / 3 = (Real.pi / 6) * u ^ 2 * ((2 / Real.pi) * u) := by
            field_simp [Real.pi_ne_zero]; ring
          rw [this]
          exact mul_le_mul_of_nonneg_left hsin_ge (by positivity)
        linarith
      have h2 : pCrit * ((Real.pi / 6) * u ^ 2) = (Real.pi ^ 2 / 12) * v ^ 2 := by
        simp only [u, pCrit, T]
        field_simp [Real.pi_ne_zero]; ring
      have hpi2 : Real.pi ^ 2 / 12 ≤ 1 := by
        have hpi := Real.pi_lt_d2
        nlinarith [Real.pi_pos]
      calc pCrit * ((Real.sin u - u * Real.cos u) / Real.sin u)
          ≤ pCrit * ((Real.pi / 6) * u ^ 2) := mul_le_mul_of_nonneg_left h1 pCrit_pos.le
        _ = (Real.pi ^ 2 / 12) * v ^ 2 := h2
        _ ≤ 1 * v ^ 2 := mul_le_mul_of_nonneg_right hpi2 (sq_nonneg v)
        _ = v ^ 2 := one_mul _

/-! ### 2. Inverse saddle `s_of_x`, rate `B_rate`, and excess `E_excess` (eqs. (23)–(25)) -/

lemma Preal_surj_Icc {x : ℝ} (hx0 : 0 ≤ x) (hxp : x ≤ pCrit) :
    ∃ s ∈ Set.Icc (0 : ℝ) 1, Preal s = x := by
  have h := intermediate_value_Icc (a := (0 : ℝ)) (b := 1) zero_le_one Preal_continuousOn
  rw [Preal_zero, Preal_one] at h
  exact h ⟨hx0, hxp⟩

/-- The unique saddle `s_x ∈ [0, 1]` solving `Preal (s_of_x x) = x` for `x ∈ [0, pCrit]`
(clamped to `0` for `x < 0` and `1` for `x > pCrit`). -/
def s_of_x (x : ℝ) : ℝ :=
  if h : 0 ≤ x ∧ x ≤ pCrit then Classical.choose (Preal_surj_Icc h.1 h.2)
  else if x < 0 then 0 else 1

lemma s_of_x_mem {x : ℝ} (hx0 : 0 ≤ x) (hxp : x ≤ pCrit) :
    s_of_x x ∈ Set.Icc (0 : ℝ) 1 := by
  simp only [s_of_x, hx0, hxp, and_self, ↓reduceDIte]
  exact (Classical.choose_spec (Preal_surj_Icc hx0 hxp)).1

lemma Preal_s_of_x {x : ℝ} (hx0 : 0 ≤ x) (hxp : x ≤ pCrit) :
    Preal (s_of_x x) = x := by
  simp only [s_of_x, hx0, hxp, and_self, ↓reduceDIte]
  exact (Classical.choose_spec (Preal_surj_Icc hx0 hxp)).2

lemma s_of_x_Preal {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    s_of_x (Preal s) = s := by
  have hx0 : 0 ≤ Preal s := Preal_nonneg hs0 hs1
  have hxp : Preal s ≤ pCrit := Preal_le_pCrit hs0 hs1
  exact Preal_strictMono.injOn (s_of_x_mem hx0 hxp) ⟨hs0, hs1⟩ (Preal_s_of_x hx0 hxp)

lemma s_of_x_zero : s_of_x 0 = 0 := by
  conv_lhs => rw [← Preal_zero]
  exact s_of_x_Preal le_rfl zero_le_one
lemma s_of_x_pCrit : s_of_x pCrit = 1 := by rw [← Preal_one, s_of_x_Preal zero_le_one le_rfl]

lemma s_of_x_strictMono : StrictMonoOn s_of_x (Set.Icc 0 pCrit) := by
  intro x hx y hy hxy
  by_contra hge
  push Not at hge
  have hP := Preal_strictMono.monotoneOn (s_of_x_mem hy.1 hy.2) (s_of_x_mem hx.1 hx.2) hge
  rw [Preal_s_of_x hx.1 hx.2, Preal_s_of_x hy.1 hy.2] at hP
  linarith

lemma s_of_x_lt_iff {x : ℝ} (hx0 : 0 ≤ x) (hxp : x ≤ pCrit) {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    s_of_x x < u ↔ x < Preal u := by
  constructor
  · intro h
    have := Preal_strictMono (s_of_x_mem hx0 hxp) ⟨hu0, hu1⟩ h
    rwa [Preal_s_of_x hx0 hxp] at this
  · intro h
    have := s_of_x_strictMono ⟨hx0, hxp⟩ ⟨Preal_nonneg hu0 hu1, Preal_le_pCrit hu0 hu1⟩ h
    rwa [s_of_x_Preal hu0 hu1] at this

lemma s_of_x_continuousOn : ContinuousOn s_of_x (Set.Icc 0 pCrit) := by
  -- Inverse of a continuous bijection on compact `[0, 1]`!
  rw [Metric.continuousOn_iff]
  intro x hx ε hε
  set s := s_of_x x
  have hs : s ∈ Set.Icc (0 : ℝ) 1 := s_of_x_mem hx.1 hx.2
  have hlo : ∃ δ₁ > 0, ∀ y ∈ Set.Icc (0 : ℝ) pCrit, x - δ₁ < y → s - ε < s_of_x y := by
    by_cases hs0 : s ≤ 0
    · refine ⟨1, one_pos, fun y hy _ => by linarith [(s_of_x_mem hy.1 hy.2).1]⟩
    · push Not at hs0
      set s_l := max 0 (s - ε / 2)
      have hsl_lt : s_l < s := max_lt hs0 (by linarith)
      have hsl_mem : s_l ∈ Set.Icc (0 : ℝ) 1 := ⟨le_max_left _ _, by linarith [hs.2]⟩
      have hPlt : Preal s_l < x := by
        rw [← Preal_s_of_x hx.1 hx.2]
        exact Preal_strictMono hsl_mem hs hsl_lt
      refine ⟨x - Preal s_l, by linarith, fun y hy hylt => ?_⟩
      have hsy := (s_of_x_strictMono ⟨Preal_nonneg hsl_mem.1 hsl_mem.2, Preal_le_pCrit hsl_mem.1 hsl_mem.2⟩
        hy (by linarith))
      rw [s_of_x_Preal hsl_mem.1 hsl_mem.2] at hsy
      linarith [le_max_right (0 : ℝ) (s - ε / 2)]
  have hhi : ∃ δ₂ > 0, ∀ y ∈ Set.Icc (0 : ℝ) pCrit, y < x + δ₂ → s_of_x y < s + ε := by
    by_cases hs1 : 1 ≤ s
    · refine ⟨1, one_pos, fun y hy _ => by linarith [(s_of_x_mem hy.1 hy.2).2]⟩
    · push Not at hs1
      set s_r := min 1 (s + ε / 2)
      have hsr_gt : s < s_r := lt_min hs1 (by linarith)
      have hsr_mem : s_r ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hs.1], min_le_left _ _⟩
      have hPgt : x < Preal s_r := by
        rw [← Preal_s_of_x hx.1 hx.2]
        exact Preal_strictMono hs hsr_mem hsr_gt
      refine ⟨Preal s_r - x, by linarith, fun y hy hygt => ?_⟩
      have hsy := (s_of_x_strictMono hy ⟨Preal_nonneg hsr_mem.1 hsr_mem.2, Preal_le_pCrit hsr_mem.1 hsr_mem.2⟩
        (by linarith))
      rw [s_of_x_Preal hsr_mem.1 hsr_mem.2] at hsy
      linarith [min_le_right (1 : ℝ) (s + ε / 2)]
  rcases hlo with ⟨δ₁, hδ₁, h1⟩
  rcases hhi with ⟨δ₂, hδ₂, h2⟩
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun y hy hdist => ?_⟩
  rw [Real.dist_eq] at hdist ⊢
  rw [abs_lt] at hdist ⊢
  constructor
  · linarith [h1 y hy (by linarith [min_le_left δ₁ δ₂])]
  · linarith [h2 y hy (by linarith [min_le_right δ₁ δ₂])]

lemma one_sub_s_of_x_bounds {x : ℝ} (hx0 : 0 ≤ x) (hxp : x ≤ pCrit) :
    Real.sqrt (pCrit - x) ≤ 1 - s_of_x x ∧ 1 - s_of_x x ≤ Real.sqrt (3 * (pCrit - x)) := by
  have hs := s_of_x_mem hx0 hxp
  have hbd := Preal_one_sub_bounds (v := 1 - s_of_x x) (by linarith [hs.2]) (by linarith [hs.1])
  rw [sub_sub_cancel, Preal_s_of_x hx0 hxp] at hbd
  constructor
  · rw [Real.sqrt_le_left (by linarith [hs.2])]; exact hbd.2
  · rw [Real.le_sqrt (by linarith [hs.2]) (by linarith)]; linarith [hbd.1]

/-- Rate function `B(x) = s_x - D(s_x)` (eq. (23)). -/
def B_rate (x : ℝ) : ℝ := s_of_x x - Dreal (s_of_x x)

lemma B_rate_eq {x : ℝ} (hx0 : 0 ≤ x) (hxp : x ≤ pCrit) :
    B_rate x = x * Zreal (s_of_x x) - Dreal (s_of_x x) := by
  unfold B_rate
  have hs := s_of_x_mem hx0 hxp
  have hmul := Preal_mul_Zreal (s := s_of_x x) (by linarith [hs.1]) (by linarith [hs.2])
  rw [Preal_s_of_x hx0 hxp] at hmul
  rw [hmul]

lemma B_rate_zero : B_rate 0 = 0 := by simp [B_rate, s_of_x_zero, Dreal_zero]

lemma B_rate_pCrit : B_rate pCrit = 1 + Real.log pCrit := by
  simp only [B_rate, s_of_x_pCrit, Dreal_one]
  have hT : T = pCrit⁻¹ := eq_inv_of_mul_eq_one_left T_mul_pCrit
  rw [hT, Real.log_inv]; ring

lemma B_rate_continuousOn : ContinuousOn B_rate (Set.Icc 0 pCrit) := by
  unfold B_rate
  exact s_of_x_continuousOn.sub
    (Dreal_continuousOn.comp s_of_x_continuousOn fun x hx => s_of_x_mem hx.1 hx.2)

/-- Derivative `B'(x) = Z(s_x)` on `(0, pCrit)` (eq. (24)). -/
theorem hasDerivAt_B_rate {x : ℝ} (hx0 : 0 < x) (hxp : x < pCrit) :
    HasDerivAt B_rate (Zreal (s_of_x x)) x := by
  set s := s_of_x x
  have hs0 : 0 < s := by
    have := s_of_x_strictMono ⟨le_rfl, pCrit_pos.le⟩ ⟨hx0.le, hxp.le⟩ hx0
    rwa [s_of_x_zero] at this
  have hs1 : s < 1 := by
    have := s_of_x_strictMono ⟨hx0.le, hxp.le⟩ ⟨pCrit_pos.le, le_rfl⟩ hxp
    rwa [s_of_x_pCrit] at this
  have hP_deriv : HasDerivAt Preal (deriv P (s : ℂ)).re s := hasDerivAt_Preal (by linarith) (by linarith)
  have hP'_pos : 0 < (deriv P (s : ℂ)).re := deriv_P_ofReal_pos hs0.le hs1
  -- `s_of_x` is a local left inverse of `Preal` near `x = Preal s`!
  have hs_cont : ContinuousAt s_of_x x :=
    s_of_x_continuousOn.continuousAt (Icc_mem_nhds hx0 hxp)
  have hleft : ∀ᶠ y in 𝓝 x, Preal (s_of_x y) = y := by
    filter_upwards [Icc_mem_nhds hx0 hxp] with y hy
    exact Preal_s_of_x hy.1 hy.2
  have hs_deriv : HasDerivAt s_of_x ((deriv P (s : ℂ)).re)⁻¹ x := by
    have hP_at : HasDerivAt Preal (deriv P (s : ℂ)).re (s_of_x x) := hP_deriv
    exact hP_at.of_local_left_inverse hs_cont hP'_pos.ne' hleft
  -- Differentiate `s - Dreal s` at `s`: `(s - Dreal s)' = 1 - Preal s * Zreal' s = Preal' s * Zreal s`!
  have hPZ_deriv : (deriv P (s : ℂ)).re * Zreal s + Preal s * (deriv Z (s : ℂ)).re = 1 := by
    have hprod : HasDerivAt (fun u : ℝ => Preal u * Zreal u)
        ((deriv P (s : ℂ)).re * Zreal s + Preal s * (deriv Z (s : ℂ)).re) s :=
      hP_deriv.mul (hasDerivAt_Zreal (by linarith) (by linarith))
    have hev : (fun u : ℝ => u) =ᶠ[𝓝 s] fun u : ℝ => Preal u * Zreal u := by
      filter_upwards [Ioo_mem_nhds (by linarith : (-1 : ℝ) < s) (by linarith : s < 2)] with u hu
      exact (Preal_mul_Zreal hu.1 hu.2).symm
    exact (hprod.congr_of_eventuallyEq hev).unique (hasDerivAt_id' s)
  have hsub_deriv : HasDerivAt (fun u : ℝ => u - Dreal u) ((deriv P (s : ℂ)).re * Zreal s) s := by
    have h := (hasDerivAt_id' s).sub (hasDerivAt_Dreal (by linarith) (by linarith))
    convert h using 1
    linarith
  have hcomp : HasDerivAt B_rate ((deriv P (s : ℂ)).re * Zreal s * ((deriv P (s : ℂ)).re)⁻¹) x := by
    have h1 := HasDerivAt.comp x (h₂ := fun u : ℝ => u - Dreal u) hsub_deriv hs_deriv
    exact h1
  convert hcomp using 1
  field_simp [hP'_pos.ne']

lemma B_rate_strictMono : StrictMonoOn B_rate (Set.Icc 0 pCrit) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc 0 pCrit) B_rate_continuousOn fun x hx => ?_
  rw [interior_Icc] at hx
  rw [(hasDerivAt_B_rate hx.1 hx.2).deriv]
  have hs := s_of_x_mem hx.1.le hx.2.le
  exact Zreal_pos hs.1 hs.2

/-- Tangent excess `E(x) = B(x) - 1 - log x` (eq. (25)). -/
def E_excess (x : ℝ) : ℝ := B_rate x - 1 - Real.log x

lemma E_excess_pCrit : E_excess pCrit = 0 := by
  simp [E_excess, B_rate_pCrit]

lemma hasDerivAt_E_excess {x : ℝ} (hx0 : 0 < x) (hxp : x < pCrit) :
    HasDerivAt E_excess (-(1 - s_of_x x) / x) x := by
  have h : HasDerivAt E_excess (Zreal (s_of_x x) - x⁻¹) x :=
    ((hasDerivAt_B_rate hx0 hxp).sub_const 1).sub (Real.hasDerivAt_log hx0.ne')
  convert h using 1
  have hs := s_of_x_mem hx0.le hxp.le
  have hmul := Preal_mul_Zreal (s := s_of_x x) (by linarith [hs.1]) (by linarith [hs.2])
  rw [Preal_s_of_x hx0.le hxp.le] at hmul
  have hZ : Zreal (s_of_x x) = s_of_x x / x := eq_div_of_mul_eq hx0.ne' (by linarith)
  rw [hZ]; field_simp [hx0.ne']; ring

lemma E_excess_pos {x : ℝ} (hx0 : 0 < x) (hxp : x < pCrit) : 0 < E_excess x := by
  have hanti : StrictAntiOn E_excess (Set.Icc x pCrit) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc x pCrit) ?_ ?_
    · refine ((B_rate_continuousOn.mono fun t ht => ⟨by linarith [ht.1], ht.2⟩).sub
        continuousOn_const).sub (Real.continuousOn_log.mono fun t ht => ne_of_gt (by linarith [ht.1]))
    · intro t ht
      rw [interior_Icc] at ht
      rw [(hasDerivAt_E_excess (by linarith [ht.1]) ht.2).deriv]
      have hst : s_of_x t < 1 := by
        have := s_of_x_strictMono ⟨by linarith [ht.1], ht.2.le⟩ ⟨pCrit_pos.le, le_rfl⟩ ht.2
        rwa [s_of_x_pCrit] at this
      exact div_neg_of_neg_of_pos (by linarith) (by linarith [ht.1])
  have := hanti ⟨le_rfl, hxp.le⟩ ⟨hxp.le, le_rfl⟩ hxp
  rwa [E_excess_pCrit] at this

/-- Explicit tangent-excess upper bound (eq. (25)):
`E(x) ≤ (4 / pCrit) * (pCrit - x)^(3/2)` on `[pCrit / 2, pCrit]`. -/
theorem E_excess_le_rpow {x : ℝ} (hx_lo : pCrit / 2 ≤ x) (hx_hi : x ≤ pCrit) :
    E_excess x ≤ (4 / pCrit) * (pCrit - x) ^ (3 / 2 : ℝ) := by
  let g : ℝ → ℝ := fun t => E_excess t - (4 / pCrit) * (pCrit - t) ^ (3 / 2 : ℝ)
  have hg_cont : ContinuousOn g (Set.Icc (pCrit / 2) pCrit) := by
    refine (((B_rate_continuousOn.mono fun t ht => ⟨by linarith [ht.1, pCrit_pos], ht.2⟩).sub
      continuousOn_const).sub (Real.continuousOn_log.mono fun t ht =>
        ne_of_gt (by linarith [ht.1, pCrit_pos]))).sub ?_
    exact continuousOn_const.mul ((continuousOn_const.sub continuousOn_id).rpow_const fun _ _ => Or.inr (by norm_num))
  have hg_mono : MonotoneOn g (Set.Icc (pCrit / 2) pCrit) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc (pCrit / 2) pCrit) hg_cont ?_ ?_
    · intro t ht
      rw [interior_Icc] at ht
      have hd1 := hasDerivAt_E_excess (by linarith [ht.1, pCrit_pos]) ht.2
      have hd2 : HasDerivAt (fun u : ℝ => (pCrit - u) ^ (3 / 2 : ℝ))
          (-(3 / 2 : ℝ) * (pCrit - t) ^ (1 / 2 : ℝ)) t := by
        have hsub : HasDerivAt (fun u : ℝ => pCrit - u) (-1) t := by
          simpa using (hasDerivAt_id' t).const_sub pCrit
        have hrp := hsub.rpow_const (p := (3 / 2 : ℝ)) (Or.inl (by linarith [ht.2]))
        convert hrp using 1; ring_nf
      exact (hd1.sub (hd2.const_mul (4 / pCrit))).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      have hd1 := hasDerivAt_E_excess (by linarith [ht.1, pCrit_pos]) ht.2
      have hd2 : HasDerivAt (fun u : ℝ => (pCrit - u) ^ (3 / 2 : ℝ))
          (-(3 / 2 : ℝ) * (pCrit - t) ^ (1 / 2 : ℝ)) t := by
        have hsub : HasDerivAt (fun u : ℝ => pCrit - u) (-1) t := by
          simpa using (hasDerivAt_id' t).const_sub pCrit
        have hrp := hsub.rpow_const (p := (3 / 2 : ℝ)) (Or.inl (by linarith [ht.2]))
        convert hrp using 1; ring_nf
      have hd : HasDerivAt g (-(1 - s_of_x t) / t - 4 / pCrit * (-(3 / 2) * (pCrit - t) ^ (1 / 2 : ℝ))) t :=
        hd1.sub (hd2.const_mul (4 / pCrit))
      rw [hd.deriv]
      -- `-(1 - s_t) / t + (6 / pCrit) * √(pCrit - t) ≥ 0`:
      rw [← Real.sqrt_eq_rpow]
      have hs_ub := (one_sub_s_of_x_bounds (by linarith [ht.1, pCrit_pos]) ht.2.le).2
      have hsqrt3 : Real.sqrt (3 * (pCrit - t)) ≤ 2 * Real.sqrt (pCrit - t) := by
        rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3)]
        have h3 : Real.sqrt 3 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
        exact mul_le_mul_of_nonneg_right h3 (Real.sqrt_nonneg _)
      have ht_pos : 0 < t := by linarith [ht.1, pCrit_pos]
      have hfrac : (1 - s_of_x t) / t ≤ (4 / pCrit) * Real.sqrt (pCrit - t) := by
        calc (1 - s_of_x t) / t
            ≤ (2 * Real.sqrt (pCrit - t)) / t := div_le_div_of_nonneg_right (hs_ub.trans hsqrt3) ht_pos.le
          _ ≤ (2 * Real.sqrt (pCrit - t)) / (pCrit / 2) :=
              div_le_div_of_nonneg_left (by positivity) (div_pos pCrit_pos two_pos) ht.1.le
          _ = (4 / pCrit) * Real.sqrt (pCrit - t) := by field_simp [pCrit_ne_zero]; ring
      have hp_nn : 0 ≤ (1 / pCrit) * Real.sqrt (pCrit - t) :=
        mul_nonneg (div_nonneg zero_le_one pCrit_pos.le) (Real.sqrt_nonneg _)
      have : -(1 - s_of_x t) / t - 4 / pCrit * (-(3 / 2) * Real.sqrt (pCrit - t)) =
          (6 / pCrit) * Real.sqrt (pCrit - t) - (1 - s_of_x t) / t := by ring
      rw [this]
      linarith [show (6 / pCrit) * Real.sqrt (pCrit - t) - (4 / pCrit) * Real.sqrt (pCrit - t) =
        2 * ((1 / pCrit) * Real.sqrt (pCrit - t)) by ring]
  have hle := hg_mono ⟨hx_lo, hx_hi⟩ ⟨by linarith [pCrit_pos], le_rfl⟩ hx_hi
  simp only [g, E_excess_pCrit, sub_self, Real.zero_rpow (by norm_num : (3 / 2 : ℝ) ≠ 0),
    mul_zero] at hle
  linarith

/-! ### 3. Vertical descent (Section 4.1, eq. (26)) -/

/-- Exact real and imaginary parts of `P(s + iy)` for `0 ≤ s ≤ 1` and `y > 0` (Section 4.1). -/
lemma P_vertical_im_re {s y : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hy : 0 < y) :
    (P ((s : ℂ) + (y : ℂ) * I)).im =
      ((1 - s) * Real.sinh (Real.pi * y) - y * Real.sin (Real.pi * s)) /
        (Real.cosh (Real.pi * y) + Real.cos (Real.pi * s)) ∧
    (P ((s : ℂ) + (y : ℂ) * I)).re - Preal s =
      (y * Real.sinh (Real.pi * y) - Preal s * (Real.cosh (Real.pi * y) - 1)) /
        (Real.cosh (Real.pi * y) + Real.cos (Real.pi * s)) := by
  have hmem : (s : ℂ) + (y : ℂ) * I ∈ U_strip := ⟨by simp; linarith, by simp; linarith⟩
  have hne1 : (s : ℂ) + (y : ℂ) * I ≠ 1 := by
    intro h; have := congrArg Complex.im h; simp at this; linarith
  have hden_pos : 0 < Real.cosh (Real.pi * y) + Real.cos (Real.pi * s) := by
    have hcosh : 1 < Real.cosh (Real.pi * y) := by
      rw [Real.cosh_eq]
      have h1 : 0 < Real.exp (Real.pi * y) - 1 := by
        linarith [Real.one_lt_exp_iff.mpr (mul_pos Real.pi_pos hy)]
      have h2 : Real.exp (Real.pi * y) * Real.exp (-(Real.pi * y)) = 1 := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      have h3 : 0 < (Real.exp (Real.pi * y) - 1) ^ 2 := sq_pos_of_pos h1
      nlinarith [Real.exp_pos (-(Real.pi * y))]
    linarith [Real.neg_one_le_cos (Real.pi * s)]
  -- Step 1: Compute `sin(T(s+iy)) / cos(T(s+iy)) = (sin(πs) + i sinh(πy)) / (cosh(πy) + cos(πs))`!
  have htan : Complex.sin ((T : ℂ) * ((s : ℂ) + (y : ℂ) * I)) /
      Complex.cos ((T : ℂ) * ((s : ℂ) + (y : ℂ) * I)) =
      (((Real.sin (Real.pi * s) / (Real.cosh (Real.pi * y) + Real.cos (Real.pi * s)) : ℝ) : ℂ) +
       ((Real.sinh (Real.pi * y) / (Real.cosh (Real.pi * y) + Real.cos (Real.pi * s)) : ℝ) : ℂ) * I) := by
    set u : ℝ := T * s
    set v : ℝ := T * y
    have harg : (T : ℂ) * ((s : ℂ) + (y : ℂ) * I) = (u : ℂ) + (v : ℂ) * I := by
      simp only [u, v]; push_cast; ring
    have h2u : Real.pi * s = 2 * u := by simp only [u, T]; ring
    have h2v : Real.pi * y = 2 * v := by simp only [v, T]; ring
    have hsin_e : Complex.sin ((u : ℂ) + (v : ℂ) * I) =
        ((Real.sin u * Real.cosh v : ℝ) : ℂ) + ((Real.cos u * Real.sinh v : ℝ) : ℂ) * I := by
      rw [Complex.sin_add, Complex.sin_mul_I, Complex.cos_mul_I,
          ← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_sinh, ← Complex.ofReal_cosh]
      push_cast; ring
    have hcos_e : Complex.cos ((u : ℂ) + (v : ℂ) * I) =
        ((Real.cos u * Real.cosh v : ℝ) : ℂ) - ((Real.sin u * Real.sinh v : ℝ) : ℂ) * I := by
      rw [Complex.cos_add, Complex.sin_mul_I, Complex.cos_mul_I,
          ← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_sinh, ← Complex.ofReal_cosh]
      push_cast; ring
    have hcos_ne : Complex.cos ((u : ℂ) + (v : ℂ) * I) ≠ 0 := by
      rw [hcos_e]
      intro h
      have hre := congrArg Complex.re h
      have him := congrArg Complex.im h
      simp only [sub_re, mul_re, ofReal_re, ofReal_im, I_re, I_im, mul_zero, mul_one, sub_zero,
        zero_re, sub_im, mul_im, add_zero, zero_im, zero_sub, neg_eq_zero] at hre him
      have hcs := Real.sin_sq_add_cos_sq u
      have hsh : 0 < Real.sinh v := by
        rw [Real.sinh_eq]
        have : Real.exp (-v) < Real.exp v := Real.exp_lt_exp.mpr (by linarith [mul_pos T_pos hy])
        linarith
      have hch : 0 < Real.cosh v := Real.cosh_pos v
      have hcos0 : Real.cos u = 0 := (mul_eq_zero.mp hre).resolve_right hch.ne'
      have hsin0 : Real.sin u = 0 := (mul_eq_zero.mp him).resolve_right hsh.ne'
      rw [hcos0, hsin0] at hcs; norm_num at hcs
    rw [harg]
    apply div_eq_of_eq_mul hcos_ne
    rw [hsin_e, hcos_e, h2u, h2v, Real.sin_two_mul, Real.cos_two_mul,
        Real.sinh_two_mul, Real.cosh_two_mul]
    set Dden : ℝ := Real.cosh v ^ 2 + Real.sinh v ^ 2 + (2 * Real.cos u ^ 2 - 1)
    have hden' : Dden ≠ 0 := by
      simp only [Dden]
      rw [← Real.cosh_two_mul, ← Real.cos_two_mul, ← h2u, ← h2v]; exact hden_pos.ne'
    have hsc := Real.sin_sq_add_cos_sq u
    have hch := Real.cosh_sq_sub_sinh_sq v
    apply Complex.ext
    · simp only [add_re, mul_re, sub_re, ofReal_re, ofReal_im, I_re, I_im,
        add_im, sub_im, mul_im, mul_zero, mul_one, sub_zero, add_zero, zero_add]
      field_simp [hden']
      simp only [Dden]
      linear_combination Real.sin u * hch
    · simp only [add_im, mul_im, sub_im, ofReal_re, ofReal_im, I_re, I_im,
        add_re, sub_re, mul_re, mul_zero, mul_one, sub_zero, add_zero, zero_add]
      field_simp [hden']
      simp only [Dden]
      linear_combination (Real.cos u * Real.sinh v) * (2 * hsc - hch)
  -- Step 2: Multiply `htan` by `1 - (s + iy) = (1 - s) - iy`.
  have hP := P_eq_tan hne1 hmem
  rw [htan] at hP
  have hP_re : (P ((s : ℂ) + (y : ℂ) * I)).re =
      ((1 - s) * Real.sin (Real.pi * s) + y * Real.sinh (Real.pi * y)) /
        (Real.cosh (Real.pi * y) + Real.cos (Real.pi * s)) := by
    rw [hP]
    simp only [mul_re, sub_re, one_re, add_re, ofReal_re, ofReal_im, I_re, I_im,
      sub_im, one_im, add_im, mul_im, mul_zero, mul_one, sub_zero, add_zero, zero_add]
    field_simp [hden_pos.ne']; ring
  have hP_im : (P ((s : ℂ) + (y : ℂ) * I)).im =
      ((1 - s) * Real.sinh (Real.pi * y) - y * Real.sin (Real.pi * s)) /
        (Real.cosh (Real.pi * y) + Real.cos (Real.pi * s)) := by
    rw [hP]
    simp only [mul_im, sub_re, one_re, add_re, ofReal_re, ofReal_im, I_re, I_im,
      sub_im, one_im, add_im, mul_re, mul_zero, mul_one, sub_zero, add_zero, zero_add]
    field_simp [hden_pos.ne']; ring
  -- Step 3: Key identity `(1 - s) * sin(π s) = Preal s * (1 + cos(π s))` for all `s ∈ [0, 1]`!
  have hP_ident : (1 - s) * Real.sin (Real.pi * s) = Preal s * (1 + Real.cos (Real.pi * s)) := by
    rcases eq_or_lt_of_le hs1 with rfl | hs_lt
    · simp [Real.sin_pi, Real.cos_pi]
    · rw [Preal_eq_tan (by linarith) hs_lt]
      have h2s : Real.pi * s = 2 * (T * s) := by unfold T; ring
      rw [h2s, Real.sin_two_mul, Real.cos_two_mul]
      have hcos_ne : Real.cos (T * s) ≠ 0 := by
        refine (Real.cos_pos_of_mem_Ioo ⟨?_, ?_⟩).ne'
        · unfold T; nlinarith [Real.pi_pos]
        · unfold T; nlinarith [Real.pi_pos]
      set c := Real.cos (T * s)
      set sn := Real.sin (T * s)
      field_simp [hcos_ne]; ring
  refine ⟨hP_im, ?_⟩
  rw [hP_re, hP_ident]
  field_simp [hden_pos.ne']; ring

lemma P_vertical_signs {s y : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hy : 0 < y) :
    0 ≤ (P ((s : ℂ) + (y : ℂ) * I)).im ∧ Preal s < (P ((s : ℂ) + (y : ℂ) * I)).re := by
  have ⟨him, hre⟩ := P_vertical_im_re hs0 hs1 hy
  have hden_pos : 0 < Real.cosh (Real.pi * y) + Real.cos (Real.pi * s) := by
    have hcosh : 1 < Real.cosh (Real.pi * y) := by
      rw [Real.cosh_eq]
      have h1 : 0 < Real.exp (Real.pi * y) - 1 := by
        linarith [Real.one_lt_exp_iff.mpr (mul_pos Real.pi_pos hy)]
      have h2 : Real.exp (Real.pi * y) * Real.exp (-(Real.pi * y)) = 1 := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      have h3 : 0 < (Real.exp (Real.pi * y) - 1) ^ 2 := sq_pos_of_pos h1
      nlinarith [Real.exp_pos (-(Real.pi * y))]
    linarith [Real.neg_one_le_cos (Real.pi * s)]
  constructor
  · rw [him]
    refine div_nonneg ?_ hden_pos.le
    have hsh : Real.pi * y < Real.sinh (Real.pi * y) := real_sinh_gt_self (mul_pos Real.pi_pos hy)
    have hsn : Real.sin (Real.pi * s) ≤ Real.pi * (1 - s) := by
      rw [show Real.pi * s = Real.pi - Real.pi * (1 - s) by ring, Real.sin_pi_sub]
      exact Real.sin_le (mul_nonneg Real.pi_pos.le (by linarith))
    have h1 : (1 - s) * (Real.pi * y) ≤ (1 - s) * Real.sinh (Real.pi * y) :=
      mul_le_mul_of_nonneg_left hsh.le (by linarith)
    have h2 : y * Real.sin (Real.pi * s) ≤ y * (Real.pi * (1 - s)) :=
      mul_le_mul_of_nonneg_left hsn hy.le
    linarith
  · rw [← sub_pos, hre]
    refine div_pos ?_ hden_pos
    have hP_le : Preal s ≤ pCrit := Preal_le_pCrit hs0 hs1
    have hch_ge : 0 ≤ Real.cosh (Real.pi * y) - 1 := by
      have : 1 ≤ Real.cosh (Real.pi * y) := Real.one_le_cosh _
      linarith
    have h1 : Preal s * (Real.cosh (Real.pi * y) - 1) ≤ pCrit * (Real.cosh (Real.pi * y) - 1) :=
      mul_le_mul_of_nonneg_right hP_le hch_ge
    -- Show `pCrit * (cosh(πy) - 1) < y * sinh(πy)` using `u = T y > 0` and `sinh u < u cosh u`!
    set u : ℝ := T * y
    have hu_pos : 0 < u := mul_pos T_pos hy
    have h2u : Real.pi * y = 2 * u := by simp only [u, T]; ring
    have hsh_lt : Real.sinh u < u * Real.cosh u := by
      let k : ℝ → ℝ := fun t => t * Real.cosh t - Real.sinh t
      have hk : StrictMonoOn k (Set.Ici 0) := by
        refine strictMonoOn_of_deriv_pos (convex_Ici 0)
          ((continuous_id.mul Real.continuous_cosh).sub Real.continuous_sinh).continuousOn ?_
        intro t ht
        have ht0 : 0 < t := by simpa [interior_Ici] using ht
        have hd : HasDerivAt k (t * Real.sinh t) t := by
          have h := ((hasDerivAt_id' t).mul (Real.hasDerivAt_cosh t)).sub (Real.hasDerivAt_sinh t)
          convert h using 1; ring
        rw [hd.deriv]
        exact mul_pos ht0 (by linarith [real_sinh_gt_self ht0])
      have := hk (le_rfl : (0 : ℝ) ∈ Set.Ici 0) hu_pos.le hu_pos
      simp only [k, zero_mul, Real.sinh_zero, sub_zero] at this
      linarith
    have hsh_pos : 0 < Real.sinh u := by linarith [real_sinh_gt_self hu_pos]
    have hkey : pCrit * (Real.cosh (Real.pi * y) - 1) < y * Real.sinh (Real.pi * y) := by
      rw [h2u, Real.cosh_two_mul, Real.sinh_two_mul]
      have hy_eq : y = pCrit * u := by simp only [u]; rw [← mul_assoc, pCrit_mul_T, one_mul]
      rw [hy_eq]
      have hch_id : Real.cosh u ^ 2 + Real.sinh u ^ 2 - 1 = 2 * Real.sinh u ^ 2 := by
        linarith [Real.cosh_sq_sub_sinh_sq u]
      rw [hch_id]
      have hfactor : pCrit * u * (2 * Real.sinh u * Real.cosh u) -
          pCrit * (2 * Real.sinh u ^ 2) =
          2 * pCrit * Real.sinh u * (u * Real.cosh u - Real.sinh u) := by ring
      have hpos_rhs : 0 < 2 * pCrit * Real.sinh u * (u * Real.cosh u - Real.sinh u) := by
        have := sub_pos.mpr hsh_lt
        positivity [pCrit_pos]
      linarith
    linarith

/-- Eq. (26) (Vertical descent): for `0 ≤ s ≤ 1`, `y ↦ Re(D(s + iy) - P(s) Z(s + iy))` is even
and strictly decreasing on `[0, ∞)`. -/
lemma vertical_descent_even {s y : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    (D ((s : ℂ) + ((-y : ℝ) : ℂ) * I) - (Preal s : ℂ) * Z ((s : ℂ) + ((-y : ℝ) : ℂ) * I)).re =
    (D ((s : ℂ) + (y : ℂ) * I) - (Preal s : ℂ) * Z ((s : ℂ) + (y : ℂ) * I)).re := by
  have hmem : (s : ℂ) + (y : ℂ) * I ∈ U_strip := ⟨by simp; linarith, by simp; linarith⟩
  have hconj : (s : ℂ) + ((-y : ℝ) : ℂ) * I = starRingEnd ℂ ((s : ℂ) + (y : ℂ) * I) := by
    apply Complex.ext <;> simp
  rw [hconj, D_conj hmem, Z_conj]
  conv_lhs => rw [← Complex.conj_ofReal (Preal s), ← map_mul, ← map_sub, Complex.conj_re]

theorem vertical_descent_strictAnti {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    StrictAntiOn (fun y : ℝ => (D ((s : ℂ) + (y : ℂ) * I) - (Preal s : ℂ) * Z ((s : ℂ) + (y : ℂ) * I)).re)
      (Set.Ici 0) := by
  let f : ℝ → ℝ := fun y => (D ((s : ℂ) + (y : ℂ) * I) - (Preal s : ℂ) * Z ((s : ℂ) + (y : ℂ) * I)).re
  have hderiv : ∀ y : ℝ, HasDerivAt f
      (-((P ((s : ℂ) + (y : ℂ) * I) - (Preal s : ℂ)) * deriv Z ((s : ℂ) + (y : ℂ) * I)).im) y := by
    intro y
    have hmem : (s : ℂ) + (y : ℂ) * I ∈ U_strip := ⟨by simp; linarith, by simp; linarith⟩
    have hline : HasDerivAt (fun u : ℝ => (s : ℂ) + (u : ℂ) * I) I y := by
      simpa using ((Complex.ofRealCLM.hasDerivAt (x := y)).mul_const I).const_add (s : ℂ)
    have hPhi : HasDerivAt (fun w : ℂ => D w - (Preal s : ℂ) * Z w)
        ((P ((s : ℂ) + (y : ℂ) * I) - (Preal s : ℂ)) * deriv Z ((s : ℂ) + (y : ℂ) * I))
        ((s : ℂ) + (y : ℂ) * I) := by
      have h1 := (hasDerivAt_D_eq_P_mul_derivZ hmem).sub
        ((Z_differentiableAt hmem).hasDerivAt.const_mul (Preal s : ℂ))
      convert h1 using 1; ring
    have hcomp := hPhi.scomp y hline
    rw [smul_eq_mul] at hcomp
    have hre : HasDerivAt f (Complex.reCLM (I * ((P ((s : ℂ) + (y : ℂ) * I) - (Preal s : ℂ)) *
        deriv Z ((s : ℂ) + (y : ℂ) * I)))) y :=
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt y hcomp
    simpa only [Complex.reCLM_apply, Complex.I_mul_re] using hre
  refine strictAntiOn_of_deriv_neg (convex_Ici 0)
    (fun y _ => (hderiv y).continuousAt.continuousWithinAt) ?_
  intro y hy
  have hy_pos : 0 < y := by simpa [interior_Ici] using hy
  rw [(hderiv y).deriv]
  set w : ℂ := (s : ℂ) + (y : ℂ) * I
  have hw0 : 0 ≤ w.re := by simp [w, hs0]
  have hw1 : w.re ≤ 1 := by simp [w, hs1]
  have hwy : 0 < w.im := by simp [w, hy_pos]
  have hP := P_vertical_signs hs0 hs1 hy_pos
  have hZre := re_deriv_Z_pos hw0 hw1
  have hZim := im_deriv_Z_pos hw0 hw1 hwy
  have him_pos : 0 < ((P w - (Preal s : ℂ)) * deriv Z w).im := by
    rw [Complex.mul_im, Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, sub_zero]
    have h1 : 0 < ((P w).re - Preal s) * (deriv Z w).im := mul_pos (sub_pos.mpr hP.2) hZim
    have h2 : 0 ≤ (P w).im * (deriv Z w).re := mul_nonneg hP.1 hZre.le
    linarith
  linarith

theorem vertical_descent_lt {s y : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hy : y ≠ 0) :
    (D ((s : ℂ) + (y : ℂ) * I) - (Preal s : ℂ) * Z ((s : ℂ) + (y : ℂ) * I)).re <
      -B_rate (Preal s) := by
  have h0_eq : (D ((s : ℂ) + ((0 : ℝ) : ℂ) * I) - (Preal s : ℂ) * Z ((s : ℂ) + ((0 : ℝ) : ℂ) * I)).re =
      -B_rate (Preal s) := by
    simp only [ofReal_zero, zero_mul, add_zero, B_rate, s_of_x_Preal hs0 hs1,
      D_ofReal_eq (by linarith) (by linarith), Z_ofReal_eq s]
    rw [← Complex.ofReal_mul, ← Complex.ofReal_sub, Complex.ofReal_re,
        Preal_mul_Zreal (by linarith) (by linarith)]
    ring
  rw [← h0_eq]
  rcases lt_or_gt_of_ne hy with hneg | hpos
  · rw [← vertical_descent_even hs0 hs1 (y := y)]
    exact vertical_descent_strictAnti hs0 hs1 (le_rfl : (0 : ℝ) ∈ Set.Ici 0)
      (show (0 : ℝ) ≤ -y by linarith) (by linarith)
  · exact vertical_descent_strictAnti hs0 hs1 (le_rfl : (0 : ℝ) ∈ Set.Ici 0) hpos.le hpos

/-! ### 4. Reusable 3rd-order Taylor bound for holomorphic phases -/

/-- Elementary 3rd-order Taylor bound on `[-r, r]` for a `C^3` function `f : ℝ → ℂ`
with `f' 0 = 0` and `‖f''' t‖ ≤ M`. Reused in Sections 4.2 and 15! -/
theorem taylor_quad_bound {f f1 f2 f3 : ℝ → ℂ} {r M : ℝ} (hr : 0 ≤ r) (_hM : 0 ≤ M)
    (hf1 : ∀ t ∈ Set.Icc (-r) r, HasDerivAt f (f1 t) t)
    (hf2 : ∀ t ∈ Set.Icc (-r) r, HasDerivAt f1 (f2 t) t)
    (hf3 : ∀ t ∈ Set.Icc (-r) r, HasDerivAt f2 (f3 t) t)
    (_hf3_cont : ContinuousOn f3 (Set.Icc (-r) r))
    (hf1_zero : f1 0 = 0)
    (hf3_bd : ∀ t ∈ Set.Icc (-r) r, ‖f3 t‖ ≤ M) :
    ∀ y : ℝ, |y| ≤ r →
      ‖f y - f 0 - f2 0 * (((y ^ 2 / 2 : ℝ) : ℂ))‖ ≤ (M / 6) * |y| ^ 3 := by
  intro y hy
  have hsub : ∀ t : ℝ, t ∈ Set.Icc (-r) r → ‖f2 t - f2 0‖ ≤ M * |t| := by
    intro t ht
    have hmv := Convex.norm_image_sub_le_of_norm_deriv_le (f := f2) (C := M)
      (fun u hu => (hf3 u hu).differentiableAt)
      (fun u hu => by rw [(hf3 u hu).deriv]; exact hf3_bd u hu)
      (convex_Icc (-r) r) ⟨by linarith, hr⟩ ht
    simpa [Real.norm_eq_abs] using hmv
  -- Integrate twice from `0` to `y` (split `0 ≤ y` and `y < 0` cleanly via `wlog`):
  have hnonneg : ∀ (g g1 g2 : ℝ → ℂ),
      (∀ t ∈ Set.Icc (0 : ℝ) r, HasDerivAt g (g1 t) t) →
      (∀ t ∈ Set.Icc (0 : ℝ) r, HasDerivAt g1 (g2 t) t) →
      ContinuousOn g2 (Set.Icc 0 r) →
      g1 0 = 0 →
      (∀ t ∈ Set.Icc (0 : ℝ) r, ‖g2 t - g2 0‖ ≤ M * t) →
      ∀ z ∈ Set.Icc (0 : ℝ) r, ‖g z - g 0 - g2 0 * (((z ^ 2 / 2 : ℝ) : ℂ))‖ ≤ (M / 6) * z ^ 3 := by
    intro g g1 g2 hg1 hg2 hg2c hg10 hbd2 z hz
    have h1 : ∀ t ∈ Set.Icc (0 : ℝ) z, ‖g1 t - g2 0 * (t : ℂ)‖ ≤ (M / 2) * t ^ 2 := by
      intro t ht
      have hder : ∀ u ∈ Set.uIcc (0 : ℝ) t,
          HasDerivAt (fun s : ℝ => g1 s - g2 0 * (s : ℂ)) (g2 u - g2 0) u := by
        intro u hu
        rw [Set.uIcc_of_le ht.1] at hu
        have hu' : u ∈ Set.Icc 0 r := ⟨hu.1, hu.2.trans (ht.2.trans hz.2)⟩
        have hlin : HasDerivAt (fun s : ℝ => g2 0 * (s : ℂ)) (g2 0) u := by
          simpa using (Complex.ofRealCLM.hasDerivAt (x := u)).const_mul (g2 0)
        exact (hg2 u hu').sub hlin
      have hint : IntervalIntegrable (fun u : ℝ => g2 u - g2 0) volume 0 t := by
        refine (hg2c.sub continuousOn_const |>.mono ?_).intervalIntegrable
        rw [Set.uIcc_of_le ht.1]; exact fun u hu => ⟨hu.1, hu.2.trans (ht.2.trans hz.2)⟩
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hder hint
      simp only [hg10, ofReal_zero, mul_zero, sub_self, sub_zero] at hftc
      rw [← hftc]
      have hle := intervalIntegral.norm_integral_le_of_norm_le ht.1
        (Eventually.of_forall fun u hu => hbd2 u ⟨hu.1.le, hu.2.trans (ht.2.trans hz.2)⟩)
        ((continuous_const.mul continuous_id).intervalIntegrable (μ := volume) 0 t)
      have heval : (∫ u : ℝ in (0 : ℝ)..t, M * u) = (M / 2) * t ^ 2 := by
        rw [intervalIntegral.integral_const_mul, integral_id]
        ring
      rwa [heval] at hle
    have hder : ∀ t ∈ Set.uIcc (0 : ℝ) z,
        HasDerivAt (fun s : ℝ => g s - g2 0 * (((s ^ 2 / 2 : ℝ) : ℂ))) (g1 t - g2 0 * (t : ℂ)) t := by
      intro t ht
      rw [Set.uIcc_of_le hz.1] at ht
      have ht' : t ∈ Set.Icc 0 r := ⟨ht.1, ht.2.trans hz.2⟩
      have hq : HasDerivAt (fun s : ℝ => g2 0 * (((s ^ 2 / 2 : ℝ) : ℂ))) (g2 0 * (t : ℂ)) t := by
        have h1' : HasDerivAt (fun s : ℝ => s ^ 2 / 2) t t := by
          have := ((hasDerivAt_id' t).pow 2).div_const 2
          convert this using 1; ring
        have h2' := (h1'.ofReal_comp).const_mul (g2 0)
        exact h2'
      exact (hg1 t ht').sub hq
    have hint : IntervalIntegrable (fun t : ℝ => g1 t - g2 0 * (t : ℂ)) volume 0 z := by
      have hg1c : ContinuousOn g1 (Set.Icc 0 z) :=
        fun t ht => (hg2 t ⟨ht.1, ht.2.trans hz.2⟩).continuousAt.continuousWithinAt
      refine (hg1c.sub (continuousOn_const.mul Complex.continuous_ofReal.continuousOn)).mono ?_ |>.intervalIntegrable
      rw [Set.uIcc_of_le hz.1]
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hder hint
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, ofReal_zero,
      mul_zero, sub_zero] at hftc
    have hsub_eq : g z - g 0 - g2 0 * (((z ^ 2 / 2 : ℝ) : ℂ)) =
        (g z - g2 0 * (((z ^ 2 / 2 : ℝ) : ℂ))) - g 0 := by ring
    rw [hsub_eq, ← hftc]
    have hle := intervalIntegral.norm_integral_le_of_norm_le hz.1
      (Eventually.of_forall fun t ht => h1 t ⟨ht.1.le, ht.2⟩)
      ((continuous_const.mul (continuous_id.pow 2)).intervalIntegrable (μ := volume) 0 z)
    have heval : (∫ t : ℝ in (0 : ℝ)..z, (M / 2) * t ^ 2) = (M / 6) * z ^ 3 := by
      rw [intervalIntegral.integral_const_mul, integral_pow]
      ring
    rwa [heval] at hle
  rcases le_or_gt 0 y with hy0 | hy0
  · rw [abs_of_nonneg hy0] at hy ⊢
    exact hnonneg f f1 f2
      (fun t ht => hf1 t ⟨by linarith [ht.1], ht.2⟩)
      (fun t ht => hf2 t ⟨by linarith [ht.1], ht.2⟩)
      (fun t ht => (hf3 t ⟨by linarith [ht.1], ht.2⟩).continuousAt.continuousWithinAt)
      hf1_zero
      (fun t ht => by simpa [abs_of_nonneg ht.1] using hsub t ⟨by linarith [ht.1], ht.2⟩)
      y ⟨hy0, hy⟩
  · rw [abs_of_neg hy0] at hy ⊢
    have hneg := hnonneg (fun t => f (-t)) (fun t => -f1 (-t)) (fun t => f2 (-t))
      (fun t ht => by
        have h : HasDerivAt (fun s : ℝ => f (-s)) ((-1 : ℝ) • f1 (-t)) t :=
          (hf1 (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩).scomp t (hasDerivAt_neg t)
        rwa [neg_one_smul] at h)
      (fun t ht => by
        have h : HasDerivAt (fun s : ℝ => -f1 (-s)) (-((-1 : ℝ) • f2 (-t))) t :=
          ((hf2 (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩).scomp t (hasDerivAt_neg t)).neg
        rwa [neg_one_smul, neg_neg] at h)
      (fun t ht => ((hf3 (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩).continuousAt.comp
        continuous_neg.continuousAt).continuousWithinAt)
      (by simp [hf1_zero])
      (fun t ht => by
        have := hsub (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
        simpa [abs_neg, abs_of_nonneg ht.1] using this)
      (-y) ⟨by linarith, hy⟩
    simpa [neg_sq] using hneg

/-! ### 5. The Gaussian window `W_win`, kernel `K_m`, contour shift, and uniform positivity -/

/-- Gaussian window `W(w) = exp(w^2)` (Section 4.2). -/
def W_win (w : ℂ) : ℂ := Complex.exp (w ^ 2)

lemma W_win_differentiable : Differentiable ℂ W_win :=
  Complex.differentiable_exp.comp (differentiable_id.pow 2)

lemma W_win_conj (w : ℂ) : W_win (starRingEnd ℂ w) = starRingEnd ℂ (W_win w) := by
  simp only [W_win, ← Complex.exp_conj, map_pow]

lemma norm_W_win (s y : ℝ) :
    ‖W_win ((s : ℂ) + (y : ℂ) * I)‖ = Real.exp (s ^ 2 - y ^ 2) := by
  unfold W_win
  rw [Complex.norm_exp]
  congr 1
  simp [sq, mul_re, add_re, add_im, ofReal_re, ofReal_im, I_re, I_im]

lemma norm_W_win_le_exp_one {s y : ℝ} (hs0 : -1 ≤ s) (hs1 : s ≤ 1) :
    ‖W_win ((s : ℂ) + (y : ℂ) * I)‖ ≤ Real.exp 1 * Real.exp (-(y ^ 2)) := by
  rw [norm_W_win, ← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  have hs2 : s ^ 2 ≤ 1 := by nlinarith
  linarith

/-- Complex-valued integral definition of `K_m(x)` on `Re w = 1` (eq. (27)):
`K_m(x) = (1 / (2π)) ∫_ℝ W(1 + iy) exp(m (D(1 + iy) - x Z(1 + iy))) dy` (since `dw / (2πi) = dy / (2π)`). -/
def K_m_complex (m x : ℝ) : ℂ :=
  ((1 / (2 * Real.pi) : ℝ) : ℂ) *
    ∫ y : ℝ, W_win (1 + (y : ℂ) * I) *
      Complex.exp ((m : ℂ) * (D (1 + (y : ℂ) * I) - (x : ℂ) * Z (1 + (y : ℂ) * I)))

/-- Real-valued kernel `K_m(x)` (eq. (27)). -/
def K_m (m x : ℝ) : ℝ := (K_m_complex m x).re

lemma K_m_integrand_integrable {m x s : ℝ} (hm : 0 ≤ m) (hx : 0 ≤ x)
    (hs0 : -1 / 4 ≤ s) (hs1 : s ≤ 5 / 4) (hZpos : ∀ y : ℝ, 0 ≤ (Z ((s : ℂ) + (y : ℂ) * I)).re) :
    Integrable (fun y : ℝ => W_win ((s : ℂ) + (y : ℂ) * I) *
      Complex.exp ((m : ℂ) * (D ((s : ℂ) + (y : ℂ) * I) - (x : ℂ) * Z ((s : ℂ) + (y : ℂ) * I)))) volume := by
  rcases re_D_diff_right_bdd with ⟨C_D, _, hCD⟩
  have hcont : Continuous (fun y : ℝ => W_win ((s : ℂ) + (y : ℂ) * I) *
      Complex.exp ((m : ℂ) * (D ((s : ℂ) + (y : ℂ) * I) - (x : ℂ) * Z ((s : ℂ) + (y : ℂ) * I)))) := by
    have hline : Continuous (fun y : ℝ => (s : ℂ) + (y : ℂ) * I) :=
      continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
    have hmem : ∀ y : ℝ, (s : ℂ) + (y : ℂ) * I ∈ U_strip := fun y => ⟨by simp; linarith, by simp; linarith⟩
    refine (W_win_differentiable.continuous.comp hline).mul (Complex.continuous_exp.comp ?_)
    refine continuous_const.mul ((D_differentiableOn.continuousOn.comp_continuous hline hmem).sub
      (continuous_const.mul (Z_differentiableOn.continuousOn.comp_continuous hline hmem)))
  refine ((integrable_exp_neg_mul_sq one_pos).const_mul
      (Real.exp (s ^ 2 + m * (Real.log T + C_D)))).mono' hcont.aestronglyMeasurable ?_
  filter_upwards with y
  rw [norm_mul, norm_W_win, Complex.norm_exp]
  have hre : ((m : ℂ) * (D ((s : ℂ) + (y : ℂ) * I) - (x : ℂ) * Z ((s : ℂ) + (y : ℂ) * I))).re =
      m * ((D ((s : ℂ) + (y : ℂ) * I)).re - x * (Z ((s : ℂ) + (y : ℂ) * I)).re) := by
    simp [mul_re, sub_re, ofReal_re, ofReal_im]
  rw [hre, ← Real.exp_add, ← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  have hDle : (D ((s : ℂ) + (y : ℂ) * I)).re ≤ Real.log T + C_D := by
    have h1 := (abs_le.mp (hCD s y hs0 hs1)).2
    have h2 : Real.log (A_edge y) ≤ Real.log T := Real.log_le_log (A_edge_pos y) (A_edge_le_T y)
    linarith
  have hxZ : 0 ≤ x * (Z ((s : ℂ) + (y : ℂ) * I)).re := mul_nonneg hx (hZpos y)
  have hm_le : m * ((D ((s : ℂ) + (y : ℂ) * I)).re - x * (Z ((s : ℂ) + (y : ℂ) * I)).re) ≤
      m * (Real.log T + C_D) := mul_le_mul_of_nonneg_left (by linarith) hm
  linarith

/-- `K_m_complex m x` is purely real by conjugation symmetry `y ↦ -y`. -/
lemma K_m_complex_im_zero {m x : ℝ} (hm : 0 ≤ m) (hx : 0 ≤ x) :
    (K_m_complex m x).im = 0 := by
  let g : ℝ → ℂ := fun y => W_win (1 + (y : ℂ) * I) *
    Complex.exp ((m : ℂ) * (D (1 + (y : ℂ) * I) - (x : ℂ) * Z (1 + (y : ℂ) * I)))
  have hg_int : Integrable g volume := by
    have h := K_m_integrand_integrable (s := 1) hm hx (by norm_num) (by norm_num)
      (fun y => (re_Z_pos_on_strip (by simp) (by simp)).le)
    simpa [g] using h
  have hconj : starRingEnd ℂ (∫ y : ℝ, g y) = ∫ y : ℝ, g y := by
    have hcomm := Complex.conjCLE.toContinuousLinearMap.integral_comp_comm hg_int
    change Complex.conjCLE.toContinuousLinearMap (∫ y : ℝ, g y) = _
    rw [← hcomm]
    have hneg : (∫ y : ℝ, Complex.conjCLE.toContinuousLinearMap (g y)) = ∫ y : ℝ, g (-y) := by
      refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      have hmem : (1 : ℂ) + (y : ℂ) * I ∈ U_strip := by simp [U_strip]
      have hpt : (1 : ℂ) + ((-y : ℝ) : ℂ) * I = starRingEnd ℂ ((1 : ℂ) + (y : ℂ) * I) := by
        apply Complex.ext <;> simp
      change starRingEnd ℂ (g y) = g (-y)
      simp only [g, hpt, map_mul, ← W_win_conj, ← Complex.exp_conj, Complex.conj_ofReal,
        map_sub, ← D_conj hmem, ← Z_conj]
    rw [hneg]
    simpa using Measure.integral_comp_mul_left (g := g) (-1 : ℝ)
  have him_int : (∫ y : ℝ, g y).im = 0 := by
    have h := congrArg Complex.im hconj
    simp only [Complex.conj_im] at h; linarith
  unfold K_m_complex
  change (((1 / (2 * Real.pi) : ℝ) : ℂ) * (∫ y : ℝ, g y)).im = 0
  simp [mul_im, him_int]

lemma K_m_complex_eq_ofReal {m x : ℝ} (hm : 0 ≤ m) (hx : 0 ≤ x) :
    K_m_complex m x = (K_m m x : ℂ) := by
  apply Complex.ext
  · simp [K_m]
  · simp [K_m_complex_im_zero hm hx]

/-- Pointwise bound on `|K_m(x)|` from the `Re w = 1` integral (used in Section 5!). -/
lemma abs_K_m_le {m x : ℝ} (hm : 0 ≤ m) (hx : 0 ≤ x) :
    |K_m m x| ≤ (1 / (2 * Real.pi)) *
      ∫ y : ℝ, Real.exp (1 - y ^ 2) * (A_edge y) ^ m * Real.exp (-m * x * A_edge y) := by
  have hnorm_eq : |K_m m x| = ‖K_m_complex m x‖ := by
    rw [K_m_complex_eq_ofReal hm hx, Complex.norm_real, Real.norm_eq_abs]
  rw [hnorm_eq]
  unfold K_m_complex
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  dsimp only
  rw [norm_mul, show (1 : ℂ) + (y : ℂ) * I = ((1 : ℝ) : ℂ) + (y : ℂ) * I by simp,
      norm_W_win 1 y, one_pow, Complex.norm_exp]
  have hre : ((m : ℂ) * (D (((1 : ℝ) : ℂ) + (y : ℂ) * I) - (x : ℂ) * Z (((1 : ℝ) : ℂ) + (y : ℂ) * I))).re =
      m * Real.log (A_edge y) + (-m * x * A_edge y) := by
    have h1 : ((1 : ℝ) : ℂ) + (y : ℂ) * I = 1 + (y : ℂ) * I := by simp
    rw [h1]
    simp only [mul_re, sub_re, ofReal_re, ofReal_im, zero_mul, sub_zero, re_D_right y]
    have hZre : (Z (1 + (y : ℂ) * I)).re = A_edge y := by
      rw [Z_right y]; simp [mul_re, add_re, ofReal_re, ofReal_im, I_re, I_im]
    rw [hZre]; ring
  rw [hre, Real.exp_add, Real.rpow_def_of_pos (A_edge_pos y), mul_comm (Real.log (A_edge y)) m]
  ring

/-- Continuity of `x ↦ K_m m x` on `[0, ∞)` (hence measurability for Section 5!). -/
lemma K_m_continuousOn {m : ℝ} (hm : 0 ≤ m) : ContinuousOn (K_m m) (Set.Ici 0) := by
  have hcont_c : ContinuousOn (K_m_complex m) (Set.Ici 0) := by
    unfold K_m_complex
    refine continuousOn_const.mul ?_
    rw [continuousOn_iff_continuous_domRestrict]
    let bound : ℝ → ℝ := fun y => Real.exp (1 + m * Real.log T) * Real.exp (-1 * y ^ 2)
    have hbound_int : Integrable bound volume :=
      (integrable_exp_neg_mul_sq one_pos).const_mul _
    refine continuous_of_dominated
      (F := fun (x : Set.Ici (0 : ℝ)) (y : ℝ) => W_win (1 + (y : ℂ) * I) *
        Complex.exp ((m : ℂ) * (D (1 + (y : ℂ) * I) - ((x.1 : ℝ) : ℂ) * Z (1 + (y : ℂ) * I))))
      (bound := bound) ?_ ?_ hbound_int ?_
    · intro x
      have h := K_m_integrand_integrable (s := 1) hm x.2 (by norm_num) (by norm_num)
        (fun y => (re_Z_pos_on_strip (by simp) (by simp)).le)
      exact (by simpa using h : Integrable _ volume).aestronglyMeasurable
    · intro x
      filter_upwards with y
      rw [norm_mul, show (1 : ℂ) + (y : ℂ) * I = ((1 : ℝ) : ℂ) + (y : ℂ) * I by simp,
          norm_W_win 1 y, one_pow, Complex.norm_exp, ← Real.exp_add]
      have hre : ((m : ℂ) * (D (1 + (y : ℂ) * I) - ((x.1 : ℝ) : ℂ) * Z (1 + (y : ℂ) * I))).re =
          m * (Real.log (A_edge y) - x.1 * A_edge y) := by
        simp only [mul_re, sub_re, ofReal_re, ofReal_im, zero_mul, sub_zero, re_D_right y]
        have hZre : (Z (1 + (y : ℂ) * I)).re = A_edge y := by
          rw [Z_right y]; simp [mul_re, add_re, ofReal_re, ofReal_im, I_re, I_im]
        rw [hZre]
      have h1 : ((1 : ℝ) : ℂ) + (y : ℂ) * I = 1 + (y : ℂ) * I := by simp
      rw [h1, hre]
      simp only [bound, ← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have hlog : Real.log (A_edge y) ≤ Real.log T := Real.log_le_log (A_edge_pos y) (A_edge_le_T y)
      have hxa : 0 ≤ x.1 * A_edge y := mul_nonneg x.2 (A_edge_pos y).le
      have : m * (Real.log (A_edge y) - x.1 * A_edge y) ≤ m * Real.log T :=
        mul_le_mul_of_nonneg_left (by linarith) hm
      linarith
    · filter_upwards with y
      refine continuous_const.mul (Complex.continuous_exp.comp (continuous_const.mul
        (continuous_const.sub ((Complex.continuous_ofReal.comp continuous_subtype_val).mul continuous_const))))
  exact Complex.continuous_re.continuousOn.comp hcont_c (Set.mapsTo_univ _ _)

/-- Contour shift of `K_m(x)` from `Re w = 1` to any `Re w = s ∈ [0, 1]` (Section 4.2). -/
theorem K_m_contour_shift {m x s : ℝ} (hm : 0 ≤ m) (hx : 0 ≤ x) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    K_m_complex m x = ((1 / (2 * Real.pi) : ℝ) : ℂ) *
      ∫ y : ℝ, W_win ((s : ℂ) + (y : ℂ) * I) *
        Complex.exp ((m : ℂ) * (D ((s : ℂ) + (y : ℂ) * I) - (x : ℂ) * Z ((s : ℂ) + (y : ℂ) * I))) := by
  rcases eq_or_lt_of_le hs1 with rfl | hs_lt
  · simp [K_m_complex]
  · unfold K_m_complex
    congr 1
    let g : ℂ → ℂ := fun w => W_win w * Complex.exp ((m : ℂ) * (D w - (x : ℂ) * Z w))
    have hg_diff : DifferentiableOn ℂ g U_strip :=
      W_win_differentiable.differentiableOn.mul
        (Complex.differentiable_exp.comp_differentiableOn
          ((differentiableOn_const _).mul (D_differentiableOn.sub ((differentiableOn_const _).mul Z_differentiableOn))))
    have hsub : Set.Icc s 1 ×ℂ Set.univ ⊆ U_strip := fun w hw => ⟨by linarith [hw.1.1], by linarith [hw.1.2]⟩
    rcases re_D_diff_right_bdd with ⟨C_D, _, hCD⟩
    have hpt : ∀ u ∈ Set.Icc s 1, ∀ y : ℝ, ‖g ((u : ℂ) + (y : ℂ) * I)‖ ≤
        Real.exp (1 + m * (Real.log T + C_D)) * Real.exp (-(y ^ 2)) := by
      intro u hu y
      simp only [g, norm_mul, norm_W_win, Complex.norm_exp, ← Real.exp_add]
      have hre : ((m : ℂ) * (D ((u : ℂ) + (y : ℂ) * I) - (x : ℂ) * Z ((u : ℂ) + (y : ℂ) * I))).re =
          m * ((D ((u : ℂ) + (y : ℂ) * I)).re - x * (Z ((u : ℂ) + (y : ℂ) * I)).re) := by
        simp [mul_re, sub_re, ofReal_re, ofReal_im]
      rw [hre]
      refine Real.exp_le_exp.mpr ?_
      have hu2 : u ^ 2 ≤ 1 := by nlinarith [hu.1, hu.2]
      have hDle : (D ((u : ℂ) + (y : ℂ) * I)).re ≤ Real.log T + C_D := by
        have h1 := (abs_le.mp (hCD u y (by linarith [hu.1]) (by linarith [hu.2]))).2
        have h2 : Real.log (A_edge y) ≤ Real.log T := Real.log_le_log (A_edge_pos y) (A_edge_le_T y)
        linarith
      have hZnn : 0 ≤ (Z ((u : ℂ) + (y : ℂ) * I)).re :=
        (re_Z_pos_on_strip (by simp; linarith [hu.1]) (by simp; linarith [hu.2])).le
      have hxZ : 0 ≤ x * (Z ((u : ℂ) + (y : ℂ) * I)).re := mul_nonneg hx hZnn
      have hm_le : m * ((D ((u : ℂ) + (y : ℂ) * I)).re - x * (Z ((u : ℂ) + (y : ℂ) * I)).re) ≤
          m * (Real.log T + C_D) := mul_le_mul_of_nonneg_left (by linarith) hm
      linarith
    have hdom : Tendsto (fun Y : ℝ => (Real.exp (1 + m * (Real.log T + C_D)) * Real.exp (-(Y ^ 2))) * |1 - s|)
        atTop (𝓝 0) := by
      have h1 : Tendsto (fun Y : ℝ => -(Y ^ 2)) atTop atBot :=
        Filter.tendsto_neg_atTop_atBot.comp (tendsto_pow_atTop (by norm_num : 2 ≠ 0))
      have h2 := ((Real.tendsto_exp_atBot.comp h1).const_mul (Real.exp (1 + m * (Real.log T + C_D)))).mul_const |1 - s|
      simpa using h2
    have htop : Tendsto (fun Y : ℝ => ∫ u : ℝ in s..1, g ((u : ℂ) + (Y : ℂ) * I)) atTop (𝓝 0) := by
      refine squeeze_zero_norm ?_ hdom
      intro Y
      exact intervalIntegral.norm_integral_le_of_norm_le_const fun u hu => by
        rw [Set.uIoc_of_le hs_lt.le] at hu
        exact hpt u ⟨hu.1.le, hu.2⟩ Y
    have hbot : Tendsto (fun Y : ℝ => ∫ u : ℝ in s..1, g ((u : ℂ) + ((-Y : ℝ) : ℂ) * I)) atTop (𝓝 0) := by
      refine squeeze_zero_norm ?_ hdom
      intro Y
      exact intervalIntegral.norm_integral_le_of_norm_le_const fun u hu => by
        rw [Set.uIoc_of_le hs_lt.le] at hu
        simpa [neg_sq] using hpt u ⟨hu.1.le, hu.2⟩ (-Y)
    have hshift := vertical_shift_strip hs_lt.le (hg_diff.mono hsub)
      (K_m_integrand_integrable hm hx (by linarith) (by linarith)
        (fun y => (re_Z_pos_on_strip (by simp; linarith) (by simp; linarith)).le))
      (K_m_integrand_integrable (s := 1) hm hx (by norm_num) (by norm_num)
        (fun y => (re_Z_pos_on_strip (by simp) (by simp)).le))
      htop hbot
    simpa [g] using hshift

/-- **Uniform positivity of `K_m(x)` on `[0, v₀]` for any `0 < v₀ < pCrit`** (eqs. (29)–(30))! -/
theorem K_m_uniform_pos {v₀ : ℝ} (hv0 : 0 < v₀) (hvp : v₀ < pCrit) :
    ∃ c : ℝ, 0 < c ∧ ∃ M₀ : ℝ, 0 < M₀ ∧ ∀ m : ℝ, M₀ ≤ m → ∀ x ∈ Set.Icc (0 : ℝ) v₀,
      c * m ^ (-(1 / 2 : ℝ)) * Real.exp (-m * B_rate x) ≤ K_m m x := by
  set s₀ : ℝ := s_of_x v₀
  have hs₀_lt : s₀ < 1 := by
    have := s_of_x_strictMono ⟨hv0.le, hvp.le⟩ ⟨pCrit_pos.le, le_rfl⟩ hvp
    rwa [s_of_x_pCrit] at this
  have hs₀_nn : 0 ≤ s₀ := (s_of_x_mem hv0.le hvp.le).1
  -- Compact box `[0, 1] × [-1, 1]` inside `U_strip` for uniform derivative bounds.
  let Kbox : Set ℂ := Set.Icc (0 : ℝ) 1 ×ℂ Set.Icc (-1 : ℝ) 1
  have hKbox_comp : IsCompact Kbox := isCompact_Icc.reProdIm isCompact_Icc
  have hKbox_sub : Kbox ⊆ U_strip := fun w hw => ⟨by linarith [hw.1.1], by linarith [hw.1.2]⟩
  -- Higher derivatives of `D` and `Z` on `U_strip`:
  have hD1 : DifferentiableOn ℂ (deriv D) U_strip := D_differentiableOn.deriv isOpen_U_strip
  have hD2 : DifferentiableOn ℂ (deriv (deriv D)) U_strip := hD1.deriv isOpen_U_strip
  have hD3 : DifferentiableOn ℂ (deriv (deriv (deriv D))) U_strip := hD2.deriv isOpen_U_strip
  have hZ1 : DifferentiableOn ℂ (deriv Z) U_strip := Z_differentiableOn.deriv isOpen_U_strip
  have hZ2 : DifferentiableOn ℂ (deriv (deriv Z)) U_strip := hZ1.deriv isOpen_U_strip
  have hZ3 : DifferentiableOn ℂ (deriv (deriv (deriv Z))) U_strip := hZ2.deriv isOpen_U_strip
  rcases hKbox_comp.exists_bound_of_continuousOn (hD3.continuousOn.mono hKbox_sub) with ⟨MD3, hMD3⟩
  rcases hKbox_comp.exists_bound_of_continuousOn (hZ3.continuousOn.mono hKbox_sub) with ⟨MZ3, hMZ3⟩
  set M3_raw : ℝ := max MD3 0 + pCrit * max MZ3 0
  have hM3_raw_nn : 0 ≤ M3_raw := by positivity [pCrit_pos]
  set M₃ : ℝ := M3_raw / 6
  have hM₃_nn : 0 ≤ M₃ := by positivity
  -- Positive lower and upper bounds on `A(x) = P'(s_x) * Z'(s_x)` on `s ∈ [0, s₀]`!
  let A_s : ℝ → ℝ := fun s => (deriv P (s : ℂ)).re * (deriv Z (s : ℂ)).re
  have hA_s_cont : ContinuousOn A_s (Set.Icc 0 s₀) := by
    have hP1 : DifferentiableOn ℂ (deriv P) U_strip := P_differentiableOn.deriv isOpen_U_strip
    have hmaps : MapsTo (fun s : ℝ => (s : ℂ)) (Set.Icc 0 s₀) U_strip :=
      fun s hs => ⟨by simp; linarith [hs.1], by simp; linarith [hs.2, hs₀_lt]⟩
    exact (Complex.continuous_re.continuousOn.comp
      (hP1.continuousOn.comp Complex.continuous_ofReal.continuousOn hmaps) (mapsTo_univ _ _)).mul
      (Complex.continuous_re.continuousOn.comp
        (hZ1.continuousOn.comp Complex.continuous_ofReal.continuousOn hmaps) (mapsTo_univ _ _))
  rcases isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr hs₀_nn) hA_s_cont with ⟨s_min, hs_min_mem, hs_min⟩
  rcases isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr hs₀_nn) hA_s_cont with ⟨s_max, hs_max_mem, hs_max⟩
  set α₀ : ℝ := A_s s_min
  set α₁ : ℝ := A_s s_max
  have hα₀ : 0 < α₀ := mul_pos (deriv_P_ofReal_pos hs_min_mem.1 (lt_of_le_of_lt hs_min_mem.2 hs₀_lt))
    (re_deriv_Z_pos (by simpa using hs_min_mem.1) (by simpa using (hs_min_mem.2.trans hs₀_lt.le)))
  have hα₁ : α₀ ≤ α₁ := hs_max hs_min_mem
  -- Radius `r₀` and outer drop `η₀`:
  set r₀ : ℝ := min 1 (α₀ / (4 * max M₃ 1))
  have hr₀ : 0 < r₀ := lt_min one_pos (by positivity)
  have hr₀_le_1 : r₀ ≤ 1 := min_le_left _ _
  set η₀ : ℝ := (α₀ / 4) * r₀ ^ 2
  have hη₀ : 0 < η₀ := by positivity
  -- Window `W` bounds on `Kbox`:
  have hW1_cont : ContinuousOn (deriv W_win) Kbox :=
    (W_win_differentiable.deriv.continuous).continuousOn
  rcases hKbox_comp.exists_bound_of_continuousOn hW1_cont with ⟨LW0, hLW0⟩
  set Lw : ℝ := max LW0 0
  have hLw : 0 ≤ Lw := le_max_right _ _
  set wmin : ℝ := 1
  set wmax : ℝ := Real.exp 1
  have hwmin : 0 < wmin := one_pos
  have hwmax : wmin ≤ wmax := Real.one_le_exp zero_le_one
  set Mw : ℝ := Real.exp 1 * Real.sqrt Real.pi
  have hMw : 0 ≤ Mw := by positivity
  -- Define `Φ x y`, `W x y`, `A x` for `uniform_saddle_point`:
  let Φ : ℝ → ℝ → ℂ := fun x y =>
    D ((s_of_x x : ℂ) + (y : ℂ) * I) - (x : ℂ) * Z ((s_of_x x : ℂ) + (y : ℂ) * I)
  let W : ℝ → ℝ → ℂ := fun x y => W_win ((s_of_x x : ℂ) + (y : ℂ) * I)
  let A : ℝ → ℝ := fun x => A_s (s_of_x x)
  -- Helper: second derivative `deriv (deriv (D - x Z)) s = A x`!
  have hPhi_spec : ∀ x ∈ Set.Icc (0 : ℝ) v₀,
      ∀ y : ℝ, |y| ≤ r₀ →
        ‖Φ x y - Φ x 0 + (((A x * y ^ 2 / 2 : ℝ) : ℂ))‖ ≤ M₃ * |y| ^ 3 ∧
        (Φ x y - Φ x 0).re ≤ -(α₀ / 4) * y ^ 2 := by
    intro x hx
    set s := s_of_x x
    have hs_mem : s ∈ Set.Icc 0 s₀ :=
      ⟨(s_of_x_mem hx.1 (hx.2.trans hvp.le)).1,
       s_of_x_strictMono.monotoneOn ⟨hx.1, hx.2.trans hvp.le⟩ ⟨hv0.le, hvp.le⟩ hx.2⟩
    have hs1 : s ≤ 1 := hs_mem.2.trans hs₀_lt.le
    let g : ℂ → ℂ := fun w => D w - (x : ℂ) * Z w
    have hg_diff : DifferentiableOn ℂ g U_strip :=
      D_differentiableOn.sub ((differentiableOn_const _).mul Z_differentiableOn)
    have hg1_eq : ∀ w ∈ U_strip, deriv g w = (P w - (x : ℂ)) * deriv Z w := by
      intro w hw
      have h : HasDerivAt g (P w * deriv Z w - (x : ℂ) * deriv Z w) w :=
        (hasDerivAt_D_eq_P_mul_derivZ hw).sub ((Z_differentiableAt hw).hasDerivAt.const_mul (x : ℂ))
      rw [h.deriv]; ring
    have hg1_zero : deriv g (s : ℂ) = 0 := by
      rw [hg1_eq (s : ℂ) ⟨by simp; linarith [hs_mem.1], by simp; linarith⟩,
          P_ofReal_eq s, Preal_s_of_x hx.1 (hx.2.trans hvp.le), sub_self, zero_mul]
    have hg2_zero : deriv (deriv g) (s : ℂ) = (A x : ℂ) := by
      have hmem : (s : ℂ) ∈ U_strip := ⟨by simp; linarith [hs_mem.1], by simp; linarith⟩
      have hev : deriv g =ᶠ[𝓝 (s : ℂ)] fun w => (P w - (x : ℂ)) * deriv Z w := by
        filter_upwards [isOpen_U_strip.mem_nhds hmem] with w hw
        exact hg1_eq w hw
      have hdP : HasDerivAt (fun w => P w - (x : ℂ)) (deriv P (s : ℂ)) (s : ℂ) :=
        ((P_differentiableOn.differentiableAt (isOpen_U_strip.mem_nhds hmem)).hasDerivAt).sub_const _
      have hdZ1 : HasDerivAt (deriv Z) (deriv (deriv Z) (s : ℂ)) (s : ℂ) :=
        (hZ1.differentiableAt (isOpen_U_strip.mem_nhds hmem)).hasDerivAt
      have hprod := (hdP.mul hdZ1).congr_of_eventuallyEq hev
      rw [hprod.deriv, P_ofReal_eq s, Preal_s_of_x hx.1 (hx.2.trans hvp.le), sub_self, zero_mul, add_zero]
      -- Both `deriv P (s)` and `deriv Z (s)` are real!
      have hP_im : (deriv P (s : ℂ)).im = 0 := by
        have hP1_conj : deriv P (starRingEnd ℂ (s : ℂ)) = starRingEnd ℂ (deriv P (s : ℂ)) := by
          have hd := (P_differentiableOn.differentiableAt (isOpen_U_strip.mem_nhds hmem)).hasDerivAt
          rw [hasDerivAt_iff_tendsto_slope_zero] at hd
          have hd2 : HasDerivAt P (starRingEnd ℂ (deriv P (s : ℂ))) (starRingEnd ℂ (s : ℂ)) := by
            rw [hasDerivAt_iff_tendsto_slope_zero]
            have hconj0 : Tendsto (fun t : ℂ => starRingEnd ℂ t) (𝓝[≠] 0) (𝓝[≠] 0) := by
              rw [tendsto_nhdsWithin_iff]
              exact ⟨by simpa using (Complex.continuous_conj.tendsto (0 : ℂ)).mono_left nhdsWithin_le_nhds,
                     by filter_upwards [self_mem_nhdsWithin] with t ht h; exact ht ((map_eq_zero _).mp h)⟩
            refine ((Complex.continuous_conj.tendsto _).comp hd |>.comp hconj0).congr fun t => ?_
            simp only [Function.comp_def, smul_eq_mul, map_mul, map_inv₀, map_sub, ← P_conj,
              map_add, Complex.conj_conj]
          exact hd2.deriv
        rw [Complex.conj_ofReal] at hP1_conj
        have him := congrArg Complex.im hP1_conj
        simp only [Complex.conj_im] at him; linarith
      have hZ_im : (deriv Z (s : ℂ)).im = 0 := deriv_Z_ofReal_im (by linarith [hs_mem.1]) (by linarith)
      apply Complex.ext
      · simp [A, A_s, s, mul_re, hP_im, hZ_im]
      · simp [A, A_s, s, mul_im, hP_im, hZ_im]
    -- Apply `taylor_quad_bound` to `y ↦ Φ x y = g (s + iy)`:
    have hline_mem : ∀ t ∈ Set.Icc (-r₀) r₀, (s : ℂ) + (t : ℂ) * I ∈ U_strip := fun t _ =>
      ⟨by simp; linarith [hs_mem.1], by simp; linarith⟩
    have hline_K : ∀ t ∈ Set.Icc (-r₀) r₀, (s : ℂ) + (t : ℂ) * I ∈ Kbox := fun t ht =>
      ⟨⟨by simp; exact hs_mem.1, by simp; exact hs1⟩,
       ⟨by simp; linarith [ht.1, hr₀_le_1], by simp; linarith [ht.2, hr₀_le_1]⟩⟩
    have hderiv_line : ∀ (h : ℂ → ℂ), DifferentiableOn ℂ h U_strip →
        ∀ t ∈ Set.Icc (-r₀) r₀,
          HasDerivAt (fun u : ℝ => h ((s : ℂ) + (u : ℂ) * I)) (I * deriv h ((s : ℂ) + (t : ℂ) * I)) t := by
      intro h hh t ht
      have hl : HasDerivAt (fun u : ℝ => (s : ℂ) + (u : ℂ) * I) I t := by
        simpa using ((Complex.ofRealCLM.hasDerivAt (x := t)).mul_const I).const_add (s : ℂ)
      have hc := (hh.differentiableAt (isOpen_U_strip.mem_nhds (hline_mem t ht))).hasDerivAt.scomp t hl
      rwa [smul_eq_mul] at hc
    have hg1_diff : DifferentiableOn ℂ (deriv g) U_strip := hg_diff.deriv isOpen_U_strip
    have hg2_diff : DifferentiableOn ℂ (deriv (deriv g)) U_strip := hg1_diff.deriv isOpen_U_strip
    have hg3_diff : DifferentiableOn ℂ (deriv (deriv (deriv g))) U_strip := hg2_diff.deriv isOpen_U_strip
    have hg3_eq : ∀ w ∈ U_strip, deriv (deriv (deriv g)) w =
        deriv (deriv (deriv D)) w - (x : ℂ) * deriv (deriv (deriv Z)) w := by
      have h1 : ∀ w ∈ U_strip, deriv g w = deriv D w - (x : ℂ) * deriv Z w := by
        intro w hw
        exact ((D_differentiableAt hw).hasDerivAt.sub
          ((Z_differentiableAt hw).hasDerivAt.const_mul (x : ℂ))).deriv
      have h2 : ∀ w ∈ U_strip, deriv (deriv g) w = deriv (deriv D) w - (x : ℂ) * deriv (deriv Z) w := by
        intro w hw
        have hev : deriv g =ᶠ[𝓝 w] fun ζ => deriv D ζ - (x : ℂ) * deriv Z ζ := by
          filter_upwards [isOpen_U_strip.mem_nhds hw] with ζ hζ; exact h1 ζ hζ
        exact (((hD1.differentiableAt (isOpen_U_strip.mem_nhds hw)).hasDerivAt.sub
          ((hZ1.differentiableAt (isOpen_U_strip.mem_nhds hw)).hasDerivAt.const_mul (x : ℂ))).congr_of_eventuallyEq hev).deriv
      intro w hw
      have hev : deriv (deriv g) =ᶠ[𝓝 w] fun ζ => deriv (deriv D) ζ - (x : ℂ) * deriv (deriv Z) ζ := by
        filter_upwards [isOpen_U_strip.mem_nhds hw] with ζ hζ; exact h2 ζ hζ
      exact (((hD2.differentiableAt (isOpen_U_strip.mem_nhds hw)).hasDerivAt.sub
        ((hZ2.differentiableAt (isOpen_U_strip.mem_nhds hw)).hasDerivAt.const_mul (x : ℂ))).congr_of_eventuallyEq hev).deriv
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
      (by
        refine continuousOn_const.mul (hg3_diff.continuousOn.comp
          (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousOn
          (fun t ht => hline_mem t ht)) )
      (by simp [hg1_zero])
      (fun t ht => by
        rw [norm_mul, norm_neg, Complex.norm_I, one_mul, hg3_eq _ (hline_mem t ht)]
        calc ‖deriv (deriv (deriv D)) ((s : ℂ) + (t : ℂ) * I) -
                (x : ℂ) * deriv (deriv (deriv Z)) ((s : ℂ) + (t : ℂ) * I)‖
            ≤ ‖deriv (deriv (deriv D)) ((s : ℂ) + (t : ℂ) * I)‖ +
              ‖(x : ℂ) * deriv (deriv (deriv Z)) ((s : ℂ) + (t : ℂ) * I)‖ := norm_sub_le _ _
          _ ≤ max MD3 0 + pCrit * max MZ3 0 := by
              refine add_le_add ((hMD3 _ (hline_K t ht)).trans (le_max_left _ _)) ?_
              rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hx.1]
              exact mul_le_mul (hx.2.trans hvp.le) ((hMZ3 _ (hline_K t ht)).trans (le_max_left _ _))
                (norm_nonneg _) pCrit_pos.le)
    intro y hy
    have hq := htay y hy
    simp only [ofReal_zero, zero_mul, add_zero, hg2_zero] at hq
    have hrewrite : Φ x y - Φ x 0 - -(A x : ℂ) * (((y ^ 2 / 2 : ℝ) : ℂ)) =
        Φ x y - Φ x 0 + (((A x * y ^ 2 / 2 : ℝ) : ℂ)) := by push_cast; ring
    rw [hrewrite] at hq
    refine ⟨hq, ?_⟩
    -- Deduce real drop `(Φ x y - Φ x 0).re ≤ -(α₀ / 4) y^2`!
    have hre_diff : |(Φ x y - Φ x 0).re + A x * y ^ 2 / 2| ≤ M₃ * |y| ^ 3 := by
      have h1 : (Φ x y - Φ x 0 + (((A x * y ^ 2 / 2 : ℝ) : ℂ))).re =
          (Φ x y - Φ x 0).re + A x * y ^ 2 / 2 := by simp only [Complex.add_re, Complex.ofReal_re]
      rw [← h1]
      exact (Complex.abs_re_le_norm _).trans hq
    have hAx_ge : α₀ ≤ A x := hs_min hs_mem
    have hM3y : M₃ * |y| ≤ α₀ / 4 := by
      have hr0_bd : r₀ ≤ α₀ / (4 * max M₃ 1) := min_le_right _ _
      have h1 : M₃ * |y| ≤ max M₃ 1 * r₀ :=
        mul_le_mul (le_max_left _ _) hy (abs_nonneg y) (by positivity)
      have h2 : max M₃ 1 * r₀ ≤ α₀ / 4 := by
        calc max M₃ 1 * r₀ ≤ max M₃ 1 * (α₀ / (4 * max M₃ 1)) :=
              mul_le_mul_of_nonneg_left hr0_bd (by positivity)
          _ = α₀ / 4 := by
              have hne : max M₃ 1 ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one (le_max_right _ _))
              field_simp [hne]
      exact h1.trans h2
    have hcub : M₃ * |y| ^ 3 ≤ (α₀ / 4) * y ^ 2 := by
      rw [show |y| ^ 3 = |y| * y ^ 2 by rw [pow_succ', sq_abs], ← mul_assoc]
      exact mul_le_mul_of_nonneg_right hM3y (sq_nonneg y)
    have h2 : (Φ x y - Φ x 0).re ≤ -(A x / 2) * y ^ 2 + M₃ * |y| ^ 3 := by
      linarith [(abs_le.mp hre_diff).2]
    have h3 : -(A x / 2) * y ^ 2 ≤ -(α₀ / 2) * y ^ 2 :=
      mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg y)
    linarith
  -- Apply `uniform_saddle_point` with `ε = 1 / 2`!
  have hsaddle := uniform_saddle_point (S := Set.Icc (0 : ℝ) v₀) Φ W A
    hα₀ hα₁ hr₀ hM₃_nn hη₀ hwmin hwmax hLw hMw
    (fun x hx => by
      have hs_mem : s_of_x x ∈ Set.Icc 0 s₀ :=
        ⟨(s_of_x_mem hx.1 (hx.2.trans hvp.le)).1,
         s_of_x_strictMono.monotoneOn ⟨hx.1, hx.2.trans hvp.le⟩ ⟨hv0.le, hvp.le⟩ hx.2⟩
      exact ⟨hs_min hs_mem, hs_max hs_mem⟩)
    (fun x hx y hy => (hPhi_spec x hx y hy).1)
    (fun x hx y hy => (hPhi_spec x hx y hy).2)
    (fun x hx y hy => by
      set s := s_of_x x
      have hs := s_of_x_mem hx.1 (hx.2.trans hvp.le)
      have hPeq : x = Preal s := (Preal_s_of_x hx.1 (hx.2.trans hvp.le)).symm
      have hle_r0 : (Φ x y - Φ x 0).re ≤ (Φ x r₀ - Φ x 0).re := by
        have hbase : (D ((s : ℂ) + (y : ℂ) * I) - (x : ℂ) * Z ((s : ℂ) + (y : ℂ) * I)).re ≤
            (D ((s : ℂ) + (r₀ : ℂ) * I) - (x : ℂ) * Z ((s : ℂ) + (r₀ : ℂ) * I)).re := by
          rw [hPeq]
          rcases le_or_gt 0 y with hy0 | hy0
          · rw [abs_of_nonneg hy0] at hy
            exact (vertical_descent_strictAnti hs.1 hs.2).antitoneOn hr₀.le hy0 hy
          · rw [abs_of_neg hy0] at hy
            rw [← vertical_descent_even hs.1 hs.2 (y := y)]
            exact (vertical_descent_strictAnti hs.1 hs.2).antitoneOn
              (show (0 : ℝ) ≤ r₀ from hr₀.le) (show (0 : ℝ) ≤ -y by linarith) hy
        change (Φ x y).re - (Φ x 0).re ≤ (Φ x r₀).re - (Φ x 0).re
        exact sub_le_sub_right hbase _
      have hspec := (hPhi_spec x hx r₀ (by rw [abs_of_pos hr₀])).2
      have hη_eq : -(α₀ / 4) * r₀ ^ 2 = -η₀ := by simp only [η₀]; ring
      exact hle_r0.trans (hspec.trans_eq hη_eq))
    (fun x hx => by
      have hs := s_of_x_mem hx.1 (hx.2.trans hvp.le)
      have h0 : W x 0 = ((Real.exp ((s_of_x x) ^ 2) : ℝ) : ℂ) := by
        simp only [W, W_win, ofReal_zero, zero_mul, add_zero, ← Complex.ofReal_pow, ← Complex.ofReal_exp]
      rw [h0]
      refine ⟨Complex.ofReal_im _, ?_, ?_⟩
      · simp only [ofReal_re, wmin]; exact Real.one_le_exp (sq_nonneg _)
      · simp only [ofReal_re, wmax]; exact Real.exp_le_exp.mpr (by nlinarith [hs.1, hs.2]))
    (fun x hx y hy => by
      have hs := s_of_x_mem hx.1 (hx.2.trans hvp.le)
      have hmv := Convex.norm_image_sub_le_of_norm_deriv_le (f := W x) (C := Lw)
        (fun t _ => by
          have hl : HasDerivAt (fun u : ℝ => (s_of_x x : ℂ) + (u : ℂ) * I) I t := by
            simpa using ((Complex.ofRealCLM.hasDerivAt (x := t)).mul_const I).const_add (s_of_x x : ℂ)
          exact ((W_win_differentiable _).hasDerivAt.scomp t hl).differentiableAt)
        (fun t ht => by
          have hl : HasDerivAt (fun u : ℝ => (s_of_x x : ℂ) + (u : ℂ) * I) I t := by
            simpa using ((Complex.ofRealCLM.hasDerivAt (x := t)).mul_const I).const_add (s_of_x x : ℂ)
          have hd : HasDerivAt (W x) (I • deriv W_win ((s_of_x x : ℂ) + (t : ℂ) * I)) t :=
            (W_win_differentiable _).hasDerivAt.scomp t hl
          rw [hd.deriv, smul_eq_mul, norm_mul, Complex.norm_I, one_mul]
          have hK : (s_of_x x : ℂ) + (t : ℂ) * I ∈ Kbox :=
            ⟨⟨by simp; exact hs.1, by simp; exact hs.2⟩,
             ⟨by simp; linarith [ht.1, hr₀_le_1], by simp; linarith [ht.2, hr₀_le_1]⟩⟩
          exact (hLW0 _ hK).trans (le_max_left _ _))
        (convex_Icc (-r₀) r₀) ⟨by linarith, hr₀.le⟩ (abs_le.mp hy)
      simpa [Real.norm_eq_abs] using hmv)
    (fun x hx => by
      have hs := s_of_x_mem hx.1 (hx.2.trans hvp.le)
      have hnorm : (fun y : ℝ => ‖W x y‖) = fun y : ℝ => Real.exp ((s_of_x x) ^ 2) * Real.exp (-1 * y ^ 2) := by
        ext y; simp only [W, norm_W_win, ← Real.exp_add]; congr 1; ring
      rw [hnorm]
      refine ⟨(integrable_exp_neg_mul_sq one_pos).const_mul _, ?_⟩
      rw [integral_const_mul]
      have hg : (∫ y : ℝ, Real.exp (-1 * y ^ 2)) = Real.sqrt Real.pi := by
        have := integral_gaussian (1 : ℝ)
        simpa using this
      rw [hg]
      exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by nlinarith [hs.1, hs.2])) (Real.sqrt_nonneg _))
    (fun x hx m hm => by
      have hs := s_of_x_mem hx.1 (hx.2.trans hvp.le)
      have h1 := K_m_integrand_integrable (s := s_of_x x) hm.le hx.1 (by linarith [hs.1]) (by linarith [hs.2])
        (fun y => (re_Z_pos_on_strip (by simp; exact hs.1) (by simp; exact hs.2)).le)
      have hfac : (fun y : ℝ => W x y * Complex.exp ((m : ℂ) * (Φ x y - Φ x 0))) =
          fun y : ℝ => Complex.exp (-(m : ℂ) * Φ x 0) *
            (W_win ((s_of_x x : ℂ) + (y : ℂ) * I) *
              Complex.exp ((m : ℂ) * (D ((s_of_x x : ℂ) + (y : ℂ) * I) -
                (x : ℂ) * Z ((s_of_x x : ℂ) + (y : ℂ) * I)))) := by
        ext y; simp only [W, Φ]
        rw [← mul_assoc, mul_comm (Complex.exp _) (W_win _), mul_assoc, ← Complex.exp_add]
        congr 2; ring
      rw [hfac]; exact h1.const_mul _)
    (1 / 2) (by norm_num)
  rcases hsaddle with ⟨M₀, hM₀, hbound⟩
  have hα₁_pos : 0 < α₁ := lt_of_lt_of_le hα₀ hα₁
  refine ⟨1 / (2 * Real.sqrt (2 * Real.pi * α₁)), by positivity,
    M₀, hM₀, fun m hm x hx => ?_⟩
  have hm_pos : 0 < m := lt_of_lt_of_le hM₀ hm
  have hs := s_of_x_mem hx.1 (hx.2.trans hvp.le)
  have hD0 : D (s_of_x x : ℂ) = (Dreal (s_of_x x) : ℂ) :=
    D_ofReal_eq (by linarith [hs.1]) (by linarith [hs.2])
  have hPhi0 : Φ x 0 = ((-B_rate x : ℝ) : ℂ) := by
    simp only [Φ, ofReal_zero, zero_mul, add_zero, hD0, Z_ofReal_eq]
    rw [B_rate_eq hx.1 (hx.2.trans hvp.le)]
    push_cast; ring
  have hshift := K_m_contour_shift hm_pos.le hx.1 hs.1 hs.2
  -- Relate `K_m_complex m x` to `exp(-m B(x)) * (1/(2π)) ∫ W x y exp(m (Φ x y - Φ x 0)) dy`!
  have hfactor_K : K_m_complex m x = ((Real.exp (-m * B_rate x) : ℝ) : ℂ) *
      (((1 / (2 * Real.pi) : ℝ) : ℂ) * ∫ y : ℝ, W x y * Complex.exp ((m : ℂ) * (Φ x y - Φ x 0))) := by
    rw [hshift, ← mul_assoc, mul_comm ((Real.exp (-m * B_rate x) : ℝ) : ℂ), mul_assoc]
    congr 1
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp only [W, Φ, hPhi0]
    rw [Complex.ofReal_exp, ← mul_assoc, mul_comm (Complex.exp _) (W_win _), mul_assoc, ← Complex.exp_add]
    congr 2; push_cast; ring
  have hbd := hbound m hm x hx
  have hW0_re : (W x 0).re = Real.exp ((s_of_x x) ^ 2) := by
    simp [W, W_win, ← Complex.ofReal_pow, ← Complex.ofReal_exp]
  have hW0_im : (W x 0).im = 0 := by
    simp [W, W_win, ← Complex.ofReal_pow, ← Complex.ofReal_exp]
  have hre_bd := (Complex.abs_re_le_norm _).trans hbd
  have hsub_re : (((1 / (2 * Real.pi) : ℝ) : ℂ) *
        (∫ y : ℝ, W x y * Complex.exp ((m : ℂ) * (Φ x y - Φ x 0))) -
      W x 0 / ((Real.sqrt (2 * Real.pi * m * A x) : ℝ) : ℂ)).re =
      (((1 / (2 * Real.pi) : ℝ) : ℂ) *
        (∫ y : ℝ, W x y * Complex.exp ((m : ℂ) * (Φ x y - Φ x 0)))).re -
      (W x 0).re / Real.sqrt (2 * Real.pi * m * A x) := by
    rw [Complex.sub_re]
    congr 1
    rw [div_eq_mul_inv, ← Complex.ofReal_inv, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        mul_zero, sub_zero, div_eq_mul_inv]
  rw [hsub_re] at hre_bd
  have hI_ge : (1 / 2) * (W x 0).re / Real.sqrt (2 * Real.pi * m * A x) ≤
      (((1 / (2 * Real.pi) : ℝ) : ℂ) *
        (∫ y : ℝ, W x y * Complex.exp ((m : ℂ) * (Φ x y - Φ x 0)))).re := by
    have hhalf : (W x 0).re / Real.sqrt (2 * Real.pi * m * A x) -
        (1 / 2) * (W x 0).re / Real.sqrt (2 * Real.pi * m * A x) =
        (1 / 2) * (W x 0).re / Real.sqrt (2 * Real.pi * m * A x) := by ring
    linarith [(abs_le.mp hre_bd).1]
  have hK_eq_re : K_m m x = Real.exp (-m * B_rate x) *
      (((1 / (2 * Real.pi) : ℝ) : ℂ) *
        (∫ y : ℝ, W x y * Complex.exp ((m : ℂ) * (Φ x y - Φ x 0)))).re := by
    unfold K_m
    rw [hfactor_K, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  rw [hK_eq_re]
  have hW0_ge1 : 1 ≤ (W x 0).re := by rw [hW0_re]; exact Real.one_le_exp (sq_nonneg _)
  have hAx_le : A x ≤ α₁ := hs_max ⟨hs.1, s_of_x_strictMono.monotoneOn ⟨hx.1, hx.2.trans hvp.le⟩ ⟨hv0.le, hvp.le⟩ hx.2⟩
  have hAx_pos : 0 < A x := lt_of_lt_of_le hα₀
    (hs_min ⟨hs.1, s_of_x_strictMono.monotoneOn ⟨hx.1, hx.2.trans hvp.le⟩ ⟨hv0.le, hvp.le⟩ hx.2⟩)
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
  calc 1 / (2 * Real.sqrt (2 * Real.pi * α₁)) * m ^ (-(1 / 2 : ℝ)) * Real.exp (-m * B_rate x)
      = Real.exp (-m * B_rate x) * (1 / (2 * Real.sqrt (2 * Real.pi * α₁)) * m ^ (-(1 / 2 : ℝ))) := by ring
    _ ≤ Real.exp (-m * B_rate x) * (((1 / (2 * Real.pi) : ℝ) : ℂ) *
          (∫ y : ℝ, W x y * Complex.exp ((m : ℂ) * (Φ x y - Φ x 0)))).re :=
        mul_le_mul_of_nonneg_left (hcoeff.trans hI_ge) (Real.exp_pos _).le

end HermiteBeyondPiSq
