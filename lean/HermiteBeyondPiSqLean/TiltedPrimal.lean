module

public import HermiteBeyondPiSqLean.AnalyticTilt
public import HermiteBeyondPiSqLean.DualEnvelope
public import Mathlib.Analysis.Complex.Liouville

@[expose] public section

/-!
# Section 13: The Deformed Primal Contour and Competing Exponents

Formalizes:
- The tilted kernel `K_{m,ε}(x)` (eq. (63)), its reality, continuity, contour shifting to any
  `Re w = s ∈ [-epsMax, 1 + epsMax]`, and pointwise right-line bound `|K_{m,ε}(x)|`.
- The shifted tilted crossing identity (eq. (64)) and constant-term bound `C₀ exp(-κ ε m)` (eq. (65)).
- Section 13.1: right-boundary matching `a_ε(y) = Re Z(1 + ε - iy)`, `J_ε(y) = Re D(1 + ε - iy) - log a_ε(y)`,
  exact vanishing `J_0(y) = 0`, `∂_ε J_0(y) = 0` (eq. (66)), uniform bound `J_ε(y) = O(ε²)` (eq. (67)),
  and local asymptotic `J_ε(y) = (1/2 + o(1)) ε²` as `(ε, y) → (0, 0)` (eq. (68)).
- Section 13.2: local expansions of `a_ε(y)` (eq. (70)) and `Re ψ(-ε + iy)`, explicit 4-region
  competing-exponents bound `sup_y E_{ε,q}(y) ≤ -(1/2 + 3τ) ε²` (eqs. (71)–(73)), and the total
  tilted primal bound `|∫ K_{m,ε}(x) dν(x)| ≤ exp(-m (1/2 + 2τ) ε²)` (eq. (74)).
-/

noncomputable section

open Set Filter MeasureTheory Topology Complex
open scoped Real

namespace HermiteBeyondPiSq

/-! ### 1. Combined strip margin `epsMax` and uniform tilt bound `M_psi` -/

def eps0_Z : ℝ := exists_enlarge_re_Z_pos.choose
def eps1_arc : ℝ := exists_arc_neighborhood.choose

lemma eps0_Z_pos : 0 < eps0_Z := exists_enlarge_re_Z_pos.choose_spec.1
lemma eps0_Z_le_quarter : eps0_Z ≤ 1 / 4 := exists_enlarge_re_Z_pos.choose_spec.2.1
lemma re_Z_pos_eps0 {w : ℂ} (h1 : -eps0_Z ≤ w.re) (h2 : w.re ≤ 1 + eps0_Z) : 0 < (Z w).re :=
  exists_enlarge_re_Z_pos.choose_spec.2.2 w h1 h2

lemma eps1_arc_pos : 0 < eps1_arc := exists_arc_neighborhood.choose_spec.1
lemma eps1_arc_le_quarter : eps1_arc ≤ 1 / 4 := exists_arc_neighborhood.choose_spec.2.1

/-- Shared positive strip enlargement margin `epsMax ∈ (0, 1/8]` where `Re Z > 0`, `ψ` and its
first three derivatives are uniformly bounded, and the arc neighborhood bounds hold. -/
def epsMax : ℝ := min (min (min eps0_Z eps1_arc) deltaTilt) (1 / 8)

lemma epsMax_pos : 0 < epsMax :=
  lt_min (lt_min (lt_min eps0_Z_pos eps1_arc_pos) deltaTilt_pos) (by norm_num)

lemma epsMax_le_eps0 : epsMax ≤ eps0_Z :=
  ((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_left _ _)

lemma epsMax_le_eps1 : epsMax ≤ eps1_arc :=
  ((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_right _ _)

lemma epsMax_le_deltaTilt : epsMax ≤ deltaTilt :=
  (min_le_left _ _).trans (min_le_right _ _)

lemma epsMax_le_eighth : epsMax ≤ 1 / 8 := min_le_right _ _

lemma re_Z_pos_epsMax {w : ℂ} (h1 : -epsMax ≤ w.re) (h2 : w.re ≤ 1 + epsMax) : 0 < (Z w).re :=
  re_Z_pos_eps0 (by linarith [epsMax_le_eps0]) (by linarith [epsMax_le_eps0])

lemma D_sub_D_one_sub_epsMax {w : ℂ} (h1 : -epsMax ≤ w.re) (h2 : w.re ≤ 1 + epsMax) :
    D w - D (1 - w) = Complex.log (Z w) :=
  D_sub_D_one_sub_eq_log_Z epsMax_pos.le (by linarith [epsMax_le_eighth])
    (fun ζ hζ1 hζ2 => re_Z_pos_epsMax hζ1 hζ2) h1 h2

/-- Uniform bound on `‖ψ‖, ‖ψ'‖, ‖ψ''‖, ‖ψ'''‖` on `[-deltaTilt, 1 + deltaTilt] × ℝ`. -/
def M_psi : ℝ := psiTilt_uniform_bounds.choose

lemma M_psi_pos : 0 < M_psi := psiTilt_uniform_bounds.choose_spec.1

lemma norm_psiTilt_le {w : ℂ} (h1 : -deltaTilt ≤ w.re) (h2 : w.re ≤ 1 + deltaTilt) :
    ‖psiTilt w‖ ≤ M_psi ∧ ‖deriv psiTilt w‖ ≤ M_psi ∧
    ‖deriv (deriv psiTilt) w‖ ≤ M_psi ∧ ‖deriv (deriv (deriv psiTilt)) w‖ ≤ M_psi :=
  psiTilt_uniform_bounds.choose_spec.2 w h1 h2

/-! ### 2. The tilted kernel `K_{m,ε}(x)` (eq. (63)), contour shift, and right-edge bound -/

/-- Complex integral defining the tilted kernel `K_{m,ε}(x)` on `Re w = 1` (eq. (63)). -/
def K_tilt_complex (m ε x : ℝ) : ℂ :=
  ((1 / (2 * Real.pi) : ℝ) : ℂ) *
    ∫ y : ℝ, W_win (1 + (y : ℂ) * I) *
      Complex.exp ((m : ℂ) * (D (1 + (y : ℂ) * I) + (ε : ℂ) * psiTilt (1 + (y : ℂ) * I) -
        (x : ℂ) * Z (1 + (y : ℂ) * I)))

/-- Real-valued tilted kernel `K_{m,ε}(x) = Re K_tilt_complex m ε x`. -/
def K_tilt (m ε x : ℝ) : ℝ := (K_tilt_complex m ε x).re

lemma K_tilt_integrand_integrable {m ε x s : ℝ} (hm : 0 ≤ m) (hx : 0 ≤ x)
    (hs1 : -epsMax ≤ s) (hs2 : s ≤ 1 + epsMax) :
    Integrable (fun y : ℝ =>
      W_win ((s : ℂ) + (y : ℂ) * I) *
        Complex.exp ((m : ℂ) * (D ((s : ℂ) + (y : ℂ) * I) + (ε : ℂ) * psiTilt ((s : ℂ) + (y : ℂ) * I) -
          (x : ℂ) * Z ((s : ℂ) + (y : ℂ) * I)))) volume := by
  rcases re_D_diff_right_bdd with ⟨C_D, _, hCD⟩
  have hcont : Continuous (fun y : ℝ =>
      W_win ((s : ℂ) + (y : ℂ) * I) *
        Complex.exp ((m : ℂ) * (D ((s : ℂ) + (y : ℂ) * I) + (ε : ℂ) * psiTilt ((s : ℂ) + (y : ℂ) * I) -
          (x : ℂ) * Z ((s : ℂ) + (y : ℂ) * I)))) := by
    have hline : Continuous (fun y : ℝ => (s : ℂ) + (y : ℂ) * I) :=
      continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
    have hD_c : Continuous (fun y : ℝ => D ((s : ℂ) + (y : ℂ) * I)) :=
      continuous_iff_continuousAt.mpr fun y => by
        have hmem : (s : ℂ) + (y : ℂ) * I ∈ U_strip := by
          constructor <;> simp <;> linarith [epsMax_le_eighth]
        exact (D_differentiableOn.differentiableAt (isOpen_U_strip.mem_nhds hmem)).continuousAt.comp
          (f := fun t : ℝ => (s : ℂ) + (t : ℂ) * I) hline.continuousAt
    have hpsi_c : Continuous (fun y : ℝ => psiTilt ((s : ℂ) + (y : ℂ) * I)) :=
      continuous_iff_continuousAt.mpr fun y => by
        have hopen : IsOpen {w : ℂ | -2 * deltaTilt < w.re ∧ w.re < 2 - 2 * deltaTilt} :=
          (isOpen_lt continuous_const Complex.continuous_re).inter
            (isOpen_lt Complex.continuous_re continuous_const)
        have hmem : (s : ℂ) + (y : ℂ) * I ∈ {w : ℂ | -2 * deltaTilt < w.re ∧ w.re < 2 - 2 * deltaTilt} := by
          constructor <;> simp <;> linarith [epsMax_le_deltaTilt, deltaTilt_pos, deltaTilt_le_eighth]
        exact (psiTilt_differentiableOn.differentiableAt (hopen.mem_nhds hmem)).continuousAt.comp
          (f := fun t : ℝ => (s : ℂ) + (t : ℂ) * I) hline.continuousAt
    have hZ_c : Continuous (fun y : ℝ => Z ((s : ℂ) + (y : ℂ) * I)) :=
      continuous_iff_continuousAt.mpr fun y => by
        have hmem : (s : ℂ) + (y : ℂ) * I ∈ U_strip := by
          constructor <;> simp <;> linarith [epsMax_le_eighth]
        exact (Z_differentiableAt hmem).continuousAt.comp
          (f := fun t : ℝ => (s : ℂ) + (t : ℂ) * I) hline.continuousAt
    exact (W_win_differentiable.continuous.comp hline).mul
      (Complex.continuous_exp.comp (continuous_const.mul ((hD_c.add (continuous_const.mul hpsi_c)).sub
        (continuous_const.mul hZ_c))))
  refine ((integrable_exp_neg_mul_sq one_pos).const_mul
      (Real.exp (s ^ 2 + m * (Real.log T + C_D + |ε| * M_psi)))).mono'
    hcont.aestronglyMeasurable (Eventually.of_forall fun y => ?_)
  rw [norm_mul, norm_W_win, Complex.norm_exp, ← Real.exp_add, ← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  have hre : ((m : ℂ) * (D ((s : ℂ) + (y : ℂ) * I) + (ε : ℂ) * psiTilt ((s : ℂ) + (y : ℂ) * I) -
      (x : ℂ) * Z ((s : ℂ) + (y : ℂ) * I))).re =
      m * ((D ((s : ℂ) + (y : ℂ) * I)).re + ε * (psiTilt ((s : ℂ) + (y : ℂ) * I)).re -
        x * (Z ((s : ℂ) + (y : ℂ) * I)).re) := by
    simp [mul_re, add_re, sub_re, ofReal_re, ofReal_im]
  rw [hre]
  have hDle : (D ((s : ℂ) + (y : ℂ) * I)).re ≤ Real.log T + C_D := by
    have h1 := (abs_le.mp (hCD s y (by linarith [epsMax_le_eighth]) (by linarith [epsMax_le_eighth]))).2
    have h2 : Real.log (A_edge y) ≤ Real.log T := Real.log_le_log (A_edge_pos y) (A_edge_le_T y)
    linarith
  have hpsi_le : ε * (psiTilt ((s : ℂ) + (y : ℂ) * I)).re ≤ |ε| * M_psi := by
    have h1 : |(psiTilt ((s : ℂ) + (y : ℂ) * I)).re| ≤ M_psi :=
      (Complex.abs_re_le_norm _).trans (norm_psiTilt_le (by simp; linarith [epsMax_le_deltaTilt])
        (by simp; linarith [epsMax_le_deltaTilt])).1
    have h2 := le_abs_self (ε * (psiTilt ((s : ℂ) + (y : ℂ) * I)).re)
    rw [abs_mul] at h2
    exact h2.trans (mul_le_mul_of_nonneg_left h1 (abs_nonneg ε))
  have hZnn : 0 ≤ (Z ((s : ℂ) + (y : ℂ) * I)).re :=
    (re_Z_pos_epsMax (by simp; linarith) (by simp; linarith)).le
  have hxZ : 0 ≤ x * (Z ((s : ℂ) + (y : ℂ) * I)).re := mul_nonneg hx hZnn
  have hm_le := mul_le_mul_of_nonneg_left (show (D ((s : ℂ) + (y : ℂ) * I)).re +
      ε * (psiTilt ((s : ℂ) + (y : ℂ) * I)).re - x * (Z ((s : ℂ) + (y : ℂ) * I)).re ≤
      Real.log T + C_D + |ε| * M_psi by linarith) hm
  linarith

lemma K_tilt_complex_im_zero {m ε x : ℝ} (hm : 0 ≤ m) (hx : 0 ≤ x) :
    (K_tilt_complex m ε x).im = 0 := by
  let g : ℝ → ℂ := fun y =>
    W_win (1 + (y : ℂ) * I) *
      Complex.exp ((m : ℂ) * (D (1 + (y : ℂ) * I) + (ε : ℂ) * psiTilt (1 + (y : ℂ) * I) -
        (x : ℂ) * Z (1 + (y : ℂ) * I)))
  have hg_int : Integrable g volume := by
    have h := K_tilt_integrand_integrable (m := m) (ε := ε) (x := x) (s := 1) hm hx
      (by linarith [epsMax_pos]) (by linarith [epsMax_pos])
    simpa [g] using h
  have hconj : starRingEnd ℂ (∫ y : ℝ, g y) = ∫ y : ℝ, g y := by
    have hcomm := Complex.conjCLE.toContinuousLinearMap.integral_comp_comm hg_int
    change Complex.conjCLE.toContinuousLinearMap (∫ y : ℝ, g y) = _
    rw [← hcomm]
    have hneg : (∫ y : ℝ, Complex.conjCLE.toContinuousLinearMap (g y)) = ∫ y : ℝ, g (-y) := by
      refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      set w : ℂ := 1 + (y : ℂ) * I
      have hmem : w ∈ U_strip := by simp [w, U_strip]
      have hpt : (1 : ℂ) + ((-y : ℝ) : ℂ) * I = starRingEnd ℂ w := by
        apply Complex.ext <;> simp [w]
      have hpsi_c : psiTilt (starRingEnd ℂ w) = starRingEnd ℂ (psiTilt w) :=
        psiTilt_conj (by simp [w]; linarith [deltaTilt_pos]) (by simp [w]; linarith [deltaTilt_le_eighth])
      change starRingEnd ℂ (g y) = g (-y)
      dsimp only [g]
      change starRingEnd ℂ (W_win w * Complex.exp ((m : ℂ) * (D w + (ε : ℂ) * psiTilt w - (x : ℂ) * Z w))) =
        W_win (1 + ((-y : ℝ) : ℂ) * I) * Complex.exp ((m : ℂ) * (D (1 + ((-y : ℝ) : ℂ) * I) +
          (ε : ℂ) * psiTilt (1 + ((-y : ℝ) : ℂ) * I) - (x : ℂ) * Z (1 + ((-y : ℝ) : ℂ) * I)))
      rw [hpt, W_win_conj, D_conj hmem, Z_conj, hpsi_c]
      simp only [map_mul, ← Complex.exp_conj, Complex.conj_ofReal, map_sub, map_add]
    rw [hneg]
    simpa using Measure.integral_comp_mul_left (g := g) (-1 : ℝ)
  have him_int : (∫ y : ℝ, g y).im = 0 := by
    have h := congrArg Complex.im hconj
    simp only [Complex.conj_im] at h; linarith
  unfold K_tilt_complex
  change (((1 / (2 * Real.pi) : ℝ) : ℂ) * (∫ y : ℝ, g y)).im = 0
  simp [mul_im, him_int]

lemma K_tilt_complex_eq_ofReal {m ε x : ℝ} (hm : 0 ≤ m) (hx : 0 ≤ x) :
    K_tilt_complex m ε x = (K_tilt m ε x : ℂ) :=
  Complex.ext (by simp [K_tilt]) (by simp [K_tilt_complex_im_zero hm hx])

/-- Contour shift of `K_{m,ε}(x)` from `Re w = 1` to any `Re w = s ∈ [-epsMax, 1 + epsMax]`. -/
theorem K_tilt_contour_shift {m ε x s : ℝ} (hm : 0 ≤ m) (hx : 0 ≤ x)
    (hs1 : -epsMax ≤ s) (hs2 : s ≤ 1 + epsMax) :
    K_tilt_complex m ε x = ((1 / (2 * Real.pi) : ℝ) : ℂ) *
      ∫ y : ℝ, W_win ((s : ℂ) + (y : ℂ) * I) *
        Complex.exp ((m : ℂ) * (D ((s : ℂ) + (y : ℂ) * I) + (ε : ℂ) * psiTilt ((s : ℂ) + (y : ℂ) * I) -
          (x : ℂ) * Z ((s : ℂ) + (y : ℂ) * I))) := by
  let g : ℂ → ℂ := fun w => W_win w * Complex.exp ((m : ℂ) * (D w + (ε : ℂ) * psiTilt w - (x : ℂ) * Z w))
  let a : ℝ := min s 1
  let b : ℝ := max s 1
  have hab : a ≤ b := min_le_max
  have ha_ge : -epsMax ≤ a := le_min hs1 (by linarith [epsMax_pos])
  have hb_le : b ≤ 1 + epsMax := max_le hs2 (by linarith [epsMax_pos])
  have hg_diff : DifferentiableOn ℂ g (Set.Icc a b ×ℂ Set.univ) := by
    have hsubU : Set.Icc a b ×ℂ Set.univ ⊆ U_strip := fun w hw =>
      ⟨by linarith [hw.1.1, ha_ge, epsMax_le_eighth], by linarith [hw.1.2, hb_le, epsMax_le_eighth]⟩
    have hsubPsi : Set.Icc a b ×ℂ Set.univ ⊆ {w : ℂ | -2 * deltaTilt < w.re ∧ w.re < 2 - 2 * deltaTilt} :=
      fun w hw => ⟨by linarith [hw.1.1, ha_ge, epsMax_le_deltaTilt, deltaTilt_pos],
                   by linarith [hw.1.2, hb_le, epsMax_le_deltaTilt, deltaTilt_le_eighth]⟩
    exact (W_win_differentiable.differentiableOn.mono hsubU).mul
      (Complex.differentiable_exp.comp_differentiableOn
        ((differentiableOn_const _).mul
          (((D_differentiableOn.mono hsubU).add
            ((differentiableOn_const _).mul (psiTilt_differentiableOn.mono hsubPsi))).sub
            ((differentiableOn_const _).mul (Z_differentiableOn.mono hsubU)))))
  rcases re_D_diff_right_bdd with ⟨C_D, _, hCD⟩
  have hpt : ∀ u ∈ Set.Icc a b, ∀ y : ℝ, ‖g ((u : ℂ) + (y : ℂ) * I)‖ ≤
      Real.exp (4 + m * (Real.log T + C_D + |ε| * M_psi)) * Real.exp (-(y ^ 2)) := by
    intro u hu y
    simp only [g, norm_mul, norm_W_win, Complex.norm_exp, ← Real.exp_add]
    have hre : ((m : ℂ) * (D ((u : ℂ) + (y : ℂ) * I) + (ε : ℂ) * psiTilt ((u : ℂ) + (y : ℂ) * I) -
        (x : ℂ) * Z ((u : ℂ) + (y : ℂ) * I))).re =
        m * ((D ((u : ℂ) + (y : ℂ) * I)).re + ε * (psiTilt ((u : ℂ) + (y : ℂ) * I)).re -
          x * (Z ((u : ℂ) + (y : ℂ) * I)).re) := by
      simp [mul_re, add_re, sub_re, ofReal_re, ofReal_im]
    rw [hre]
    refine Real.exp_le_exp.mpr ?_
    have hu_lo : -epsMax ≤ u := le_trans ha_ge hu.1
    have hu_hi : u ≤ 1 + epsMax := le_trans hu.2 hb_le
    have hu2 : u ^ 2 ≤ 4 := by nlinarith [epsMax_le_eighth]
    have hDle : (D ((u : ℂ) + (y : ℂ) * I)).re ≤ Real.log T + C_D := by
      have h1 := (abs_le.mp (hCD u y (by linarith [epsMax_le_eighth]) (by linarith [epsMax_le_eighth]))).2
      have h2 : Real.log (A_edge y) ≤ Real.log T := Real.log_le_log (A_edge_pos y) (A_edge_le_T y)
      linarith
    have hpsi_le : ε * (psiTilt ((u : ℂ) + (y : ℂ) * I)).re ≤ |ε| * M_psi := by
      have h1 : |(psiTilt ((u : ℂ) + (y : ℂ) * I)).re| ≤ M_psi :=
        (Complex.abs_re_le_norm _).trans (norm_psiTilt_le (by simp; linarith [epsMax_le_deltaTilt])
          (by simp; linarith [epsMax_le_deltaTilt])).1
      have h2 := le_abs_self (ε * (psiTilt ((u : ℂ) + (y : ℂ) * I)).re)
      rw [abs_mul] at h2
      exact h2.trans (mul_le_mul_of_nonneg_left h1 (abs_nonneg ε))
    have hZnn : 0 ≤ (Z ((u : ℂ) + (y : ℂ) * I)).re :=
      (re_Z_pos_epsMax (by simp; linarith) (by simp; linarith)).le
    have hxZ : 0 ≤ x * (Z ((u : ℂ) + (y : ℂ) * I)).re := mul_nonneg hx hZnn
    have hm_le := mul_le_mul_of_nonneg_left (show (D ((u : ℂ) + (y : ℂ) * I)).re +
        ε * (psiTilt ((u : ℂ) + (y : ℂ) * I)).re - x * (Z ((u : ℂ) + (y : ℂ) * I)).re ≤
        Real.log T + C_D + |ε| * M_psi by linarith) hm
    linarith
  have hdom : Tendsto (fun Y : ℝ => (Real.exp (4 + m * (Real.log T + C_D + |ε| * M_psi)) * Real.exp (-(Y ^ 2))) * |b - a|)
      atTop (𝓝 0) := by
    have h1 : Tendsto (fun Y : ℝ => -(Y ^ 2)) atTop atBot :=
      Filter.tendsto_neg_atTop_atBot.comp (tendsto_pow_atTop (by norm_num : 2 ≠ 0))
    simpa using ((Real.tendsto_exp_atBot.comp h1).const_mul _).mul_const |b - a|
  have htop : Tendsto (fun Y : ℝ => ∫ u : ℝ in a..b, g ((u : ℂ) + (Y : ℂ) * I)) atTop (𝓝 0) := by
    refine squeeze_zero_norm ?_ hdom
    intro Y
    exact intervalIntegral.norm_integral_le_of_norm_le_const fun u hu => by
      rw [Set.uIoc_of_le hab] at hu; exact hpt u ⟨hu.1.le, hu.2⟩ Y
  have hbot : Tendsto (fun Y : ℝ => ∫ u : ℝ in a..b, g ((u : ℂ) + ((-Y : ℝ) : ℂ) * I)) atTop (𝓝 0) := by
    refine squeeze_zero_norm ?_ hdom
    intro Y
    exact intervalIntegral.norm_integral_le_of_norm_le_const fun u hu => by
      rw [Set.uIoc_of_le hab] at hu; simpa [neg_sq] using hpt u ⟨hu.1.le, hu.2⟩ (-Y)
  have hshift := vertical_shift_strip hab hg_diff
    (K_tilt_integrand_integrable hm hx ha_ge (by linarith))
    (K_tilt_integrand_integrable hm hx (by linarith) hb_le) htop hbot
  unfold K_tilt_complex; congr 1
  rcases le_total s 1 with hle | hge
  · have ha_eq : a = s := min_eq_left hle
    have hb_eq : b = 1 := max_eq_right hle
    rw [ha_eq, hb_eq] at hshift
    simpa [g] using hshift
  · have ha_eq : a = 1 := min_eq_right hge
    have hb_eq : b = s := max_eq_left hge
    rw [ha_eq, hb_eq] at hshift
    simpa [g] using hshift.symm

/-- Pointwise bound on `|K_{m,ε}(x)|` from the `Re w = 1` line using `Re ψ(1 + iy) = -κ` (eq. (61)). -/
lemma abs_K_tilt_le {m ε x : ℝ} (hm : 0 ≤ m) (hx : 0 ≤ x) :
    |K_tilt m ε x| ≤ Real.exp (-(kappaTilt * ε * m)) * (1 / (2 * Real.pi)) *
      ∫ y : ℝ, Real.exp (1 - y ^ 2) * (A_edge y) ^ m * Real.exp (-m * x * A_edge y) := by
  have hnorm_eq : |K_tilt m ε x| = ‖K_tilt_complex m ε x‖ := by
    rw [K_tilt_complex_eq_ofReal hm hx, Complex.norm_real, Real.norm_eq_abs]
  rw [hnorm_eq]
  unfold K_tilt_complex
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have heq : (∫ y : ℝ, ‖W_win (1 + (y : ℂ) * I) *
      Complex.exp ((m : ℂ) * (D (1 + (y : ℂ) * I) + (ε : ℂ) * psiTilt (1 + (y : ℂ) * I) -
        (x : ℂ) * Z (1 + (y : ℂ) * I)))‖) =
      Real.exp (-(kappaTilt * ε * m)) *
        ∫ y : ℝ, Real.exp (1 - y ^ 2) * (A_edge y) ^ m * Real.exp (-m * x * A_edge y) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    dsimp only
    rw [norm_mul, show (1 : ℂ) + (y : ℂ) * I = ((1 : ℝ) : ℂ) + (y : ℂ) * I by simp,
      norm_W_win 1 y, one_pow, Complex.norm_exp]
    have hre : ((m : ℂ) * (D (((1 : ℝ) : ℂ) + (y : ℂ) * I) + (ε : ℂ) * psiTilt (((1 : ℝ) : ℂ) + (y : ℂ) * I) -
        (x : ℂ) * Z (((1 : ℝ) : ℂ) + (y : ℂ) * I))).re =
        -(kappaTilt * ε * m) + (m * Real.log (A_edge y) + (-m * x * A_edge y)) := by
      have h1 : ((1 : ℝ) : ℂ) + (y : ℂ) * I = 1 + (y : ℂ) * I := by simp
      rw [h1]
      simp only [mul_re, add_re, sub_re, ofReal_re, ofReal_im, zero_mul, sub_zero,
        re_D_right y, re_psiTilt_right y]
      have hZre : (Z (1 + (y : ℂ) * I)).re = A_edge y := by
        rw [Z_right y]; simp [mul_re, add_re, ofReal_re, ofReal_im, I_re, I_im]
      rw [hZre]; ring
    rw [hre, Real.exp_add, Real.exp_add, Real.rpow_def_of_pos (A_edge_pos y), mul_comm (Real.log (A_edge y)) m]
    ring
  calc (1 / (2 * Real.pi)) * ‖∫ y : ℝ, W_win (1 + (y : ℂ) * I) *
        Complex.exp ((m : ℂ) * (D (1 + (y : ℂ) * I) + (ε : ℂ) * psiTilt (1 + (y : ℂ) * I) -
          (x : ℂ) * Z (1 + (y : ℂ) * I)))‖
      ≤ (1 / (2 * Real.pi)) * ∫ y : ℝ, ‖W_win (1 + (y : ℂ) * I) *
        Complex.exp ((m : ℂ) * (D (1 + (y : ℂ) * I) + (ε : ℂ) * psiTilt (1 + (y : ℂ) * I) -
          (x : ℂ) * Z (1 + (y : ℂ) * I)))‖ :=
        mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (by positivity)
    _ = (1 / (2 * Real.pi)) * (Real.exp (-(kappaTilt * ε * m)) *
        ∫ y : ℝ, Real.exp (1 - y ^ 2) * (A_edge y) ^ m * Real.exp (-m * x * A_edge y)) := by rw [heq]
    _ = Real.exp (-(kappaTilt * ε * m)) * (1 / (2 * Real.pi)) *
        ∫ y : ℝ, Real.exp (1 - y ^ 2) * (A_edge y) ^ m * Real.exp (-m * x * A_edge y) := by ring

lemma K_tilt_continuousOn {m ε : ℝ} (hm : 0 ≤ m) : ContinuousOn (K_tilt m ε) (Set.Ici 0) := by
  have hcont_c : ContinuousOn (K_tilt_complex m ε) (Set.Ici 0) := by
    unfold K_tilt_complex
    refine continuousOn_const.mul ?_
    rw [continuousOn_iff_continuous_domRestrict]
    let bound : ℝ → ℝ := fun y => Real.exp (1 + m * (Real.log T - kappaTilt * ε)) * Real.exp (-1 * y ^ 2)
    have hbound_int : Integrable bound volume := (integrable_exp_neg_mul_sq one_pos).const_mul _
    refine continuous_of_dominated
      (F := fun (x : Set.Ici (0 : ℝ)) (y : ℝ) => W_win (1 + (y : ℂ) * I) *
        Complex.exp ((m : ℂ) * (D (1 + (y : ℂ) * I) + (ε : ℂ) * psiTilt (1 + (y : ℂ) * I) -
          ((x.1 : ℝ) : ℂ) * Z (1 + (y : ℂ) * I))))
      (bound := bound) ?_ ?_ hbound_int ?_
    · intro x
      have h := K_tilt_integrand_integrable (m := m) (ε := ε) (x := x.1) (s := 1) hm x.2
        (by linarith [epsMax_pos]) (by linarith [epsMax_pos])
      exact (by simpa using h : Integrable _ volume).aestronglyMeasurable
    · intro x
      filter_upwards with y
      rw [norm_mul, show (1 : ℂ) + (y : ℂ) * I = ((1 : ℝ) : ℂ) + (y : ℂ) * I by simp,
        norm_W_win 1 y, one_pow, Complex.norm_exp, ← Real.exp_add]
      have hre : ((m : ℂ) * (D (1 + (y : ℂ) * I) + (ε : ℂ) * psiTilt (1 + (y : ℂ) * I) -
          ((x.1 : ℝ) : ℂ) * Z (1 + (y : ℂ) * I))).re =
          m * (Real.log (A_edge y) - kappaTilt * ε - x.1 * A_edge y) := by
        simp only [mul_re, add_re, sub_re, ofReal_re, ofReal_im, zero_mul, sub_zero,
          re_D_right y, re_psiTilt_right y]
        have hZre : (Z (1 + (y : ℂ) * I)).re = A_edge y := by
          rw [Z_right y]; simp [mul_re, add_re, ofReal_re, ofReal_im, I_re, I_im]
        rw [hZre]; ring
      have h1 : ((1 : ℝ) : ℂ) + (y : ℂ) * I = 1 + (y : ℂ) * I := by simp
      rw [h1, hre]
      simp only [bound, ← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have hlog : Real.log (A_edge y) ≤ Real.log T := Real.log_le_log (A_edge_pos y) (A_edge_le_T y)
      have hxa : 0 ≤ x.1 * A_edge y := mul_nonneg x.2 (A_edge_pos y).le
      have := mul_le_mul_of_nonneg_left (show Real.log (A_edge y) - kappaTilt * ε - x.1 * A_edge y ≤
          Real.log T - kappaTilt * ε by linarith) hm
      linarith
    · filter_upwards with y
      refine continuous_const.mul (Complex.continuous_exp.comp (continuous_const.mul
        (continuous_const.sub ((Complex.continuous_ofReal.comp continuous_subtype_val).mul continuous_const))))
  exact Complex.continuous_re.continuousOn.comp hcont_c (Set.mapsTo_univ _ _)

/-! ### 3. Shifted tilted crossing identity (eqs. (64)–(65)) -/

/-- Shifted tilted crossing bound (eqs. (64)–(65)): for any `NormalizedCrossingPair m q` and
`0 ≤ ε ≤ epsMax`, `K_{m,ε}` is `P.ν`-integrable and
`|∫ K_{m,ε}(x) dν(x)| ≤ C_win exp(-κ ε m) + (1/(2π)) ∫ exp(ε² - y²) exp(m (Re D(1+ε-iy) + ε Re ψ(-ε+iy))) |f(Z(1+ε-iy))| dy`. -/
theorem NormalizedCrossingPair.tilted_crossing_bound {m q ε : ℝ}
    (P : NormalizedCrossingPair m q) (hε0 : 0 ≤ ε) (hε : ε ≤ epsMax) :
    Integrable (fun x : ℝ => K_tilt m ε x) P.ν ∧
    |∫ x : ℝ, K_tilt m ε x ∂P.ν| ≤
      C_win * Real.exp (-(kappaTilt * ε * m)) +
      (1 / (2 * Real.pi)) * ∫ y : ℝ, Real.exp (ε ^ 2 - y ^ 2) *
        Real.exp (m * ((D (((1 + ε : ℝ) : ℂ) - (y : ℂ) * I)).re +
          ε * (psiTilt (((-ε : ℝ) : ℂ) + (y : ℂ) * I)).re)) *
        ‖laplaceComplex m P.μ (Z (((1 + ε : ℝ) : ℂ) - (y : ℂ) * I))‖ := by
  have : SigmaFinite P.ν := P.toCrossingPair.sigmaFinite_ν
  -- Step 1: Joint integrability of `F (y, x)` on `volume × P.ν` (same as `scaled_crossing_integral` with `C = 1`):
  let F : ℝ × ℝ → ℂ := fun p =>
    W_win (1 + (p.1 : ℂ) * I) *
      Complex.exp ((m : ℂ) * (D (1 + (p.1 : ℂ) * I) + (ε : ℂ) * psiTilt (1 + (p.1 : ℂ) * I) -
        (p.2 : ℂ) * Z (1 + (p.1 : ℂ) * I)))
  have hF_norm : ∀ y x : ℝ, ‖F (y, x)‖ =
      Real.exp (-(kappaTilt * ε * m)) * Real.exp (1 - y ^ 2) * (A_edge y) ^ m *
        Real.exp (-(m * A_edge y * x)) := by
    intro y x
    simp only [F, norm_mul, show (1 : ℂ) + (y : ℂ) * I = ((1 : ℝ) : ℂ) + (y : ℂ) * I by simp,
      norm_W_win 1 y, one_pow, Complex.norm_exp]
    have hre : ((m : ℂ) * (D (((1 : ℝ) : ℂ) + (y : ℂ) * I) + (ε : ℂ) * psiTilt (((1 : ℝ) : ℂ) + (y : ℂ) * I) -
        (x : ℂ) * Z (((1 : ℝ) : ℂ) + (y : ℂ) * I))).re =
        -(kappaTilt * ε * m) + (m * Real.log (A_edge y) + -(m * A_edge y * x)) := by
      have h1 : ((1 : ℝ) : ℂ) + (y : ℂ) * I = 1 + (y : ℂ) * I := by simp
      rw [h1]
      simp only [mul_re, add_re, sub_re, ofReal_re, ofReal_im, zero_mul, sub_zero,
        re_D_right y, re_psiTilt_right y]
      have hZre : (Z (1 + (y : ℂ) * I)).re = A_edge y := by
        rw [Z_right y]; simp [mul_re, add_re, ofReal_re, ofReal_im, I_re, I_im]
      rw [hZre]; ring
    rw [hre, Real.exp_add, Real.exp_add, Real.rpow_def_of_pos (A_edge_pos y), mul_comm (Real.log (A_edge y)) m]
    ring
  have hF_cont : Continuous F := by
    have hline : Continuous (fun p : ℝ × ℝ => (1 : ℂ) + (p.1 : ℂ) * I) :=
      continuous_const.add ((Complex.continuous_ofReal.comp continuous_fst).mul continuous_const)
    have hD_c : Continuous (fun p : ℝ × ℝ => D (1 + (p.1 : ℂ) * I)) :=
      continuous_iff_continuousAt.mpr fun p =>
        (D_differentiableOn.differentiableAt (isOpen_U_strip.mem_nhds (by simp [U_strip]))).continuousAt.comp
          (f := fun q : ℝ × ℝ => (1 : ℂ) + (q.1 : ℂ) * I) hline.continuousAt
    have hpsi_c : Continuous (fun p : ℝ × ℝ => psiTilt (1 + (p.1 : ℂ) * I)) :=
      continuous_iff_continuousAt.mpr fun p => by
        have hopen : IsOpen {w : ℂ | -2 * deltaTilt < w.re ∧ w.re < 2 - 2 * deltaTilt} :=
          (isOpen_lt continuous_const Complex.continuous_re).inter
            (isOpen_lt Complex.continuous_re continuous_const)
        have hmem : (1 : ℂ) + (p.1 : ℂ) * I ∈ {w : ℂ | -2 * deltaTilt < w.re ∧ w.re < 2 - 2 * deltaTilt} := by
          constructor <;> simp <;> linarith [deltaTilt_pos, deltaTilt_le_eighth]
        exact (psiTilt_differentiableOn.differentiableAt (hopen.mem_nhds hmem)).continuousAt.comp
          (f := fun q : ℝ × ℝ => (1 : ℂ) + (q.1 : ℂ) * I) hline.continuousAt
    have hZ_c : Continuous (fun p : ℝ × ℝ => Z (1 + (p.1 : ℂ) * I)) :=
      continuous_iff_continuousAt.mpr fun p =>
        (Z_differentiableAt (by simp [U_strip])).continuousAt.comp
          (f := fun q : ℝ × ℝ => (1 : ℂ) + (q.1 : ℂ) * I) hline.continuousAt
    exact (W_win_differentiable.continuous.comp hline).mul
      (Complex.continuous_exp.comp (continuous_const.mul ((hD_c.add (continuous_const.mul hpsi_c)).sub
        ((Complex.continuous_ofReal.comp continuous_snd).mul hZ_c))))
  have hF_int : Integrable F (volume.prod P.ν) := by
    rw [integrable_prod_iff hF_cont.aestronglyMeasurable]
    refine ⟨Eventually.of_forall fun y => ?_, ?_⟩
    · have hA : 0 < A_edge y := A_edge_pos y
      refine ((P.hν_int (A_edge y) hA).const_mul
          (Real.exp (-(kappaTilt * ε * m)) * Real.exp (1 - y ^ 2) * (A_edge y) ^ m)).mono'
        (hF_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
        (Eventually.of_forall fun x => by rw [hF_norm y x])
    · have hG_bd : ∀ y : ℝ, (∫ x : ℝ, ‖F (y, x)‖ ∂P.ν) ≤
          Real.exp (-(kappaTilt * ε * m)) * Real.exp 1 * (1 + T ^ m) * Real.exp (-1 * y ^ 2) := by
        intro y
        have hA : 0 < A_edge y := A_edge_pos y
        simp_rw [hF_norm y]
        rw [integral_const_mul]
        have hcross := P.hcross (A_edge y) hA
        have hf_bd : laplaceReal m P.μ (1 / A_edge y) ≤ (A_edge y) ^ m := by
          have h := P.f_le_rpow (one_div_pos.mpr hA)
          have hrhs : (1 / A_edge y) ^ (-m) = (A_edge y) ^ m := by
            rw [one_div, Real.inv_rpow hA.le, Real.rpow_neg hA.le, inv_inv]
          exact h.trans_eq hrhs
        have hA_pow : (A_edge y) ^ m * laplaceReal m P.ν (A_edge y) = 1 + laplaceReal m P.μ (1 / A_edge y) := by
          rw [hcross, ← mul_assoc, ← Real.rpow_add hA, add_neg_cancel, Real.rpow_zero, one_mul]
        have hA_le_T : (A_edge y) ^ m ≤ T ^ m :=
          Real.rpow_le_rpow hA.le (A_edge_le_T y) P.hm.le
        have hrew : Real.exp (-(kappaTilt * ε * m)) * Real.exp (1 - y ^ 2) * (A_edge y) ^ m *
            laplaceReal m P.ν (A_edge y) =
            Real.exp (-(kappaTilt * ε * m)) * Real.exp 1 *
              ((A_edge y) ^ m * laplaceReal m P.ν (A_edge y)) * Real.exp (-1 * y ^ 2) := by
          rw [show Real.exp (1 - y ^ 2) = Real.exp 1 * Real.exp (-1 * y ^ 2) by
            rw [← Real.exp_add]; congr 1; ring]
          ring
        change Real.exp (-(kappaTilt * ε * m)) * Real.exp (1 - y ^ 2) * (A_edge y) ^ m *
            laplaceReal m P.ν (A_edge y) ≤ _
        rw [hrew, hA_pow]
        have h1T : 1 + laplaceReal m P.μ (1 / A_edge y) ≤ 1 + T ^ m := by linarith
        have hmul1 := mul_le_mul_of_nonneg_left h1T
          (mul_nonneg (Real.exp_pos (-(kappaTilt * ε * m))).le (Real.exp_pos 1).le)
        exact mul_le_mul_of_nonneg_right hmul1 (Real.exp_pos _).le
      have hmeas : AEStronglyMeasurable (fun y : ℝ => ∫ x : ℝ, ‖F (y, x)‖ ∂P.ν) volume :=
        (hF_cont.norm.aestronglyMeasurable).integral_prod_right'
      refine ((integrable_exp_neg_mul_sq one_pos).const_mul
          (Real.exp (-(kappaTilt * ε * m)) * Real.exp 1 * (1 + T ^ m))).mono' hmeas
        (Eventually.of_forall fun y => ?_)
      rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
      exact hG_bd y
  -- Step 2: Fubini swap + integrability of `K_tilt m ε` wrt `P.ν`:
  have hF_swap : Integrable (fun p : ℝ × ℝ => F (p.2, p.1)) (P.ν.prod volume) := hF_int.swap
  have hK_int_c : Integrable (fun x : ℝ => K_tilt_complex m ε x) P.ν := by
    unfold K_tilt_complex
    exact (hF_swap.integral_prod_left).const_mul _
  have hK_int : Integrable (fun x : ℝ => K_tilt m ε x) P.ν :=
    Complex.reCLM.integrable_comp hK_int_c
  refine ⟨hK_int, ?_⟩
  have hre_int : (∫ x : ℝ, K_tilt m ε x ∂P.ν) = (∫ x : ℝ, K_tilt_complex m ε x ∂P.ν).re := by
    exact Complex.reCLM.integral_comp_comm hK_int_c
  have hswap_eq : (∫ x : ℝ, K_tilt_complex m ε x ∂P.ν) =
      ((1 / (2 * Real.pi) : ℝ) : ℂ) *
        ∫ y : ℝ, W_win (1 + (y : ℂ) * I) *
          Complex.exp ((m : ℂ) * (D (1 + (y : ℂ) * I) + (ε : ℂ) * psiTilt (1 + (y : ℂ) * I))) *
          laplaceComplex m P.ν (Z (1 + (y : ℂ) * I)) := by
    unfold K_tilt_complex
    rw [integral_const_mul, MeasureTheory.integral_integral_swap hF_swap]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    have hfac : ∀ x : ℝ, F (y, x) =
        (W_win (1 + (y : ℂ) * I) *
          Complex.exp ((m : ℂ) * (D (1 + (y : ℂ) * I) + (ε : ℂ) * psiTilt (1 + (y : ℂ) * I)))) *
          Complex.exp (-(m : ℂ) * Z (1 + (y : ℂ) * I) * (x : ℂ)) := fun x => by
      dsimp only [F]
      rw [mul_assoc, ← Complex.exp_add]; congr 2; ring
    change (∫ x : ℝ, F (y, x) ∂P.ν) = _
    simp_rw [hfac]
    rw [integral_const_mul]; rfl
  -- Step 3: Substitute crossing identity `G(Z(w)) = Z(w)^(-m) (1 + f(Z(1 - w)))` and split into `g1 + g2`:
  let g1 : ℂ → ℂ := fun w => W_win w * Complex.exp ((m : ℂ) * (D (1 - w) + (ε : ℂ) * psiTilt w))
  let g2 : ℂ → ℂ := fun w =>
    W_win w * Complex.exp ((m : ℂ) * (D (1 - w) + (ε : ℂ) * psiTilt w)) * laplaceComplex m P.μ (Z (1 - w))
  have hpoint_split : ∀ y : ℝ,
      W_win (1 + (y : ℂ) * I) *
        Complex.exp ((m : ℂ) * (D (1 + (y : ℂ) * I) + (ε : ℂ) * psiTilt (1 + (y : ℂ) * I))) *
        laplaceComplex m P.ν (Z (1 + (y : ℂ) * I)) =
      g1 (1 + (y : ℂ) * I) + g2 (1 + (y : ℂ) * I) := by
    intro y
    set w : ℂ := 1 + (y : ℂ) * I
    have hw_re1 : -epsMax ≤ w.re := by simp [w]; linarith [epsMax_pos]
    have hw_re2 : w.re ≤ 1 + epsMax := by simp [w]; linarith [epsMax_pos]
    have hZpos : 0 < (Z w).re := re_Z_pos_epsMax hw_re1 hw_re2
    have hlog := D_sub_D_one_sub_epsMax hw_re1 hw_re2
    have hcr := P.toCrossingPair.laplaceComplex_cross hZpos
    have hZinv : (1 : ℂ) / Z w = Z (1 - w) := by rw [one_div, Z_recip w]
    rw [hZinv] at hcr
    have hexp_mul := exp_m_D_mul_Z_div_cpow (m := m) (C := 1) one_pos hZpos hlog
    simp only [div_one, Real.one_rpow, Complex.ofReal_one, one_mul] at hexp_mul
    dsimp only [g1, g2]
    have hadd : Complex.exp ((m : ℂ) * (D w + (ε : ℂ) * psiTilt w)) =
        Complex.exp ((m : ℂ) * D w) * Complex.exp ((m : ℂ) * ((ε : ℂ) * psiTilt w)) := by
      rw [← Complex.exp_add]; congr 1; ring
    have hadd2 : Complex.exp ((m : ℂ) * (D (1 - w) + (ε : ℂ) * psiTilt w)) =
        Complex.exp ((m : ℂ) * D (1 - w)) * Complex.exp ((m : ℂ) * ((ε : ℂ) * psiTilt w)) := by
      rw [← Complex.exp_add]; congr 1; ring
    rw [hcr, hadd, hadd2]
    calc W_win w * (Complex.exp ((m : ℂ) * D w) * Complex.exp ((m : ℂ) * ((ε : ℂ) * psiTilt w))) *
          (Z w ^ (-(m : ℂ)) * (1 + laplaceComplex m P.μ (Z (1 - w))))
        = W_win w * ((Complex.exp ((m : ℂ) * D w) * Z w ^ (-(m : ℂ))) *
            Complex.exp ((m : ℂ) * ((ε : ℂ) * psiTilt w))) * (1 + laplaceComplex m P.μ (Z (1 - w))) := by ring
      _ = W_win w * (Complex.exp ((m : ℂ) * D (1 - w)) * Complex.exp ((m : ℂ) * ((ε : ℂ) * psiTilt w))) *
            (1 + laplaceComplex m P.μ (Z (1 - w))) := by rw [hexp_mul]
      _ = W_win w * (Complex.exp ((m : ℂ) * D (1 - w)) * Complex.exp ((m : ℂ) * ((ε : ℂ) * psiTilt w))) +
          W_win w * (Complex.exp ((m : ℂ) * D (1 - w)) * Complex.exp ((m : ℂ) * ((ε : ℂ) * psiTilt w))) *
            laplaceComplex m P.μ (Z (1 - w)) := by ring
  -- Step 4: Shift `g2` vertically from `Re w = 1` to `Re w = -ε`:
  have hg1_int : Integrable (fun y : ℝ => g1 (1 + (y : ℂ) * I)) volume := by
    have hcont : Continuous (fun y : ℝ => g1 (1 + (y : ℂ) * I)) := by
      have hline : Continuous (fun y : ℝ => (1 : ℂ) + (y : ℂ) * I) :=
        continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
      have h1m : Continuous (fun y : ℝ => (1 : ℂ) - ((1 : ℂ) + (y : ℂ) * I)) :=
        continuous_const.sub hline
      have hD_c : Continuous (fun y : ℝ => D (1 - ((1 : ℂ) + (y : ℂ) * I))) :=
        continuous_iff_continuousAt.mpr fun y =>
          (D_differentiableOn.differentiableAt (isOpen_U_strip.mem_nhds (by simp [U_strip]))).continuousAt.comp
            (f := fun t : ℝ => (1 : ℂ) - ((1 : ℂ) + (t : ℂ) * I)) h1m.continuousAt
      have hpsi_c : Continuous (fun y : ℝ => psiTilt (1 + (y : ℂ) * I)) :=
        continuous_iff_continuousAt.mpr fun y => by
          have hopen : IsOpen {w : ℂ | -2 * deltaTilt < w.re ∧ w.re < 2 - 2 * deltaTilt} :=
            (isOpen_lt continuous_const Complex.continuous_re).inter
              (isOpen_lt Complex.continuous_re continuous_const)
          exact (psiTilt_differentiableOn.differentiableAt
            (hopen.mem_nhds ⟨by simp; linarith [deltaTilt_pos], by simp; linarith [deltaTilt_le_eighth]⟩)).continuousAt.comp
            (f := fun t : ℝ => (1 : ℂ) + (t : ℂ) * I) hline.continuousAt
      exact (W_win_differentiable.continuous.comp hline).mul
        (Complex.continuous_exp.comp (continuous_const.mul (hD_c.add (continuous_const.mul hpsi_c))))
    refine ((integrable_exp_neg_mul_sq one_pos).const_mul (Real.exp (1 - kappaTilt * ε * m))).mono'
      hcont.aestronglyMeasurable (Eventually.of_forall fun y => ?_)
    dsimp only [g1]
    rw [norm_mul, show (1 : ℂ) + (y : ℂ) * I = ((1 : ℝ) : ℂ) + (y : ℂ) * I by simp,
      norm_W_win 1 y, one_pow, Complex.norm_exp, ← Real.exp_add, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have h1my : (1 : ℂ) - (((1 : ℝ) : ℂ) + (y : ℂ) * I) = ((-y : ℝ) : ℂ) * I := by push_cast; ring
    have hDre : (D (((-y : ℝ) : ℂ) * I)).re = -(1 / 2 : ℝ) * Real.log (1 + y ^ 2) := by
      have h := re_D_left (-y); rwa [neg_sq] at h
    have hDle0 : (D (((-y : ℝ) : ℂ) * I)).re ≤ 0 := by
      rw [hDre]; have : 0 ≤ Real.log (1 + y ^ 2) := Real.log_nonneg (by linarith [sq_nonneg y]); linarith
    have hre : ((m : ℂ) * (D (1 - (((1 : ℝ) : ℂ) + (y : ℂ) * I)) +
        (ε : ℂ) * psiTilt (((1 : ℝ) : ℂ) + (y : ℂ) * I))).re =
        m * (D (((-y : ℝ) : ℂ) * I)).re - kappaTilt * ε * m := by
      rw [h1my]
      have h1 : ((1 : ℝ) : ℂ) + (y : ℂ) * I = 1 + (y : ℂ) * I := by simp
      rw [h1]; simp only [mul_re, add_re, ofReal_re, ofReal_im, zero_mul, sub_zero, re_psiTilt_right y]; ring
    rw [hre]
    nlinarith [P.hm]
  have hg2_diff : DifferentiableOn ℂ g2 (Set.Icc (-ε) 1 ×ℂ Set.univ) := by
    intro w hw
    have hw_lo : -epsMax ≤ w.re := by linarith [hw.1.1]
    have hw_hi : w.re ≤ 1 + epsMax := by linarith [hw.1.2, epsMax_pos]
    have h1w_lo : -epsMax ≤ (1 - w).re := by simp; linarith [hw.1.2, epsMax_pos]
    have h1w_hi : (1 - w).re ≤ 1 + epsMax := by simp; linarith [hw.1.1]
    have h1wU : 1 - w ∈ U_strip := ⟨by simp; linarith [hw.1.2], by simp; linarith [hw.1.1, epsMax_le_eighth]⟩
    have hopenPsi : IsOpen {z : ℂ | -2 * deltaTilt < z.re ∧ z.re < 2 - 2 * deltaTilt} :=
      (isOpen_lt continuous_const Complex.continuous_re).inter
        (isOpen_lt Complex.continuous_re continuous_const)
    have hwPsi : w ∈ {z : ℂ | -2 * deltaTilt < z.re ∧ z.re < 2 - 2 * deltaTilt} :=
      ⟨by linarith [epsMax_le_deltaTilt, deltaTilt_pos],
       by linarith [epsMax_le_deltaTilt, deltaTilt_le_eighth]⟩
    have hD1 : DifferentiableAt ℂ (fun z : ℂ => D (1 - z)) w :=
      (D_differentiableOn.differentiableAt (isOpen_U_strip.mem_nhds h1wU)).comp w
        ((differentiableAt_const (1 : ℂ)).sub differentiableAt_id)
    have hpsi_d : DifferentiableAt ℂ psiTilt w := psiTilt_differentiableOn.differentiableAt (hopenPsi.mem_nhds hwPsi)
    have hZ1 : DifferentiableAt ℂ (fun z : ℂ => Z (1 - z)) w :=
      (Z_differentiableAt h1wU).comp w ((differentiableAt_const (1 : ℂ)).sub differentiableAt_id)
    have hf_d : DifferentiableAt ℂ (fun z : ℂ => laplaceComplex m P.μ (Z (1 - z))) w := by
      have hopenR : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
      have hZpos := re_Z_pos_epsMax h1w_lo h1w_hi
      have hlap := P.toCrossingPair.differentiableOn_laplaceComplex_μ.differentiableAt (hopenR.mem_nhds hZpos)
      exact DifferentiableAt.comp (g := laplaceComplex m P.μ) (f := fun z : ℂ => Z (1 - z)) w hlap hZ1
    exact ((W_win_differentiable.differentiableAt.mul
      (Complex.differentiable_exp.differentiableAt.comp _
        ((differentiableAt_const _).mul (hD1.add ((differentiableAt_const _).mul hpsi_d))))).mul hf_d).differentiableWithinAt
  rcases re_D_diff_right_bdd with ⟨C_D, _, hCD⟩
  have hg2_cap : ∀ u ∈ Set.Icc (-ε) 1, ∀ y : ℝ, 2 ≤ |y| →
      ‖g2 ((u : ℂ) + (y : ℂ) * I)‖ ≤
        (Real.exp (1 + m * (Real.log T + C_D + ε * M_psi)) * (4 : ℝ) ^ m) * (|y| ^ m * Real.exp (-(y ^ 2))) := by
    intro u hu y hy
    have h1mu : (1 : ℂ) - ((u : ℂ) + (y : ℂ) * I) = ((1 - u : ℝ) : ℂ) + ((-y : ℝ) : ℂ) * I := by
      push_cast; ring
    dsimp only [g2]
    rw [norm_mul, norm_mul, norm_W_win, Complex.norm_exp, h1mu]
    have hre_exp : ((m : ℂ) * (D (((1 - u : ℝ) : ℂ) + ((-y : ℝ) : ℂ) * I) +
        (ε : ℂ) * psiTilt ((u : ℂ) + (y : ℂ) * I))).re =
        m * ((D (((1 - u : ℝ) : ℂ) + ((-y : ℝ) : ℂ) * I)).re +
          ε * (psiTilt ((u : ℂ) + (y : ℂ) * I)).re) := by
      simp [mul_re, add_re, ofReal_re, ofReal_im]
    rw [hre_exp]
    have hu2 : u ^ 2 ≤ 1 := by nlinarith [hu.1, hu.2, epsMax_le_eighth]
    have hDle : (D (((1 - u : ℝ) : ℂ) + ((-y : ℝ) : ℂ) * I)).re ≤ Real.log T + C_D := by
      have h1 := (abs_le.mp (hCD (1 - u) (-y) (by linarith [hu.2]) (by linarith [hu.1, epsMax_le_eighth]))).2
      have h2 : Real.log (A_edge (-y)) ≤ Real.log T := Real.log_le_log (A_edge_pos _) (A_edge_le_T _)
      linarith
    have hpsi_le : (psiTilt ((u : ℂ) + (y : ℂ) * I)).re ≤ M_psi :=
      (Complex.re_le_norm _).trans (norm_psiTilt_le
        (by simp; linarith [hu.1, epsMax_le_deltaTilt])
        (by simp; linarith [hu.2, deltaTilt_pos])).1
    have hZ_ge : 1 / (4 * |y|) ≤ (Z (((1 - u : ℝ) : ℂ) + ((-y : ℝ) : ℂ) * I)).re := by
      have h := re_Z_vert_ge (s := 1 - u) (y := -y) (by linarith [hu.2]) (by linarith [hu.1, epsMax_le_eighth])
        (by rwa [abs_neg])
      rwa [abs_neg] at h
    have hy_pos : 0 < |y| := by linarith
    have h4y_pos : 0 < 1 / (4 * |y|) := by positivity
    have hf_le : ‖laplaceComplex m P.μ (Z (((1 - u : ℝ) : ℂ) + ((-y : ℝ) : ℂ) * I))‖ ≤ 4 ^ m * |y| ^ m := by
      have hf1 := (P.toCrossingPair.norm_laplaceComplex_μ_le (lt_of_lt_of_le h4y_pos hZ_ge)).trans
        (P.f_le_rpow (lt_of_lt_of_le h4y_pos hZ_ge))
      have hpow_le : ((Z (((1 - u : ℝ) : ℂ) + ((-y : ℝ) : ℂ) * I)).re) ^ (-m) ≤ (1 / (4 * |y|)) ^ (-m) := by
        rw [Real.rpow_neg (lt_of_lt_of_le h4y_pos hZ_ge).le, Real.rpow_neg h4y_pos.le]
        exact inv_anti₀ (Real.rpow_pos_of_pos h4y_pos m) (Real.rpow_le_rpow h4y_pos.le hZ_ge P.hm.le)
      have hpow_eq : (1 / (4 * |y|)) ^ (-m) = 4 ^ m * |y| ^ m := by
        rw [one_div, Real.inv_rpow (by positivity), Real.rpow_neg (by positivity), inv_inv,
          Real.mul_rpow (by norm_num) hy_pos.le]
      exact (hf1.trans hpow_le).trans_eq hpow_eq
    have hexp_le : Real.exp (u ^ 2 - y ^ 2) *
        Real.exp (m * ((D (((1 - u : ℝ) : ℂ) + ((-y : ℝ) : ℂ) * I)).re +
          ε * (psiTilt ((u : ℂ) + (y : ℂ) * I)).re)) ≤
        Real.exp (1 + m * (Real.log T + C_D + ε * M_psi)) * Real.exp (-(y ^ 2)) := by
      rw [← Real.exp_add, ← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have h1 : (D (((1 - u : ℝ) : ℂ) + ((-y : ℝ) : ℂ) * I)).re +
          ε * (psiTilt ((u : ℂ) + (y : ℂ) * I)).re ≤ Real.log T + C_D + ε * M_psi := by nlinarith
      nlinarith [P.hm]
    calc Real.exp (u ^ 2 - y ^ 2) *
          Real.exp (m * ((D (((1 - u : ℝ) : ℂ) + ((-y : ℝ) : ℂ) * I)).re +
            ε * (psiTilt ((u : ℂ) + (y : ℂ) * I)).re)) *
          ‖laplaceComplex m P.μ (Z (((1 - u : ℝ) : ℂ) + ((-y : ℝ) : ℂ) * I))‖
        ≤ (Real.exp (1 + m * (Real.log T + C_D + ε * M_psi)) * Real.exp (-(y ^ 2))) * (4 ^ m * |y| ^ m) :=
          mul_le_mul hexp_le hf_le (norm_nonneg _) (by positivity)
      _ = (Real.exp (1 + m * (Real.log T + C_D + ε * M_psi)) * 4 ^ m) * (|y| ^ m * Real.exp (-(y ^ 2))) := by ring
  have hg2_int_line : ∀ u ∈ Set.Icc (-ε) 1, Integrable (fun y : ℝ => g2 ((u : ℂ) + (y : ℂ) * I)) volume := by
    intro u hu
    have hcont : Continuous (fun y : ℝ => g2 ((u : ℂ) + (y : ℂ) * I)) :=
      hg2_diff.continuousOn.comp_continuous
        (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)) (fun y => ⟨by simpa using hu, trivial⟩)
    rcases (isCompact_Icc (a := (-2 : ℝ)) (b := 2)).exists_bound_of_continuousOn hcont.continuousOn with ⟨M_loc, hM_loc⟩
    let C_big := max (max M_loc 0 * Real.exp 4) (Real.exp (1 + m * (Real.log T + C_D + ε * M_psi)) * 4 ^ m)
    refine ((integrable_exp_neg_sq_mul_one_add_sq_rpow (m := m / 2) (by have := P.hm; positivity)).const_mul C_big).mono'
      hcont.aestronglyMeasurable (Eventually.of_forall fun y => ?_)
    by_cases hy : 2 ≤ |y|
    · have h1 := hg2_cap u hu y hy
      have hpow : |y| ^ m ≤ (1 + y ^ 2) ^ (m / 2) := by
        have hsq : |y| ^ 2 ≤ 1 + y ^ 2 := by rw [sq_abs]; linarith
        have h := Real.rpow_le_rpow (sq_nonneg |y|) hsq (by have := P.hm; positivity : 0 ≤ m / 2)
        rw [← Real.rpow_two |y|, ← Real.rpow_mul (abs_nonneg y), show (2 : ℝ) * (m / 2) = m by ring] at h
        exact h
      have hC1 : Real.exp (1 + m * (Real.log T + C_D + ε * M_psi)) * 4 ^ m ≤ C_big := le_max_right _ _
      calc ‖g2 ((u : ℂ) + (y : ℂ) * I)‖
          ≤ (Real.exp (1 + m * (Real.log T + C_D + ε * M_psi)) * 4 ^ m) * (|y| ^ m * Real.exp (-(y ^ 2))) := h1
        _ ≤ C_big * ((1 + y ^ 2) ^ (m / 2) * Real.exp (-(y ^ 2))) :=
            mul_le_mul hC1 (mul_le_mul_of_nonneg_right hpow (Real.exp_pos _).le) (by positivity)
              (le_trans (by positivity) hC1)
        _ = C_big * (Real.exp (-(y ^ 2)) * (1 + y ^ 2) ^ (m / 2)) := by ring
    · push Not at hy
      have hloc : ‖g2 ((u : ℂ) + (y : ℂ) * I)‖ ≤ max M_loc 0 :=
        (hM_loc y (abs_le.mp hy.le)).trans (le_max_left _ _)
      have hy2 : y ^ 2 ≤ 4 := by rw [← sq_abs y]; nlinarith [abs_nonneg y]
      have hexp1 : 1 ≤ Real.exp 4 * Real.exp (-(y ^ 2)) := by
        rw [← Real.exp_add]; exact Real.one_le_exp (by linarith)
      have hpow1 : 1 ≤ (1 + y ^ 2) ^ (m / 2) :=
        Real.one_le_rpow (by linarith [sq_nonneg y]) (by have := P.hm; positivity)
      have hC0 : max M_loc 0 * Real.exp 4 ≤ C_big := le_max_left _ _
      calc ‖g2 ((u : ℂ) + (y : ℂ) * I)‖ ≤ max M_loc 0 * 1 := by linarith
        _ ≤ max M_loc 0 * (Real.exp 4 * Real.exp (-(y ^ 2))) :=
            mul_le_mul_of_nonneg_left hexp1 (le_max_right _ _)
        _ = (max M_loc 0 * Real.exp 4) * Real.exp (-(y ^ 2)) := by ring
        _ ≤ C_big * (Real.exp (-(y ^ 2)) * (1 + y ^ 2) ^ (m / 2)) := by
            have h1 : Real.exp (-(y ^ 2)) ≤ Real.exp (-(y ^ 2)) * (1 + y ^ 2) ^ (m / 2) := by
              nlinarith [Real.exp_pos (-(y ^ 2))]
            exact mul_le_mul hC0 h1 (Real.exp_pos _).le (le_trans (by positivity) hC0)
  have hshift_g2 : (∫ y : ℝ, g2 ((1 : ℝ) + (y : ℂ) * I)) = ∫ y : ℝ, g2 (((-ε : ℝ) : ℂ) + (y : ℂ) * I) := by
    have hlim : Tendsto (fun Y : ℝ =>
        (Real.exp (1 + m * (Real.log T + C_D + ε * M_psi)) * 4 ^ m) * (Y ^ m * Real.exp (-(Y ^ 2))) * |1 - -ε|)
        atTop (𝓝 0) := by
      simpa using ((tendsto_rpow_mul_exp_neg_sq_atTop m).const_mul _).mul_const |1 - -ε|
    refine vertical_shift_strip (by linarith : -ε ≤ 1) hg2_diff
      (hg2_int_line (-ε) ⟨le_rfl, by linarith⟩) (hg2_int_line 1 ⟨by linarith, le_rfl⟩) ?_ ?_
    · refine squeeze_zero_norm' ?_ hlim
      filter_upwards [eventually_ge_atTop (2 : ℝ)] with Y hY
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun u hu => ?_
      rw [Set.uIoc_of_le (by linarith)] at hu
      have h1 := hg2_cap u ⟨hu.1.le, hu.2⟩ Y (by rw [abs_of_pos (by linarith)]; exact hY)
      rwa [abs_of_pos (by linarith)] at h1
    · refine squeeze_zero_norm' ?_ hlim
      filter_upwards [eventually_ge_atTop (2 : ℝ)] with Y hY
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun u hu => ?_
      rw [Set.uIoc_of_le (by linarith)] at hu
      have h1 := hg2_cap u ⟨hu.1.le, hu.2⟩ (-Y) (by rw [abs_neg, abs_of_pos (by linarith)]; exact hY)
      rwa [abs_neg, abs_of_pos (by linarith), neg_sq] at h1
  -- Step 5: Combine Term 1 bound (`C_win * exp(-κ ε m)`) and shifted Term 2 norm bound!
  have hB1 : (1 / (2 * Real.pi)) * ‖∫ y : ℝ, g1 (1 + (y : ℂ) * I)‖ ≤ C_win * Real.exp (-(kappaTilt * ε * m)) := by
    have hint_rhs : Integrable (fun y : ℝ => Real.exp (-(kappaTilt * ε * m)) * Real.exp (1 - y ^ 2)) volume := by
      have h1 : (fun y : ℝ => Real.exp (-(kappaTilt * ε * m)) * Real.exp (1 - y ^ 2)) =
          fun y : ℝ => (Real.exp (-(kappaTilt * ε * m)) * Real.exp 1) * Real.exp (-1 * y ^ 2) := by
        ext y; rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
      rw [h1]; exact (integrable_exp_neg_mul_sq one_pos).const_mul _
    have hnorm_g1 : ∀ y : ℝ, ‖g1 (1 + (y : ℂ) * I)‖ ≤ Real.exp (-(kappaTilt * ε * m)) * Real.exp (1 - y ^ 2) := by
      intro y
      dsimp only [g1]
      rw [norm_mul, show (1 : ℂ) + (y : ℂ) * I = ((1 : ℝ) : ℂ) + (y : ℂ) * I by simp,
        norm_W_win 1 y, one_pow, Complex.norm_exp, ← Real.exp_add, ← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have h1my : (1 : ℂ) - (((1 : ℝ) : ℂ) + (y : ℂ) * I) = ((-y : ℝ) : ℂ) * I := by push_cast; ring
      have hDre : (D (((-y : ℝ) : ℂ) * I)).re ≤ 0 := by
        have h := re_D_left (-y); rw [neg_sq] at h; rw [h]
        have : 0 ≤ Real.log (1 + y ^ 2) := Real.log_nonneg (by linarith [sq_nonneg y]); linarith
      have hre : ((m : ℂ) * (D (1 - (((1 : ℝ) : ℂ) + (y : ℂ) * I)) +
          (ε : ℂ) * psiTilt (((1 : ℝ) : ℂ) + (y : ℂ) * I))).re =
          m * (D (((-y : ℝ) : ℂ) * I)).re - kappaTilt * ε * m := by
        rw [h1my]
        have h1 : ((1 : ℝ) : ℂ) + (y : ℂ) * I = 1 + (y : ℂ) * I := by simp
        rw [h1]; simp only [mul_re, add_re, ofReal_re, ofReal_im, zero_mul, sub_zero, re_psiTilt_right y]; ring
      rw [hre]; nlinarith [P.hm]
    calc (1 / (2 * Real.pi)) * ‖∫ y : ℝ, g1 (1 + (y : ℂ) * I)‖
        ≤ (1 / (2 * Real.pi)) * ∫ y : ℝ, ‖g1 (1 + (y : ℂ) * I)‖ :=
          mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (by positivity)
      _ ≤ (1 / (2 * Real.pi)) * ∫ y : ℝ, Real.exp (-(kappaTilt * ε * m)) * Real.exp (1 - y ^ 2) :=
          mul_le_mul_of_nonneg_left (integral_mono hg1_int.norm hint_rhs hnorm_g1) (by positivity)
      _ = Real.exp (-(kappaTilt * ε * m)) * ((1 / (2 * Real.pi)) * ∫ y : ℝ, Real.exp (1 - y ^ 2)) := by
          rw [integral_const_mul]; ring
      _ = C_win * Real.exp (-(kappaTilt * ε * m)) := by rw [integral_exp_one_sub_sq]; ring
  have hB2_eq : ∀ y : ℝ, ‖g2 (((-ε : ℝ) : ℂ) + (y : ℂ) * I)‖ =
      Real.exp (ε ^ 2 - y ^ 2) *
        Real.exp (m * ((D (((1 + ε : ℝ) : ℂ) - (y : ℂ) * I)).re +
          ε * (psiTilt (((-ε : ℝ) : ℂ) + (y : ℂ) * I)).re)) *
        ‖laplaceComplex m P.μ (Z (((1 + ε : ℝ) : ℂ) - (y : ℂ) * I))‖ := by
    intro y
    have h1me : (1 : ℂ) - (((-ε : ℝ) : ℂ) + (y : ℂ) * I) = ((1 + ε : ℝ) : ℂ) - (y : ℂ) * I := by
      push_cast; ring
    dsimp only [g2]
    rw [norm_mul, norm_mul, norm_W_win, neg_sq, Complex.norm_exp, h1me]
    congr 2
    simp [mul_re, add_re, ofReal_re, ofReal_im]
  have hsplit_int : (∫ y : ℝ, W_win (1 + (y : ℂ) * I) *
        Complex.exp ((m : ℂ) * (D (1 + (y : ℂ) * I) + (ε : ℂ) * psiTilt (1 + (y : ℂ) * I))) *
        laplaceComplex m P.ν (Z (1 + (y : ℂ) * I))) =
      (∫ y : ℝ, g1 (1 + (y : ℂ) * I)) + (∫ y : ℝ, g2 (((-ε : ℝ) : ℂ) + (y : ℂ) * I)) := by
    simp_rw [hpoint_split]
    have hg2_1 : Integrable (fun y : ℝ => g2 (1 + (y : ℂ) * I)) volume := by
      simpa only [ofReal_one] using hg2_int_line 1 ⟨by linarith, le_rfl⟩
    rw [integral_add hg1_int hg2_1]
    exact congrArg ((∫ y : ℝ, g1 (1 + (y : ℂ) * I)) + ·) (by simpa only [ofReal_one] using hshift_g2)
  calc |∫ x : ℝ, K_tilt m ε x ∂P.ν|
      = |(∫ x : ℝ, K_tilt_complex m ε x ∂P.ν).re| := by rw [hre_int]
    _ ≤ ‖∫ x : ℝ, K_tilt_complex m ε x ∂P.ν‖ := Complex.abs_re_le_norm _
    _ = (1 / (2 * Real.pi)) * ‖(∫ y : ℝ, g1 (1 + (y : ℂ) * I)) + (∫ y : ℝ, g2 (((-ε : ℝ) : ℂ) + (y : ℂ) * I))‖ := by
        rw [hswap_eq, hsplit_int, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    _ ≤ (1 / (2 * Real.pi)) * (‖∫ y : ℝ, g1 (1 + (y : ℂ) * I)‖ + ‖∫ y : ℝ, g2 (((-ε : ℝ) : ℂ) + (y : ℂ) * I)‖) :=
        mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity)
    _ = (1 / (2 * Real.pi)) * ‖∫ y : ℝ, g1 (1 + (y : ℂ) * I)‖ +
        (1 / (2 * Real.pi)) * ‖∫ y : ℝ, g2 (((-ε : ℝ) : ℂ) + (y : ℂ) * I)‖ := by ring
    _ ≤ C_win * Real.exp (-(kappaTilt * ε * m)) +
        (1 / (2 * Real.pi)) * ∫ y : ℝ, ‖g2 (((-ε : ℝ) : ℂ) + (y : ℂ) * I)‖ :=
        add_le_add hB1 (mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (by positivity))
    _ = C_win * Real.exp (-(kappaTilt * ε * m)) +
        (1 / (2 * Real.pi)) * ∫ y : ℝ, Real.exp (ε ^ 2 - y ^ 2) *
          Real.exp (m * ((D (((1 + ε : ℝ) : ℂ) - (y : ℂ) * I)).re +
            ε * (psiTilt (((-ε : ℝ) : ℂ) + (y : ℂ) * I)).re)) *
          ‖laplaceComplex m P.μ (Z (((1 + ε : ℝ) : ℂ) - (y : ℂ) * I))‖ := by
        simp_rw [hB2_eq]

/-! ### 4. Section 13.1: Right-boundary matching `a_ε(y)` and `J_ε(y)` (eqs. (66)–(68)) -/

/-- Real 2nd-order Taylor bound on `[a, b]` containing `0`: if `|f''| ≤ M` on `[a, b]`,
then `|f t - f 0 - f' 0 * t| ≤ (M / 2) * t²`. -/
lemma taylor2_real_bound {f f' f'' : ℝ → ℝ} {a b M : ℝ} (ha : a ≤ 0) (hb : 0 ≤ b) (_hM : 0 ≤ M)
    (hd1 : ∀ t ∈ Set.Icc a b, HasDerivAt f (f' t) t)
    (hd2 : ∀ t ∈ Set.Icc a b, HasDerivAt f' (f'' t) t)
    (hbd : ∀ t ∈ Set.Icc a b, |f'' t| ≤ M) :
    ∀ t ∈ Set.Icc a b, |f t - f 0 - f' 0 * t| ≤ (M / 2) * t ^ 2 := by
  have hlip : ∀ u ∈ Set.Icc a b, |f' u - f' 0| ≤ M * |u| := by
    intro u hu
    have hmv := Convex.norm_image_sub_le_of_norm_deriv_le (f := f') (C := M)
      (fun x hx => (hd2 x hx).differentiableAt)
      (fun x hx => by rw [(hd2 x hx).deriv, Real.norm_eq_abs]; exact hbd x hx)
      (convex_Icc a b) ⟨ha, hb⟩ hu
    simpa [Real.norm_eq_abs, sub_zero] using hmv
  intro t ht
  rw [abs_le]
  rcases le_total 0 t with ht0 | ht0
  · -- `0 ≤ t ≤ b`:
    let gp : ℝ → ℝ := fun u => (M / 2) * u ^ 2 - (f u - f 0 - f' 0 * u)
    let gm : ℝ → ℝ := fun u => (M / 2) * u ^ 2 + (f u - f 0 - f' 0 * u)
    have hgp_mono : MonotoneOn gp (Set.Icc 0 t) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 t) ?_ ?_ ?_
      · exact fun u hu => (((hasDerivAt_id' u).pow 2 |>.const_mul (M / 2)).sub
          (((hd1 u ⟨le_trans ha hu.1, le_trans hu.2 ht.2⟩).sub_const _).sub
            ((hasDerivAt_id' u).const_mul (f' 0)))).continuousAt.continuousWithinAt
      · exact fun u hu =>
          have hu' : u ∈ Set.Icc 0 t := interior_subset hu
          (((hasDerivAt_id' u).pow 2 |>.const_mul (M / 2)).sub
            (((hd1 u ⟨le_trans ha hu'.1, le_trans hu'.2 ht.2⟩).sub_const _).sub
              ((hasDerivAt_id' u).const_mul (f' 0)))).differentiableAt.differentiableWithinAt
      · intro u hu
        have hu' : u ∈ Set.Icc 0 t := interior_subset hu
        have hdu : HasDerivAt gp (M * u - (f' u - f' 0)) u := by
          have h := (((hasDerivAt_id' u).pow 2 |>.const_mul (M / 2)).sub
            (((hd1 u ⟨le_trans ha hu'.1, le_trans hu'.2 ht.2⟩).sub_const (f 0)).sub
              ((hasDerivAt_id' u).const_mul (f' 0))))
          convert h using 1; ring
        rw [hdu.deriv]
        have hlu := hlip u ⟨le_trans ha hu'.1, le_trans hu'.2 ht.2⟩
        rw [abs_of_nonneg hu'.1] at hlu
        linarith [(abs_le.mp hlu).2]
    have hgm_mono : MonotoneOn gm (Set.Icc 0 t) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 t) ?_ ?_ ?_
      · exact fun u hu => (((hasDerivAt_id' u).pow 2 |>.const_mul (M / 2)).add
          (((hd1 u ⟨le_trans ha hu.1, le_trans hu.2 ht.2⟩).sub_const _).sub
            ((hasDerivAt_id' u).const_mul (f' 0)))).continuousAt.continuousWithinAt
      · exact fun u hu =>
          have hu' : u ∈ Set.Icc 0 t := interior_subset hu
          (((hasDerivAt_id' u).pow 2 |>.const_mul (M / 2)).add
            (((hd1 u ⟨le_trans ha hu'.1, le_trans hu'.2 ht.2⟩).sub_const _).sub
              ((hasDerivAt_id' u).const_mul (f' 0)))).differentiableAt.differentiableWithinAt
      · intro u hu
        have hu' : u ∈ Set.Icc 0 t := interior_subset hu
        have hdu : HasDerivAt gm (M * u + (f' u - f' 0)) u := by
          have h := (((hasDerivAt_id' u).pow 2 |>.const_mul (M / 2)).add
            (((hd1 u ⟨le_trans ha hu'.1, le_trans hu'.2 ht.2⟩).sub_const (f 0)).sub
              ((hasDerivAt_id' u).const_mul (f' 0))))
          convert h using 1; ring
        rw [hdu.deriv]
        have hlu := hlip u ⟨le_trans ha hu'.1, le_trans hu'.2 ht.2⟩
        rw [abs_of_nonneg hu'.1] at hlu
        linarith [(abs_le.mp hlu).1]
    have hp := hgp_mono ⟨le_rfl, ht0⟩ ⟨ht0, le_rfl⟩ ht0
    have hm := hgm_mono ⟨le_rfl, ht0⟩ ⟨ht0, le_rfl⟩ ht0
    simp only [gp, gm, zero_pow two_ne_zero, mul_zero, sub_self, add_zero] at hp hm
    exact ⟨by linarith, by linarith⟩
  · -- `a ≤ t ≤ 0`: antitone on `[t, 0]`:
    let gp : ℝ → ℝ := fun u => (M / 2) * u ^ 2 - (f u - f 0 - f' 0 * u)
    let gm : ℝ → ℝ := fun u => (M / 2) * u ^ 2 + (f u - f 0 - f' 0 * u)
    have hgp_anti : AntitoneOn gp (Set.Icc t 0) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc t 0) ?_ ?_ ?_
      · exact fun u hu => (((hasDerivAt_id' u).pow 2 |>.const_mul (M / 2)).sub
          (((hd1 u ⟨le_trans ht.1 hu.1, le_trans hu.2 hb⟩).sub_const _).sub
            ((hasDerivAt_id' u).const_mul (f' 0)))).continuousAt.continuousWithinAt
      · exact fun u hu =>
          have hu' : u ∈ Set.Icc t 0 := interior_subset hu
          (((hasDerivAt_id' u).pow 2 |>.const_mul (M / 2)).sub
            (((hd1 u ⟨le_trans ht.1 hu'.1, le_trans hu'.2 hb⟩).sub_const _).sub
              ((hasDerivAt_id' u).const_mul (f' 0)))).differentiableAt.differentiableWithinAt
      · intro u hu
        have hu' : u ∈ Set.Icc t 0 := interior_subset hu
        have hdu : HasDerivAt gp (M * u - (f' u - f' 0)) u := by
          have h := (((hasDerivAt_id' u).pow 2 |>.const_mul (M / 2)).sub
            (((hd1 u ⟨le_trans ht.1 hu'.1, le_trans hu'.2 hb⟩).sub_const (f 0)).sub
              ((hasDerivAt_id' u).const_mul (f' 0))))
          convert h using 1; ring
        rw [hdu.deriv]
        have hlu := hlip u ⟨le_trans ht.1 hu'.1, le_trans hu'.2 hb⟩
        rw [abs_of_nonpos hu'.2] at hlu
        linarith [(abs_le.mp hlu).1]
    have hgm_anti : AntitoneOn gm (Set.Icc t 0) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc t 0) ?_ ?_ ?_
      · exact fun u hu => (((hasDerivAt_id' u).pow 2 |>.const_mul (M / 2)).add
          (((hd1 u ⟨le_trans ht.1 hu.1, le_trans hu.2 hb⟩).sub_const _).sub
            ((hasDerivAt_id' u).const_mul (f' 0)))).continuousAt.continuousWithinAt
      · exact fun u hu =>
          have hu' : u ∈ Set.Icc t 0 := interior_subset hu
          (((hasDerivAt_id' u).pow 2 |>.const_mul (M / 2)).add
            (((hd1 u ⟨le_trans ht.1 hu'.1, le_trans hu'.2 hb⟩).sub_const _).sub
              ((hasDerivAt_id' u).const_mul (f' 0)))).differentiableAt.differentiableWithinAt
      · intro u hu
        have hu' : u ∈ Set.Icc t 0 := interior_subset hu
        have hdu : HasDerivAt gm (M * u + (f' u - f' 0)) u := by
          have h := (((hasDerivAt_id' u).pow 2 |>.const_mul (M / 2)).add
            (((hd1 u ⟨le_trans ht.1 hu'.1, le_trans hu'.2 hb⟩).sub_const (f 0)).sub
              ((hasDerivAt_id' u).const_mul (f' 0))))
          convert h using 1; ring
        rw [hdu.deriv]
        have hlu := hlip u ⟨le_trans ht.1 hu'.1, le_trans hu'.2 hb⟩
        rw [abs_of_nonpos hu'.2] at hlu
        linarith [(abs_le.mp hlu).2]
    have hp := hgp_anti ⟨le_rfl, ht0⟩ ⟨ht0, le_rfl⟩ ht0
    have hm := hgm_anti ⟨le_rfl, ht0⟩ ⟨ht0, le_rfl⟩ ht0
    simp only [gp, gm, zero_pow two_ne_zero, mul_zero, sub_self, add_zero] at hp hm
    exact ⟨by linarith, by linarith⟩

/-- Right-edge real part `a_ε(y) = Re Z(1 + ε - iy)` (Section 13.1). -/
def a_eps (ε y : ℝ) : ℝ := (Z (((1 + ε : ℝ) : ℂ) - (y : ℂ) * I)).re

/-- Right-edge matching deficit `J_ε(y) = Re D(1 + ε - iy) - log a_ε(y)` (Section 13.1). -/
def J_eps (ε y : ℝ) : ℝ := (D (((1 + ε : ℝ) : ℂ) - (y : ℂ) * I)).re - Real.log (a_eps ε y)

def J_eps1 (ε y : ℝ) : ℝ :=
  (deriv D (((1 + ε : ℝ) : ℂ) - (y : ℂ) * I)).re -
    (deriv Z (((1 + ε : ℝ) : ℂ) - (y : ℂ) * I)).re / a_eps ε y

def J_eps2 (ε y : ℝ) : ℝ :=
  (deriv (deriv D) (((1 + ε : ℝ) : ℂ) - (y : ℂ) * I)).re -
    (deriv (deriv Z) (((1 + ε : ℝ) : ℂ) - (y : ℂ) * I)).re / a_eps ε y +
    ((deriv Z (((1 + ε : ℝ) : ℂ) - (y : ℂ) * I)).re / a_eps ε y) ^ 2

lemma a_eps_pos {ε : ℝ} (hε : |ε| ≤ epsMax) (y : ℝ) : 0 < a_eps ε y := by
  unfold a_eps
  exact re_Z_pos_epsMax (by simp; linarith [(abs_le.mp hε).1, epsMax_pos])
    (by simp; linarith [(abs_le.mp hε).2])

lemma a_eps_zero (y : ℝ) : a_eps 0 y = A_edge y := by
  unfold a_eps
  have h1 : (((1 + 0 : ℝ) : ℂ) - (y : ℂ) * I) = 1 + ((-y : ℝ) : ℂ) * I := by push_cast; ring
  rw [h1, Z_right (-y), A_edge_neg]
  simp [mul_re, ofReal_re, ofReal_im]

lemma J_eps_zero (y : ℝ) : J_eps 0 y = 0 := by
  unfold J_eps
  rw [a_eps_zero]
  have h1 : (((1 + 0 : ℝ) : ℂ) - (y : ℂ) * I) = 1 + ((-y : ℝ) : ℂ) * I := by push_cast; ring
  rw [h1, re_D_right (-y), A_edge_neg, sub_self]

lemma hasDerivAt_J_eps {ε : ℝ} (hε : |ε| ≤ epsMax) (y : ℝ) :
    HasDerivAt (fun t : ℝ => J_eps t y) (J_eps1 ε y) ε := by
  set w : ℂ := ((1 + ε : ℝ) : ℂ) - (y : ℂ) * I
  have hwU : w ∈ U_strip := ⟨by simp [w]; linarith [(abs_le.mp hε).1, epsMax_le_eighth],
    by simp [w]; linarith [(abs_le.mp hε).2, epsMax_le_eighth]⟩
  have hline : HasDerivAt (fun t : ℝ => ((1 + t : ℝ) : ℂ) - (y : ℂ) * I) (1 : ℂ) ε := by
    have h1 : HasDerivAt (fun t : ℝ => (1 : ℝ) + t) 1 ε := by simpa using (hasDerivAt_id ε).const_add (1 : ℝ)
    have h2 : HasDerivAt (fun t : ℝ => ((1 + t : ℝ) : ℂ)) (1 : ℂ) ε := h1.ofReal_comp
    exact h2.sub_const ((y : ℂ) * I)
  have hD_d : HasDerivAt (fun t : ℝ => (D (((1 + t : ℝ) : ℂ) - (y : ℂ) * I)).re) (deriv D w).re ε := by
    have h1 := (D_differentiableOn.differentiableAt (isOpen_U_strip.mem_nhds hwU)).hasDerivAt.scomp ε hline
    have h2 := Complex.reCLM.hasFDerivAt.comp_hasDerivAt ε h1
    simpa only [Function.comp_def, Complex.reCLM_apply, smul_eq_mul, one_mul] using h2
  have hZ_d : HasDerivAt (fun t : ℝ => a_eps t y) (deriv Z w).re ε := by
    have h1 := (Z_differentiableAt hwU).hasDerivAt.scomp ε hline
    have h2 := Complex.reCLM.hasFDerivAt.comp_hasDerivAt ε h1
    simpa only [a_eps, Function.comp_def, Complex.reCLM_apply, smul_eq_mul, one_mul] using h2
  exact hD_d.sub (hZ_d.log (a_eps_pos hε y).ne')

lemma J_eps1_zero (y : ℝ) : J_eps1 0 y = 0 := by
  unfold J_eps1
  rw [a_eps_zero]
  set w : ℂ := ((1 + 0 : ℝ) : ℂ) - (y : ℂ) * I
  have hw_eq : w = 1 + ((-y : ℝ) : ℂ) * I := by dsimp only [w]; push_cast; ring
  have hwU : w ∈ U_strip := by rw [hw_eq]; simp [U_strip]
  have hD_eq : deriv D w = P w * deriv Z w := (hasDerivAt_D_eq_P_mul_derivZ hwU).deriv
  have hP_eq : P w = ((A_edge y)⁻¹ : ℂ) := by
    have hPZ := P_mul_Z hwU
    have hZw : Z w = (A_edge y : ℂ) * w := by rw [hw_eq, Z_right (-y), A_edge_neg]
    have hw_ne : w ≠ 0 := by intro h; have := congrArg Complex.re h; rw [hw_eq] at this; simp at this
    have hA_ne : (A_edge y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (A_edge_pos y).ne'
    apply mul_right_cancel₀ (mul_ne_zero hA_ne hw_ne)
    calc P w * ((A_edge y : ℂ) * w) = P w * Z w := by rw [hZw]
      _ = w := hPZ
      _ = ((A_edge y)⁻¹ : ℂ) * ((A_edge y : ℂ) * w) := by
          rw [← mul_assoc, ← Complex.ofReal_inv, ← Complex.ofReal_mul, inv_mul_cancel₀ (A_edge_pos y).ne',
            Complex.ofReal_one, one_mul]
  rw [hD_eq, hP_eq, ← Complex.ofReal_inv, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, inv_mul_eq_div, sub_self]

lemma hasDerivAt_J_eps1 {ε : ℝ} (hε : |ε| ≤ epsMax) (y : ℝ) :
    HasDerivAt (fun t : ℝ => J_eps1 t y) (J_eps2 ε y) ε := by
  set w : ℂ := ((1 + ε : ℝ) : ℂ) - (y : ℂ) * I
  have hwU : w ∈ U_strip := ⟨by simp [w]; linarith [(abs_le.mp hε).1, epsMax_le_eighth],
    by simp [w]; linarith [(abs_le.mp hε).2, epsMax_le_eighth]⟩
  have hline : HasDerivAt (fun t : ℝ => ((1 + t : ℝ) : ℂ) - (y : ℂ) * I) (1 : ℂ) ε := by
    have h1 : HasDerivAt (fun t : ℝ => (1 : ℝ) + t) 1 ε := by simpa using (hasDerivAt_id ε).const_add (1 : ℝ)
    have h2 : HasDerivAt (fun t : ℝ => ((1 + t : ℝ) : ℂ)) (1 : ℂ) ε := h1.ofReal_comp
    exact h2.sub_const ((y : ℂ) * I)
  have hD2_d : HasDerivAt (fun t : ℝ => (deriv D (((1 + t : ℝ) : ℂ) - (y : ℂ) * I)).re) (deriv (deriv D) w).re ε := by
    have hdiff := (D_differentiableOn.deriv isOpen_U_strip).differentiableAt (isOpen_U_strip.mem_nhds hwU)
    have h2 := Complex.reCLM.hasFDerivAt.comp_hasDerivAt ε (hdiff.hasDerivAt.scomp ε hline)
    simpa only [Function.comp_def, Complex.reCLM_apply, smul_eq_mul, one_mul] using h2
  have hZ2_d : HasDerivAt (fun t : ℝ => (deriv Z (((1 + t : ℝ) : ℂ) - (y : ℂ) * I)).re) (deriv (deriv Z) w).re ε := by
    have hdiff := (Z_differentiableOn.deriv isOpen_U_strip).differentiableAt (isOpen_U_strip.mem_nhds hwU)
    have h2 := Complex.reCLM.hasFDerivAt.comp_hasDerivAt ε (hdiff.hasDerivAt.scomp ε hline)
    simpa only [Function.comp_def, Complex.reCLM_apply, smul_eq_mul, one_mul] using h2
  have hZ_d : HasDerivAt (fun t : ℝ => a_eps t y) (deriv Z w).re ε := by
    have h1 := (Z_differentiableAt hwU).hasDerivAt.scomp ε hline
    have h2 := Complex.reCLM.hasFDerivAt.comp_hasDerivAt ε h1
    simpa only [a_eps, Function.comp_def, Complex.reCLM_apply, smul_eq_mul, one_mul] using h2
  have hq := hZ2_d.div hZ_d (a_eps_pos hε y).ne'
  change HasDerivAt (fun t : ℝ => (deriv D (((1 + t : ℝ) : ℂ) - (y : ℂ) * I)).re -
    (deriv Z (((1 + t : ℝ) : ℂ) - (y : ℂ) * I)).re / a_eps t y) (J_eps2 ε y) ε
  convert hD2_d.sub hq using 1
  unfold J_eps2
  have ha_ne : a_eps ε y ≠ 0 := (a_eps_pos hε y).ne'
  field_simp [ha_ne]; ring

/-- Uniform bound on `|J_eps2 ε y|` for all `|ε| ≤ epsMax` and all `y ∈ ℝ` via Cauchy estimates. -/
lemma J_eps2_uniform_bdd :
    ∃ C : ℝ, 0 < C ∧ ∀ ε y : ℝ, |ε| ≤ epsMax → |J_eps2 ε y| ≤ C := by
  rcases uniform_strip_bounds with ⟨M_u, hM_u, hbd_u⟩
  -- Uniform bound on `‖deriv (deriv D) w‖ ≤ 16 * M_u` for `w.re ∈ [1 - epsMax, 1 + epsMax]`:
  have hD2_bd : ∀ w : ℂ, 1 - epsMax ≤ w.re → w.re ≤ 1 + epsMax → ‖deriv (deriv D) w‖ ≤ 16 * M_u := by
    intro w hw1 hw2
    have hball_sub : Metric.closedBall w (1 / 16) ⊆ {z : ℂ | -1 / 4 ≤ z.re ∧ z.re ≤ 5 / 4} := by
      intro z hz
      have hre : |z.re - w.re| ≤ 1 / 16 := by
        calc |z.re - w.re| ≤ ‖z - w‖ := by rw [← Complex.sub_re]; exact Complex.abs_re_le_norm _
          _ ≤ 1 / 16 := by simpa [Complex.dist_eq] using Metric.mem_closedBall.mp hz
      exact ⟨by linarith [(abs_le.mp hre).1, epsMax_le_eighth], by linarith [(abs_le.mp hre).2, epsMax_le_eighth]⟩
    have hdiff : DiffContOnCl ℂ (deriv D) (Metric.ball w (1 / 16)) := by
      have hsub : closure (Metric.ball w (1 / 16)) ⊆ U_strip := fun z hz => by
        have h := hball_sub (Metric.closure_ball_subset_closedBall hz)
        exact ⟨by linarith [h.1], by linarith [h.2]⟩
      exact ⟨(D_differentiableOn.deriv isOpen_U_strip).mono (subset_closure.trans hsub),
        (D_differentiableOn.deriv isOpen_U_strip).continuousOn.mono hsub⟩
    have hsphere : ∀ z ∈ Metric.sphere w (1 / 16), ‖deriv D z‖ ≤ M_u := fun z hz => by
      have hm := hball_sub (Metric.sphere_subset_closedBall hz)
      have hU : z ∈ U_strip := ⟨by linarith [hm.1], by linarith [hm.2]⟩
      rw [(hasDerivAt_D hU).deriv]
      exact (hbd_u z hm.1 hm.2).2.2
    have hc := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by norm_num : (0 : ℝ) < 1 / 16) hdiff hsphere
    linarith
  -- Compact box `[1 - epsMax, 1 + epsMax] × [-2, 2]` gives a uniform bound for `|y| ≤ 2`:
  let K : Set ℂ := Set.Icc (1 - epsMax) (1 + epsMax) ×ℂ Set.Icc (-2 : ℝ) 2
  have hK_comp : IsCompact K := isCompact_Icc.reProdIm isCompact_Icc
  have hK_sub : K ⊆ U_strip := fun w hw => ⟨by linarith [hw.1.1, epsMax_le_eighth], by linarith [hw.1.2, epsMax_le_eighth]⟩
  have hK_ne : K.Nonempty := ⟨(1 : ℂ), ⟨by simp [epsMax_pos.le], by simp [epsMax_pos.le]⟩, by simp⟩
  have hReZ_cont : ContinuousOn (fun w : ℂ => (Z w).re) K :=
    Complex.continuous_re.comp_continuousOn (Z_differentiableOn.continuousOn.mono hK_sub)
  rcases hK_comp.exists_isMinOn hK_ne hReZ_cont with ⟨w_min, hw_min_K, hw_min⟩
  set cZ_min := (Z w_min).re
  have hcZ_pos : 0 < cZ_min := re_Z_pos_epsMax (by linarith [hw_min_K.1.1, epsMax_pos]) hw_min_K.1.2
  have hZ2_cont : ContinuousOn (deriv (deriv Z)) K :=
    ((Z_differentiableOn.deriv isOpen_U_strip).deriv isOpen_U_strip).continuousOn.mono hK_sub
  rcases hK_comp.exists_bound_of_continuousOn hZ2_cont with ⟨M_Z2, hM_Z2⟩
  let C_tot : ℝ := 16 * M_u + max (max M_Z2 0 / cZ_min + (M_u / cZ_min) ^ 2) (15360 + 120 ^ 2)
  refine ⟨C_tot, by dsimp only [C_tot]; positivity, fun ε y hε => ?_⟩
  set w : ℂ := ((1 + ε : ℝ) : ℂ) - (y : ℂ) * I
  have hw1 : 1 - epsMax ≤ w.re := by simp [w]; linarith [(abs_le.mp hε).1]
  have hw2 : w.re ≤ 1 + epsMax := by simp [w]; linarith [(abs_le.mp hε).2]
  have ha_pos : 0 < a_eps ε y := a_eps_pos hε y
  have hD2_w : |(deriv (deriv D) w).re| ≤ 16 * M_u :=
    (Complex.abs_re_le_norm _).trans (hD2_bd w hw1 hw2)
  have hZ_part : |(deriv (deriv Z) w).re / a_eps ε y| + ((deriv Z w).re / a_eps ε y) ^ 2 ≤
      max (max M_Z2 0 / cZ_min + (M_u / cZ_min) ^ 2) (15360 + 120 ^ 2) := by
    by_cases hy : |y| ≤ 2
    · refine le_trans ?_ (le_max_left _ _)
      have hwK : w ∈ K := by
        refine ⟨⟨hw1, hw2⟩, ?_⟩
        have hwim : w.im = -y := by simp [w]
        show -2 ≤ w.im ∧ w.im ≤ 2
        rw [hwim]
        exact ⟨by linarith [(abs_le.mp hy).2], by linarith [(abs_le.mp hy).1]⟩
      have ha_ge : cZ_min ≤ a_eps ε y := hw_min hwK
      have hZ2_w : |(deriv (deriv Z) w).re| ≤ max M_Z2 0 :=
        ((Complex.abs_re_le_norm _).trans (hM_Z2 w hwK)).trans (le_max_left _ _)
      have hZ1_w : |(deriv Z w).re| ≤ M_u :=
        (Complex.abs_re_le_norm _).trans (hbd_u w (by linarith [epsMax_le_eighth]) (by linarith [epsMax_le_eighth])).2.1
      have ht1 : |(deriv (deriv Z) w).re / a_eps ε y| ≤ max M_Z2 0 / cZ_min := by
        rw [abs_div, abs_of_pos ha_pos]
        exact div_le_div₀ (le_max_right _ _) hZ2_w hcZ_pos ha_ge
      have ht2 : ((deriv Z w).re / a_eps ε y) ^ 2 ≤ (M_u / cZ_min) ^ 2 := by
        rw [← sq_abs ((deriv Z w).re / a_eps ε y), abs_div, abs_of_pos ha_pos]
        exact pow_le_pow_left₀ (by positivity) (div_le_div₀ hM_u.le hZ1_w hcZ_pos ha_ge) 2
      linarith
    · push Not at hy
      refine le_trans ?_ (le_max_right _ _)
      have hy_pos : 0 < |y| := by linarith
      have hw_re_im : w = ((1 + ε : ℝ) : ℂ) + ((-y : ℝ) : ℂ) * I := by dsimp only [w]; push_cast; ring
      have ha_ge : 1 / (4 * |y|) ≤ a_eps ε y := by
        unfold a_eps
        have h := re_Z_vert_ge (s := 1 + ε) (y := -y) (by linarith [(abs_le.mp hε).1, epsMax_le_eighth])
          (by linarith [(abs_le.mp hε).2, epsMax_le_eighth]) (by rw [abs_neg]; exact hy.le)
        rw [abs_neg] at h; rw [show (((1 + ε : ℝ) : ℂ) - (y : ℂ) * I) = ((1 + ε : ℝ) : ℂ) + ((-y : ℝ) : ℂ) * I by push_cast; ring]
        exact h
      have hZ1_w : |(deriv Z w).re| ≤ 60 / y ^ 2 := by
        have h := norm_deriv_Z_vert_le (s := 1 + ε) (y := -y)
          (by linarith [(abs_le.mp hε).1, epsMax_le_eighth])
          (by linarith [(abs_le.mp hε).2, epsMax_le_eighth]) (by rw [abs_neg]; linarith)
        rw [neg_sq] at h
        exact (Complex.abs_re_le_norm _).trans (by rwa [hw_re_im])
      -- Cauchy estimate on radius `1/16` gives `‖deriv (deriv Z) w‖ ≤ 16 * (60 / (|y|/2)^2) = 3840 / y^2`:
      have hZ2_w : |(deriv (deriv Z) w).re| ≤ 3840 / y ^ 2 := by
        have hball_sub : Metric.closedBall w (1 / 16) ⊆ {z : ℂ | -1 / 4 ≤ z.re ∧ z.re ≤ 5 / 4 ∧ |y| / 2 ≤ |z.im|} := by
          intro z hz
          have hdist : ‖z - w‖ ≤ 1 / 16 := by simpa [Complex.dist_eq] using Metric.mem_closedBall.mp hz
          have hre : |z.re - w.re| ≤ 1 / 16 := le_trans (by rw [← Complex.sub_re]; exact Complex.abs_re_le_norm _) hdist
          have him : |z.im - w.im| ≤ 1 / 16 := le_trans (by rw [← Complex.sub_im]; exact Complex.abs_im_le_norm _) hdist
          have hwim : |w.im| = |y| := by simp [w]
          have htri := abs_sub_abs_le_abs_sub w.im z.im
          rw [abs_sub_comm, hwim] at htri
          exact ⟨by linarith [(abs_le.mp hre).1, epsMax_le_eighth],
                 by linarith [(abs_le.mp hre).2, epsMax_le_eighth], by linarith⟩
        have hdiff : DiffContOnCl ℂ (deriv Z) (Metric.ball w (1 / 16)) := by
          have hsub : closure (Metric.ball w (1 / 16)) ⊆ U_strip := fun z hz => by
            have h := hball_sub (Metric.closure_ball_subset_closedBall hz)
            exact ⟨by linarith [h.1], by linarith [h.2.1]⟩
          exact ⟨(Z_differentiableOn.deriv isOpen_U_strip).mono (subset_closure.trans hsub),
            (Z_differentiableOn.deriv isOpen_U_strip).continuousOn.mono hsub⟩
        have hsphere : ∀ z ∈ Metric.sphere w (1 / 16), ‖deriv Z z‖ ≤ 240 / y ^ 2 := fun z hz => by
          have hm := hball_sub (Metric.sphere_subset_closedBall hz)
          have hz_eq : z = (z.re : ℂ) + (z.im : ℂ) * I := (Complex.re_add_im z).symm
          have h1 := norm_deriv_Z_vert_le (s := z.re) (y := z.im) hm.1 hm.2.1 (by linarith [hm.2.2])
          rw [← hz_eq] at h1
          have hsq : y ^ 2 / 4 ≤ z.im ^ 2 := by
            rw [← sq_abs y, ← sq_abs z.im]
            have := pow_le_pow_left₀ (by positivity) hm.2.2 2
            linarith
          have hy2_pos : 0 < y ^ 2 / 4 := by
            have : 0 < y ^ 2 := by rw [← sq_abs y]; positivity
            linarith
          calc ‖deriv Z z‖ ≤ 60 / z.im ^ 2 := h1
            _ ≤ 60 / (y ^ 2 / 4) := div_le_div_of_nonneg_left (by norm_num) hy2_pos hsq
            _ = 240 / y ^ 2 := by ring
        have hc := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by norm_num : (0 : ℝ) < 1 / 16) hdiff hsphere
        have h3840 : 240 / y ^ 2 / (1 / 16) = 3840 / y ^ 2 := by ring
        exact (Complex.abs_re_le_norm _).trans (hc.trans_eq h3840)
      have ht1 : |(deriv (deriv Z) w).re / a_eps ε y| ≤ 15360 := by
        rw [abs_div, abs_of_pos ha_pos]
        calc |(deriv (deriv Z) w).re| / a_eps ε y ≤ (3840 / y ^ 2) / (1 / (4 * |y|)) :=
              div_le_div₀ (by positivity) hZ2_w (by positivity) ha_ge
          _ = 15360 / |y| := by rw [← sq_abs y]; field_simp [hy_pos.ne']; ring
          _ ≤ 15360 := div_le_self (by norm_num) (by linarith)
      have ht2_abs : |(deriv Z w).re / a_eps ε y| ≤ 120 := by
        rw [abs_div, abs_of_pos ha_pos]
        calc |(deriv Z w).re| / a_eps ε y ≤ (60 / y ^ 2) / (1 / (4 * |y|)) :=
              div_le_div₀ (by positivity) hZ1_w (by positivity) ha_ge
          _ = 240 / |y| := by rw [← sq_abs y]; field_simp [hy_pos.ne']; ring
          _ ≤ 240 / 2 := div_le_div_of_nonneg_left (by norm_num) two_pos hy.le
          _ = 120 := by norm_num
      have ht2 : ((deriv Z w).re / a_eps ε y) ^ 2 ≤ 120 ^ 2 := by
        rw [← sq_abs ((deriv Z w).re / a_eps ε y)]
        exact pow_le_pow_left₀ (abs_nonneg _) ht2_abs 2
      linarith
  unfold J_eps2
  calc |(deriv (deriv D) w).re - (deriv (deriv Z) w).re / a_eps ε y + ((deriv Z w).re / a_eps ε y) ^ 2|
      ≤ |(deriv (deriv D) w).re| + (|(deriv (deriv Z) w).re / a_eps ε y| + ((deriv Z w).re / a_eps ε y) ^ 2) := by
        have h1 := abs_add_le ((deriv (deriv D) w).re - (deriv (deriv Z) w).re / a_eps ε y) (((deriv Z w).re / a_eps ε y) ^ 2)
        have h2 := abs_sub ((deriv (deriv D) w).re) ((deriv (deriv Z) w).re / a_eps ε y)
        rw [abs_of_nonneg (sq_nonneg ((deriv Z w).re / a_eps ε y))] at h1; linarith
    _ ≤ C_tot := by dsimp only [C_tot]; linarith

/-- Eq. (67): Uniform bound `|J_ε(y)| ≤ C_J * ε²` for all `|ε| ≤ epsMax` and all `y ∈ ℝ`. -/
theorem J_eps_uniform_O_sq :
    ∃ C_J : ℝ, 0 < C_J ∧ ∀ ε y : ℝ, |ε| ≤ epsMax → |J_eps ε y| ≤ C_J * ε ^ 2 := by
  rcases J_eps2_uniform_bdd with ⟨C, hC, hbd⟩
  refine ⟨C / 2, half_pos hC, fun ε y hε => ?_⟩
  have ht := taylor2_real_bound (f := fun t => J_eps t y) (f' := fun t => J_eps1 t y)
    (f'' := fun t => J_eps2 t y) (a := -epsMax) (b := epsMax) (M := C)
    (by linarith [epsMax_pos]) epsMax_pos.le hC.le
    (fun t ht => hasDerivAt_J_eps (abs_le.mpr ht) y)
    (fun t ht => hasDerivAt_J_eps1 (abs_le.mpr ht) y)
    (fun t ht => hbd t y (abs_le.mpr ht))
    ε (abs_le.mp hε)
  simpa [J_eps_zero, J_eps1_zero] using ht

/-- At `y = 0`, `J_ε(0) = Dreal(-ε)`, so `J_eps2 0 0 = 1`. -/
lemma J_eps2_zero_zero : J_eps2 0 0 = 1 := by
  -- First show `J_eps t 0 = Dreal (-t)` for all `|t| ≤ epsMax`:
  have heq : ∀ t : ℝ, |t| ≤ epsMax → J_eps t 0 = Dreal (-t) := by
    intro t ht
    unfold J_eps a_eps Dreal
    have hw_eq : ((1 + t : ℝ) : ℂ) - ((0 : ℝ) : ℂ) * I = ((1 + t : ℝ) : ℂ) := by simp
    rw [hw_eq]
    have hlog := D_sub_D_one_sub_epsMax (w := ((1 + t : ℝ) : ℂ))
      (by simp; linarith [(abs_le.mp ht).1, epsMax_pos]) (by simp; linarith [(abs_le.mp ht).2])
    have h1m : (1 : ℂ) - ((1 + t : ℝ) : ℂ) = ((-t : ℝ) : ℂ) := by push_cast; ring
    rw [h1m] at hlog
    have hZ_eq : Z ((1 + t : ℝ) : ℂ) = (((Z ((1 + t : ℝ) : ℂ)).re : ℝ) : ℂ) :=
      Complex.ext (by simp) (by rw [Complex.ofReal_im]; exact Z_ofReal_im (1 + t))
    have hZ_pos : 0 < (Z ((1 + t : ℝ) : ℂ)).re :=
      re_Z_pos_epsMax (by simp; linarith [(abs_le.mp ht).1, epsMax_pos]) (by simp; linarith [(abs_le.mp ht).2])
    have hlog_re : (Complex.log (Z ((1 + t : ℝ) : ℂ))).re = Real.log (Z ((1 + t : ℝ) : ℂ)).re := by
      conv_lhs => rw [hZ_eq, ← Complex.ofReal_log hZ_pos.le, Complex.ofReal_re]
    have hre := congrArg Complex.re hlog
    rw [Complex.sub_re, hlog_re] at hre
    linarith
  -- Differentiate `Dreal (-t)` twice at `t = 0`: `d/dt Dreal(-t) = t * (ellDeriv (-t)).re`, 2nd deriv at 0 is `(ellDeriv 0).re = 1`!
  have hhd1 : ∀ t : ℝ, |t| ≤ epsMax → HasDerivAt (fun u : ℝ => Dreal (-u)) (t * (ellDeriv ((-t : ℝ) : ℂ)).re) t := by
    intro t ht
    have hmem : ((-t : ℝ) : ℂ) ∈ U_strip := ⟨by simp; linarith [(abs_le.mp ht).2, epsMax_le_eighth],
      by simp; linarith [(abs_le.mp ht).1, epsMax_le_eighth]⟩
    have hneg : HasDerivAt (fun u : ℝ => ((-u : ℝ) : ℂ)) (-1 : ℂ) t := by
      have h1 : HasDerivAt (fun u : ℝ => -u) (-1 : ℝ) t := (hasDerivAt_id t).neg
      simpa using h1.ofReal_comp
    have hD := (hasDerivAt_D hmem).scomp t hneg
    have hre : HasDerivAt (fun u : ℝ => (D ((-u : ℝ) : ℂ)).re)
        (((-1 : ℂ) * (((-t : ℝ) : ℂ) * ellDeriv ((-t : ℝ) : ℂ))).re) t := by
      simpa only [Function.comp_def, Complex.reCLM_apply, smul_eq_mul] using
        Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hD
    change HasDerivAt (fun u : ℝ => (D ((-u : ℝ) : ℂ)).re) (t * (ellDeriv ((-t : ℝ) : ℂ)).re) t
    convert hre using 1
    simp [mul_re, ofReal_re, ofReal_im]
  have hJ1_ev : (fun t : ℝ => J_eps1 t 0) =ᶠ[𝓝 (0 : ℝ)] (fun t : ℝ => t * (ellDeriv ((-t : ℝ) : ℂ)).re) := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) epsMax_pos] with t ht
    have ht_lt : |t| < epsMax := by simpa [Real.dist_eq] using Metric.mem_ball.mp ht
    have hev_t : (fun u : ℝ => J_eps u 0) =ᶠ[𝓝 t] (fun u : ℝ => Dreal (-u)) := by
      filter_upwards [Metric.isOpen_ball.mem_nhds ht] with u hu
      exact heq u (le_of_lt (by simpa [Real.dist_eq] using Metric.mem_ball.mp hu))
    exact (hasDerivAt_J_eps ht_lt.le 0).unique ((hhd1 t ht_lt.le).congr_of_eventuallyEq hev_t)
  have hprod_d : HasDerivAt (fun t : ℝ => t * (ellDeriv ((-t : ℝ) : ℂ)).re) 1 0 := by
    have hell_d : DifferentiableAt ℝ (fun t : ℝ => (ellDeriv ((-t : ℝ) : ℂ)).re) 0 := by
      have h0U : (0 : ℂ) ∈ U_strip := by simp [U_strip]
      have h1 : DifferentiableAt ℝ (fun u : ℝ => ellDeriv (u : ℂ)) (-(0 : ℝ)) := by
        simpa only [neg_zero] using
          ((ellDeriv_differentiableOn.differentiableAt (isOpen_U_strip.mem_nhds h0U)).hasDerivAt.comp_ofReal).differentiableAt
      have h2 : DifferentiableAt ℝ (fun u : ℝ => ellDeriv ((-u : ℝ) : ℂ)) 0 :=
        DifferentiableAt.comp (g := fun u : ℝ => ellDeriv (u : ℂ)) (f := fun u : ℝ => -u) 0 h1
          (hasDerivAt_neg (0 : ℝ)).differentiableAt
      exact DifferentiableAt.comp (g := fun z : ℂ => z.re) (f := fun u : ℝ => ellDeriv ((-u : ℝ) : ℂ)) 0
        Complex.reCLM.differentiableAt h2
    have hmul := (hasDerivAt_id' (0 : ℝ)).mul hell_d.hasDerivAt
    convert hmul using 1
    simp [ellDeriv_zero]
  exact (hasDerivAt_J_eps1 (by simp [epsMax_pos.le]) 0).unique (hprod_d.congr_of_eventuallyEq hJ1_ev)

/-- Eq. (68): Local asymptotic `J_ε(y) = (1/2 + o(1)) ε²` as `(ε, y) → (0, 0)`. -/
theorem J_eps_local_asymp {δ : ℝ} (hδ : 0 < δ) :
    ∃ r : ℝ, 0 < r ∧ r ≤ epsMax ∧ ∀ ε y : ℝ, |ε| ≤ r → |y| ≤ r →
      |J_eps ε y - (1 / 2 : ℝ) * ε ^ 2| ≤ δ * ε ^ 2 := by
  -- `p = (ε, y) ↦ J_eps2 ε y` is continuous at `(0, 0)` with value `1`!
  have hcont : ContinuousAt (fun p : ℝ × ℝ => J_eps2 p.1 p.2) (0, 0) := by
    let mapW : ℝ × ℝ → ℂ := fun p => ((1 + p.1 : ℝ) : ℂ) - (p.2 : ℂ) * I
    have hmap : ContinuousAt mapW (0, 0) :=
      ((Complex.continuous_ofReal.comp (continuous_const.add continuous_fst)).sub
        ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const)).continuousAt
    have h1U : mapW (0, 0) ∈ U_strip := by simp [mapW, U_strip]
    have hD2_c : ContinuousAt (fun p : ℝ × ℝ => (deriv (deriv D) (mapW p)).re) (0, 0) :=
      Complex.continuous_re.continuousAt.comp
        (f := fun p : ℝ × ℝ => deriv (deriv D) (mapW p))
        ((((D_differentiableOn.deriv isOpen_U_strip).deriv isOpen_U_strip).differentiableAt
          (isOpen_U_strip.mem_nhds h1U)).continuousAt.comp (f := mapW) hmap)
    have hZ2_c : ContinuousAt (fun p : ℝ × ℝ => (deriv (deriv Z) (mapW p)).re) (0, 0) :=
      Complex.continuous_re.continuousAt.comp
        (f := fun p : ℝ × ℝ => deriv (deriv Z) (mapW p))
        ((((Z_differentiableOn.deriv isOpen_U_strip).deriv isOpen_U_strip).differentiableAt
          (isOpen_U_strip.mem_nhds h1U)).continuousAt.comp (f := mapW) hmap)
    have hZ1_c : ContinuousAt (fun p : ℝ × ℝ => (deriv Z (mapW p)).re) (0, 0) :=
      Complex.continuous_re.continuousAt.comp
        (f := fun p : ℝ × ℝ => deriv Z (mapW p))
        (((Z_differentiableOn.deriv isOpen_U_strip).differentiableAt
          (isOpen_U_strip.mem_nhds h1U)).continuousAt.comp (f := mapW) hmap)
    have ha_c : ContinuousAt (fun p : ℝ × ℝ => a_eps p.1 p.2) (0, 0) :=
      Complex.continuous_re.continuousAt.comp
        (f := fun p : ℝ × ℝ => Z (mapW p))
        ((Z_differentiableAt h1U).continuousAt.comp (f := mapW) hmap)
    have ha0_ne : a_eps 0 0 ≠ 0 := (a_eps_pos (by simp [epsMax_pos.le]) 0).ne'
    unfold J_eps2
    exact (hD2_c.sub (hZ2_c.div ha_c ha0_ne)).add ((hZ1_c.div ha_c ha0_ne).pow 2)
  rw [Metric.continuousAt_iff] at hcont
  rcases hcont (2 * δ) (by positivity) with ⟨ρ, hρ, hclose⟩
  let r : ℝ := min (ρ / 2) epsMax
  have hr : 0 < r := lt_min (half_pos hρ) epsMax_pos
  refine ⟨r, hr, min_le_right _ _, fun ε y hε hy => ?_⟩
  have hε_max : |ε| ≤ epsMax := hε.trans (min_le_right _ _)
  -- Apply `taylor2_real_bound` to `g(t) = J_eps t y - (1/2) * t²` on `[-r, r]`:
  have ht := taylor2_real_bound
    (f := fun t => J_eps t y - (1 / 2 : ℝ) * t ^ 2)
    (f' := fun t => J_eps1 t y - t)
    (f'' := fun t => J_eps2 t y - 1)
    (a := -r) (b := r) (M := 2 * δ) (by linarith) hr.le (by positivity)
    (fun t ht => by
      have ht_max : |t| ≤ epsMax := (abs_le.mpr ht).trans (min_le_right _ _)
      have hd := (hasDerivAt_J_eps ht_max y).sub (((hasDerivAt_id' t).pow 2).const_mul (1 / 2 : ℝ))
      convert hd using 1; ring)
    (fun t ht => by
      have ht_max : |t| ≤ epsMax := (abs_le.mpr ht).trans (min_le_right _ _)
      exact (hasDerivAt_J_eps1 ht_max y).sub (hasDerivAt_id' t))
    (fun t ht => by
      have hdist : dist (t, y) (0, 0) < ρ := by
        rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero, sub_zero]
        have hr_lt : r < ρ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hρ)
        exact max_lt (lt_of_le_of_lt (abs_le.mpr ht) hr_lt) (lt_of_le_of_lt hy hr_lt)
      have h1 := hclose hdist
      rw [Real.dist_eq, J_eps2_zero_zero] at h1
      exact h1.le)
    ε (abs_le.mp hε)
  have hsimp : (2 * δ / 2) * ε ^ 2 = δ * ε ^ 2 := by ring
  simpa [J_eps_zero, J_eps1_zero, hsimp] using ht

/-! ### 5. Section 13.2: Local expansions of `a_ε(y)` and `Re ψ(-ε + iy)` -/

/-- Exact second derivative `Z''(1) = (2/3) T³` (computed via `Re Z(1 + iy) = tanh(Ty)/y`). -/
lemma deriv2_Z_one : deriv (deriv Z) 1 = (((2 / 3 : ℝ) * T ^ 3 : ℝ) : ℂ) := by
  -- Step 1: On `[0, 1]`, `cosh u ≤ 1 + u²/2 + u⁴/8` and `sinh u ≤ u + u³/6 + u⁵/40`:
  have hstep_mono : ∀ {g g' : ℝ → ℝ}, ContinuousOn g (Set.Icc 0 1) →
      (∀ x ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt g (g' x) x) →
      (∀ x ∈ Set.Ioo (0 : ℝ) 1, 0 ≤ g' x) → g 0 = 0 → ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ g x := by
    intro g g' hc hd hnn hg0 x hx
    have hmono : MonotoneOn g (Set.Icc 0 1) :=
      monotoneOn_of_deriv_nonneg (convex_Icc 0 1) hc
        (fun t ht => (hd t (by rwa [interior_Icc] at ht)).differentiableAt.differentiableWithinAt)
        (fun t ht => by rw [interior_Icc] at ht; rw [(hd t ht).deriv]; exact hnn t ht)
    have := hmono ⟨le_rfl, zero_le_one⟩ hx hx.1; linarith
  have hcosh_le3 : ∀ x ∈ Set.Icc (0 : ℝ) 1, Real.cosh x ≤ 3 := fun x hx => by
    rw [Real.cosh_eq]
    have h1 : Real.exp x ≤ Real.exp 1 := Real.exp_le_exp.mpr hx.2
    have h2 : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [hx.1])
    linarith [Real.exp_one_lt_d9]
  have hsinh1 : ∀ x ∈ Set.Icc (0 : ℝ) 1, Real.sinh x ≤ 3 * x := fun x hx => by
    have := hstep_mono (g := fun t => 3 * t - Real.sinh t) (g' := fun t => 3 - Real.cosh t)
      ((continuous_const.mul continuous_id).sub Real.continuous_sinh).continuousOn
      (fun t _ => by
        have h := ((hasDerivAt_id' t).const_mul 3).sub (Real.hasDerivAt_sinh t)
        convert h using 1; ring)
      (fun t ht => by linarith [hcosh_le3 t ⟨ht.1.le, ht.2.le⟩]) (by simp) x hx
    linarith
  have hcosh2 : ∀ x ∈ Set.Icc (0 : ℝ) 1, Real.cosh x ≤ 1 + (3 / 2) * x ^ 2 := fun x hx => by
    have := hstep_mono (g := fun t => 1 + (3 / 2) * t ^ 2 - Real.cosh t) (g' := fun t => 3 * t - Real.sinh t)
      (((continuous_const.add (continuous_const.mul (continuous_id.pow 2))).sub Real.continuous_cosh)).continuousOn
      (fun t _ => by
        have h := ((hasDerivAt_id' t).pow 2 |>.const_mul (3 / 2 : ℝ) |>.const_add 1).sub (Real.hasDerivAt_cosh t)
        convert h using 1; ring)
      (fun t ht => by linarith [hsinh1 t ⟨ht.1.le, ht.2.le⟩]) (by simp) x hx
    linarith
  have hsinh3 : ∀ x ∈ Set.Icc (0 : ℝ) 1, Real.sinh x ≤ x + (1 / 2) * x ^ 3 := fun x hx => by
    have := hstep_mono (g := fun t => t + (1 / 2) * t ^ 3 - Real.sinh t) (g' := fun t => 1 + (3 / 2) * t ^ 2 - Real.cosh t)
      (((continuous_id.add (continuous_const.mul (continuous_id.pow 3))).sub Real.continuous_sinh)).continuousOn
      (fun t _ => by
        have h := ((hasDerivAt_id' t).add ((hasDerivAt_id' t).pow 3 |>.const_mul (1 / 2 : ℝ))).sub (Real.hasDerivAt_sinh t)
        convert h using 1; ring)
      (fun t ht => by linarith [hcosh2 t ⟨ht.1.le, ht.2.le⟩]) (by simp) x hx
    linarith
  have hcosh4 : ∀ x ∈ Set.Icc (0 : ℝ) 1, Real.cosh x ≤ 1 + x ^ 2 / 2 + x ^ 4 / 8 := fun x hx => by
    have := hstep_mono (g := fun t => 1 + t ^ 2 / 2 + t ^ 4 / 8 - Real.cosh t)
      (g' := fun t => t + (1 / 2) * t ^ 3 - Real.sinh t)
      ((((continuous_const.add ((continuous_id.pow 2).div_const 2)).add
        ((continuous_id.pow 4).div_const 8)).sub Real.continuous_cosh)).continuousOn
      (fun t _ => by
        have h := ((((hasDerivAt_id' t).pow 2 |>.div_const 2 |>.const_add 1).add
          ((hasDerivAt_id' t).pow 4 |>.div_const 8))).sub (Real.hasDerivAt_cosh t)
        convert h using 1; ring)
      (fun t ht => by linarith [hsinh3 t ⟨ht.1.le, ht.2.le⟩]) (by simp) x hx
    linarith
  have hsinh5 : ∀ x ∈ Set.Icc (0 : ℝ) 1, Real.sinh x ≤ x + x ^ 3 / 6 + x ^ 5 / 40 := fun x hx => by
    have := hstep_mono (g := fun t => t + t ^ 3 / 6 + t ^ 5 / 40 - Real.sinh t)
      (g' := fun t => 1 + t ^ 2 / 2 + t ^ 4 / 8 - Real.cosh t)
      ((((continuous_id.add ((continuous_id.pow 3).div_const 6)).add
        ((continuous_id.pow 5).div_const 40)).sub Real.continuous_sinh)).continuousOn
      (fun t _ => by
        have h := (((hasDerivAt_id' t).add ((hasDerivAt_id' t).pow 3 |>.div_const 6)).add
          ((hasDerivAt_id' t).pow 5 |>.div_const 40)).sub (Real.hasDerivAt_sinh t)
        convert h using 1; ring)
      (fun t ht => by linarith [hcosh4 t ⟨ht.1.le, ht.2.le⟩]) (by simp) x hx
    linarith
  -- Step 2: Compute `(A_edge y - T) / y² → -(1/3) T³` as `y = 1/(k+10) → 0+`:
  have hlim_tanh : Tendsto (fun k : ℕ => (A_edge (1 / ((k : ℝ) + 10)) - T) / (1 / ((k : ℝ) + 10)) ^ 2)
      atTop (𝓝 (-(1 / 3 : ℝ) * T ^ 3)) := by
    have hy0 : Tendsto (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 10)) atTop (𝓝 0) := by
      have h := tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right atTop (10 : ℝ) tendsto_natCast_atTop_atTop)
      simpa only [Function.comp_def, one_div] using h
    have hch_lim : Tendsto (fun k : ℕ => Real.cosh (T * (1 / ((k : ℝ) + 10)))) atTop (𝓝 1) := by
      have h1 : Tendsto (fun k : ℕ => T * (1 / ((k : ℝ) + 10))) atTop (𝓝 0) := by
        simpa only [mul_zero] using hy0.const_mul T
      have h2 := (Real.continuous_cosh.tendsto 0).comp h1
      simpa only [Function.comp_def, Real.cosh_zero] using h2
    have hu2_lim : Tendsto (fun k : ℕ => (T * (1 / ((k : ℝ) + 10))) ^ 2) atTop (𝓝 0) := by
      have h1 : Tendsto (fun k : ℕ => T * (1 / ((k : ℝ) + 10))) atTop (𝓝 0) := by
        simpa only [mul_zero] using hy0.const_mul T
      simpa only [zero_pow two_ne_zero] using h1.pow 2
    have hlo_lim : Tendsto (fun k : ℕ => (-(1 / 3 : ℝ) - (1 / 8 : ℝ) * (T * (1 / ((k : ℝ) + 10))) ^ 2) /
        Real.cosh (T * (1 / ((k : ℝ) + 10))) * T ^ 3) atTop (𝓝 (-(1 / 3 : ℝ) * T ^ 3)) := by
      have h1 : Tendsto (fun k : ℕ => -(1 / 3 : ℝ) - (1 / 8 : ℝ) * (T * (1 / ((k : ℝ) + 10))) ^ 2)
          atTop (𝓝 (-(1 / 3 : ℝ))) := by
        simpa only [mul_zero, sub_zero] using tendsto_const_nhds.sub (hu2_lim.const_mul (1 / 8 : ℝ))
      simpa only [Pi.div_apply, div_one] using (h1.div hch_lim one_ne_zero).mul_const (T ^ 3)
    have hhi_lim : Tendsto (fun k : ℕ => (-(1 / 3 : ℝ) + (1 / 40 : ℝ) * (T * (1 / ((k : ℝ) + 10))) ^ 2) /
        Real.cosh (T * (1 / ((k : ℝ) + 10))) * T ^ 3) atTop (𝓝 (-(1 / 3 : ℝ) * T ^ 3)) := by
      have h1 : Tendsto (fun k : ℕ => -(1 / 3 : ℝ) + (1 / 40 : ℝ) * (T * (1 / ((k : ℝ) + 10))) ^ 2)
          atTop (𝓝 (-(1 / 3 : ℝ))) := by
        simpa only [mul_zero, add_zero] using tendsto_const_nhds.add (hu2_lim.const_mul (1 / 40 : ℝ))
      simpa only [Pi.div_apply, div_one] using (h1.div hch_lim one_ne_zero).mul_const (T ^ 3)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_lim hhi_lim
      (Eventually.of_forall fun k => ?_) (Eventually.of_forall fun k => ?_)
    · set y := (1 : ℝ) / ((k : ℝ) + 10)
      set u := T * y
      have hy0 : 0 < y := by positivity
      have hu0 : 0 < u := mul_pos T_pos hy0
      have hu1 : u ≤ 1 := by
        dsimp only [u, y]; unfold T
        have hpi : Real.pi < 4 := Real.pi_lt_four
        have hk : (10 : ℝ) ≤ (k : ℝ) + 10 := by linarith [Nat.cast_nonneg (α := ℝ) k]
        rw [mul_one_div, div_le_one (by positivity)]; linarith
      have hA_eq : (A_edge y - T) / y ^ 2 = ((Real.sinh u - u * Real.cosh u) / (u ^ 3 * Real.cosh u)) * T ^ 3 := by
        unfold A_edge
        rw [ite_eq_right (fun h => absurd h hy0.ne'), Real.tanh_eq_sinh_div_cosh]
        dsimp only [u]
        have hch_ne : Real.cosh (T * y) ≠ 0 := (Real.cosh_pos _).ne'
        field_simp [hy0.ne', T_pos.ne', hch_ne]
      rw [hA_eq]
      refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg T_pos.le 3)
      have h1 := real_sinh_gt_cubic hu0
      have h2 := hcosh4 u ⟨hu0.le, hu1⟩
      have hnum : -(1 / 3 : ℝ) * u ^ 3 - (1 / 8 : ℝ) * u ^ 5 ≤ Real.sinh u - u * Real.cosh u := by
        have hmul := mul_le_mul_of_nonneg_left h2 hu0.le; linarith
      have hdiv := div_le_div_of_nonneg_right hnum (mul_nonneg (pow_nonneg hu0.le 3) (Real.cosh_pos u).le)
      have hrew : (-(1 / 3 : ℝ) * u ^ 3 - (1 / 8 : ℝ) * u ^ 5) / (u ^ 3 * Real.cosh u) =
          (-(1 / 3 : ℝ) - (1 / 8 : ℝ) * u ^ 2) / Real.cosh u := by
        field_simp [hu0.ne', (Real.cosh_pos u).ne']
      rwa [hrew] at hdiv
    · set y := (1 : ℝ) / ((k : ℝ) + 10)
      set u := T * y
      have hy0 : 0 < y := by positivity
      have hu0 : 0 < u := mul_pos T_pos hy0
      have hu1 : u ≤ 1 := by
        dsimp only [u, y]; unfold T
        have hpi : Real.pi < 4 := Real.pi_lt_four
        have hk : (10 : ℝ) ≤ (k : ℝ) + 10 := by linarith [Nat.cast_nonneg (α := ℝ) k]
        rw [mul_one_div, div_le_one (by positivity)]; linarith
      have hA_eq : (A_edge y - T) / y ^ 2 = ((Real.sinh u - u * Real.cosh u) / (u ^ 3 * Real.cosh u)) * T ^ 3 := by
        unfold A_edge
        rw [ite_eq_right (fun h => absurd h hy0.ne'), Real.tanh_eq_sinh_div_cosh]
        dsimp only [u]
        have hch_ne : Real.cosh (T * y) ≠ 0 := (Real.cosh_pos _).ne'
        field_simp [hy0.ne', T_pos.ne', hch_ne]
      rw [hA_eq]
      refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg T_pos.le 3)
      have h1 := hsinh5 u ⟨hu0.le, hu1⟩
      have h2 := cosh_sub_one_ge_poly4 u
      have hnum : Real.sinh u - u * Real.cosh u ≤ -(1 / 3 : ℝ) * u ^ 3 + (1 / 40 : ℝ) * u ^ 5 := by
        have hch : 1 + u ^ 2 / 2 ≤ Real.cosh u := by linarith [show 0 ≤ u ^ 4 / 24 by positivity]
        have hmul := mul_le_mul_of_nonneg_left hch hu0.le; linarith
      have hdiv := div_le_div_of_nonneg_right hnum (mul_nonneg (pow_nonneg hu0.le 3) (Real.cosh_pos u).le)
      have hrew : (-(1 / 3 : ℝ) * u ^ 3 + (1 / 40 : ℝ) * u ^ 5) / (u ^ 3 * Real.cosh u) =
          (-(1 / 3 : ℝ) + (1 / 40 : ℝ) * u ^ 2) / Real.cosh u := by
        field_simp [hu0.ne', (Real.cosh_pos u).ne']
      rwa [hrew] at hdiv
  -- Step 3: Compute the same limit from `f(y) = (Z(1 + iy)).re = A_edge y` via 2nd-order Taylor!
  have hre_eq : (deriv (deriv Z) 1).re = (2 / 3 : ℝ) * T ^ 3 := by
    let f : ℝ → ℝ := fun y => (Z (1 + (y : ℂ) * I)).re
    let f1 : ℝ → ℝ := fun y => (I * deriv Z (1 + (y : ℂ) * I)).re
    let f2 : ℝ → ℝ := fun y => -(deriv (deriv Z) (1 + (y : ℂ) * I)).re
    have hfeq : ∀ y : ℝ, f y = A_edge y := fun y => by
      dsimp only [f]; rw [Z_right y]; simp [mul_re, ofReal_re, ofReal_im]
    have hd1 : ∀ y : ℝ, HasDerivAt f (f1 y) y := fun y => by
      have hmem : (1 : ℂ) + (y : ℂ) * I ∈ U_strip := by simp [U_strip]
      have hline : HasDerivAt (fun t : ℝ => (1 : ℂ) + (t : ℂ) * I) I y := by
        have h1 : HasDerivAt (fun t : ℝ => (t : ℂ)) (1 : ℂ) y := (hasDerivAt_id y).ofReal_comp
        simpa using (h1.mul_const I).const_add (1 : ℂ)
      have hZ := (Z_differentiableAt hmem).hasDerivAt.scomp y hline
      have hre := Complex.reCLM.hasFDerivAt.comp_hasDerivAt y hZ
      simpa only [f, f1, Function.comp_def, Complex.reCLM_apply, smul_eq_mul] using hre
    have hd2 : ∀ y : ℝ, HasDerivAt f1 (f2 y) y := fun y => by
      have hmem : (1 : ℂ) + (y : ℂ) * I ∈ U_strip := by simp [U_strip]
      have hline : HasDerivAt (fun t : ℝ => (1 : ℂ) + (t : ℂ) * I) I y := by
        have h1 : HasDerivAt (fun t : ℝ => (t : ℂ)) (1 : ℂ) y := (hasDerivAt_id y).ofReal_comp
        simpa using (h1.mul_const I).const_add (1 : ℂ)
      have hZ2 := ((Z_differentiableOn.deriv isOpen_U_strip).differentiableAt
        (isOpen_U_strip.mem_nhds hmem)).hasDerivAt.scomp y hline
      have hmul := hZ2.const_mul I
      have hre : HasDerivAt (fun t : ℝ => (I * deriv Z (1 + (t : ℂ) * I)).re)
          (I * (I * deriv (deriv Z) (1 + (y : ℂ) * I))).re y := by
        simpa only [Function.comp_def, Complex.reCLM_apply, smul_eq_mul] using
          Complex.reCLM.hasFDerivAt.comp_hasDerivAt y hmul
      change HasDerivAt (fun t : ℝ => (I * deriv Z (1 + (t : ℂ) * I)).re) (f2 y) y
      convert hre using 1
      dsimp only [f2]
      rw [← mul_assoc, Complex.I_mul_I, neg_one_mul, Complex.neg_re]
    have hf0 : f 0 = T := by rw [hfeq 0, A_edge_zero]
    have hf1_0 : f1 0 = 0 := by dsimp only [f1]; simp [deriv_Z_one]
    have hf2_cont : ContinuousAt f2 0 := by
      have h1U : (1 : ℂ) ∈ U_strip := by simp [U_strip]
      have hline : ContinuousAt (fun y : ℝ => (1 : ℂ) + (y : ℂ) * I) 0 :=
        (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousAt
      have hZ2 : ContinuousAt (deriv (deriv Z)) ((1 : ℂ) + ((0 : ℝ) : ℂ) * I) := by
        have h := (((Z_differentiableOn.deriv isOpen_U_strip).deriv isOpen_U_strip).differentiableAt
          (isOpen_U_strip.mem_nhds h1U)).continuousAt
        simpa using h
      exact (Complex.continuous_re.continuousAt.comp
        (f := fun y : ℝ => deriv (deriv Z) (1 + (y : ℂ) * I))
        (hZ2.comp (f := fun y : ℝ => (1 : ℂ) + (y : ℂ) * I) hline)).neg
    have hlim_Z : Tendsto (fun k : ℕ => (A_edge (1 / ((k : ℝ) + 10)) - T) / (1 / ((k : ℝ) + 10)) ^ 2)
        atTop (𝓝 (-(1 / 2 : ℝ) * (deriv (deriv Z) 1).re)) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      rcases Metric.continuousAt_iff.mp hf2_cont ε hε with ⟨ρ, hρ, hcl⟩
      let K : ℕ := Nat.ceil (2 / ρ) + 1
      refine ⟨K, fun k hk => ?_⟩
      set y := (1 : ℝ) / ((k : ℝ) + 10)
      have hy0 : 0 < y := by positivity
      have hy_lt : y < ρ := by
        have hk1 : (K : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk
        have hK : 2 / ρ < (k : ℝ) + 10 := by dsimp only [K] at hk1; push_cast at hk1; linarith [Nat.le_ceil (2 / ρ)]
        dsimp only [y]; rw [div_lt_iff₀ (by positivity)]
        have := (div_lt_iff₀ hρ).mp hK; linarith
      have ht := taylor2_real_bound
        (f := fun t => f t - (f2 0 / 2) * t ^ 2)
        (f' := fun t => f1 t - f2 0 * t)
        (f'' := fun t => f2 t - f2 0)
        (a := 0) (b := y) (M := ε) le_rfl hy0.le hε.le
        (fun t _ => by
          have h := (hd1 t).sub (((hasDerivAt_id' t).pow 2).const_mul (f2 0 / 2))
          convert h using 1; ring)
        (fun t _ => by
          have h := (hd2 t).sub ((hasDerivAt_id' t).const_mul (f2 0))
          convert h using 1; ring)
        (fun t ht => by
          have h1 := hcl (by rw [Real.dist_eq, sub_zero, abs_of_nonneg ht.1]; exact lt_of_le_of_lt ht.2 hy_lt)
          rw [Real.dist_eq] at h1; exact h1.le)
        y ⟨hy0.le, le_rfl⟩
      have hf2_0 : f2 0 = -(deriv (deriv Z) 1).re := by simp [f2]
      rw [Real.dist_eq]
      have hdiv_eq : (A_edge y - T) / y ^ 2 - -(1 / 2 : ℝ) * (deriv (deriv Z) 1).re =
          (f y - (f2 0 / 2) * y ^ 2 - (f 0 - (f2 0 / 2) * 0 ^ 2) - (f1 0 - f2 0 * 0) * y) / y ^ 2 := by
        rw [hfeq y, hf0, hf1_0, hf2_0]; field_simp [hy0.ne']; ring
      rw [hdiv_eq, abs_div, abs_of_pos (sq_pos_of_pos hy0)]
      have hle : |f y - (f2 0 / 2) * y ^ 2 - (f 0 - (f2 0 / 2) * 0 ^ 2) - (f1 0 - f2 0 * 0) * y| / y ^ 2 ≤ ε / 2 := by
        rw [div_le_iff₀ (sq_pos_of_pos hy0)]; linarith
      linarith
    have heq_lim := tendsto_nhds_unique hlim_tanh hlim_Z
    linarith
  -- Step 4: `(deriv (deriv Z) 1).im = 0` by `Z_conj`:
  have him_eq : (deriv (deriv Z) 1).im = 0 := by
    have hZ2_conj : ∀ s : ℝ, -1 < s → s < 2 → (deriv (deriv Z) (s : ℂ)).im = 0 := by
      -- Since `Z` maps `ℝ` into `ℝ` (`Z_ofReal_im`), its derivatives on `(-1, 2)` are real!
      intro s hs1 hs2
      have h1 : ∀ t : ℝ, -1 < t → t < 2 → (deriv Z (t : ℂ)).im = 0 := by
        intro t ht1 ht2
        have hcomp := (Z_differentiableAt (w := (t : ℂ)) ⟨by simpa using ht1, by simpa using ht2⟩).hasDerivAt.comp_ofReal
        have him_d := Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hcomp
        have h0 : HasDerivAt (fun u : ℝ => (Z (u : ℂ)).im) 0 t := by
          have : (fun u : ℝ => (Z (u : ℂ)).im) = fun _ => 0 := by ext u; exact Z_ofReal_im u
          rw [this]; exact hasDerivAt_const t 0
        exact him_d.unique h0
      have hcomp2 := ((Z_differentiableOn.deriv isOpen_U_strip).differentiableAt
        (isOpen_U_strip.mem_nhds ⟨by simpa using hs1, by simpa using hs2⟩)).hasDerivAt.comp_ofReal
      have him_d2 := Complex.imCLM.hasFDerivAt.comp_hasDerivAt s hcomp2
      have hev : (fun u : ℝ => (deriv Z (u : ℂ)).im) =ᶠ[𝓝 s] 0 := by
        filter_upwards [isOpen_Ioo.mem_nhds (⟨hs1, hs2⟩ : s ∈ Set.Ioo (-1) 2)] with u hu
        exact h1 u hu.1 hu.2
      exact him_d2.unique ((hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq hev)
    simpa using hZ2_conj 1 (by norm_num) (by norm_num)
  exact Complex.ext (by rw [Complex.ofReal_re]; exact hre_eq) (by rw [Complex.ofReal_im]; exact him_eq)

/-- Eq. (70): Local expansion of `a_ε(y) = Re Z(1 + ε - iy)` near `(0, 0)`:
`|a_ε(y) - (T + T ε - (T³/3) y²)| ≤ C_a (ε² + |y|³)` for `|ε| ≤ 1/4`, `|y| ≤ 1/4`. -/
lemma a_eps_local_expansion :
    ∃ C_a : ℝ, 0 < C_a ∧ ∀ ε y : ℝ, |ε| ≤ 1 / 4 → |y| ≤ 1 / 4 →
      |a_eps ε y - (T + T * ε - (T ^ 3 / 3) * y ^ 2)| ≤ C_a * (ε ^ 2 + |y| ^ 3) := by
  -- Bound `‖deriv^[3] Z‖ ≤ M3` on compact closed ball `closedBall 1 (1/2) ⊂ U_strip`:
  have hsub : Metric.closedBall (1 : ℂ) (1 / 2) ⊆ U_strip := fun z hz => by
    have hre : |z.re - 1| ≤ 1 / 2 := by
      calc |z.re - 1| ≤ ‖z - 1‖ := by rw [← Complex.one_re, ← Complex.sub_re]; exact Complex.abs_re_le_norm _
        _ ≤ 1 / 2 := by simpa [Complex.dist_eq] using Metric.mem_closedBall.mp hz
    exact ⟨by linarith [(abs_le.mp hre).1], by linarith [(abs_le.mp hre).2]⟩
  have hZ3_cont : ContinuousOn (deriv (deriv (deriv Z))) (Metric.closedBall (1 : ℂ) (1 / 2)) :=
    (((Z_differentiableOn.deriv isOpen_U_strip).deriv isOpen_U_strip).deriv isOpen_U_strip).continuousOn.mono hsub
  rcases (isCompact_closedBall (1 : ℂ) (1 / 2)).exists_bound_of_continuousOn hZ3_cont with ⟨M3, hM3⟩
  let M3' := max M3 1
  have hM3'_pos : 0 < M3' := lt_of_lt_of_le one_pos (le_max_right _ _)
  refine ⟨T ^ 3 / 3 + 4 * M3', add_pos (div_pos (pow_pos T_pos 3) (by norm_num)) (by positivity), fun ε y hε hy => ?_⟩
  set h : ℂ := (ε : ℂ) - (y : ℂ) * I
  have hh_norm : ‖h‖ ≤ 1 / 2 := by
    calc ‖h‖ ≤ |ε| + |y| := by
          have := Complex.norm_le_abs_re_add_abs_im h
          simpa [h] using this
      _ ≤ 1 / 2 := by linarith
  -- Real path `g(t) = (Z (1 + t * h)).re` on `[0, 1]`, with 3rd derivative `≤ M3' * ‖h‖³`:
  let g : ℝ → ℝ := fun t => (Z (1 + (t : ℂ) * h)).re
  let g1 : ℝ → ℝ := fun t => (h * deriv Z (1 + (t : ℂ) * h)).re
  let g2 : ℝ → ℝ := fun t => (h ^ 2 * deriv (deriv Z) (1 + (t : ℂ) * h)).re
  let g3 : ℝ → ℝ := fun t => (h ^ 3 * deriv (deriv (deriv Z)) (1 + (t : ℂ) * h)).re
  have hpath_mem : ∀ t ∈ Set.Icc (0 : ℝ) 1, (1 : ℂ) + (t : ℂ) * h ∈ Metric.closedBall (1 : ℂ) (1 / 2) := fun t ht => by
    rw [Metric.mem_closedBall, Complex.dist_eq, add_sub_cancel_left, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg ht.1]
    nlinarith [norm_nonneg h, ht.2]
  have hline : ∀ t : ℝ, HasDerivAt (fun s : ℝ => (1 : ℂ) + (s : ℂ) * h) h t := fun t => by
    have h1 : HasDerivAt (fun s : ℝ => (s : ℂ)) (1 : ℂ) t := (hasDerivAt_id t).ofReal_comp
    simpa using (h1.mul_const h).const_add (1 : ℂ)
  have hgd1 : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt g (g1 t) t := fun t ht => by
    have hU := hsub (hpath_mem t ht)
    have hZ := (Z_differentiableAt hU).hasDerivAt.scomp t (hline t)
    have hre := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hZ
    simpa only [g, g1, Function.comp_def, Complex.reCLM_apply, smul_eq_mul] using hre
  have hgd2 : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt g1 (g2 t) t := fun t ht => by
    have hU := hsub (hpath_mem t ht)
    have hZ := ((Z_differentiableOn.deriv isOpen_U_strip).differentiableAt
      (isOpen_U_strip.mem_nhds hU)).hasDerivAt.scomp t (hline t)
    have hre : HasDerivAt (fun s : ℝ => (h * deriv Z (1 + (s : ℂ) * h)).re)
        (h * (h * deriv (deriv Z) (1 + (t : ℂ) * h))).re t := by
      simpa only [Function.comp_def, Complex.reCLM_apply, smul_eq_mul] using
        Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (hZ.const_mul h)
    change HasDerivAt (fun s : ℝ => (h * deriv Z (1 + (s : ℂ) * h)).re) (g2 t) t
    convert hre using 1
    dsimp only [g2]; congr 1; ring
  have hgd3 : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt g2 (g3 t) t := fun t ht => by
    have hU := hsub (hpath_mem t ht)
    have hZ := (((Z_differentiableOn.deriv isOpen_U_strip).deriv isOpen_U_strip).differentiableAt
      (isOpen_U_strip.mem_nhds hU)).hasDerivAt.scomp t (hline t)
    have hre : HasDerivAt (fun s : ℝ => (h ^ 2 * deriv (deriv Z) (1 + (s : ℂ) * h)).re)
        (h ^ 2 * (h * deriv (deriv (deriv Z)) (1 + (t : ℂ) * h))).re t := by
      simpa only [Function.comp_def, Complex.reCLM_apply, smul_eq_mul] using
        Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (hZ.const_mul (h ^ 2))
    change HasDerivAt (fun s : ℝ => (h ^ 2 * deriv (deriv Z) (1 + (s : ℂ) * h)).re) (g3 t) t
    convert hre using 1
    dsimp only [g3]; congr 1; ring
  have hg3_bd : ∀ t ∈ Set.Icc (0 : ℝ) 1, |g3 t| ≤ M3' * ‖h‖ ^ 3 := fun t ht => by
    calc |g3 t| ≤ ‖h ^ 3 * deriv (deriv (deriv Z)) (1 + (t : ℂ) * h)‖ := Complex.abs_re_le_norm _
      _ = ‖h‖ ^ 3 * ‖deriv (deriv (deriv Z)) (1 + (t : ℂ) * h)‖ := by rw [norm_mul, norm_pow]
      _ ≤ ‖h‖ ^ 3 * M3' := mul_le_mul_of_nonneg_left ((hM3 _ (hpath_mem t ht)).trans (le_max_left _ _)) (by positivity)
      _ = M3' * ‖h‖ ^ 3 := mul_comm _ _
  -- Apply `taylor2_real_bound` to `t ↦ g t - (g2 0 / 2) * t²` on `[0, 1]`, whose 2nd deriv is `g2 t - g2 0` with `|g2 t - g2 0| ≤ M3' * ‖h‖³`!
  have hg2_diff : ∀ t ∈ Set.Icc (0 : ℝ) 1, |g2 t - g2 0| ≤ M3' * ‖h‖ ^ 3 := fun t ht => by
    have hmv := Convex.norm_image_sub_le_of_norm_deriv_le (f := g2) (C := M3' * ‖h‖ ^ 3)
      (fun u hu => (hgd3 u hu).differentiableAt)
      (fun u hu => by rw [(hgd3 u hu).deriv, Real.norm_eq_abs]; exact hg3_bd u hu)
      (convex_Icc 0 1) ⟨le_rfl, zero_le_one⟩ ht
    rw [Real.norm_eq_abs, Real.norm_eq_abs, sub_zero, abs_of_nonneg ht.1] at hmv
    nlinarith [ht.2, mul_nonneg hM3'_pos.le (pow_nonneg (norm_nonneg h) 3)]
  have ht := taylor2_real_bound
    (f := fun t => g t - (g2 0 / 2) * t ^ 2)
    (f' := fun t => g1 t - g2 0 * t)
    (f'' := fun t => g2 t - g2 0)
    (a := 0) (b := 1) (M := M3' * ‖h‖ ^ 3) le_rfl zero_le_one (by positivity)
    (fun t ht => by
      have hd := (hgd1 t ht).sub (((hasDerivAt_id' t).pow 2).const_mul (g2 0 / 2))
      convert hd using 1; ring)
    (fun t ht => by
      have hd := (hgd2 t ht).sub ((hasDerivAt_id' t).const_mul (g2 0))
      convert hd using 1; ring)
    hg2_diff 1 ⟨zero_le_one, le_rfl⟩
  have hg1_val : g 1 = a_eps ε y := by
    dsimp only [g, h, a_eps]; congr 2; push_cast; ring
  have hg0_val : g 0 = T := by dsimp only [g]; simp [Z_one]
  have hg1_0 : g1 0 = T * ε := by dsimp only [g1, h]; simp [deriv_Z_one, mul_re]; ring
  have hg2_0 : g2 0 = (2 / 3 : ℝ) * T ^ 3 * (ε ^ 2 - y ^ 2) := by
    dsimp only [g2, h]
    rw [Complex.ofReal_zero, zero_mul, add_zero, deriv2_Z_one, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      mul_zero, sub_zero]
    have hsq_re : (((ε : ℂ) - (y : ℂ) * I) ^ 2).re = ε ^ 2 - y ^ 2 := by
      simp [sq, mul_re]
    rw [hsq_re]; ring
  have hnorm3 : ‖h‖ ^ 3 ≤ 4 * (ε ^ 2 + |y| ^ 3) := by
    have h1 : ‖h‖ ≤ |ε| + |y| := by simpa [h] using Complex.norm_le_abs_re_add_abs_im h
    have h2 : (|ε| + |y|) ^ 3 ≤ 4 * (|ε| ^ 3 + |y| ^ 3) := by
      nlinarith [sq_nonneg (|ε| - |y|), abs_nonneg ε, abs_nonneg y]
    have h3 : |ε| ^ 3 ≤ ε ^ 2 := by
      rw [← sq_abs ε]; nlinarith [sq_nonneg |ε|, abs_nonneg ε]
    calc ‖h‖ ^ 3 ≤ (|ε| + |y|) ^ 3 := pow_le_pow_left₀ (norm_nonneg h) h1 3
      _ ≤ 4 * (|ε| ^ 3 + |y| ^ 3) := h2
      _ ≤ 4 * (ε ^ 2 + |y| ^ 3) := by linarith
  rw [hg1_val, hg0_val, hg1_0, hg2_0] at ht
  simp only [one_pow, mul_one, zero_pow two_ne_zero, mul_zero, sub_zero] at ht
  have htri : |a_eps ε y - (T + T * ε - (T ^ 3 / 3) * y ^ 2)| ≤
      |a_eps ε y - ((2 / 3 : ℝ) * T ^ 3 * (ε ^ 2 - y ^ 2) / 2) - T - T * ε| + (T ^ 3 / 3) * ε ^ 2 := by
    have hrew : a_eps ε y - (T + T * ε - (T ^ 3 / 3) * y ^ 2) =
        (a_eps ε y - ((2 / 3 : ℝ) * T ^ 3 * (ε ^ 2 - y ^ 2) / 2) - T - T * ε) + (T ^ 3 / 3) * ε ^ 2 := by ring
    rw [hrew]
    exact (abs_add_le _ _).trans (by rw [abs_of_nonneg (mul_nonneg (div_nonneg (pow_nonneg T_pos.le 3) (by norm_num)) (sq_nonneg ε))])
  have hbd2 : (M3' * ‖h‖ ^ 3 / 2) ≤ 4 * M3' * (ε ^ 2 + |y| ^ 3) := by
    have h1 := mul_le_mul_of_nonneg_left hnorm3 hM3'_pos.le
    have h2 : 0 ≤ M3' * (ε ^ 2 + |y| ^ 3) := mul_nonneg hM3'_pos.le (add_nonneg (sq_nonneg ε) (pow_nonneg (abs_nonneg y) 3))
    linarith
  have hbd3 : (T ^ 3 / 3) * ε ^ 2 ≤ (T ^ 3 / 3) * (ε ^ 2 + |y| ^ 3) := by
    have : 0 ≤ T ^ 3 / 3 := div_nonneg (pow_nonneg T_pos.le 3) (by norm_num)
    nlinarith [pow_nonneg (abs_nonneg y) 3]
  linarith

/-- Global horizontal bound on `Re ψ(-ε + iy)` off `arcI`:
`Re ψ(-ε + iy) ≤ -κ y² / (1 + y²) + M_psi * ε`. -/
lemma re_psiTilt_left_shift_global {ε y : ℝ} (hε0 : 0 ≤ ε) (hε : ε ≤ epsMax) (hy : y ∉ arcI) :
    (psiTilt (((-ε : ℝ) : ℂ) + (y : ℂ) * I)).re ≤ -kappaTilt * (y ^ 2 / (1 + y ^ 2)) + M_psi * ε := by
  let f : ℝ → ℝ := fun u => (psiTilt ((u : ℂ) + (y : ℂ) * I)).re
  have hopen : IsOpen {w : ℂ | -2 * deltaTilt < w.re ∧ w.re < 2 - 2 * deltaTilt} :=
    (isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt Complex.continuous_re continuous_const)
  have hd : ∀ u ∈ Set.Icc (-ε) 0, HasDerivAt f (deriv psiTilt ((u : ℂ) + (y : ℂ) * I)).re u := fun u hu => by
    have hmem : (u : ℂ) + (y : ℂ) * I ∈ {w : ℂ | -2 * deltaTilt < w.re ∧ w.re < 2 - 2 * deltaTilt} :=
      ⟨by simp; linarith [hu.1, epsMax_le_deltaTilt, deltaTilt_pos],
       by simp; linarith [hu.2, deltaTilt_le_eighth]⟩
    have hline : HasDerivAt (fun t : ℝ => (t : ℂ) + (y : ℂ) * I) (1 : ℂ) u :=
      ((hasDerivAt_id u).ofReal_comp).add_const ((y : ℂ) * I)
    have hpsi := (psiTilt_differentiableOn.differentiableAt (hopen.mem_nhds hmem)).hasDerivAt.scomp u hline
    have hre := Complex.reCLM.hasFDerivAt.comp_hasDerivAt u hpsi
    simpa only [f, Function.comp_def, Complex.reCLM_apply, smul_eq_mul, one_mul] using hre
  have hmv := Convex.norm_image_sub_le_of_norm_deriv_le (f := f) (C := M_psi)
    (fun u hu => (hd u hu).differentiableAt)
    (fun u hu => by
      rw [(hd u hu).deriv, Real.norm_eq_abs]
      exact (Complex.abs_re_le_norm _).trans (norm_psiTilt_le
        (by simp; linarith [hu.1, epsMax_le_deltaTilt])
        (by simp; linarith [hu.2, deltaTilt_pos])).2.1)
    (convex_Icc (-ε) 0) ⟨by linarith, le_rfl⟩ ⟨le_rfl, by linarith⟩
  rw [Real.norm_eq_abs, Real.norm_eq_abs, sub_zero, abs_neg, abs_of_nonneg hε0] at hmv
  have hf0 : f 0 ≤ -kappaTilt * (y ^ 2 / (1 + y ^ 2)) := by
    dsimp only [f]; simp only [ofReal_zero, zero_add]; exact re_psiTilt_left_off_arc hy
  linarith [(abs_le.mp hmv).2]

/-- Local horizontal bound on `Re ψ(-ε + iy)` near `(0, 0)` using `ψ'(0) = 1`:
for any `δ > 0`, there is `r ∈ (0, epsMax]` such that for `0 ≤ ε ≤ r` and `|y| ≤ r`,
`Re ψ(-ε + iy) ≤ -κ y² / (1 + y²) - (1 - δ) ε`. -/
lemma re_psiTilt_left_shift_local {δ : ℝ} (hδ : 0 < δ) :
    ∃ r : ℝ, 0 < r ∧ r ≤ min epsMax 1 ∧ ∀ ε y : ℝ, 0 ≤ ε → ε ≤ r → |y| ≤ r →
      (psiTilt (((-ε : ℝ) : ℂ) + (y : ℂ) * I)).re ≤ -kappaTilt * (y ^ 2 / (1 + y ^ 2)) - (1 - δ) * ε := by
  have hopen : IsOpen {w : ℂ | -2 * deltaTilt < w.re ∧ w.re < 2 - 2 * deltaTilt} :=
    (isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt Complex.continuous_re continuous_const)
  have h0_mem : (0 : ℂ) ∈ {w : ℂ | -2 * deltaTilt < w.re ∧ w.re < 2 - 2 * deltaTilt} :=
    ⟨by simp [deltaTilt_pos], by simp; linarith [deltaTilt_le_eighth]⟩
  have hcont : ContinuousAt (fun w : ℂ => (deriv psiTilt w).re) 0 :=
    Complex.continuous_re.continuousAt.comp
      ((psiTilt_differentiableOn.deriv hopen).differentiableAt (hopen.mem_nhds h0_mem)).continuousAt
  rw [Metric.continuousAt_iff] at hcont
  rcases hcont δ hδ with ⟨ρ, hρ, hcl⟩
  let r : ℝ := min (ρ / 3) (min epsMax 1)
  have hr : 0 < r := lt_min (by positivity) (lt_min epsMax_pos one_pos)
  refine ⟨r, hr, min_le_right _ _, fun ε y hε0 hεr hyr => ?_⟩
  have hnot_arc : y ∉ arcI := by
    intro h; have h52 := h.1; have : r ≤ 1 := (min_le_right _ _).trans (min_le_right _ _); linarith
  have hf0 : (psiTilt ((y : ℂ) * I)).re ≤ -kappaTilt * (y ^ 2 / (1 + y ^ 2)) :=
    re_psiTilt_left_off_arc hnot_arc
  let g : ℝ → ℝ := fun u => (psiTilt ((u : ℂ) + (y : ℂ) * I)).re - (1 - δ) * u
  have hmono : MonotoneOn g (Set.Icc (-ε) 0) := by
    have hd : ∀ u ∈ Set.Icc (-ε) 0, HasDerivAt g ((deriv psiTilt ((u : ℂ) + (y : ℂ) * I)).re - (1 - δ)) u := by
      intro u hu
      have hmem : (u : ℂ) + (y : ℂ) * I ∈ {w : ℂ | -2 * deltaTilt < w.re ∧ w.re < 2 - 2 * deltaTilt} :=
        ⟨by simp; have := (min_le_right (ρ / 3) (min epsMax 1)).trans (min_le_left _ _); linarith [hu.1, epsMax_le_deltaTilt, deltaTilt_pos],
         by simp; linarith [hu.2, deltaTilt_le_eighth]⟩
      have hline : HasDerivAt (fun t : ℝ => (t : ℂ) + (y : ℂ) * I) (1 : ℂ) u :=
        ((hasDerivAt_id u).ofReal_comp).add_const ((y : ℂ) * I)
      have hpsi := (psiTilt_differentiableOn.differentiableAt (hopen.mem_nhds hmem)).hasDerivAt.scomp u hline
      have hre : HasDerivAt (fun t : ℝ => (psiTilt ((t : ℂ) + (y : ℂ) * I)).re) (deriv psiTilt ((u : ℂ) + (y : ℂ) * I)).re u := by
        simpa only [Function.comp_def, Complex.reCLM_apply, smul_eq_mul, one_mul] using
          Complex.reCLM.hasFDerivAt.comp_hasDerivAt u hpsi
      have hsub := hre.sub ((hasDerivAt_id' u).const_mul (1 - δ))
      convert hsub using 1; ring
    refine monotoneOn_of_deriv_nonneg (convex_Icc (-ε) 0)
      (fun u hu => (hd u hu).continuousAt.continuousWithinAt)
      (fun u hu => (hd u (interior_subset hu)).differentiableAt.differentiableWithinAt) fun u hu => ?_
    have hu' := interior_subset hu
    rw [(hd u hu').deriv]
    have hdist : dist ((u : ℂ) + (y : ℂ) * I) 0 < ρ := by
      rw [Complex.dist_eq, sub_zero]
      have h1 : ‖(u : ℂ) + (y : ℂ) * I‖ ≤ |u| + |y| := by
        simpa using Complex.norm_le_abs_re_add_abs_im ((u : ℂ) + (y : ℂ) * I)
      have hu_abs : |u| ≤ r := by rw [abs_of_nonpos hu'.2]; linarith [hu'.1]
      have hr3 : r ≤ ρ / 3 := min_le_left _ _
      linarith
    have h1 := hcl hdist
    rw [Real.dist_eq, deriv_psiTilt_zero, Complex.one_re] at h1
    linarith [(abs_lt.mp h1).1]
  have hle := hmono ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩ (by linarith : -ε ≤ 0)
  simp only [g, ofReal_zero, zero_add, mul_zero, sub_zero] at hle
  linarith

/-! ### 6. Competing-exponents minimization (eqs. (71)–(73)) and total tilted primal bound (eq. (74)) -/

def chiTilt : ℝ := T ^ 2 / 3
def rStarTilt : ℝ := min 1 (kappaTilt / chiTilt)
def cStarTilt : ℝ := rStarTilt - rStarTilt ^ 2 / 2
def tauTilt : ℝ := cStarTilt / 16
def etaArcConst : ℝ := 1 / 10 ^ 12

lemma chiTilt_pos : 0 < chiTilt := by unfold chiTilt; exact div_pos (sq_pos_of_pos T_pos) (by norm_num)
lemma rStarTilt_pos : 0 < rStarTilt := lt_min one_pos (div_pos kappaTilt_pos chiTilt_pos)
lemma rStarTilt_le_one : rStarTilt ≤ 1 := min_le_left _ _
lemma cStarTilt_pos : 0 < cStarTilt := by
  unfold cStarTilt
  have h1 := rStarTilt_pos
  have h2 := rStarTilt_le_one
  nlinarith
lemma cStarTilt_le_half : cStarTilt ≤ 1 / 2 := by
  unfold cStarTilt; nlinarith [sq_nonneg (rStarTilt - 1)]
lemma tauTilt_pos : 0 < tauTilt := div_pos cStarTilt_pos (by norm_num)
lemma tauTilt_le : tauTilt ≤ 1 / 32 := by unfold tauTilt; linarith [cStarTilt_le_half]

/-- Eq. (73): For all `Y ≥ 0`, `c_* ≤ κ Y + (1/2) (max (1 - χ Y) 0)²`. -/
lemma min_quad_tilt {Y : ℝ} (hY : 0 ≤ Y) :
    cStarTilt ≤ kappaTilt * Y + (1 / 2 : ℝ) * (max (1 - chiTilt * Y) 0) ^ 2 := by
  unfold cStarTilt rStarTilt
  by_cases h1 : 1 - chiTilt * Y ≤ 0
  · rw [max_eq_right h1]
    have hY_ge : 1 / chiTilt ≤ Y := by rw [div_le_iff₀ chiTilt_pos]; linarith
    have hkY : kappaTilt / chiTilt ≤ kappaTilt * Y := by
      have := mul_le_mul_of_nonneg_left hY_ge kappaTilt_pos.le
      rwa [mul_one_div] at this
    have hr_le : min 1 (kappaTilt / chiTilt) ≤ kappaTilt / chiTilt := min_le_right _ _
    have hsq : 0 ≤ (min 1 (kappaTilt / chiTilt)) ^ 2 / 2 := by positivity
    linarith
  · push Not at h1
    rw [max_eq_left h1.le]
    set t : ℝ := chiTilt * Y
    have ht0 : 0 ≤ t := mul_nonneg chiTilt_pos.le hY
    have ht1 : t ≤ 1 := by linarith
    have hkY : kappaTilt * Y = (kappaTilt / chiTilt) * t := by
      dsimp only [t]; field_simp [chiTilt_pos.ne']
    rw [hkY]
    set a := kappaTilt / chiTilt
    have hmin_ge : min 1 a - (min 1 a) ^ 2 / 2 ≤ a * t + (1 / 2 : ℝ) * (1 - t) ^ 2 := by
      by_cases ha : 1 ≤ a
      · rw [min_eq_left ha]
        have h2 : (1 - t) ^ 2 / 2 + t ≤ a * t + (1 / 2) * (1 - t) ^ 2 := by nlinarith
        nlinarith [sq_nonneg (1 - t)]
      · push Not at ha
        rw [min_eq_right ha.le]
        nlinarith [sq_nonneg (t - (1 - a))]
    exact hmin_ge

section ClassicalTilt
open Classical

/-- Combined primal cost exponent `E_{ε,q}(y)` (eq. (69)) parameterized by arc saving `η > 0`. -/
def E_cost (η ε q y : ℝ) : ℝ :=
  J_eps ε y + ε * (psiTilt (((-ε : ℝ) : ℂ) + (y : ℂ) * I)).re -
    if y ∈ arcI then η else rateIPlus (q * a_eps ε y)

/-- Explicit 4-region bound at `q = pCrit`: for any `η > 0` and all sufficiently small `ε > 0`,
`∀ y : ℝ, E_cost η ε pCrit y ≤ -(1/2 + 4 τ) ε²`. -/
lemma E_cost_at_pCrit {η : ℝ} (hη : 0 < η) :
    ∃ ε_p : ℝ, 0 < ε_p ∧ ε_p ≤ epsMax ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε_p → ∀ y : ℝ,
      E_cost η ε pCrit y ≤ -(1 / 2 + 4 * tauTilt) * ε ^ 2 := by
  rcases J_eps_uniform_O_sq with ⟨C_J, hC_J, hJ_unif⟩
  rcases a_eps_local_expansion with ⟨C_a, hC_a, ha_loc⟩
  let δ : ℝ := tauTilt / 2
  have hδ : 0 < δ := half_pos tauTilt_pos
  rcases J_eps_local_asymp hδ with ⟨r1, hr1, hr1_max, hJ_loc⟩
  rcases re_psiTilt_left_shift_local hδ with ⟨r2, hr2, hr2_max, hpsi_loc⟩
  let r : ℝ := min (min r1 r2) (1 / 4)
  have hr_pos : 0 < r := lt_min (lt_min hr1 hr2) (by norm_num)
  have hr_r1 : r ≤ r1 := (min_le_left _ _).trans (min_le_left _ _)
  have hr_r2 : r ≤ r2 := (min_le_left _ _).trans (min_le_right _ _)
  have hr_14 : r ≤ 1 / 4 := min_le_right _ _
  have hr_max : r ≤ epsMax := hr_r1.trans hr1_max
  let Ymax : ℝ := (2 * C_J + 2 * M_psi + 4) / kappaTilt
  have hMpsi_pos : 0 < M_psi := M_psi_pos
  have hchi_pos : 0 < chiTilt := chiTilt_pos
  have hkap_pos0 : 0 < kappaTilt := kappaTilt_pos
  have hYmax_pos : 0 < Ymax := div_pos (by linarith) hkap_pos0
  -- Region 4 explicit error constants (all independent of `ε, y`!):
  let C1 : ℝ := pCrit * C_a * (1 + Ymax * Real.sqrt Ymax)
  have hC1_pos : 0 < C1 := by
    dsimp only [C1]; exact mul_pos (mul_pos pCrit_pos hC_a) (by positivity)
  let B0 : ℝ := 1 + chiTilt * Ymax
  have hB0_pos : 0 < B0 := by dsimp only [B0]; linarith [mul_pos hchi_pos hYmax_pos]
  let C_err : ℝ := kappaTilt * Ymax ^ 2 + C1 * B0 + (B0 + C1) ^ 3 / 3
  have hC_err_pos : 0 < C_err := by
    dsimp only [C_err]
    have : 0 < kappaTilt * Ymax ^ 2 := mul_pos hkap_pos0 (sq_pos_of_pos hYmax_pos)
    have : 0 < C1 * B0 := mul_pos hC1_pos hB0_pos
    have : 0 < (B0 + C1) ^ 3 / 3 := by positivity
    linarith
  -- Choose `ε_p > 0` small enough for all 4 regions simultaneously!
  have hden_pos : 0 < 2 * (C_J + M_psi + 1) := by linarith
  let b1 : ℝ := η / (2 * (C_J + M_psi + 1))
  let b2 : ℝ := (kappaTilt * (r ^ 2 / (1 + r ^ 2))) / (2 * (C_J + M_psi + 1))
  let b4a : ℝ := (tauTilt / C_err) ^ 2
  let b4b : ℝ := (1 / (2 * (B0 + C1))) ^ 2
  let ε_p : ℝ := min (min (min r b1) (min b2 b4a)) (min b4b 1)
  have hεp_pos : 0 < ε_p := by
    have hb1 : 0 < b1 := div_pos hη hden_pos
    have hb2 : 0 < b2 := div_pos (mul_pos hkap_pos0 (by positivity)) hden_pos
    have hb4a : 0 < b4a := sq_pos_of_pos (div_pos tauTilt_pos hC_err_pos)
    have hb4b : 0 < b4b := sq_pos_of_pos (by positivity)
    exact lt_min (lt_min (lt_min hr_pos hb1) (lt_min hb2 hb4a)) (lt_min hb4b one_pos)
  have hεp_r : ε_p ≤ r := ((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_left _ _)
  have hεp_b1 : ε_p ≤ b1 := ((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_right _ _)
  have hεp_b2 : ε_p ≤ b2 := ((min_le_left _ _).trans (min_le_right _ _)).trans (min_le_left _ _)
  have hεp_b4a : ε_p ≤ b4a := ((min_le_left _ _).trans (min_le_right _ _)).trans (min_le_right _ _)
  have hεp_b4b : ε_p ≤ b4b := (min_le_right _ _).trans (min_le_left _ _)
  have hεp_1 : ε_p ≤ 1 := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨ε_p, hεp_pos, hεp_r.trans hr_max, fun ε hε0 hε y => ?_⟩
  have hε_r : ε ≤ r := hε.trans hεp_r
  have hε_max : |ε| ≤ epsMax := by rw [abs_of_pos hε0]; exact hε_r.trans hr_max
  have hε_1 : ε ≤ 1 := hε.trans hεp_1
  have h4tau : 1 / 2 + 4 * tauTilt ≤ 1 := by linarith [tauTilt_le]
  have hsq_le_eps : ε ^ 2 ≤ ε := by nlinarith only [hε0, hε_1]
  -- Case 1: `y ∈ arcI`
  by_cases harc : y ∈ arcI
  · unfold E_cost
    rw [ite_eq_left_iff.mpr fun h => (h harc).elim]
    have hJ := (abs_le.mp (hJ_unif ε y hε_max)).2
    have hpsi : (psiTilt (((-ε : ℝ) : ℂ) + (y : ℂ) * I)).re ≤ M_psi :=
      (Complex.re_le_norm _).trans (norm_psiTilt_le
        (by simp; linarith [hε_r.trans hr_max, epsMax_le_deltaTilt])
        (by simp; linarith [deltaTilt_pos])).1
    have hε_b1 : ε ≤ b1 := hε.trans hεp_b1
    have hlin : (C_J + M_psi + 1) * ε ≤ η / 2 := by
      have h1 := (le_div_iff₀ hden_pos).mp hε_b1
      linarith
    have h1 : J_eps ε y + ε * (psiTilt (((-ε : ℝ) : ℂ) + (y : ℂ) * I)).re ≤ (C_J + M_psi) * ε := by
      have h1a : C_J * ε ^ 2 ≤ C_J * ε := mul_le_mul_of_nonneg_left hsq_le_eps hC_J.le
      have h1b : ε * (psiTilt (((-ε : ℝ) : ℂ) + (y : ℂ) * I)).re ≤ ε * M_psi :=
        mul_le_mul_of_nonneg_left hpsi hε0.le
      linarith
    have h2 : (1 / 2 + 4 * tauTilt) * ε ^ 2 ≤ ε := by
      have h2a := mul_le_mul_of_nonneg_right h4tau (sq_nonneg ε)
      linarith
    linarith
  -- Now `y ∉ arcI`:
  · unfold E_cost
    rw [ite_eq_right_iff.mpr fun h => (harc h).elim]
    -- Case 2: `|y| > r`
    by_cases hy_big : r < |y|
    · have hJ := (abs_le.mp (hJ_unif ε y hε_max)).2
      have hpsi := re_psiTilt_left_shift_global hε0.le (hε_r.trans hr_max) harc
      have hI_nn : 0 ≤ rateIPlus (pCrit * a_eps ε y) :=
        rateIPlus_nonneg (mul_pos pCrit_pos (a_eps_pos hε_max y))
      have hrat_ge : r ^ 2 / (1 + r ^ 2) ≤ y ^ 2 / (1 + y ^ 2) := by
        have hsq : r ^ 2 ≤ y ^ 2 := by rw [← sq_abs y]; exact pow_le_pow_left₀ hr_pos.le hy_big.le 2
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith only [hsq]
      have hε_b2 : ε ≤ b2 := hε.trans hεp_b2
      have hlin : (C_J + M_psi + 1) * ε ≤ kappaTilt * (r ^ 2 / (1 + r ^ 2)) / 2 := by
        have h1 := (le_div_iff₀ hden_pos).mp hε_b2
        linarith
      have hlin_eps : (C_J + M_psi + 1) * ε ^ 2 ≤ (kappaTilt * (r ^ 2 / (1 + r ^ 2)) / 2) * ε := by
        have := mul_le_mul_of_nonneg_right hlin hε0.le; linarith
      have hmul_eps := mul_le_mul_of_nonneg_left hpsi hε0.le
      have hmul_rat := mul_le_mul_of_nonneg_left hrat_ge (mul_nonneg hε0.le hkap_pos0.le)
      have h4t_eps : (1 / 2 + 4 * tauTilt) * ε ^ 2 ≤ ε ^ 2 :=
        (mul_le_mul_of_nonneg_right h4tau (sq_nonneg ε)).trans_eq (one_mul _)
      have hkap_nn : 0 ≤ kappaTilt * (r ^ 2 / (1 + r ^ 2)) * ε := mul_nonneg (mul_nonneg hkap_pos0.le (by positivity)) hε0.le
      linarith
    · push Not at hy_big
      -- Now `|y| ≤ r ≤ 1/4`:
      -- Case 3: `Ymax * ε < y²`
      by_cases hy_med : Ymax * ε < y ^ 2
      · have hJ := (abs_le.mp (hJ_unif ε y hε_max)).2
        have hpsi := re_psiTilt_left_shift_global hε0.le (hε_r.trans hr_max) harc
        have hI_nn : 0 ≤ rateIPlus (pCrit * a_eps ε y) :=
          rateIPlus_nonneg (mul_pos pCrit_pos (a_eps_pos hε_max y))
        have hy2_le1 : y ^ 2 ≤ 1 := by rw [← sq_abs y]; nlinarith only [abs_nonneg y, hy_big, hr_14]
        have hrat_ge : y ^ 2 / 2 ≤ y ^ 2 / (1 + y ^ 2) :=
          div_le_div_of_nonneg_left (sq_nonneg y) (by positivity) (by linarith)
        have hY_term : (C_J + M_psi + 2) * ε ≤ kappaTilt * (y ^ 2 / (1 + y ^ 2)) := by
          have h1 : Ymax * ε / 2 ≤ y ^ 2 / (1 + y ^ 2) := by linarith
          have h2 : kappaTilt * (Ymax * ε / 2) = (C_J + M_psi + 2) * ε := by
            dsimp only [Ymax]; field_simp [hkap_pos0.ne']; ring
          have h3 := mul_le_mul_of_nonneg_left h1 hkap_pos0.le
          linarith
        have hmul_eps := mul_le_mul_of_nonneg_left hpsi hε0.le
        have hmul_Y := mul_le_mul_of_nonneg_left hY_term hε0.le
        have h4t_eps : (1 / 2 + 4 * tauTilt) * ε ^ 2 ≤ ε ^ 2 :=
          (mul_le_mul_of_nonneg_right h4tau (sq_nonneg ε)).trans_eq (one_mul _)
        linarith [sq_nonneg ε]
      -- Case 4: `|y| ≤ r` and `y² ≤ Ymax * ε` (competing-exponents core!)
      · push Not at hy_med
        set Y : ℝ := y ^ 2 / ε
        have hY0 : 0 ≤ Y := div_nonneg (sq_nonneg y) hε0.le
        have hY_le : Y ≤ Ymax := (div_le_iff₀ hε0).mpr hy_med
        have hy2_eq : y ^ 2 = Y * ε := (div_mul_cancel₀ (y ^ 2) hε0.ne').symm
        -- Bound `J_eps ε y ≤ (1/2 + δ) ε²`:
        have hJ_ub : J_eps ε y ≤ (1 / 2 + δ) * ε ^ 2 := by
          have h1 := (abs_le.mp (hJ_loc ε y (by rw [abs_of_pos hε0]; exact hε_r.trans hr_r1) (hy_big.trans hr_r1))).2
          linarith
        -- Bound `ε * Re ψ(-ε + iy) ≤ -κ Y ε² + κ Ymax² ε³ - (1 - δ) ε²`:
        have hpsi_ub : ε * (psiTilt (((-ε : ℝ) : ℂ) + (y : ℂ) * I)).re ≤
            -kappaTilt * Y * ε ^ 2 + kappaTilt * Ymax ^ 2 * ε ^ 3 - (1 - δ) * ε ^ 2 := by
          have h1 := hpsi_loc ε y hε0.le (hε_r.trans hr_r2) (hy_big.trans hr_r2)
          have hrat : y ^ 2 - y ^ 4 ≤ y ^ 2 / (1 + y ^ 2) := by
            rw [le_div_iff₀ (by positivity)]; nlinarith [pow_nonneg (sq_nonneg y) 3]
          have hy4 : y ^ 4 ≤ Ymax ^ 2 * ε ^ 2 := by
            have h := pow_le_pow_left₀ (sq_nonneg y) hy_med 2
            rw [mul_pow] at h; linarith
          have h2 : (psiTilt (((-ε : ℝ) : ℂ) + (y : ℂ) * I)).re ≤
              -kappaTilt * Y * ε + kappaTilt * Ymax ^ 2 * ε ^ 2 - (1 - δ) * ε := by
            have hk1 := mul_le_mul_of_nonneg_left hrat kappaTilt_pos.le
            have hk2 := mul_le_mul_of_nonneg_left hy4 kappaTilt_pos.le
            rw [hy2_eq] at h1 hk1; linarith
          have h3 := mul_le_mul_of_nonneg_left h2 hε0.le
          linarith
        -- Bound `rateIPlus (pCrit * a_eps ε y) ≥ (1/2) (max (1 - chiTilt * Y) 0)² ε² - (C1 * B0 + (B0+C1)³/3) ε^(5/2)`:
        set v : ℝ := pCrit * a_eps ε y - 1
        set v0 : ℝ := ε * (1 - chiTilt * Y)
        have hv_diff : |v - v0| ≤ C1 * (ε * Real.sqrt ε) := by
          have ha_bd := ha_loc ε y (by rw [abs_of_pos hε0]; exact hε_r.trans hr_14) (hy_big.trans hr_14)
          have hrew : v - v0 = pCrit * (a_eps ε y - (T + T * ε - (T ^ 3 / 3) * y ^ 2)) := by
            dsimp only [v, v0, chiTilt]
            rw [hy2_eq]
            have hpT : pCrit * T = 1 := pCrit_mul_T
            calc pCrit * a_eps ε y - 1 - ε * (1 - T ^ 2 / 3 * Y)
                = pCrit * a_eps ε y - (pCrit * T) - ε * (pCrit * T) + (pCrit * T) * (T ^ 2 / 3) * (Y * ε) := by
                    rw [hpT]; ring
              _ = pCrit * (a_eps ε y - (T + T * ε - T ^ 3 / 3 * (Y * ε))) := by ring
          rw [hrew, abs_mul, abs_of_pos pCrit_pos]
          have hy3 : |y| ^ 3 ≤ (Ymax * Real.sqrt Ymax) * (ε * Real.sqrt ε) := by
            have hy_le : |y| ≤ Real.sqrt Ymax * Real.sqrt ε := by
              rw [← Real.sqrt_mul hYmax_pos.le, ← Real.sqrt_sq_eq_abs]
              exact Real.sqrt_le_sqrt hy_med
            have h3 := pow_le_pow_left₀ (abs_nonneg y) hy_le 3
            have hsY : Real.sqrt Ymax ^ 3 = Ymax * Real.sqrt Ymax := by
              rw [show Real.sqrt Ymax ^ 3 = Real.sqrt Ymax ^ 2 * Real.sqrt Ymax by ring,
                Real.sq_sqrt hYmax_pos.le]
            have hse : Real.sqrt ε ^ 3 = ε * Real.sqrt ε := by
              rw [show Real.sqrt ε ^ 3 = Real.sqrt ε ^ 2 * Real.sqrt ε by ring,
                Real.sq_sqrt hε0.le]
            rwa [mul_pow, hsY, hse] at h3
          have hε_le_s : ε ≤ Real.sqrt ε := by
            rw [Real.le_sqrt hε0.le hε0.le]; exact hsq_le_eps
          have hε2_le : ε ^ 2 ≤ ε * Real.sqrt ε := by
            nlinarith only [hε0, hε_le_s]
          have hsum : ε ^ 2 + |y| ^ 3 ≤ (1 + Ymax * Real.sqrt Ymax) * (ε * Real.sqrt ε) := by linarith
          calc pCrit * |a_eps ε y - (T + T * ε - T ^ 3 / 3 * y ^ 2)|
              ≤ pCrit * (C_a * (ε ^ 2 + |y| ^ 3)) := mul_le_mul_of_nonneg_left ha_bd pCrit_pos.le
            _ ≤ pCrit * (C_a * ((1 + Ymax * Real.sqrt Ymax) * (ε * Real.sqrt ε))) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum hC_a.le) pCrit_pos.le
            _ = C1 * (ε * Real.sqrt ε) := by dsimp only [C1]; ring
        have hε_le_s : ε ≤ Real.sqrt ε := by
          rw [Real.le_sqrt hε0.le hε0.le]; exact hsq_le_eps
        have hsqrt_le1 : Real.sqrt ε ≤ 1 := by rw [Real.sqrt_le_one]; exact hε_1
        have hv0_abs : |v0| ≤ B0 * ε := by
          dsimp only [v0]; rw [abs_mul, abs_of_pos hε0]
          have h1 : |1 - chiTilt * Y| ≤ B0 := by
            dsimp only [B0]; rw [abs_le]
            have hchiY : 0 ≤ chiTilt * Y := mul_nonneg hchi_pos.le hY0
            have hchiY_le : chiTilt * Y ≤ chiTilt * Ymax := mul_le_mul_of_nonneg_left hY_le hchi_pos.le
            exact ⟨by linarith, by linarith⟩
          exact mul_le_mul_of_nonneg_left h1 hε0.le |>.trans_eq (mul_comm _ _)
        have hv_abs : |v| ≤ (B0 + C1) * ε := by
          calc |v| = |v0 + (v - v0)| := by ring_nf
            _ ≤ |v0| + |v - v0| := abs_add_le _ _
            _ ≤ B0 * ε + C1 * (ε * Real.sqrt ε) := add_le_add hv0_abs hv_diff
            _ ≤ B0 * ε + C1 * ε := by
                have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsqrt_le1 hε0.le) hC1_pos.le
                linarith
            _ = (B0 + C1) * ε := by ring
        have hsqrt_b4b : Real.sqrt ε ≤ 1 / (2 * (B0 + C1)) := by
          rw [Real.sqrt_le_left (by positivity)]; exact hε.trans hεp_b4b
        have hv_half : |v| ≤ 1 / 2 := by
          have h1 : (B0 + C1) * ε ≤ (B0 + C1) * (1 / (2 * (B0 + C1))) :=
            mul_le_mul_of_nonneg_left (hε_le_s.trans hsqrt_b4b) (by positivity)
          have h2 : (B0 + C1) * (1 / (2 * (B0 + C1))) = 1 / 2 := by field_simp [(by positivity : 0 < B0 + C1).ne']
          linarith
        have hI_quad := rateIPlus_quad_bound (v := v) (by linarith [(abs_le.mp hv_half).1])
        have hmax_sq : (max v0 0) ^ 2 / 2 - C1 * B0 * (ε ^ 2 * Real.sqrt ε) ≤ (max v 0) ^ 2 / 2 := by
          have hlip_m : max v0 0 - max v 0 ≤ |v - v0| := by
            have h1 : v0 - v ≤ |v - v0| := by rw [abs_sub_comm]; exact le_abs_self _
            have h2 : 0 ≤ |v - v0| := abs_nonneg _
            have h3 : max v0 0 ≤ max v 0 + |v - v0| := max_le (by linarith [le_max_left v 0]) (by linarith [le_max_right v 0])
            linarith
          have hdiff_sq : (max v0 0) ^ 2 - (max v 0) ^ 2 ≤ 2 * (B0 * ε) * (C1 * (ε * Real.sqrt ε)) := by
            have hfac : (max v0 0) ^ 2 - (max v 0) ^ 2 = (max v0 0 - max v 0) * (max v0 0 + max v 0) := by ring
            rw [hfac]
            by_cases hle_m : max v0 0 ≤ max v 0
            · have : (max v0 0 - max v 0) * (max v0 0 + max v 0) ≤ 0 :=
                mul_nonpos_of_nonpos_of_nonneg (by linarith) (add_nonneg (le_max_right _ _) (le_max_right _ _))
              linarith [mul_nonneg (mul_nonneg two_pos.le (mul_nonneg hB0_pos.le hε0.le))
                (mul_nonneg hC1_pos.le (mul_nonneg hε0.le (Real.sqrt_nonneg ε)))]
            · push Not at hle_m
              have hsum2 : max v0 0 + max v 0 ≤ 2 * (B0 * ε) := by
                have hm0 : max v0 0 ≤ B0 * ε := max_le ((le_abs_self v0).trans hv0_abs) (by positivity)
                linarith
              exact (mul_le_mul (hlip_m.trans hv_diff) hsum2
                (add_nonneg (le_max_right _ _) (le_max_right _ _)) (by positivity)).trans_eq (mul_comm _ _)
          linarith
        have hε3_le : ε ^ 3 ≤ ε ^ 2 * Real.sqrt ε := by
          have := mul_le_mul_of_nonneg_left hε_le_s (sq_nonneg ε)
          linarith [show ε ^ 2 * ε = ε ^ 3 by ring]
        have hI_lb : (max (1 - chiTilt * Y) 0) ^ 2 / 2 * ε ^ 2 -
            (C1 * B0 + (B0 + C1) ^ 3 / 3) * (ε ^ 2 * Real.sqrt ε) ≤ rateIPlus (pCrit * a_eps ε y) := by
          have hv_1 : 1 + v = pCrit * a_eps ε y := by dsimp only [v]; ring
          rw [hv_1] at hI_quad
          have hm0_eq : (max v0 0) ^ 2 / 2 = (max (1 - chiTilt * Y) 0) ^ 2 / 2 * ε ^ 2 := by
            have h1 : max v0 0 = ε * max (1 - chiTilt * Y) 0 := by
              dsimp only [v0]; rw [mul_max_of_nonneg _ _ hε0.le, mul_zero]
            rw [h1, mul_pow]; ring
          have hv3_bd : |v| ^ 3 / 3 ≤ ((B0 + C1) ^ 3 / 3) * (ε ^ 2 * Real.sqrt ε) := by
            have h1 : |v| ^ 3 ≤ (B0 + C1) ^ 3 * ε ^ 3 := by
              rw [← mul_pow]; exact pow_le_pow_left₀ (abs_nonneg v) hv_abs 3
            have h3 : (B0 + C1) ^ 3 * ε ^ 3 ≤ (B0 + C1) ^ 3 * (ε ^ 2 * Real.sqrt ε) :=
              mul_le_mul_of_nonneg_left hε3_le (by positivity)
            linarith
          linarith [(abs_le.mp hI_quad).1]
        -- Put all 3 pieces together and apply `min_quad_tilt`!
        have hmin := min_quad_tilt hY0
        have hmin_eps := mul_le_mul_of_nonneg_right hmin (sq_nonneg ε)
        have hsqrt_b4a : Real.sqrt ε ≤ tauTilt / C_err := by
          rw [Real.sqrt_le_left (div_pos tauTilt_pos hC_err_pos).le]; exact hε.trans hεp_b4a
        have herr_le : C_err * (ε ^ 2 * Real.sqrt ε) ≤ tauTilt * ε ^ 2 := by
          have h1 : C_err * Real.sqrt ε ≤ tauTilt := (le_div_iff₀' hC_err_pos).mp hsqrt_b4a
          have h2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg ε)
          linarith
        have hc_tau : cStarTilt = 16 * tauTilt := by unfold tauTilt; ring
        have hC_err_eq : kappaTilt * Ymax ^ 2 * ε ^ 3 + (C1 * B0 + (B0 + C1) ^ 3 / 3) * (ε ^ 2 * Real.sqrt ε) ≤
            C_err * (ε ^ 2 * Real.sqrt ε) := by
          dsimp only [C_err]
          have := mul_le_mul_of_nonneg_left hε3_le (mul_nonneg hkap_pos0.le (sq_nonneg Ymax))
          linarith
        rw [hc_tau] at hmin_eps
        dsimp only [δ] at hJ_ub hpsi_ub
        linarith [mul_nonneg tauTilt_pos.le (sq_nonneg ε)]

/-- **Section 13 headline theorem (eq. (74))**: for every sufficiently small fixed `ε > 0`,
there exist `δ_q > 0` and `M_primal > 0` such that for every normalized full-rank lattice
`L ⊂ ℝ^n` with `m = n / 2 ≥ M_primal` and `|q - pCrit| ≤ δ_q`,
`|∫ K_{m,ε}(x) dν(x)| ≤ exp(-m (1/2 + 2τ) ε²)`. -/
theorem tilted_primal_bound :
    ∃ ε_primal : ℝ, 0 < ε_primal ∧ ε_primal ≤ epsMax ∧
      ∀ ε : ℝ, 0 < ε → ε ≤ ε_primal →
        ∃ (δ_q M_primal : ℝ), 0 < δ_q ∧ 0 < M_primal ∧
          ∀ {n : ℕ} (hn : 1 ≤ n) {L : Submodule ℤ (Euc n)} (hL : IsFullRankLattice L)
            (_hnorm : (latticeCrossingPair hn hL).supM = 1),
            M_primal ≤ (n : ℝ) / 2 →
            |Real.pi * (lambda1 L) ^ 2 / ((n : ℝ) / 2) - pCrit| ≤ δ_q →
            |∫ x : ℝ, K_tilt ((n : ℝ) / 2) ε x ∂(latticeCrossingPair hn hL).ν| ≤
              Real.exp (-(((n : ℝ) / 2) * (1 / 2 + 2 * tauTilt) * ε ^ 2)) := by
  rcases lattice_arc_saving with ⟨η_arc, ε_arc, M_arc, hη_arc, hε_arc_pos, _, hM_arc, harc_save⟩
  rcases E_cost_at_pCrit hη_arc with ⟨ε_p, hεp_pos, hεp_max, hEp⟩
  rcases uniform_strip_bounds with ⟨M_u, hM_u, hbd_u⟩
  let ε_primal : ℝ := min (min ε_p (kappaTilt / (1 + 6 * tauTilt))) ε_arc
  have hεpr_pos : 0 < ε_primal := lt_min (lt_min hεp_pos (div_pos kappaTilt_pos (by linarith [tauTilt_pos]))) hε_arc_pos
  refine ⟨ε_primal, hεpr_pos, ((min_le_left _ _).trans (min_le_left _ _)).trans hεp_max, fun ε hε0 hε => ?_⟩
  have hε_p : ε ≤ ε_p := hε.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hε_max : ε ≤ epsMax := hε_p.trans hεp_max
  have hε_arc : ε ≤ ε_arc := hε.trans (min_le_right _ _)
  have hε_kap : (1 / 2 + 3 * tauTilt) * ε ^ 2 ≤ kappaTilt * ε := by
    have h1 : ε ≤ kappaTilt / (1 + 6 * tauTilt) := hε.trans ((min_le_left _ _).trans (min_le_right _ _))
    have h2 : ε * (1 + 6 * tauTilt) ≤ kappaTilt := (le_div_iff₀ (by linarith [tauTilt_pos])).mp h1
    nlinarith [tauTilt_pos, hε0]
  let δ_q : ℝ := min (pCrit / 2) (min (tauTilt * ε ^ 2 / M_u) (pCrit - 3 / 5))
  have hp_gt : 3 / 5 < pCrit := by
    unfold pCrit; rw [lt_div_iff₀ Real.pi_pos]; linarith [Real.pi_lt_d2]
  have hδq_pos : 0 < δ_q :=
    lt_min (half_pos pCrit_pos) (lt_min (div_pos (mul_pos tauTilt_pos (sq_pos_of_pos hε0)) hM_u) (sub_pos.mpr hp_gt))
  -- Choose `M_primal` large enough for `lattice_arc_saving` AND to absorb `2 * C_win ≤ exp(m * τ * ε²)`!
  let M_primal : ℝ := max M_arc ((2 * C_win + 1) / (tauTilt * ε ^ 2))
  refine ⟨δ_q, M_primal, hδq_pos, lt_of_lt_of_le (by linarith) (le_max_left _ _), ?_⟩
  intro n hn L hL hnorm hm_ge hq_close
  set m : ℝ := (n : ℝ) / 2
  set q : ℝ := Real.pi * (lambda1 L) ^ 2 / m
  have hm_pos : 0 < m := by dsimp only [m]; positivity
  have hq_pos : 0 < q := by
    have h1 : |q - pCrit| ≤ pCrit / 2 := hq_close.trans (min_le_left _ _)
    linarith [(abs_le.mp h1).1]
  have hq_ge : 3 / 5 ≤ q := by
    have h1 : |q - pCrit| ≤ pCrit - 3 / 5 := hq_close.trans ((min_le_right _ _).trans (min_le_right _ _))
    linarith [(abs_le.mp h1).1]
  have hq_diff : |q - pCrit| * M_u ≤ tauTilt * ε ^ 2 := by
    have h1 : |q - pCrit| ≤ tauTilt * ε ^ 2 / M_u := hq_close.trans ((min_le_right _ _).trans (min_le_left _ _))
    exact (le_div_iff₀ hM_u).mp h1
  -- Step 1: Show `E_cost η_arc ε q y ≤ -(1/2 + 3τ) ε²` for all `y : ℝ`!
  have hEq_le : ∀ y : ℝ, E_cost η_arc ε q y ≤ -(1 / 2 + 3 * tauTilt) * ε ^ 2 := by
    intro y
    have h1 := hEp ε hε0 hε_p y
    by_cases harc : y ∈ arcI
    · have heq : E_cost η_arc ε q y = E_cost η_arc ε pCrit y := by
        unfold E_cost
        rw [ite_eq_left_iff.mpr fun h => (h harc).elim, ite_eq_left_iff.mpr fun h => (h harc).elim]
      rw [heq]; linarith [mul_nonneg tauTilt_pos.le (sq_nonneg ε)]
    · have ha_pos : 0 < a_eps ε y := a_eps_pos (by rw [abs_of_pos hε0]; exact hε_max) y
      have ha_le : a_eps ε y ≤ M_u := by
        unfold a_eps
        exact (Complex.re_le_norm _).trans (hbd_u _ (by simp; linarith [epsMax_le_eighth])
          (by simp; linarith [epsMax_le_eighth])).1
      have hlip := rateIPlus_lipschitz (mul_pos hq_pos ha_pos) (mul_pos pCrit_pos ha_pos)
      have hdiff_I : |rateIPlus (q * a_eps ε y) - rateIPlus (pCrit * a_eps ε y)| ≤ tauTilt * ε ^ 2 := by
        calc |rateIPlus (q * a_eps ε y) - rateIPlus (pCrit * a_eps ε y)|
            ≤ |q * a_eps ε y - pCrit * a_eps ε y| := hlip
          _ = |q - pCrit| * a_eps ε y := by rw [← sub_mul, abs_mul, abs_of_pos ha_pos]
          _ ≤ |q - pCrit| * M_u := mul_le_mul_of_nonneg_left ha_le (abs_nonneg _)
          _ ≤ tauTilt * ε ^ 2 := hq_diff
      unfold E_cost at h1 ⊢
      rw [ite_eq_right_iff.mpr fun h => (harc h).elim] at h1 ⊢
      linarith [(abs_le.mp hdiff_I).1]
  -- Step 2: Apply `tilted_crossing_bound` and bound the shifted integrand pointwise by `exp(ε² - y²) * exp(m * E_cost η_arc ε q y)`!
  let P : NormalizedCrossingPair m q := ⟨latticeCrossingPair hn hL, hnorm⟩
  have hcr := P.tilted_crossing_bound hε0.le hε_max
  have hpt : ∀ y : ℝ,
      Real.exp (ε ^ 2 - y ^ 2) *
        Real.exp (m * ((D (((1 + ε : ℝ) : ℂ) - (y : ℂ) * I)).re +
          ε * (psiTilt (((-ε : ℝ) : ℂ) + (y : ℂ) * I)).re)) *
        ‖laplaceComplex m P.μ (Z (((1 + ε : ℝ) : ℂ) - (y : ℂ) * I))‖ ≤
      Real.exp (-(m * (1 / 2 + 3 * tauTilt) * ε ^ 2)) * Real.exp (1 - y ^ 2) := by
    intro y
    set z : ℂ := Z (((1 + ε : ℝ) : ℂ) - (y : ℂ) * I)
    have ha_pos : 0 < a_eps ε y := a_eps_pos (by rw [abs_of_pos hε0]; exact hε_max) y
    have hf_exp : (a_eps ε y) ^ m * ‖laplaceComplex m P.μ z‖ ≤
        Real.exp (-(m * (if y ∈ arcI then η_arc else rateIPlus (q * a_eps ε y)))) := by
      by_cases harc : y ∈ arcI
      · rw [ite_eq_left_iff.mpr fun h => (h harc).elim]
        have harc_bd := harc_save hn hL hnorm
          (le_trans (le_max_left _ _) hm_ge) hq_ge ε y
          (by rw [abs_of_pos hε0]; exact hε_arc) harc
        simpa [P, z, a_eps, m, mul_comm] using harc_bd
      · rw [ite_eq_right_iff.mpr fun h => (harc h).elim]
        have h1 := P.toCrossingPair.norm_laplaceComplex_μ_le (z := z) ha_pos
        have h2 := P.R_le_exp_neg_rateIPlus (t := a_eps ε y) ha_pos
        have h3 := mul_le_mul_of_nonneg_left h1 (Real.rpow_pos_of_pos ha_pos m).le
        exact h3.trans h2
    have hD_split : Real.exp (m * ((D (((1 + ε : ℝ) : ℂ) - (y : ℂ) * I)).re +
          ε * (psiTilt (((-ε : ℝ) : ℂ) + (y : ℂ) * I)).re)) =
        Real.exp (m * (J_eps ε y + ε * (psiTilt (((-ε : ℝ) : ℂ) + (y : ℂ) * I)).re)) * (a_eps ε y) ^ m := by
      rw [Real.rpow_def_of_pos ha_pos, ← Real.exp_add]
      congr 1; unfold J_eps; ring
    have hε2_le1 : ε ^ 2 ≤ 1 := by nlinarith [hε_max.trans epsMax_le_eighth]
    have hwin : Real.exp (ε ^ 2 - y ^ 2) ≤ Real.exp (1 - y ^ 2) := Real.exp_le_exp.mpr (by linarith)
    calc Real.exp (ε ^ 2 - y ^ 2) *
          Real.exp (m * ((D (((1 + ε : ℝ) : ℂ) - (y : ℂ) * I)).re +
            ε * (psiTilt (((-ε : ℝ) : ℂ) + (y : ℂ) * I)).re)) *
          ‖laplaceComplex m P.μ z‖
        = Real.exp (ε ^ 2 - y ^ 2) *
          Real.exp (m * (J_eps ε y + ε * (psiTilt (((-ε : ℝ) : ℂ) + (y : ℂ) * I)).re)) *
          ((a_eps ε y) ^ m * ‖laplaceComplex m P.μ z‖) := by rw [hD_split]; ring
      _ ≤ Real.exp (1 - y ^ 2) *
          Real.exp (m * (J_eps ε y + ε * (psiTilt (((-ε : ℝ) : ℂ) + (y : ℂ) * I)).re)) *
          Real.exp (-(m * (if y ∈ arcI then η_arc else rateIPlus (q * a_eps ε y)))) :=
          mul_le_mul (mul_le_mul_of_nonneg_right hwin (Real.exp_pos _).le) hf_exp
            (by positivity) (by positivity)
      _ = Real.exp (m * E_cost η_arc ε q y) * Real.exp (1 - y ^ 2) := by
          rw [mul_comm (Real.exp (1 - y ^ 2)), mul_assoc, mul_comm (Real.exp (1 - y ^ 2)),
            ← mul_assoc, ← Real.exp_add]
          congr 2; unfold E_cost; ring
      _ ≤ Real.exp (-(m * (1 / 2 + 3 * tauTilt) * ε ^ 2)) * Real.exp (1 - y ^ 2) := by
          refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le
          have := mul_le_mul_of_nonneg_left (hEq_le y) hm_pos.le
          linarith
  have hint_ub : Integrable (fun y : ℝ => Real.exp (-(m * (1 / 2 + 3 * tauTilt) * ε ^ 2)) * Real.exp (1 - y ^ 2)) volume := by
    have h1 : (fun y : ℝ => Real.exp (-(m * (1 / 2 + 3 * tauTilt) * ε ^ 2)) * Real.exp (1 - y ^ 2)) =
        fun y : ℝ => (Real.exp (-(m * (1 / 2 + 3 * tauTilt) * ε ^ 2)) * Real.exp 1) * Real.exp (-1 * y ^ 2) := by
      ext y; rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
    rw [h1]; exact (integrable_exp_neg_mul_sq one_pos).const_mul _
  have hT2_le : (1 / (2 * Real.pi)) * ∫ y : ℝ, Real.exp (ε ^ 2 - y ^ 2) *
      Real.exp (m * ((D (((1 + ε : ℝ) : ℂ) - (y : ℂ) * I)).re +
        ε * (psiTilt (((-ε : ℝ) : ℂ) + (y : ℂ) * I)).re)) *
      ‖laplaceComplex m P.μ (Z (((1 + ε : ℝ) : ℂ) - (y : ℂ) * I))‖ ≤
      C_win * Real.exp (-(m * (1 / 2 + 3 * tauTilt) * ε ^ 2)) := by
    by_cases hint_l : Integrable (fun y : ℝ => Real.exp (ε ^ 2 - y ^ 2) *
        Real.exp (m * ((D (((1 + ε : ℝ) : ℂ) - (y : ℂ) * I)).re +
          ε * (psiTilt (((-ε : ℝ) : ℂ) + (y : ℂ) * I)).re)) *
        ‖laplaceComplex m P.μ (Z (((1 + ε : ℝ) : ℂ) - (y : ℂ) * I))‖) volume
    · calc (1 / (2 * Real.pi)) * ∫ y : ℝ, _
          ≤ (1 / (2 * Real.pi)) * ∫ y : ℝ, Real.exp (-(m * (1 / 2 + 3 * tauTilt) * ε ^ 2)) * Real.exp (1 - y ^ 2) :=
            mul_le_mul_of_nonneg_left (integral_mono hint_l hint_ub hpt) (by positivity)
        _ = Real.exp (-(m * (1 / 2 + 3 * tauTilt) * ε ^ 2)) * ((1 / (2 * Real.pi)) * ∫ y : ℝ, Real.exp (1 - y ^ 2)) := by
            rw [integral_const_mul]; ring
        _ = C_win * Real.exp (-(m * (1 / 2 + 3 * tauTilt) * ε ^ 2)) := by rw [integral_exp_one_sub_sq]; ring
    · rw [integral_undef hint_l, mul_zero]; exact mul_nonneg C_win_pos.le (Real.exp_pos _).le
  have hT1_le : C_win * Real.exp (-(kappaTilt * ε * m)) ≤
      C_win * Real.exp (-(m * (1 / 2 + 3 * tauTilt) * ε ^ 2)) := by
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) C_win_pos.le
    have := mul_le_mul_of_nonneg_left hε_kap hm_pos.le
    linarith
  -- Step 3: Absorb `2 * C_win` using `m * tauTilt * ε² ≥ 2 * C_win + 1`!
  have habsorb : 2 * C_win * Real.exp (-(m * (1 / 2 + 3 * tauTilt) * ε ^ 2)) ≤
      Real.exp (-(m * (1 / 2 + 2 * tauTilt) * ε ^ 2)) := by
    have hbig : 2 * C_win ≤ Real.exp (m * tauTilt * ε ^ 2) := by
      have hm2 : (2 * C_win + 1) / (tauTilt * ε ^ 2) ≤ m := le_trans (le_max_right _ _) hm_ge
      have h1 : 2 * C_win + 1 ≤ m * (tauTilt * ε ^ 2) :=
        (div_le_iff₀ (mul_pos tauTilt_pos (sq_pos_of_pos hε0))).mp hm2
      linarith [Real.add_one_le_exp (m * tauTilt * ε ^ 2)]
    have hmul := mul_le_mul_of_nonneg_right hbig (Real.exp_pos (-(m * (1 / 2 + 3 * tauTilt) * ε ^ 2))).le
    rwa [← Real.exp_add, show m * tauTilt * ε ^ 2 + -(m * (1 / 2 + 3 * tauTilt) * ε ^ 2) =
      -(m * (1 / 2 + 2 * tauTilt) * ε ^ 2) by ring] at hmul
  calc |∫ x : ℝ, K_tilt m ε x ∂P.ν|
      ≤ C_win * Real.exp (-(kappaTilt * ε * m)) +
        (1 / (2 * Real.pi)) * ∫ y : ℝ, Real.exp (ε ^ 2 - y ^ 2) *
          Real.exp (m * ((D (((1 + ε : ℝ) : ℂ) - (y : ℂ) * I)).re +
            ε * (psiTilt (((-ε : ℝ) : ℂ) + (y : ℂ) * I)).re)) *
          ‖laplaceComplex m P.μ (Z (((1 + ε : ℝ) : ℂ) - (y : ℂ) * I))‖ := hcr.2
    _ ≤ C_win * Real.exp (-(m * (1 / 2 + 3 * tauTilt) * ε ^ 2)) +
        C_win * Real.exp (-(m * (1 / 2 + 3 * tauTilt) * ε ^ 2)) := add_le_add hT1_le hT2_le
    _ = 2 * C_win * Real.exp (-(m * (1 / 2 + 3 * tauTilt) * ε ^ 2)) := by ring
    _ ≤ Real.exp (-(m * (1 / 2 + 2 * tauTilt) * ε ^ 2)) := habsorb

end ClassicalTilt

end HermiteBeyondPiSq
