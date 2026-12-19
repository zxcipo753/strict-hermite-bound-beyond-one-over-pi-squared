module

public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Complex.RemovableSingularity
public import Mathlib.Analysis.Complex.AbsMax
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

@[expose] public section

/-!
# Complex Analysis Tools: Rectangle Cauchy Formula, Strip Contour Shifting, Harmonic Minimum Principle

Self-contained complex analysis infrastructure used throughout both Part I and Part II:
1. Exact rectangle boundary integral of `(w - z₀)⁻¹` equals `2πi`.
2. Rectangle Cauchy integral formula (for arbitrary interior point `z₀`) via `Complex.differentiableOn_dslope`.
3. Vertical contour shifting on strips (with and without an interior simple pole).
4. Horizontal contour shifting across a simple pole (for the analytic tilt `ψ`).
5. Harmonic minimum principle and strong minimum principle on vertical strips via `exp (-h)`.
-/

noncomputable section

open Set Filter MeasureTheory Topology Complex
open scoped Real Interval

namespace HermiteBeyondPiSq

/-! ### 1. Exact integral of `(w - z₀)⁻¹` around a rectangle -/

private lemma arctan_add_arctan_inv_pos {x : ℝ} (hx : 0 < x) :
    Real.arctan x + Real.arctan x⁻¹ = Real.pi / 2 := by
  have h := Real.arctan_inv_of_pos hx
  linarith

private lemma integral_real_part_inv_horiz (x₀ η a b : ℝ) (hη : η ≠ 0) :
    ∫ x in a..b, (x - x₀) / ((x - x₀) ^ 2 + η ^ 2) =
      (1 / 2 : ℝ) * Real.log ((b - x₀) ^ 2 + η ^ 2) -
        (1 / 2 : ℝ) * Real.log ((a - x₀) ^ 2 + η ^ 2) := by
  have hpos : ∀ x : ℝ, 0 < (x - x₀) ^ 2 + η ^ 2 := fun x => by positivity
  have hd : ∀ x ∈ Set.uIcc a b, HasDerivAt
      (fun t : ℝ => (1 / 2 : ℝ) * Real.log ((t - x₀) ^ 2 + η ^ 2))
      ((x - x₀) / ((x - x₀) ^ 2 + η ^ 2)) x := by
    intro x _
    have h1 : HasDerivAt (fun t : ℝ => (t - x₀) ^ 2 + η ^ 2) (2 * (x - x₀)) x := by
      have hsub : HasDerivAt (fun t : ℝ => t - x₀) 1 x := (hasDerivAt_id x).sub_const x₀
      simpa using (hsub.pow 2).add_const (η ^ 2)
    have h2 := (h1.log (hpos x).ne').const_mul (1 / 2 : ℝ)
    convert h2 using 1
    ring
  have hint : IntervalIntegrable (fun x : ℝ => (x - x₀) / ((x - x₀) ^ 2 + η ^ 2)) volume a b := by
    refine Continuous.intervalIntegrable ?_ a b
    exact (continuous_id.sub continuous_const).div
      (((continuous_id.sub continuous_const).pow 2).add continuous_const) (fun x => (hpos x).ne')
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint

private lemma integral_imag_part_inv_horiz (x₀ η a b : ℝ) (hη : η ≠ 0) :
    ∫ x in a..b, η / ((x - x₀) ^ 2 + η ^ 2) =
      Real.arctan ((b - x₀) / η) - Real.arctan ((a - x₀) / η) := by
  have hpos : ∀ x : ℝ, 0 < (x - x₀) ^ 2 + η ^ 2 := fun x => by positivity
  have hd : ∀ x ∈ Set.uIcc a b, HasDerivAt
      (fun t : ℝ => Real.arctan ((t - x₀) / η))
      (η / ((x - x₀) ^ 2 + η ^ 2)) x := by
    intro x _
    have h1 : HasDerivAt (fun t : ℝ => (t - x₀) / η) (1 / η) x := by
      simpa using ((hasDerivAt_id x).sub_const x₀).div_const η
    have h2 := (Real.hasDerivAt_arctan ((x - x₀) / η)).comp x h1
    change HasDerivAt (Real.arctan ∘ fun t : ℝ => (t - x₀) / η) _ x
    convert h2 using 1
    field_simp [hη, (hpos x).ne']
    ring
  have hint : IntervalIntegrable (fun x : ℝ => η / ((x - x₀) ^ 2 + η ^ 2)) volume a b := by
    refine Continuous.intervalIntegrable ?_ a b
    exact continuous_const.div
      (((continuous_id.sub continuous_const).pow 2).add continuous_const) (fun x => (hpos x).ne')
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint

private lemma integral_inv_horiz (x₀ η a b : ℝ) (hη : η ≠ 0) :
    ∫ x : ℝ in a..b, ((x : ℂ) - (x₀ : ℂ) + (η : ℂ) * I)⁻¹ =
      (((1 / 2 : ℝ) * Real.log ((b - x₀) ^ 2 + η ^ 2) -
        (1 / 2 : ℝ) * Real.log ((a - x₀) ^ 2 + η ^ 2) : ℝ) : ℂ) -
      (((Real.arctan ((b - x₀) / η) - Real.arctan ((a - x₀) / η) : ℝ) : ℂ) * I) := by
  have hpos : ∀ x : ℝ, 0 < (x - x₀) ^ 2 + η ^ 2 := fun x => by positivity
  have hdecomp : ∀ x : ℝ, ((x : ℂ) - (x₀ : ℂ) + (η : ℂ) * I)⁻¹ =
      (((x - x₀) / ((x - x₀) ^ 2 + η ^ 2) : ℝ) : ℂ) +
      ((-(η / ((x - x₀) ^ 2 + η ^ 2)) : ℝ) : ℂ) * I := by
    intro x
    have hne : ((x : ℂ) - (x₀ : ℂ) + (η : ℂ) * I) ≠ 0 := by
      intro h
      have him := congrArg Complex.im h
      simp at him
      exact hη him
    apply inv_eq_of_mul_eq_one_right
    apply Complex.ext
    · simp only [mul_re, add_re, sub_re, ofReal_re, mul_im, add_im, sub_im, ofReal_im,
        I_re, I_im, mul_zero, mul_one, sub_zero, add_zero, one_re]
      field_simp [(hpos x).ne']
      ring
    · simp only [mul_re, add_re, sub_re, ofReal_re, mul_im, add_im, sub_im, ofReal_im,
        I_re, I_im, mul_zero, mul_one, sub_zero, add_zero, one_im]
      field_simp [(hpos x).ne']
      ring
  simp_rw [hdecomp]
  have hint1 : IntervalIntegrable (fun x : ℝ => (((x - x₀) / ((x - x₀) ^ 2 + η ^ 2) : ℝ) : ℂ))
      volume a b := by
    refine Continuous.intervalIntegrable ?_ a b
    exact Complex.continuous_ofReal.comp ((continuous_id.sub continuous_const).div
      (((continuous_id.sub continuous_const).pow 2).add continuous_const) (fun x => (hpos x).ne'))
  have hint2 : IntervalIntegrable (fun x : ℝ => ((-(η / ((x - x₀) ^ 2 + η ^ 2)) : ℝ) : ℂ) * I)
      volume a b := by
    refine Continuous.intervalIntegrable ?_ a b
    exact (Complex.continuous_ofReal.comp ((continuous_const.div
      (((continuous_id.sub continuous_const).pow 2).add continuous_const)
      (fun x => (hpos x).ne')).neg)).mul continuous_const
  rw [intervalIntegral.integral_add hint1 hint2, intervalIntegral.integral_mul_const]
  rw [intervalIntegral.integral_ofReal, intervalIntegral.integral_ofReal]
  rw [intervalIntegral.integral_neg, integral_real_part_inv_horiz x₀ η a b hη,
      integral_imag_part_inv_horiz x₀ η a b hη]
  push_cast
  ring

private lemma integral_inv_vert (ξ y₀ c d : ℝ) (hξ : ξ ≠ 0) :
    I * (∫ y : ℝ in c..d, ((ξ : ℂ) + ((y : ℂ) - (y₀ : ℂ)) * I)⁻¹) =
      (((1 / 2 : ℝ) * Real.log (ξ ^ 2 + (d - y₀) ^ 2) -
        (1 / 2 : ℝ) * Real.log (ξ ^ 2 + (c - y₀) ^ 2) : ℝ) : ℂ) +
      (((Real.arctan ((d - y₀) / ξ) - Real.arctan ((c - y₀) / ξ) : ℝ) : ℂ) * I) := by
  have hpos : ∀ y : ℝ, 0 < (y - y₀) ^ 2 + ξ ^ 2 := fun y => by positivity
  have hmul : ∀ y : ℝ, I * ((ξ : ℂ) + ((y : ℂ) - (y₀ : ℂ)) * I)⁻¹ =
      ((y : ℂ) - (y₀ : ℂ) + ((-ξ : ℝ) : ℂ) * I)⁻¹ := by
    intro y
    have hne1 : ((ξ : ℂ) + ((y : ℂ) - (y₀ : ℂ)) * I) ≠ 0 := by
      intro h; have hre := congrArg Complex.re h; simp at hre; exact hξ hre
    have hne2 : ((y : ℂ) - (y₀ : ℂ) + ((-ξ : ℝ) : ℂ) * I) ≠ 0 := by
      intro h; have him := congrArg Complex.im h; simp at him; exact hξ him
    have heq : ((ξ : ℂ) + ((y : ℂ) - (y₀ : ℂ)) * I) =
        I * ((y : ℂ) - (y₀ : ℂ) + ((-ξ : ℝ) : ℂ) * I) := by
      push_cast; ring_nf; simp [I_sq]
    rw [heq, mul_inv, ← mul_assoc]
    have : I * I⁻¹ = 1 := mul_inv_cancel₀ I_ne_zero
    rw [this, one_mul]
  rw [← intervalIntegral.integral_const_mul]
  simp_rw [hmul]
  rw [integral_inv_horiz y₀ (-ξ) c d (neg_ne_zero.mpr hξ)]
  have hlog : ∀ y : ℝ, (y - y₀) ^ 2 + (-ξ) ^ 2 = ξ ^ 2 + (y - y₀) ^ 2 := fun y => by ring
  have harc : ∀ y : ℝ, Real.arctan ((y - y₀) / (-ξ)) = -Real.arctan ((y - y₀) / ξ) := fun y => by
    rw [div_neg, Real.arctan_neg]
  simp_rw [hlog, harc]
  push_cast
  ring

/-- The counterclockwise boundary integral of `(w - z₀)⁻¹` around a rectangle `[a, b] × [c, d]`
containing `z₀` strictly in its interior equals `2πi`. -/
theorem integral_boundary_rect_inv_sub {a b c d : ℝ} {z₀ : ℂ}
    (ha : a < z₀.re) (hb : z₀.re < b) (hc : c < z₀.im) (hd : z₀.im < d) :
    (∫ x : ℝ in a..b, ((x : ℂ) + (c : ℂ) * I - z₀)⁻¹) -
      (∫ x : ℝ in a..b, ((x : ℂ) + (d : ℂ) * I - z₀)⁻¹) +
      I * (∫ y : ℝ in c..d, ((b : ℂ) + (y : ℂ) * I - z₀)⁻¹) -
      I * (∫ y : ℝ in c..d, ((a : ℂ) + (y : ℂ) * I - z₀)⁻¹) =
      2 * (Real.pi : ℂ) * I := by
  set x₀ := z₀.re
  set y₀ := z₀.im
  have hz₀ : z₀ = (x₀ : ℂ) + (y₀ : ℂ) * I := (Complex.re_add_im z₀).symm
  have hrew_h : ∀ (y : ℝ) (x : ℝ), (x : ℂ) + (y : ℂ) * I - z₀ =
      (x : ℂ) - (x₀ : ℂ) + ((y - y₀ : ℝ) : ℂ) * I := fun y x => by
    rw [hz₀]; push_cast; ring
  have hrew_v : ∀ (x : ℝ) (y : ℝ), (x : ℂ) + (y : ℂ) * I - z₀ =
      ((x - x₀ : ℝ) : ℂ) + ((y : ℂ) - (y₀ : ℂ)) * I := fun x y => by
    rw [hz₀]; push_cast; ring
  have ihc : (∫ x : ℝ in a..b, ((x : ℂ) + (c : ℂ) * I - z₀)⁻¹) =
      ∫ x : ℝ in a..b, ((x : ℂ) - (x₀ : ℂ) + ((c - y₀ : ℝ) : ℂ) * I)⁻¹ := by
    simp_rw [hrew_h]
  have ihd : (∫ x : ℝ in a..b, ((x : ℂ) + (d : ℂ) * I - z₀)⁻¹) =
      ∫ x : ℝ in a..b, ((x : ℂ) - (x₀ : ℂ) + ((d - y₀ : ℝ) : ℂ) * I)⁻¹ := by
    simp_rw [hrew_h]
  have ivb : (∫ y : ℝ in c..d, ((b : ℂ) + (y : ℂ) * I - z₀)⁻¹) =
      ∫ y : ℝ in c..d, (((b - x₀ : ℝ) : ℂ) + ((y : ℂ) - (y₀ : ℂ)) * I)⁻¹ := by
    simp_rw [hrew_v]
  have iva : (∫ y : ℝ in c..d, ((a : ℂ) + (y : ℂ) * I - z₀)⁻¹) =
      ∫ y : ℝ in c..d, (((a - x₀ : ℝ) : ℂ) + ((y : ℂ) - (y₀ : ℂ)) * I)⁻¹ := by
    simp_rw [hrew_v]
  rw [ihc, ihd, ivb, iva,
      integral_inv_horiz x₀ (c - y₀) a b (sub_ne_zero.mpr hc.ne),
      integral_inv_horiz x₀ (d - y₀) a b (sub_ne_zero.mpr hd.ne'),
      integral_inv_vert (b - x₀) y₀ c d (sub_ne_zero.mpr hb.ne'),
      integral_inv_vert (a - x₀) y₀ c d (sub_ne_zero.mpr ha.ne)]
  have h1 : 0 < b - x₀ := sub_pos.mpr hb
  have h2 : 0 < x₀ - a := sub_pos.mpr ha
  have h3 : 0 < d - y₀ := sub_pos.mpr hd
  have h4 : 0 < y₀ - c := sub_pos.mpr hc
  have hp1 : Real.arctan ((b - x₀) / (d - y₀)) + Real.arctan ((d - y₀) / (b - x₀)) = Real.pi / 2 := by
    have := arctan_add_arctan_inv_pos (div_pos h1 h3)
    rwa [inv_div] at this
  have hp2 : Real.arctan ((x₀ - a) / (d - y₀)) + Real.arctan ((d - y₀) / (x₀ - a)) = Real.pi / 2 := by
    have := arctan_add_arctan_inv_pos (div_pos h2 h3)
    rwa [inv_div] at this
  have hp3 : Real.arctan ((b - x₀) / (y₀ - c)) + Real.arctan ((y₀ - c) / (b - x₀)) = Real.pi / 2 := by
    have := arctan_add_arctan_inv_pos (div_pos h1 h4)
    rwa [inv_div] at this
  have hp4 : Real.arctan ((x₀ - a) / (y₀ - c)) + Real.arctan ((y₀ - c) / (x₀ - a)) = Real.pi / 2 := by
    have := arctan_add_arctan_inv_pos (div_pos h2 h4)
    rwa [inv_div] at this
  -- Rewrite negative arguments of arctan
  have ha1 : (a - x₀) / (c - y₀) = (x₀ - a) / (y₀ - c) := by
    rw [← neg_sub x₀ a, ← neg_sub y₀ c, neg_div_neg_eq]
  have ha2 : (b - x₀) / (c - y₀) = -((b - x₀) / (y₀ - c)) := by
    rw [← neg_sub y₀ c, div_neg]
  have ha3 : (a - x₀) / (d - y₀) = -((x₀ - a) / (d - y₀)) := by
    rw [← neg_sub x₀ a, neg_div]
  have ha4 : (c - y₀) / (b - x₀) = -((y₀ - c) / (b - x₀)) := by
    rw [← neg_sub y₀ c, neg_div]
  have ha5 : (d - y₀) / (a - x₀) = -((d - y₀) / (x₀ - a)) := by
    rw [← neg_sub x₀ a, div_neg]
  have ha6 : (c - y₀) / (a - x₀) = (y₀ - c) / (x₀ - a) := by
    rw [← neg_sub y₀ c, ← neg_sub x₀ a, neg_div_neg_eq]
  rw [ha1, ha2, ha3, ha4, ha5, ha6]
  simp only [Real.arctan_neg]
  -- Check equality of real and imaginary parts
  apply Complex.ext
  · simp; ring
  · simp; linarith

/-! ### 2. Rectangle Cauchy Integral Formula -/

/-- Rectangle Cauchy integral formula: if `F` is holomorphic on a closed rectangle
`[a, b] × [c, d]` and `z₀` lies in the open interior `(a, b) × (c, d)`, then
`∮ F(w) / (w - z₀) dw = 2πi F(z₀)`. -/
theorem cauchy_rect_formula {a b c d : ℝ} {z₀ : ℂ} {F : ℂ → ℂ}
    (ha : a < z₀.re) (hb : z₀.re < b) (hc : c < z₀.im) (hd : z₀.im < d)
    (hF : DifferentiableOn ℂ F (Set.Icc a b ×ℂ Set.Icc c d)) :
    (∫ x : ℝ in a..b, F ((x : ℂ) + (c : ℂ) * I) / ((x : ℂ) + (c : ℂ) * I - z₀)) -
      (∫ x : ℝ in a..b, F ((x : ℂ) + (d : ℂ) * I) / ((x : ℂ) + (d : ℂ) * I - z₀)) +
      I * (∫ y : ℝ in c..d, F ((b : ℂ) + (y : ℂ) * I) / ((b : ℂ) + (y : ℂ) * I - z₀)) -
      I * (∫ y : ℝ in c..d, F ((a : ℂ) + (y : ℂ) * I) / ((a : ℂ) + (y : ℂ) * I - z₀)) =
      2 * (Real.pi : ℂ) * I * F z₀ := by
  have hab : a ≤ b := (ha.trans hb).le
  have hcd : c ≤ d := (hc.trans hd).le
  have hrect_eq : ([[a, b]] ×ℂ [[c, d]]) = (Set.Icc a b ×ℂ Set.Icc c d) := by
    rw [Set.uIcc_of_le hab, Set.uIcc_of_le hcd]
  have hz₀_nhds : (Set.Icc a b ×ℂ Set.Icc c d) ∈ 𝓝 z₀ := by
    have hopen : IsOpen (Set.Ioo a b ×ℂ Set.Ioo c d) := isOpen_Ioo.reProdIm isOpen_Ioo
    have hmem : z₀ ∈ (Set.Ioo a b ×ℂ Set.Ioo c d) := ⟨⟨ha, hb⟩, ⟨hc, hd⟩⟩
    exact Filter.mem_of_superset (hopen.mem_nhds hmem)
      (Set.inter_subset_inter (Set.preimage_mono Set.Ioo_subset_Icc_self)
        (Set.preimage_mono Set.Ioo_subset_Icc_self))
  have hd_dslope : DifferentiableOn ℂ (dslope F z₀) ([[a, b]] ×ℂ [[c, d]]) := by
    rw [hrect_eq]
    exact (Complex.differentiableOn_dslope hz₀_nhds).mpr hF
  have hzero := Complex.integral_boundary_rect_eq_zero_of_differentiableOn
    (dslope F z₀) (⟨a, c⟩ : ℂ) (⟨b, d⟩ : ℂ) (by simpa using hd_dslope)
  simp only [smul_eq_mul] at hzero
  -- On every boundary edge, `w ≠ z₀`, so `dslope F z₀ w = (F w - F z₀) / (w - z₀)`.
  have hne_bot : ∀ x : ℝ, (x : ℂ) + (c : ℂ) * I ≠ z₀ := fun x h => by
    have := congrArg Complex.im h; simp at this; linarith
  have hne_top : ∀ x : ℝ, (x : ℂ) + (d : ℂ) * I ≠ z₀ := fun x h => by
    have := congrArg Complex.im h; simp at this; linarith
  have hne_right : ∀ y : ℝ, (b : ℂ) + (y : ℂ) * I ≠ z₀ := fun y h => by
    have := congrArg Complex.re h; simp at this; linarith
  have hne_left : ∀ y : ℝ, (a : ℂ) + (y : ℂ) * I ≠ z₀ := fun y h => by
    have := congrArg Complex.re h; simp at this; linarith
  have hdslope_eq : ∀ {w : ℂ}, w ≠ z₀ →
      dslope F z₀ w = F w / (w - z₀) - F z₀ * (w - z₀)⁻¹ := fun hne => by
    rw [dslope_of_ne _ hne, slope_def_field, sub_div]
    simp_rw [div_eq_mul_inv]
  have hcont_F : ContinuousOn F (Set.Icc a b ×ℂ Set.Icc c d) := hF.continuousOn
  have hint_bot_F : IntervalIntegrable (fun x : ℝ => F ((x : ℂ) + (c : ℂ) * I) / ((x : ℂ) + (c : ℂ) * I - z₀)) volume a b := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le hab]
    refine (hcont_F.comp ?_ ?_).div ?_ (fun x _ => sub_ne_zero.mpr (hne_bot x))
    · exact (Complex.continuous_ofReal.add continuous_const).continuousOn
    · intro x hx; exact ⟨by simpa using hx, by simpa using hcd⟩
    · exact ((Complex.continuous_ofReal.add continuous_const).sub continuous_const).continuousOn
  have hint_top_F : IntervalIntegrable (fun x : ℝ => F ((x : ℂ) + (d : ℂ) * I) / ((x : ℂ) + (d : ℂ) * I - z₀)) volume a b := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le hab]
    refine (hcont_F.comp ?_ ?_).div ?_ (fun x _ => sub_ne_zero.mpr (hne_top x))
    · exact (Complex.continuous_ofReal.add continuous_const).continuousOn
    · intro x hx; exact ⟨by simpa using hx, by simpa using hcd⟩
    · exact ((Complex.continuous_ofReal.add continuous_const).sub continuous_const).continuousOn
  have hint_right_F : IntervalIntegrable (fun y : ℝ => F ((b : ℂ) + (y : ℂ) * I) / ((b : ℂ) + (y : ℂ) * I - z₀)) volume c d := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le hcd]
    refine (hcont_F.comp ?_ ?_).div ?_ (fun y _ => sub_ne_zero.mpr (hne_right y))
    · exact (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousOn
    · intro y hy; exact ⟨by simpa using hab, by simpa using hy⟩
    · exact ((continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).sub continuous_const).continuousOn
  have hint_left_F : IntervalIntegrable (fun y : ℝ => F ((a : ℂ) + (y : ℂ) * I) / ((a : ℂ) + (y : ℂ) * I - z₀)) volume c d := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le hcd]
    refine (hcont_F.comp ?_ ?_).div ?_ (fun y _ => sub_ne_zero.mpr (hne_left y))
    · exact (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousOn
    · intro y hy; exact ⟨by simpa using hab, by simpa using hy⟩
    · exact ((continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).sub continuous_const).continuousOn
  have hint_bot_inv : IntervalIntegrable (fun x : ℝ => F z₀ * ((x : ℂ) + (c : ℂ) * I - z₀)⁻¹) volume a b := by
    refine ContinuousOn.intervalIntegrable ?_
    exact (continuous_const.mul (((Complex.continuous_ofReal.add continuous_const).sub continuous_const).inv₀
      (fun x => sub_ne_zero.mpr (hne_bot x)))).continuousOn
  have hint_top_inv : IntervalIntegrable (fun x : ℝ => F z₀ * ((x : ℂ) + (d : ℂ) * I - z₀)⁻¹) volume a b := by
    refine ContinuousOn.intervalIntegrable ?_
    exact (continuous_const.mul (((Complex.continuous_ofReal.add continuous_const).sub continuous_const).inv₀
      (fun x => sub_ne_zero.mpr (hne_top x)))).continuousOn
  have hint_right_inv : IntervalIntegrable (fun y : ℝ => F z₀ * ((b : ℂ) + (y : ℂ) * I - z₀)⁻¹) volume c d := by
    refine ContinuousOn.intervalIntegrable ?_
    exact (continuous_const.mul (((continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).sub
      continuous_const).inv₀ (fun y => sub_ne_zero.mpr (hne_right y)))).continuousOn
  have hint_left_inv : IntervalIntegrable (fun y : ℝ => F z₀ * ((a : ℂ) + (y : ℂ) * I - z₀)⁻¹) volume c d := by
    refine ContinuousOn.intervalIntegrable ?_
    exact (continuous_const.mul (((continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).sub
      continuous_const).inv₀ (fun y => sub_ne_zero.mpr (hne_left y)))).continuousOn
  have h1 : (∫ x : ℝ in a..b, dslope F z₀ ((x : ℂ) + (c : ℂ) * I)) =
      (∫ x : ℝ in a..b, F ((x : ℂ) + (c : ℂ) * I) / ((x : ℂ) + (c : ℂ) * I - z₀)) -
      F z₀ * (∫ x : ℝ in a..b, ((x : ℂ) + (c : ℂ) * I - z₀)⁻¹) := by
    simp_rw [hdslope_eq (hne_bot _)]
    rw [intervalIntegral.integral_sub hint_bot_F hint_bot_inv, intervalIntegral.integral_const_mul]
  have h2 : (∫ x : ℝ in a..b, dslope F z₀ ((x : ℂ) + (d : ℂ) * I)) =
      (∫ x : ℝ in a..b, F ((x : ℂ) + (d : ℂ) * I) / ((x : ℂ) + (d : ℂ) * I - z₀)) -
      F z₀ * (∫ x : ℝ in a..b, ((x : ℂ) + (d : ℂ) * I - z₀)⁻¹) := by
    simp_rw [hdslope_eq (hne_top _)]
    rw [intervalIntegral.integral_sub hint_top_F hint_top_inv, intervalIntegral.integral_const_mul]
  have h3 : (∫ y : ℝ in c..d, dslope F z₀ ((b : ℂ) + (y : ℂ) * I)) =
      (∫ y : ℝ in c..d, F ((b : ℂ) + (y : ℂ) * I) / ((b : ℂ) + (y : ℂ) * I - z₀)) -
      F z₀ * (∫ y : ℝ in c..d, ((b : ℂ) + (y : ℂ) * I - z₀)⁻¹) := by
    simp_rw [hdslope_eq (hne_right _)]
    rw [intervalIntegral.integral_sub hint_right_F hint_right_inv, intervalIntegral.integral_const_mul]
  have h4 : (∫ y : ℝ in c..d, dslope F z₀ ((a : ℂ) + (y : ℂ) * I)) =
      (∫ y : ℝ in c..d, F ((a : ℂ) + (y : ℂ) * I) / ((a : ℂ) + (y : ℂ) * I - z₀)) -
      F z₀ * (∫ y : ℝ in c..d, ((a : ℂ) + (y : ℂ) * I - z₀)⁻¹) := by
    simp_rw [hdslope_eq (hne_left _)]
    rw [intervalIntegral.integral_sub hint_left_F hint_left_inv, intervalIntegral.integral_const_mul]
  rw [h1, h2, h3, h4] at hzero
  have hinv := integral_boundary_rect_inv_sub ha hb hc hd
  linear_combination hzero + F z₀ * hinv

/-! ### 3. Vertical & Horizontal Contour Shifting on Strips -/

/-- Shifting a vertical integral from `Re w = a` to `Re w = b` when `F` is holomorphic on
`[a, b] × ℝ`, integrable on both vertical edges, and uniformly vanishing on horizontal caps. -/
theorem vertical_shift_strip {a b : ℝ} {F : ℂ → ℂ} (hab : a ≤ b)
    (hF : DifferentiableOn ℂ F (Set.Icc a b ×ℂ Set.univ))
    (hinta : Integrable (fun y : ℝ => F ((a : ℂ) + (y : ℂ) * I)) volume)
    (hintb : Integrable (fun y : ℝ => F ((b : ℂ) + (y : ℂ) * I)) volume)
    (htop : Tendsto (fun Y : ℝ => ∫ x : ℝ in a..b, F ((x : ℂ) + (Y : ℂ) * I)) atTop (𝓝 0))
    (hbot : Tendsto (fun Y : ℝ => ∫ x : ℝ in a..b, F ((x : ℂ) + ((-Y : ℝ) : ℂ) * I)) atTop (𝓝 0)) :
    (∫ y : ℝ, F ((b : ℂ) + (y : ℂ) * I)) = (∫ y : ℝ, F ((a : ℂ) + (y : ℂ) * I)) := by
  have hdiff : ∀ Y : ℝ, 0 ≤ Y →
      (∫ y : ℝ in (-Y)..Y, F ((b : ℂ) + (y : ℂ) * I)) -
      (∫ y : ℝ in (-Y)..Y, F ((a : ℂ) + (y : ℂ) * I)) =
      I * ((∫ x : ℝ in a..b, F ((x : ℂ) + ((-Y : ℝ) : ℂ) * I)) -
           (∫ x : ℝ in a..b, F ((x : ℂ) + (Y : ℂ) * I))) := by
    intro Y hY
    have hrect : ([[a, b]] ×ℂ [[-Y, Y]]) ⊆ (Set.Icc a b ×ℂ Set.univ) := by
      rw [Set.uIcc_of_le hab]
      exact Set.inter_subset_inter subset_rfl (Set.preimage_mono (Set.subset_univ _))
    have hz := Complex.integral_boundary_rect_eq_zero_of_differentiableOn
      F (⟨a, -Y⟩ : ℂ) (⟨b, Y⟩ : ℂ) (hF.mono (by simpa using hrect))
    simp only [smul_eq_mul] at hz
    have hI : I ≠ 0 := I_ne_zero
    apply mul_left_cancel₀ hI
    calc
      I * ((∫ y : ℝ in (-Y)..Y, F ((b : ℂ) + (y : ℂ) * I)) -
           (∫ y : ℝ in (-Y)..Y, F ((a : ℂ) + (y : ℂ) * I)))
          = I * (∫ y : ℝ in (-Y)..Y, F ((b : ℂ) + (y : ℂ) * I)) -
            I * (∫ y : ℝ in (-Y)..Y, F ((a : ℂ) + (y : ℂ) * I)) := by ring
      _ = -((∫ x : ℝ in a..b, F ((x : ℂ) + ((-Y : ℝ) : ℂ) * I)) -
            (∫ x : ℝ in a..b, F ((x : ℂ) + (Y : ℂ) * I))) := by
            linear_combination hz
      _ = I * (I * ((∫ x : ℝ in a..b, F ((x : ℂ) + ((-Y : ℝ) : ℂ) * I)) -
            (∫ x : ℝ in a..b, F ((x : ℂ) + (Y : ℂ) * I)))) := by
            rw [← mul_assoc, I_mul_I]; ring
  have hlhs : Tendsto (fun Y : ℝ =>
      (∫ y : ℝ in (-Y)..Y, F ((b : ℂ) + (y : ℂ) * I)) -
      (∫ y : ℝ in (-Y)..Y, F ((a : ℂ) + (y : ℂ) * I))) atTop
      (𝓝 ((∫ y : ℝ, F ((b : ℂ) + (y : ℂ) * I)) - (∫ y : ℝ, F ((a : ℂ) + (y : ℂ) * I)))) := by
    have hb_lim := MeasureTheory.intervalIntegral_tendsto_integral hintb
      tendsto_neg_atTop_atBot tendsto_id
    have ha_lim := MeasureTheory.intervalIntegral_tendsto_integral hinta
      tendsto_neg_atTop_atBot tendsto_id
    exact hb_lim.sub ha_lim
  have hrhs : Tendsto (fun Y : ℝ =>
      I * ((∫ x : ℝ in a..b, F ((x : ℂ) + ((-Y : ℝ) : ℂ) * I)) -
           (∫ x : ℝ in a..b, F ((x : ℂ) + (Y : ℂ) * I)))) atTop (𝓝 0) := by
    have := (hbot.sub htop).const_mul I
    simpa using this
  have hzero : (∫ y : ℝ, F ((b : ℂ) + (y : ℂ) * I)) - (∫ y : ℝ, F ((a : ℂ) + (y : ℂ) * I)) = 0 := by
    refine tendsto_nhds_unique hlhs (hrhs.congr' ?_)
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with Y hY
    exact (hdiff Y hY).symm
  exact sub_eq_zero.mp hzero

/-- Vertical contour shift across a single simple pole at `z₀` with `a < z₀.re < b`:
`(1/(2π)) ∫_{-∞}^∞ F(b + iy)/(b + iy - z₀) dy - (1/(2π)) ∫_{-∞}^∞ F(a + iy)/(a + iy - z₀) dy = F(z₀)`. -/
theorem vertical_shift_strip_pole {a b : ℝ} {z₀ : ℂ} {F : ℂ → ℂ}
    (ha : a < z₀.re) (hb : z₀.re < b)
    (hF : DifferentiableOn ℂ F (Set.Icc a b ×ℂ Set.univ))
    (hinta : Integrable (fun y : ℝ => F ((a : ℂ) + (y : ℂ) * I) / ((a : ℂ) + (y : ℂ) * I - z₀)) volume)
    (hintb : Integrable (fun y : ℝ => F ((b : ℂ) + (y : ℂ) * I) / ((b : ℂ) + (y : ℂ) * I - z₀)) volume)
    (htop : Tendsto (fun Y : ℝ =>
      ∫ x : ℝ in a..b, F ((x : ℂ) + (Y : ℂ) * I) / ((x : ℂ) + (Y : ℂ) * I - z₀)) atTop (𝓝 0))
    (hbot : Tendsto (fun Y : ℝ =>
      ∫ x : ℝ in a..b, F ((x : ℂ) + ((-Y : ℝ) : ℂ) * I) / ((x : ℂ) + ((-Y : ℝ) : ℂ) * I - z₀))
      atTop (𝓝 0)) :
    (1 / (2 * (Real.pi : ℂ))) * (∫ y : ℝ, F ((b : ℂ) + (y : ℂ) * I) / ((b : ℂ) + (y : ℂ) * I - z₀)) -
    (1 / (2 * (Real.pi : ℂ))) * (∫ y : ℝ, F ((a : ℂ) + (y : ℂ) * I) / ((a : ℂ) + (y : ℂ) * I - z₀)) =
    F z₀ := by
  have hdiff : ∀ Y : ℝ, |z₀.im| < Y →
      I * ((∫ y : ℝ in (-Y)..Y, F ((b : ℂ) + (y : ℂ) * I) / ((b : ℂ) + (y : ℂ) * I - z₀)) -
           (∫ y : ℝ in (-Y)..Y, F ((a : ℂ) + (y : ℂ) * I) / ((a : ℂ) + (y : ℂ) * I - z₀))) =
      2 * (Real.pi : ℂ) * I * F z₀ -
      ((∫ x : ℝ in a..b, F ((x : ℂ) + ((-Y : ℝ) : ℂ) * I) / ((x : ℂ) + ((-Y : ℝ) : ℂ) * I - z₀)) -
       (∫ x : ℝ in a..b, F ((x : ℂ) + (Y : ℂ) * I) / ((x : ℂ) + (Y : ℂ) * I - z₀))) := by
    intro Y hY
    have hc : -Y < z₀.im := by linarith [(abs_lt.mp hY).1]
    have hd : z₀.im < Y := (abs_lt.mp hY).2
    have hrect : (Set.Icc a b ×ℂ Set.Icc (-Y) Y) ⊆ (Set.Icc a b ×ℂ Set.univ) :=
      Set.inter_subset_inter subset_rfl (Set.preimage_mono (Set.subset_univ _))
    have hcauchy := cauchy_rect_formula ha hb hc hd (hF.mono hrect)
    linear_combination hcauchy
  have hlhs : Tendsto (fun Y : ℝ =>
      I * ((∫ y : ℝ in (-Y)..Y, F ((b : ℂ) + (y : ℂ) * I) / ((b : ℂ) + (y : ℂ) * I - z₀)) -
           (∫ y : ℝ in (-Y)..Y, F ((a : ℂ) + (y : ℂ) * I) / ((a : ℂ) + (y : ℂ) * I - z₀)))) atTop
      (𝓝 (I * ((∫ y : ℝ, F ((b : ℂ) + (y : ℂ) * I) / ((b : ℂ) + (y : ℂ) * I - z₀)) -
               (∫ y : ℝ, F ((a : ℂ) + (y : ℂ) * I) / ((a : ℂ) + (y : ℂ) * I - z₀))))) := by
    have hb_lim := MeasureTheory.intervalIntegral_tendsto_integral hintb
      tendsto_neg_atTop_atBot tendsto_id
    have ha_lim := MeasureTheory.intervalIntegral_tendsto_integral hinta
      tendsto_neg_atTop_atBot tendsto_id
    exact (hb_lim.sub ha_lim).const_mul I
  have hrhs : Tendsto (fun Y : ℝ =>
      2 * (Real.pi : ℂ) * I * F z₀ -
      ((∫ x : ℝ in a..b, F ((x : ℂ) + ((-Y : ℝ) : ℂ) * I) / ((x : ℂ) + ((-Y : ℝ) : ℂ) * I - z₀)) -
       (∫ x : ℝ in a..b, F ((x : ℂ) + (Y : ℂ) * I) / ((x : ℂ) + (Y : ℂ) * I - z₀)))) atTop
      (𝓝 (2 * (Real.pi : ℂ) * I * F z₀)) := by
    have := (tendsto_const_nhds (x := 2 * (Real.pi : ℂ) * I * F z₀)).sub (hbot.sub htop)
    simpa using this
  have heq : I * ((∫ y : ℝ, F ((b : ℂ) + (y : ℂ) * I) / ((b : ℂ) + (y : ℂ) * I - z₀)) -
                  (∫ y : ℝ, F ((a : ℂ) + (y : ℂ) * I) / ((a : ℂ) + (y : ℂ) * I - z₀))) =
      2 * (Real.pi : ℂ) * I * F z₀ := by
    refine tendsto_nhds_unique hlhs (hrhs.congr' ?_)
    filter_upwards [eventually_gt_atTop |z₀.im|] with Y hY
    exact (hdiff Y hY).symm
  have hpi : (2 * (Real.pi : ℂ)) ≠ 0 := by
    exact mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  have heq' : (∫ y : ℝ, F ((b : ℂ) + (y : ℂ) * I) / ((b : ℂ) + (y : ℂ) * I - z₀)) -
              (∫ y : ℝ, F ((a : ℂ) + (y : ℂ) * I) / ((a : ℂ) + (y : ℂ) * I - z₀)) =
              2 * (Real.pi : ℂ) * F z₀ := by
    apply mul_left_cancel₀ I_ne_zero
    calc
      I * ((∫ y : ℝ, F ((b : ℂ) + (y : ℂ) * I) / ((b : ℂ) + (y : ℂ) * I - z₀)) -
           (∫ y : ℝ, F ((a : ℂ) + (y : ℂ) * I) / ((a : ℂ) + (y : ℂ) * I - z₀)))
          = 2 * (Real.pi : ℂ) * I * F z₀ := heq
      _ = I * (2 * (Real.pi : ℂ) * F z₀) := by ring
  calc
    (1 / (2 * (Real.pi : ℂ))) * (∫ y : ℝ, F ((b : ℂ) + (y : ℂ) * I) / ((b : ℂ) + (y : ℂ) * I - z₀)) -
    (1 / (2 * (Real.pi : ℂ))) * (∫ y : ℝ, F ((a : ℂ) + (y : ℂ) * I) / ((a : ℂ) + (y : ℂ) * I - z₀))
        = (1 / (2 * (Real.pi : ℂ))) *
          ((∫ y : ℝ, F ((b : ℂ) + (y : ℂ) * I) / ((b : ℂ) + (y : ℂ) * I - z₀)) -
           (∫ y : ℝ, F ((a : ℂ) + (y : ℂ) * I) / ((a : ℂ) + (y : ℂ) * I - z₀))) := by ring
    _ = (1 / (2 * (Real.pi : ℂ))) * (2 * (Real.pi : ℂ) * F z₀) := by rw [heq']
    _ = F z₀ := by field_simp [hpi]

/-- Horizontal contour shift from `ℝ` down to `ℝ + c*I` across a simple pole at `z₀` with
`c < z₀.im < d` (e.g. `c = -δ`, `d = 0`):
`∫_{-∞}^∞ F(x + c*I)/(x + c*I - z₀) dx - ∫_{-∞}^∞ F(x + d*I)/(x + d*I - z₀) dx = 2πi F(z₀)`. -/
theorem horizontal_shift_strip_pole {c d : ℝ} {z₀ : ℂ} {F : ℂ → ℂ}
    (hc : c < z₀.im) (hd : z₀.im < d)
    (hF : DifferentiableOn ℂ F (Set.univ ×ℂ Set.Icc c d))
    (hintc : Integrable (fun x : ℝ => F ((x : ℂ) + (c : ℂ) * I) / ((x : ℂ) + (c : ℂ) * I - z₀)) volume)
    (hintd : Integrable (fun x : ℝ => F ((x : ℂ) + (d : ℂ) * I) / ((x : ℂ) + (d : ℂ) * I - z₀)) volume)
    (hright : Tendsto (fun R : ℝ =>
      ∫ y : ℝ in c..d, F ((R : ℂ) + (y : ℂ) * I) / ((R : ℂ) + (y : ℂ) * I - z₀)) atTop (𝓝 0))
    (hleft : Tendsto (fun R : ℝ =>
      ∫ y : ℝ in c..d, F (((-R : ℝ) : ℂ) + (y : ℂ) * I) / (((-R : ℝ) : ℂ) + (y : ℂ) * I - z₀))
      atTop (𝓝 0)) :
    (∫ x : ℝ, F ((x : ℂ) + (c : ℂ) * I) / ((x : ℂ) + (c : ℂ) * I - z₀)) -
    (∫ x : ℝ, F ((x : ℂ) + (d : ℂ) * I) / ((x : ℂ) + (d : ℂ) * I - z₀)) =
    2 * (Real.pi : ℂ) * I * F z₀ := by
  have hdiff : ∀ R : ℝ, |z₀.re| < R →
      (∫ x : ℝ in (-R)..R, F ((x : ℂ) + (c : ℂ) * I) / ((x : ℂ) + (c : ℂ) * I - z₀)) -
      (∫ x : ℝ in (-R)..R, F ((x : ℂ) + (d : ℂ) * I) / ((x : ℂ) + (d : ℂ) * I - z₀)) =
      2 * (Real.pi : ℂ) * I * F z₀ -
      I * ((∫ y : ℝ in c..d, F ((R : ℂ) + (y : ℂ) * I) / ((R : ℂ) + (y : ℂ) * I - z₀)) -
           (∫ y : ℝ in c..d, F (((-R : ℝ) : ℂ) + (y : ℂ) * I) / (((-R : ℝ) : ℂ) + (y : ℂ) * I - z₀))) := by
    intro R hR
    have ha : -R < z₀.re := by linarith [(abs_lt.mp hR).1]
    have hb : z₀.re < R := (abs_lt.mp hR).2
    have hrect : (Set.Icc (-R) R ×ℂ Set.Icc c d) ⊆ (Set.univ ×ℂ Set.Icc c d) :=
      Set.inter_subset_inter (Set.preimage_mono (Set.subset_univ _)) subset_rfl
    have hcauchy := cauchy_rect_formula ha hb hc hd (hF.mono hrect)
    linear_combination hcauchy
  have hlhs : Tendsto (fun R : ℝ =>
      (∫ x : ℝ in (-R)..R, F ((x : ℂ) + (c : ℂ) * I) / ((x : ℂ) + (c : ℂ) * I - z₀)) -
      (∫ x : ℝ in (-R)..R, F ((x : ℂ) + (d : ℂ) * I) / ((x : ℂ) + (d : ℂ) * I - z₀))) atTop
      (𝓝 ((∫ x : ℝ, F ((x : ℂ) + (c : ℂ) * I) / ((x : ℂ) + (c : ℂ) * I - z₀)) -
           (∫ x : ℝ, F ((x : ℂ) + (d : ℂ) * I) / ((x : ℂ) + (d : ℂ) * I - z₀)))) := by
    have hc_lim := MeasureTheory.intervalIntegral_tendsto_integral hintc
      tendsto_neg_atTop_atBot tendsto_id
    have hd_lim := MeasureTheory.intervalIntegral_tendsto_integral hintd
      tendsto_neg_atTop_atBot tendsto_id
    exact hc_lim.sub hd_lim
  have hrhs : Tendsto (fun R : ℝ =>
      2 * (Real.pi : ℂ) * I * F z₀ -
      I * ((∫ y : ℝ in c..d, F ((R : ℂ) + (y : ℂ) * I) / ((R : ℂ) + (y : ℂ) * I - z₀)) -
           (∫ y : ℝ in c..d, F (((-R : ℝ) : ℂ) + (y : ℂ) * I) / (((-R : ℝ) : ℂ) + (y : ℂ) * I - z₀))))
      atTop (𝓝 (2 * (Real.pi : ℂ) * I * F z₀)) := by
    have := (tendsto_const_nhds (x := 2 * (Real.pi : ℂ) * I * F z₀)).sub ((hright.sub hleft).const_mul I)
    simpa using this
  refine tendsto_nhds_unique hlhs (hrhs.congr' ?_)
  filter_upwards [eventually_gt_atTop |z₀.re|] with R hR
  exact (hdiff R hR).symm

/-! ### 4. Harmonic Minimum Principle on Strips via `exp (-h)` -/

/-- Weak harmonic minimum principle on a bounded rectangle `[a, b] × [c, d]`:
if `h` is holomorphic on the open rectangle, continuous on its closure, and `m ≤ (h w).re` on the
boundary, then `m ≤ (h w).re` on the entire closed rectangle. -/
theorem re_ge_on_rect_of_frontier {a b c d m : ℝ} {h : ℂ → ℂ}
    (hab : a < b) (hcd : c < d)
    (hc : ContinuousOn h (Set.Icc a b ×ℂ Set.Icc c d))
    (hd : DifferentiableOn ℂ h (Set.Ioo a b ×ℂ Set.Ioo c d))
    (hfront : ∀ w ∈ frontier (Set.Ioo a b ×ℂ Set.Ioo c d), m ≤ (h w).re) :
    ∀ w ∈ Set.Icc a b ×ℂ Set.Icc c d, m ≤ (h w).re := by
  set U := Set.Ioo a b ×ℂ Set.Ioo c d
  have hcl : closure U = Set.Icc a b ×ℂ Set.Icc c d := by
    rw [closure_reProdIm, closure_Ioo hab.ne, closure_Ioo hcd.ne]
  have hU_bdd : Bornology.IsBounded U :=
    Metric.isBounded_Ioo a b |>.reProdIm (Metric.isBounded_Ioo c d)
  have hdiff_exp : DiffContOnCl ℂ (fun w => Complex.exp (-h w)) U := by
    refine ⟨(hd.neg).cexp, ?_⟩
    rw [hcl]
    exact Complex.continuous_exp.comp_continuousOn hc.neg
  have hbound : ∀ w ∈ frontier U, ‖Complex.exp (-h w)‖ ≤ Real.exp (-m) := by
    intro w hw
    rw [Complex.norm_exp, Complex.neg_re]
    exact Real.exp_le_exp.mpr (neg_le_neg (hfront w hw))
  intro w hw
  have hw' : w ∈ closure U := by rwa [hcl]
  have hle := Complex.norm_le_of_forall_mem_frontier_norm_le hU_bdd hdiff_exp hbound hw'
  rw [Complex.norm_exp, Complex.neg_re] at hle
  linarith [Real.exp_le_exp.mp hle]

/-- Weak harmonic minimum principle on the upper half-strip `[a, b] × [0, ∞)` when
`inf_{s ∈ [a, b]} (h(s + iY)).re` has liminf `≥ 0` as `Y → ∞`. -/
theorem re_nonneg_on_upper_strip {a b : ℝ} {h : ℂ → ℂ} (hab : a < b)
    (hc : ContinuousOn h (Set.Icc a b ×ℂ Set.Ici 0))
    (hd : DifferentiableOn ℂ h (Set.Ioo a b ×ℂ Set.Ioi 0))
    (hleft : ∀ y : ℝ, 0 ≤ y → 0 ≤ (h ((a : ℂ) + (y : ℂ) * I)).re)
    (hright : ∀ y : ℝ, 0 ≤ y → 0 ≤ (h ((b : ℂ) + (y : ℂ) * I)).re)
    (hbot : ∀ s ∈ Set.Icc a b, 0 ≤ (h (s : ℂ)).re)
    (hinf : ∀ ε > 0, ∃ Y₀ : ℝ, ∀ Y ≥ Y₀, ∀ s ∈ Set.Icc a b, -ε ≤ (h ((s : ℂ) + (Y : ℂ) * I)).re) :
    ∀ w ∈ Set.Icc a b ×ℂ Set.Ici 0, 0 ≤ (h w).re := by
  intro w hw
  by_contra hneg
  push Not at hneg
  set ε := -(h w).re / 2 with hε_def
  have hε : 0 < ε := by linarith
  rcases hinf ε hε with ⟨Y₀, hY₀⟩
  set Y := max (max Y₀ (w.im + 1)) 1
  have hYpos : 0 < Y := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hYw : w.im ≤ Y := by
    have : w.im + 1 ≤ Y := le_trans (le_max_right _ _) (le_max_left _ _)
    linarith
  have hYY₀ : Y₀ ≤ Y := le_trans (le_max_left _ _) (le_max_left _ _)
  have hrect_sub : (Set.Icc a b ×ℂ Set.Icc 0 Y) ⊆ (Set.Icc a b ×ℂ Set.Ici 0) :=
    Set.inter_subset_inter subset_rfl (Set.preimage_mono Set.Icc_subset_Ici_self)
  have hopen_sub : (Set.Ioo a b ×ℂ Set.Ioo 0 Y) ⊆ (Set.Ioo a b ×ℂ Set.Ioi 0) :=
    Set.inter_subset_inter subset_rfl (Set.preimage_mono Set.Ioo_subset_Ioi_self)
  have hfront : ∀ z ∈ frontier (Set.Ioo a b ×ℂ Set.Ioo 0 Y), -ε ≤ (h z).re := by
    intro z hz
    have hzcl : z ∈ Set.Icc a b ×ℂ Set.Icc 0 Y := by
      have := hz.1
      rwa [closure_reProdIm, closure_Ioo hab.ne, closure_Ioo hYpos.ne] at this
    have hznot : z ∉ Set.Ioo a b ×ℂ Set.Ioo 0 Y := by
      have := hz.2
      rwa [(isOpen_Ioo.reProdIm isOpen_Ioo).interior_eq] at this
    have hcases : z.re = a ∨ z.re = b ∨ z.im = 0 ∨ z.im = Y := by
      by_contra hnone
      push Not at hnone
      refine hznot ⟨⟨lt_of_le_of_ne hzcl.1.1 (Ne.symm hnone.1),
                     lt_of_le_of_ne hzcl.1.2 hnone.2.1⟩,
                    ⟨lt_of_le_of_ne hzcl.2.1 (Ne.symm hnone.2.2.1),
                     lt_of_le_of_ne hzcl.2.2 hnone.2.2.2⟩⟩
    have hz_eq : z = (z.re : ℂ) + (z.im : ℂ) * I := (Complex.re_add_im z).symm
    rcases hcases with h1 | h2 | h3 | h4
    · rw [hz_eq, h1]; linarith [hleft z.im hzcl.2.1]
    · rw [hz_eq, h2]; linarith [hright z.im hzcl.2.1]
    · rw [hz_eq, h3]; simp only [ofReal_zero, zero_mul, add_zero]; linarith [hbot z.re hzcl.1]
    · rw [hz_eq, h4]; exact hY₀ Y hYY₀ z.re hzcl.1
  have hge := re_ge_on_rect_of_frontier hab hYpos (hc.mono hrect_sub) (hd.mono hopen_sub) hfront
    w ⟨hw.1, ⟨hw.2, hYw⟩⟩
  linarith

/-- Strong harmonic minimum principle on an open connected domain:
if `h` is holomorphic on an open connected set `U`, `0 ≤ (h w).re` on `U`, and `h` is nonconstant
(specifically `∃ w₁ ∈ U, 0 < (h w₁).re`), then `0 < (h w).re` for every `w ∈ U`. -/
theorem re_pos_of_nonneg_of_exists_pos {U : Set ℂ} {h : ℂ → ℂ}
    (hU_open : IsOpen U) (hU_conn : IsPreconnected U)
    (hd : DifferentiableOn ℂ h U)
    (hnonneg : ∀ w ∈ U, 0 ≤ (h w).re)
    (hex : ∃ w₁ ∈ U, 0 < (h w₁).re) :
    ∀ w ∈ U, 0 < (h w).re := by
  intro w hw
  rcases eq_or_lt_of_le (hnonneg w hw) with hzero | hpos
  · exfalso
    rcases hex with ⟨w₁, hw₁, hw₁_pos⟩
    have hmax : IsMaxOn (fun z => ‖Complex.exp (-h z)‖) U w := by
      intro z hz
      show ‖Complex.exp (-h z)‖ ≤ ‖Complex.exp (-h w)‖
      rw [Complex.norm_exp, Complex.norm_exp, Complex.neg_re, Complex.neg_re, ← hzero]
      exact Real.exp_le_exp.mpr (by linarith [hnonneg z hz])
    have hconst := Complex.eqOn_of_isPreconnected_of_isMaxOn_norm
      hU_conn hU_open (hd.neg).cexp hw hmax
    have heq : Complex.exp (-h w₁) = Complex.exp (-h w) := hconst hw₁
    have hnorm := congrArg norm heq
    rw [Complex.norm_exp, Complex.norm_exp, Complex.neg_re, Complex.neg_re, ← hzero] at hnorm
    have := Real.exp_injective hnorm
    linarith
  · exact hpos

end HermiteBeyondPiSq
