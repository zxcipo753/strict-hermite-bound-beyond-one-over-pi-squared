module

public import HermiteBeyondPiSqLean.DualEnvelope

@[expose] public section

/-!
# Section 6: Reconstruction with a Moving Cutoff (Proposition 3)

Proves **Proposition 3** (`reconstruction_moving_cutoff`, eq. (41)):
Uniformly over compact subintervals `[u_min, u_max] ⊂ (0, 1)` and ALL normalized crossing pairs
`P : NormalizedCrossingPair m q` with `m ≥ M₀(u_min, u_max, ε)`,
`|R(1 / Z(u)) - ∫_{[0, P(u))} exp(-m x Z(u)) dν(x)| ≤ exp(-m D(u) + ε m)`.
-/

noncomputable section

open Set Filter MeasureTheory Topology Complex
open scoped Real

namespace HermiteBeyondPiSq

/-! ### 1. MVT phase shift bound & single-energy pole-shift remainder -/

/-- Horizontal perturbation bound on `Re(D(s + iy) - x Z(s + iy))` around the saddle `s_x`:
for `0 ≤ x ≤ pCrit`, `0 ≤ s ≤ 1`, `|s - s_x| ≤ δ`, and all `y ∈ ℝ`,
`Re(D(s + iy) - x Z(s + iy)) ≤ -B(x) + (1 + pCrit) * M * δ`. -/
lemma re_phase_shift_le {M : ℝ} (hM : 0 < M)
    (hbd : ∀ w : ℂ, -1 / 4 ≤ w.re → w.re ≤ 5 / 4 →
      ‖Z w‖ ≤ M ∧ ‖deriv Z w‖ ≤ M ∧ ‖w * ellDeriv w‖ ≤ M)
    {x s δ : ℝ} (hx0 : 0 ≤ x) (hxp : x ≤ pCrit) (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (hdist : |s - s_of_x x| ≤ δ) (y : ℝ) :
    (D ((s : ℂ) + (y : ℂ) * I) - (x : ℂ) * Z ((s : ℂ) + (y : ℂ) * I)).re ≤
      -B_rate x + (1 + pCrit) * M * δ := by
  set sx := s_of_x x
  have hsx := s_of_x_mem hx0 hxp
  -- Value at `sx + iy` is `≤ -B_rate x` by vertical descent!
  have hbase : (D ((sx : ℂ) + (y : ℂ) * I) - (x : ℂ) * Z ((sx : ℂ) + (y : ℂ) * I)).re ≤ -B_rate x := by
    have hPeq : x = Preal sx := (Preal_s_of_x hx0 hxp).symm
    by_cases hy : y = 0
    · subst hy
      have hDsx : D (sx : ℂ) = (Dreal sx : ℂ) := D_ofReal_eq (by linarith [hsx.1]) (by linarith [hsx.2])
      simp only [ofReal_zero, zero_mul, add_zero, hDsx, Z_ofReal_eq sx]
      rw [← Complex.ofReal_mul, ← Complex.ofReal_sub, Complex.ofReal_re, B_rate_eq hx0 hxp]
      linarith
    · have hlt := vertical_descent_lt hsx.1 hsx.2 hy
      rw [← hPeq] at hlt
      exact hlt.le
  -- MVT on `u ↦ Re(D(u + iy) - x Z(u + iy))` over `u ∈ [0, 1]`:
  let f : ℝ → ℝ := fun u => (D ((u : ℂ) + (y : ℂ) * I) - (x : ℂ) * Z ((u : ℂ) + (y : ℂ) * I)).re
  have hderiv : ∀ u ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt f ((((u : ℂ) + (y : ℂ) * I) * ellDeriv ((u : ℂ) + (y : ℂ) * I) -
        (x : ℂ) * deriv Z ((u : ℂ) + (y : ℂ) * I)).re) u := by
    intro u hu
    have hmem : (u : ℂ) + (y : ℂ) * I ∈ U_strip := ⟨by simp; linarith [hu.1], by simp; linarith [hu.2]⟩
    have hl : HasDerivAt (fun t : ℝ => (t : ℂ) + (y : ℂ) * I) 1 u := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := u)).add_const ((y : ℂ) * I)
    have hDZ : HasDerivAt (fun w : ℂ => D w - (x : ℂ) * Z w)
        (((u : ℂ) + (y : ℂ) * I) * ellDeriv ((u : ℂ) + (y : ℂ) * I) -
          (x : ℂ) * deriv Z ((u : ℂ) + (y : ℂ) * I)) ((u : ℂ) + (y : ℂ) * I) :=
      (hasDerivAt_D hmem).sub ((Z_differentiableAt hmem).hasDerivAt.const_mul (x : ℂ))
    have hc := hDZ.scomp u hl
    have hre : HasDerivAt f (Complex.reCLM ((1 : ℝ) • _)) u :=
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt u hc
    simpa only [Complex.reCLM_apply, one_smul] using hre
  have hlip : ∀ u ∈ Set.Icc (0 : ℝ) 1, ‖deriv f u‖ ≤ (1 + pCrit) * M := by
    intro u hu
    rw [(hderiv u hu).deriv, Real.norm_eq_abs]
    have h1 := hbd ((u : ℂ) + (y : ℂ) * I) (by simp; linarith [hu.1]) (by simp; linarith [hu.2])
    refine (Complex.abs_re_le_norm _).trans ?_
    calc ‖((u : ℂ) + (y : ℂ) * I) * ellDeriv ((u : ℂ) + (y : ℂ) * I) -
            (x : ℂ) * deriv Z ((u : ℂ) + (y : ℂ) * I)‖
        ≤ ‖((u : ℂ) + (y : ℂ) * I) * ellDeriv ((u : ℂ) + (y : ℂ) * I)‖ +
          ‖(x : ℂ) * deriv Z ((u : ℂ) + (y : ℂ) * I)‖ := norm_sub_le _ _
      _ ≤ M + pCrit * M := by
          refine add_le_add h1.2.2 ?_
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hx0]
          exact mul_le_mul hxp h1.2.1 (norm_nonneg _) pCrit_pos.le
      _ = (1 + pCrit) * M := by ring
  have hmv := Convex.norm_image_sub_le_of_norm_deriv_le (f := f) (C := (1 + pCrit) * M)
    (fun u hu => (hderiv u hu).differentiableAt) hlip (convex_Icc 0 1) hsx ⟨hs0, hs1⟩
  rw [Real.norm_eq_abs, Real.norm_eq_abs] at hmv
  have hdiff : f s - f sx ≤ (1 + pCrit) * M * δ :=
    (abs_le.mp hmv).2.trans (mul_le_mul_of_nonneg_left hdist (by positivity [pCrit_pos]))
  change f s ≤ -B_rate x + (1 + pCrit) * M * δ
  linarith

/-- Single-energy contour shift for `x ∈ [0, pCrit)` across the pole `u ∈ (0, 1)`:
picks up residue `W(u) exp(m(D(u) - x Z(u)))` iff `x < P(u)` (equiv. `s_x < u`), with uniform
remainder `≤ m * C_win * exp((1 + pCrit) * M) * exp(-m B(x))`. -/
lemma single_x_pole_shift {M : ℝ} (hM : 0 < M)
    (hbd : ∀ w : ℂ, -1 / 4 ≤ w.re → w.re ≤ 5 / 4 →
      ‖Z w‖ ≤ M ∧ ‖deriv Z w‖ ≤ M ∧ ‖w * ellDeriv w‖ ≤ M)
    {m u x : ℝ} (hm : 0 < m) (hu0 : 0 < u) (hu1 : u < 1)
    (hm_u : 1 / m ≤ min u (1 - u)) (hx0 : 0 ≤ x) (hxp : x < pCrit) :
    ‖((1 / (2 * Real.pi) : ℝ) : ℂ) *
        (∫ y : ℝ, W_win (1 + (y : ℂ) * I) *
          Complex.exp ((m : ℂ) * (D (1 + (y : ℂ) * I) - (x : ℂ) * Z (1 + (y : ℂ) * I))) /
            (1 + (y : ℂ) * I - (u : ℂ))) -
      Set.indicator (Set.Ico (0 : ℝ) (Preal u))
        (fun t => W_win (u : ℂ) * Complex.exp ((m : ℂ) * (D (u : ℂ) - (t : ℂ) * Z (u : ℂ)))) x‖ ≤
      m * C_win * Real.exp ((1 + pCrit) * M) * Real.exp (-(m * B_rate x)) := by
  set sx := s_of_x x
  have hsx := s_of_x_mem hx0 hxp.le
  set s_sh : ℝ := if sx < u then max 0 (sx - 1 / m) else min 1 (sx + 1 / m)
  have hs_sh_mem : s_sh ∈ Set.Icc (0 : ℝ) 1 := by
    by_cases h : sx < u
    · simp only [s_sh, h, ↓reduceIte]
      exact ⟨le_max_left _ _, max_le zero_le_one (by linarith [hsx.2, one_div_pos.mpr hm])⟩
    · simp only [s_sh, h, ↓reduceIte]
      exact ⟨le_min zero_le_one (by linarith [hsx.1, one_div_pos.mpr hm]), min_le_left _ _⟩
  have hdist_sx : |s_sh - sx| ≤ 1 / m := by
    by_cases h : sx < u
    · simp only [s_sh, h, ↓reduceIte, abs_le]
      constructor
      · linarith [le_max_right (0 : ℝ) (sx - 1 / m)]
      · have : max 0 (sx - 1 / m) ≤ sx := max_le hsx.1 (by linarith [one_div_pos.mpr hm])
        linarith [one_div_pos.mpr hm]
    · simp only [s_sh, h, ↓reduceIte, abs_le]
      constructor
      · have : sx ≤ min 1 (sx + 1 / m) := le_min hsx.2 (by linarith [one_div_pos.mpr hm])
        linarith [one_div_pos.mpr hm]
      · linarith [min_le_right (1 : ℝ) (sx + 1 / m)]
  have hdist_u : 1 / m ≤ |s_sh - u| := by
    have h1m_le_u : 1 / m ≤ u := le_trans hm_u (min_le_left _ _)
    have h1m_le_1u : 1 / m ≤ 1 - u := le_trans hm_u (min_le_right _ _)
    by_cases h : sx < u
    · simp only [s_sh, h, ↓reduceIte]
      have hlt : max 0 (sx - 1 / m) ≤ u - 1 / m := max_le (by linarith) (by linarith)
      rw [abs_of_neg (by linarith [one_div_pos.mpr hm])]; linarith
    · simp only [s_sh, h, ↓reduceIte]
      push Not at h
      have hgt : u + 1 / m ≤ min 1 (sx + 1 / m) := le_min (by linarith) (by linarith)
      rw [abs_of_pos (by linarith [one_div_pos.mpr hm])]; linarith
  -- Holomorphic numerator `F w = W(w) exp(m(D(w) - x Z(w)))`:
  let F : ℂ → ℂ := fun w => W_win w * Complex.exp ((m : ℂ) * (D w - (x : ℂ) * Z w))
  have hF_diff : DifferentiableOn ℂ F U_strip :=
    W_win_differentiable.differentiableOn.mul
      (Complex.differentiable_exp.comp_differentiableOn
        ((differentiableOn_const _).mul (D_differentiableOn.sub ((differentiableOn_const _).mul Z_differentiableOn))))
  rcases re_D_diff_right_bdd with ⟨C_D, _, hCD⟩
  have hF_cap : ∀ w : ℂ, 0 ≤ w.re → w.re ≤ 1 →
      ‖F w‖ ≤ Real.exp (1 + m * (Real.log T + C_D)) * Real.exp (-(w.im ^ 2)) := by
    intro w hw0 hw1
    have hw_eq : w = (w.re : ℂ) + (w.im : ℂ) * I := (Complex.re_add_im w).symm
    conv_lhs => rw [hw_eq]
    simp only [F, norm_mul, norm_W_win, Complex.norm_exp, ← Real.exp_add]
    have hre : ((m : ℂ) * (D ((w.re : ℂ) + (w.im : ℂ) * I) - (x : ℂ) * Z ((w.re : ℂ) + (w.im : ℂ) * I))).re =
        m * ((D ((w.re : ℂ) + (w.im : ℂ) * I)).re - x * (Z ((w.re : ℂ) + (w.im : ℂ) * I)).re) := by
      simp [mul_re, sub_re, ofReal_re, ofReal_im]
    rw [hre]
    refine Real.exp_le_exp.mpr ?_
    have hDle : (D ((w.re : ℂ) + (w.im : ℂ) * I)).re ≤ Real.log T + C_D := by
      have h1 := (abs_le.mp (hCD w.re w.im (by linarith) (by linarith))).2
      have h2 : Real.log (A_edge w.im) ≤ Real.log T := Real.log_le_log (A_edge_pos _) (A_edge_le_T _)
      linarith
    have hZnn : 0 ≤ (Z ((w.re : ℂ) + (w.im : ℂ) * I)).re :=
      (re_Z_pos_on_strip (by simp; linarith) (by simp; linarith)).le
    have hxZ : 0 ≤ x * (Z ((w.re : ℂ) + (w.im : ℂ) * I)).re := mul_nonneg hx0 hZnn
    have hm_le : m * ((D ((w.re : ℂ) + (w.im : ℂ) * I)).re - x * (Z ((w.re : ℂ) + (w.im : ℂ) * I)).re) ≤
        m * (Real.log T + C_D) := mul_le_mul_of_nonneg_left (by linarith) hm.le
    have hw2 : w.re ^ 2 ≤ 1 := by nlinarith
    linarith
  have hF_div_int : ∀ s : ℝ, 0 ≤ s → s ≤ 1 → s ≠ u →
      Integrable (fun y : ℝ => F ((s : ℂ) + (y : ℂ) * I) / ((s : ℂ) + (y : ℂ) * I - (u : ℂ))) volume := by
    intro s hs0 hs1 hsu
    have hcont : Continuous (fun y : ℝ => F ((s : ℂ) + (y : ℂ) * I) / ((s : ℂ) + (y : ℂ) * I - (u : ℂ))) := by
      have hl : Continuous (fun y : ℝ => (s : ℂ) + (y : ℂ) * I) :=
        continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
      refine (hF_diff.continuousOn.comp_continuous hl fun y => ⟨by simp; linarith, by simp; linarith⟩).div
        (hl.sub continuous_const) fun y h => ?_
      have hre := congrArg Complex.re h; simp at hre; exact hsu (by linarith)
    have hdom : Integrable (fun y : ℝ =>
        (Real.exp (1 + m * (Real.log T + C_D)) / |s - u|) * Real.exp (-1 * y ^ 2)) volume :=
      (integrable_exp_neg_mul_sq one_pos).const_mul _
    refine hdom.mono' hcont.aestronglyMeasurable (Eventually.of_forall fun y => ?_)
    rw [norm_div]
    have hden_ge : |s - u| ≤ ‖(s : ℂ) + (y : ℂ) * I - (u : ℂ)‖ := by
      have := Complex.abs_re_le_norm ((s : ℂ) + (y : ℂ) * I - (u : ℂ))
      simpa using this
    have hsu_pos : 0 < |s - u| := abs_pos.mpr (sub_ne_zero.mpr hsu)
    have hnum := hF_cap ((s : ℂ) + (y : ℂ) * I) (by simp; exact hs0) (by simp; exact hs1)
    simp only [add_im, ofReal_im, mul_im, ofReal_re, I_re, I_im, mul_zero, mul_one, zero_add, add_zero] at hnum
    calc ‖F ((s : ℂ) + (y : ℂ) * I)‖ / ‖(s : ℂ) + (y : ℂ) * I - (u : ℂ)‖
        ≤ (Real.exp (1 + m * (Real.log T + C_D)) * Real.exp (-(y ^ 2))) / |s - u| :=
          div_le_div₀ (by positivity) hnum hsu_pos hden_ge
      _ = (Real.exp (1 + m * (Real.log T + C_D)) / |s - u|) * Real.exp (-1 * y ^ 2) := by
          rw [show -(y ^ 2) = -1 * y ^ 2 by ring]; ring
  have hcaps : ∀ s : ℝ, 0 ≤ s → s ≤ 1 →
      Tendsto (fun Y : ℝ => ∫ t : ℝ in s..1, F ((t : ℂ) + (Y : ℂ) * I) / ((t : ℂ) + (Y : ℂ) * I - (u : ℂ)))
        atTop (𝓝 0) ∧
      Tendsto (fun Y : ℝ => ∫ t : ℝ in s..1, F ((t : ℂ) + ((-Y : ℝ) : ℂ) * I) / ((t : ℂ) + ((-Y : ℝ) : ℂ) * I - (u : ℂ)))
        atTop (𝓝 0) := by
    intro s hs0 hs1
    have hlim : Tendsto (fun Y : ℝ =>
        (Real.exp (1 + m * (Real.log T + C_D)) * Real.exp (-(Y ^ 2))) * |1 - s|) atTop (𝓝 0) := by
      have h1 : Tendsto (fun Y : ℝ => -(Y ^ 2)) atTop atBot :=
        Filter.tendsto_neg_atTop_atBot.comp (tendsto_pow_atTop (by norm_num : 2 ≠ 0))
      have h2 := ((Real.tendsto_exp_atBot.comp h1).const_mul
        (Real.exp (1 + m * (Real.log T + C_D)))).mul_const |1 - s|
      simpa using h2
    constructor
    · refine squeeze_zero_norm' ?_ hlim
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with Y hY
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun t ht => ?_
      rw [Set.uIoc_of_le hs1] at ht
      rw [norm_div]
      have hden : 1 ≤ ‖(t : ℂ) + (Y : ℂ) * I - (u : ℂ)‖ := by
        have := Complex.abs_im_le_norm ((t : ℂ) + (Y : ℂ) * I - (u : ℂ))
        simp [abs_of_pos (by linarith : 0 < Y)] at this; linarith
      have hnum := hF_cap ((t : ℂ) + (Y : ℂ) * I) (by simp; linarith [ht.1]) (by simp; exact ht.2)
      simp only [add_im, ofReal_im, mul_im, ofReal_re, I_re, I_im, mul_zero, mul_one, zero_add, add_zero] at hnum
      exact (div_le_self (norm_nonneg _) hden).trans hnum
    · refine squeeze_zero_norm' ?_ hlim
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with Y hY
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun t ht => ?_
      rw [Set.uIoc_of_le hs1] at ht
      rw [norm_div]
      have hden : 1 ≤ ‖(t : ℂ) + ((-Y : ℝ) : ℂ) * I - (u : ℂ)‖ := by
        have := Complex.abs_im_le_norm ((t : ℂ) + ((-Y : ℝ) : ℂ) * I - (u : ℂ))
        simp only [sub_im, add_im, ofReal_im, mul_im, ofReal_re, I_re, I_im, mul_zero, mul_one,
          zero_add, add_zero, sub_zero, abs_neg, abs_of_pos (by linarith : 0 < Y)] at this
        linarith
      have hnum := hF_cap ((t : ℂ) + ((-Y : ℝ) : ℂ) * I) (by simp; linarith [ht.1]) (by simp; exact ht.2)
      simp only [add_im, ofReal_im, mul_im, ofReal_re, I_re, I_im, mul_zero, mul_one, zero_add, add_zero, neg_sq] at hnum
      exact (div_le_self (norm_nonneg _) hden).trans hnum
  -- Identity: LHS equals the shifted vertical integral on `Re w = s_sh`!
  have hshift_eq : ((1 / (2 * Real.pi) : ℝ) : ℂ) *
        (∫ y : ℝ, F (1 + (y : ℂ) * I) / (1 + (y : ℂ) * I - (u : ℂ))) -
      Set.indicator (Set.Ico (0 : ℝ) (Preal u)) (fun t => W_win (u : ℂ) *
        Complex.exp ((m : ℂ) * (D (u : ℂ) - (t : ℂ) * Z (u : ℂ)))) x =
      ((1 / (2 * Real.pi) : ℝ) : ℂ) *
        ∫ y : ℝ, F ((s_sh : ℂ) + (y : ℂ) * I) / ((s_sh : ℂ) + (y : ℂ) * I - (u : ℂ)) := by
    have hiff : x ∈ Set.Ico (0 : ℝ) (Preal u) ↔ sx < u := by
      simp only [Set.mem_Ico, hx0, true_and]
      exact (s_of_x_lt_iff hx0 hxp.le hu0.le hu1.le).symm
    have hsub : Set.Icc s_sh 1 ×ℂ Set.univ ⊆ U_strip :=
      fun w hw => ⟨by linarith [hw.1.1, hs_sh_mem.1], by linarith [hw.1.2]⟩
    by_cases hlt : sx < u
    · have hx_in : x ∈ Set.Ico (0 : ℝ) (Preal u) := hiff.mpr hlt
      rw [Set.indicator_of_mem hx_in]
      have hs_lt_u : s_sh < u := by
        simp only [s_sh, hlt, ↓reduceIte]
        exact max_lt hu0 (by linarith [one_div_pos.mpr hm])
      have hpole := vertical_shift_strip_pole (a := s_sh) (b := 1) (z₀ := (u : ℂ))
        (by simpa using hs_lt_u) (by simpa using hu1) (hF_diff.mono hsub)
        (hF_div_int s_sh hs_sh_mem.1 hs_sh_mem.2 hs_lt_u.ne)
        (hF_div_int 1 zero_le_one le_rfl hu1.ne')
        (hcaps s_sh hs_sh_mem.1 hs_sh_mem.2).1
        (hcaps s_sh hs_sh_mem.1 hs_sh_mem.2).2
      simp only [ofReal_one] at hpole
      -- `hpole : (1/(2π)) ∫_1 - (1/(2π)) ∫_{s_sh} = F u`!
      have hFu : F (u : ℂ) = W_win (u : ℂ) * Complex.exp ((m : ℂ) * (D (u : ℂ) - (x : ℂ) * Z (u : ℂ))) := rfl
      have hpi_cast : ((1 / (2 * Real.pi) : ℝ) : ℂ) = 1 / (2 * (Real.pi : ℂ)) := by push_cast; rfl
      rw [← hFu, hpi_cast]
      linear_combination hpole
    · have hx_not : x ∉ Set.Ico (0 : ℝ) (Preal u) := fun h => hlt (hiff.mp h)
      rw [Set.indicator_of_notMem hx_not, sub_zero]
      push Not at hlt
      have hu_lt_s : u < s_sh := by
        simp only [s_sh, not_lt.mpr hlt, ↓reduceIte]
        exact lt_min hu1 (by linarith [one_div_pos.mpr hm])
      have hdiv_diff : DifferentiableOn ℂ (fun w : ℂ => F w / (w - (u : ℂ))) (Set.Icc s_sh 1 ×ℂ Set.univ) := by
        refine (hF_diff.mono hsub).div (differentiableOn_id.sub (differentiableOn_const _)) fun w hw h => ?_
        have hre := congrArg Complex.re h; simp at hre; linarith [hw.1.1]
      have hsh := vertical_shift_strip hs_sh_mem.2 hdiv_diff
        (hF_div_int s_sh hs_sh_mem.1 hs_sh_mem.2 hu_lt_s.ne')
        (hF_div_int 1 zero_le_one le_rfl hu1.ne')
        (hcaps s_sh hs_sh_mem.1 hs_sh_mem.2).1
        (hcaps s_sh hs_sh_mem.1 hs_sh_mem.2).2
      simp only [ofReal_one] at hsh
      rw [hsh]
  change ‖((1 / (2 * Real.pi) : ℝ) : ℂ) *
      (∫ y : ℝ, F (1 + (y : ℂ) * I) / (1 + (y : ℂ) * I - (u : ℂ))) -
    Set.indicator (Set.Ico (0 : ℝ) (Preal u)) _ x‖ ≤ _
  rw [hshift_eq, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  -- Bound the shifted integral using `re_phase_shift_le` and `|s_sh - u| ≥ 1 / m`!
  have hdom : Integrable (fun y : ℝ =>
      (m * Real.exp ((1 + pCrit) * M) * Real.exp (-(m * B_rate x))) * Real.exp (1 - y ^ 2)) volume := by
    rw [show (fun y : ℝ => (m * Real.exp ((1 + pCrit) * M) * Real.exp (-(m * B_rate x))) * Real.exp (1 - y ^ 2)) =
      fun y : ℝ => (m * Real.exp ((1 + pCrit) * M) * Real.exp (-(m * B_rate x)) * Real.exp 1) * Real.exp (-1 * y ^ 2) by
        ext y; rw [show Real.exp (1 - y ^ 2) = Real.exp 1 * Real.exp (-1 * y ^ 2) by
          rw [← Real.exp_add]; congr 1; ring]; ring]
    exact (integrable_exp_neg_mul_sq one_pos).const_mul _
  have hint_sh := hF_div_int s_sh hs_sh_mem.1 hs_sh_mem.2
    (by intro h; rw [h, sub_self, abs_zero] at hdist_u; linarith [one_div_pos.mpr hm])
  have hpt_sh : ∀ y : ℝ, ‖F ((s_sh : ℂ) + (y : ℂ) * I) / ((s_sh : ℂ) + (y : ℂ) * I - (u : ℂ))‖ ≤
      (m * Real.exp ((1 + pCrit) * M) * Real.exp (-(m * B_rate x))) * Real.exp (1 - y ^ 2) := by
    intro y
    rw [norm_div]
    have hden_ge : 1 / m ≤ ‖(s_sh : ℂ) + (y : ℂ) * I - (u : ℂ)‖ :=
      hdist_u.trans (by simpa using Complex.abs_re_le_norm ((s_sh : ℂ) + (y : ℂ) * I - (u : ℂ)))
    have hphase := re_phase_shift_le hM hbd hx0 hxp.le hs_sh_mem.1 hs_sh_mem.2 hdist_sx y
    have hnum_le : ‖F ((s_sh : ℂ) + (y : ℂ) * I)‖ ≤
        Real.exp (1 - y ^ 2) * (Real.exp ((1 + pCrit) * M) * Real.exp (-(m * B_rate x))) := by
      simp only [F, norm_mul, norm_W_win, Complex.norm_exp]
      have hre : ((m : ℂ) * (D ((s_sh : ℂ) + (y : ℂ) * I) - (x : ℂ) * Z ((s_sh : ℂ) + (y : ℂ) * I))).re =
          m * (D ((s_sh : ℂ) + (y : ℂ) * I) - (x : ℂ) * Z ((s_sh : ℂ) + (y : ℂ) * I)).re := by
        simp [mul_re, ofReal_re, ofReal_im]
      rw [hre]
      conv_rhs => rw [← Real.exp_add]
      refine mul_le_mul (Real.exp_le_exp.mpr (by nlinarith [hs_sh_mem.1, hs_sh_mem.2]))
        (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le (Real.exp_pos _).le
      have h1 := mul_le_mul_of_nonneg_left hphase hm.le
      have h2 : m * (-B_rate x + (1 + pCrit) * M * (1 / m)) = (1 + pCrit) * M + -(m * B_rate x) := by
        field_simp [hm.ne']; ring
      linarith
    calc ‖F ((s_sh : ℂ) + (y : ℂ) * I)‖ / ‖(s_sh : ℂ) + (y : ℂ) * I - (u : ℂ)‖
        ≤ (Real.exp (1 - y ^ 2) * (Real.exp ((1 + pCrit) * M) * Real.exp (-(m * B_rate x)))) / (1 / m) :=
          div_le_div₀ (by positivity) hnum_le (one_div_pos.mpr hm) hden_ge
      _ = (m * Real.exp ((1 + pCrit) * M) * Real.exp (-(m * B_rate x))) * Real.exp (1 - y ^ 2) := by
          field_simp [hm.ne']
  calc 1 / (2 * Real.pi) * ‖∫ y : ℝ, F ((s_sh : ℂ) + (y : ℂ) * I) / ((s_sh : ℂ) + (y : ℂ) * I - (u : ℂ))‖
      ≤ 1 / (2 * Real.pi) * ∫ y : ℝ, (m * Real.exp ((1 + pCrit) * M) * Real.exp (-(m * B_rate x))) * Real.exp (1 - y ^ 2) :=
        mul_le_mul_of_nonneg_left ((norm_integral_le_integral_norm _).trans (integral_mono hint_sh.norm hdom hpt_sh))
          (by positivity)
    _ = (m * Real.exp ((1 + pCrit) * M) * Real.exp (-(m * B_rate x))) *
          ((1 / (2 * Real.pi)) * ∫ y : ℝ, Real.exp (1 - y ^ 2)) := by
        rw [integral_const_mul]; ring
    _ = m * C_win * Real.exp ((1 + pCrit) * M) * Real.exp (-(m * B_rate x)) := by
        rw [integral_exp_one_sub_sq]; ring

/-! ### 2. Cauchy representation of `HH(u)` & Fubini on `[0, pCrit)` -/

lemma HH_cauchy_representation {m q u : ℝ} (P : NormalizedCrossingPair m q)
    (hu0 : 0 < u) (hu1 : u < 1) :
    IntegrableOn (fun x : ℝ => ((1 / (2 * Real.pi) : ℝ) : ℂ) *
        ∫ y : ℝ, W_win (1 + (y : ℂ) * I) *
          Complex.exp ((m : ℂ) * (D (1 + (y : ℂ) * I) - (x : ℂ) * Z (1 + (y : ℂ) * I))) /
            (1 + (y : ℂ) * I - (u : ℂ))) (Set.Ico (0 : ℝ) pCrit) P.ν ∧
    ‖W_win (u : ℂ) * Complex.exp ((m : ℂ) * D (u : ℂ)) * ((P.toCrossingPair.R (1 / Zreal u) : ℝ) : ℂ) -
      ∫ x in Set.Ico (0 : ℝ) pCrit, ((1 / (2 * Real.pi) : ℝ) : ℂ) *
        (∫ y : ℝ, W_win (1 + (y : ℂ) * I) *
          Complex.exp ((m : ℂ) * (D (1 + (y : ℂ) * I) - (x : ℂ) * Z (1 + (y : ℂ) * I))) /
            (1 + (y : ℂ) * I - (u : ℂ))) ∂P.ν‖ ≤
      (C_win / min u (1 - u)) * (4 + H_m P pCrit) := by
  have : SigmaFinite P.ν := P.toCrossingPair.sigmaFinite_ν
  set δ := min u (1 - u)
  have hδ : 0 < δ := lt_min hu0 (sub_pos.mpr hu1)
  have hp_lt1 : pCrit < 1 := by
    unfold pCrit; rw [div_lt_one Real.pi_pos]; linarith [Real.pi_gt_three]
  -- Define `HH(w) = W(w) exp(m D(1 - w)) f(Z(1 - w))` (eq. (42)):
  let HH : ℂ → ℂ := fun w => W_win w * Complex.exp ((m : ℂ) * D (1 - w)) * laplaceComplex m P.μ (Z (1 - w))
  have hHH_u : HH (u : ℂ) = W_win (u : ℂ) * Complex.exp ((m : ℂ) * D (u : ℂ)) *
      ((P.toCrossingPair.R (1 / Zreal u) : ℝ) : ℂ) := by
    have hZu_pos : 0 < Zreal u := Zreal_pos hu0.le hu1.le
    have hZ1u : Z (1 - (u : ℂ)) = ((1 / Zreal u : ℝ) : ℂ) := by
      rw [Z_recip (u : ℂ), Z_ofReal_eq u]; push_cast; rw [one_div]
    have hf_u : laplaceComplex m P.μ (Z (1 - (u : ℂ))) = ((laplaceReal m P.μ (1 / Zreal u) : ℝ) : ℂ) := by
      rw [hZ1u, P.toCrossingPair.laplaceComplex_ofReal_μ (one_div_pos.mpr hZu_pos)]
    have hD_rel : Complex.exp ((m : ℂ) * D (1 - (u : ℂ))) =
        Complex.exp ((m : ℂ) * D (u : ℂ)) * (((1 / Zreal u) ^ m : ℝ) : ℂ) := by
      have hlog := D_sub_D_one_sub_eq_log_Z_on_strip (w := (u : ℂ)) (by simpa using hu0.le) (by simpa using hu1.le)
      have hexp := exp_m_D_mul_Z_div_cpow (m := m) (C := 1) (w := (u : ℂ)) one_pos
        (by rw [Z_ofReal_eq u]; simpa using hZu_pos) hlog
      simp only [div_one, ofReal_one, Real.one_rpow, one_mul] at hexp
      rw [← hexp, Z_ofReal_eq u, ← Complex.ofReal_neg, ← Complex.ofReal_cpow hZu_pos.le,
          one_div, Real.inv_rpow hZu_pos.le, Real.rpow_neg hZu_pos.le]
    simp only [HH, hf_u, hD_rel, CrossingPair.R]
    push_cast; ring
  have hHH_diff : DifferentiableOn ℂ HH (Set.Icc (0 : ℝ) 1 ×ℂ Set.univ) := by
    have hsub : Set.Icc (0 : ℝ) 1 ×ℂ Set.univ ⊆ U_strip := fun w hw => ⟨by linarith [hw.1.1], by linarith [hw.1.2]⟩
    have hsub1 : MapsTo (fun w : ℂ => 1 - w) (Set.Icc (0 : ℝ) 1 ×ℂ Set.univ) U_strip :=
      fun w hw => U_strip_one_sub (hsub hw)
    have hD1 : DifferentiableOn ℂ (fun w : ℂ => D (1 - w)) (Set.Icc (0 : ℝ) 1 ×ℂ Set.univ) :=
      D_differentiableOn.comp (differentiableOn_const (1 : ℂ) |>.sub differentiableOn_id) hsub1
    have hZ1 : DifferentiableOn ℂ (fun w : ℂ => Z (1 - w)) (Set.Icc (0 : ℝ) 1 ×ℂ Set.univ) :=
      Z_differentiableOn.comp (differentiableOn_const (1 : ℂ) |>.sub differentiableOn_id) hsub1
    have hmaps : MapsTo (fun w : ℂ => Z (1 - w)) (Set.Icc (0 : ℝ) 1 ×ℂ Set.univ) {z : ℂ | 0 < z.re} :=
      fun w hw => re_Z_pos_on_strip (by simp; linarith [hw.1.2]) (by simp; linarith [hw.1.1])
    exact (W_win_differentiable.differentiableOn.mul
      (Complex.differentiable_exp.comp_differentiableOn ((differentiableOn_const _).mul hD1))).mul
      (P.toCrossingPair.differentiableOn_laplaceComplex_μ.comp hZ1 hmaps)
  -- Bounds on `HH` on left (`Re w = 0`), right (`Re w = 1`), and horizontal caps!
  have hHH_left : ∀ y : ℝ, ‖HH ((0 : ℝ) + (y : ℂ) * I)‖ ≤ Real.exp (-(y ^ 2)) := by
    intro y
    have h1m : (1 : ℂ) - ((0 : ℝ) + (y : ℂ) * I) = 1 + ((-y : ℝ) : ℂ) * I := by push_cast; ring
    simp only [HH, norm_mul, norm_W_win 0 y, zero_pow two_ne_zero, zero_sub, Complex.norm_exp, h1m]
    have hreD : ((m : ℂ) * D (1 + ((-y : ℝ) : ℂ) * I)).re = m * Real.log (A_edge y) := by
      simp only [mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero, re_D_right (-y), A_edge_neg]
    have hreZ : (Z (1 + ((-y : ℝ) : ℂ) * I)).re = A_edge y := by
      rw [Z_right (-y), A_edge_neg]; simp [mul_re, add_re, ofReal_re, ofReal_im, I_re, I_im]
    rw [hreD, mul_comm m (Real.log (A_edge y)), ← Real.rpow_def_of_pos (A_edge_pos y)]
    have hf1 := P.toCrossingPair.norm_laplaceComplex_μ_le (by rw [hreZ]; exact A_edge_pos y)
    rw [hreZ] at hf1
    have hf := hf1.trans (P.f_le_rpow (A_edge_pos y))
    calc Real.exp (-(y ^ 2)) * (A_edge y) ^ m * ‖laplaceComplex m P.μ (Z (1 + ((-y : ℝ) : ℂ) * I))‖
        ≤ Real.exp (-(y ^ 2)) * (A_edge y) ^ m * (A_edge y) ^ (-m) :=
          mul_le_mul_of_nonneg_left hf (by positivity [A_edge_pos y])
      _ = Real.exp (-(y ^ 2)) * ((A_edge y) ^ m * (A_edge y) ^ (-m)) := by ring
      _ = Real.exp (-(y ^ 2)) := by rw [← Real.rpow_add (A_edge_pos y), add_neg_cancel, Real.rpow_zero, mul_one]
  have hHH_int_left : Integrable (fun y : ℝ => HH ((0 : ℝ) + (y : ℂ) * I) / ((0 : ℝ) + (y : ℂ) * I - (u : ℂ))) volume := by
    have hcont : Continuous (fun y : ℝ => HH ((0 : ℝ) + (y : ℂ) * I) / ((0 : ℝ) + (y : ℂ) * I - (u : ℂ))) := by
      have hl : Continuous (fun y : ℝ => ((0 : ℝ) : ℂ) + (y : ℂ) * I) :=
        continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
      refine (hHH_diff.continuousOn.comp_continuous hl fun _ => ⟨by simp, trivial⟩).div
        (hl.sub continuous_const) fun y h => ?_
      have := congrArg Complex.re h; simp at this; linarith
    have hdom : Integrable (fun y : ℝ => (1 / δ) * Real.exp (-1 * y ^ 2)) volume :=
      (integrable_exp_neg_mul_sq one_pos).const_mul _
    refine hdom.mono' hcont.aestronglyMeasurable (Eventually.of_forall fun y => ?_)
    rw [norm_div]
    have hden : δ ≤ ‖((0 : ℝ) : ℂ) + (y : ℂ) * I - (u : ℂ)‖ := by
      have := Complex.abs_re_le_norm (((0 : ℝ) : ℂ) + (y : ℂ) * I - (u : ℂ))
      simp only [sub_re, add_re, ofReal_re, mul_re, I_re, I_im, ofReal_im, mul_zero, mul_one,
        sub_zero, add_zero, zero_sub, abs_neg, abs_of_pos hu0] at this
      exact (min_le_left u (1 - u)).trans this
    calc ‖HH ((0 : ℝ) + (y : ℂ) * I)‖ / ‖((0 : ℝ) : ℂ) + (y : ℂ) * I - (u : ℂ)‖
        ≤ Real.exp (-(y ^ 2)) / δ := div_le_div₀ (Real.exp_pos _).le (hHH_left y) hδ hden
      _ = (1 / δ) * Real.exp (-1 * y ^ 2) := by rw [show -(y ^ 2) = -1 * y ^ 2 by ring]; ring
  have hHH_int_right : Integrable (fun y : ℝ => HH ((1 : ℝ) + (y : ℂ) * I) / ((1 : ℝ) + (y : ℂ) * I - (u : ℂ))) volume := by
    have hcont : Continuous (fun y : ℝ => HH ((1 : ℝ) + (y : ℂ) * I) / ((1 : ℝ) + (y : ℂ) * I - (u : ℂ))) := by
      have hl : Continuous (fun y : ℝ => ((1 : ℝ) : ℂ) + (y : ℂ) * I) :=
        continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
      refine (hHH_diff.continuousOn.comp_continuous hl fun _ => ⟨by simp, trivial⟩).div
        (hl.sub continuous_const) fun y h => ?_
      have := congrArg Complex.re h; simp at this; linarith
    have hdom : Integrable (fun y : ℝ => (Real.exp 1 * T ^ m / δ) * (Real.exp (-(y ^ 2)) * (1 + y ^ 2) ^ m)) volume :=
      (integrable_exp_neg_sq_mul_one_add_sq_rpow P.hm.le).const_mul _
    refine hdom.mono' hcont.aestronglyMeasurable (Eventually.of_forall fun y => ?_)
    rw [norm_div]
    have hden : δ ≤ ‖((1 : ℝ) : ℂ) + (y : ℂ) * I - (u : ℂ)‖ := by
      have := Complex.abs_re_le_norm (((1 : ℝ) : ℂ) + (y : ℂ) * I - (u : ℂ))
      simp only [sub_re, add_re, ofReal_re, mul_re, I_re, I_im, ofReal_im, mul_zero, mul_one,
        sub_zero, add_zero, abs_of_pos (sub_pos.mpr hu1)] at this
      exact (min_le_right u (1 - u)).trans this
    have h1m : (1 : ℂ) - ((1 : ℝ) + (y : ℂ) * I) = ((-y : ℝ) : ℂ) * I := by push_cast; ring
    have hnum : ‖HH ((1 : ℝ) + (y : ℂ) * I)‖ ≤ Real.exp 1 * T ^ m * (Real.exp (-(y ^ 2)) * (1 + y ^ 2) ^ m) := by
      simp only [HH, norm_mul, norm_W_win 1 y, one_pow, Complex.norm_exp, h1m]
      have hreD : ((m : ℂ) * D (((-y : ℝ) : ℂ) * I)).re ≤ 0 := by
        simp only [mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero, re_D_left (-y), neg_sq]
        have : 0 ≤ Real.log (1 + y ^ 2) := Real.log_nonneg (by nlinarith)
        nlinarith [P.hm]
      have hreZ : (Z (((-y : ℝ) : ℂ) * I)).re = 1 / (A_edge y * (1 + y ^ 2)) := by
        rw [Z_left (-y), A_edge_neg, neg_sq]
        simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.add_re,
          Complex.one_re, Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero, mul_one]
      have hreZ_pos : 0 < 1 / (A_edge y * (1 + y ^ 2)) := by positivity [A_edge_pos y]
      have hf1 := P.toCrossingPair.norm_laplaceComplex_μ_le (by rw [hreZ]; exact hreZ_pos)
      rw [hreZ] at hf1
      have hf := hf1.trans (P.f_le_rpow hreZ_pos)
      have hpow : (1 / (A_edge y * (1 + y ^ 2))) ^ (-m) = (A_edge y) ^ m * (1 + y ^ 2) ^ m := by
        rw [one_div, Real.inv_rpow (by positivity [A_edge_pos y]), Real.rpow_neg (by positivity [A_edge_pos y]),
            inv_inv, Real.mul_rpow (A_edge_pos y).le (by positivity)]
      rw [hpow] at hf
      have hAT : (A_edge y) ^ m ≤ T ^ m := Real.rpow_le_rpow (A_edge_pos y).le (A_edge_le_T y) P.hm.le
      calc Real.exp (1 - y ^ 2) * Real.exp (((m : ℂ) * D (((-y : ℝ) : ℂ) * I)).re) *
            ‖laplaceComplex m P.μ (Z (((-y : ℝ) : ℂ) * I))‖
          ≤ Real.exp (1 - y ^ 2) * 1 * (T ^ m * (1 + y ^ 2) ^ m) :=
            mul_le_mul (mul_le_mul le_rfl (Real.exp_le_one_iff.mpr hreD) (Real.exp_pos _).le (Real.exp_pos _).le)
              (hf.trans (mul_le_mul_of_nonneg_right hAT (Real.rpow_nonneg (by positivity) m)))
              (norm_nonneg _) (by positivity)
        _ = Real.exp 1 * T ^ m * (Real.exp (-(y ^ 2)) * (1 + y ^ 2) ^ m) := by
            rw [show Real.exp (1 - y ^ 2) = Real.exp 1 * Real.exp (-(y ^ 2)) by
              rw [← Real.exp_add, sub_eq_add_neg]]; ring
    calc ‖HH ((1 : ℝ) + (y : ℂ) * I)‖ / ‖((1 : ℝ) : ℂ) + (y : ℂ) * I - (u : ℂ)‖
        ≤ (Real.exp 1 * T ^ m * (Real.exp (-(y ^ 2)) * (1 + y ^ 2) ^ m)) / δ :=
          div_le_div₀ (by positivity [T_pos]) hnum hδ hden
      _ = (Real.exp 1 * T ^ m / δ) * (Real.exp (-(y ^ 2)) * (1 + y ^ 2) ^ m) := by ring
  -- Apply `vertical_shift_strip_pole` to `HH` on `[0, 1] × ℝ`:
  have hpole_HH : ((1 / (2 * Real.pi) : ℝ) : ℂ) *
        (∫ y : ℝ, HH ((1 : ℝ) + (y : ℂ) * I) / ((1 : ℝ) + (y : ℂ) * I - (u : ℂ))) -
      ((1 / (2 * Real.pi) : ℝ) : ℂ) *
        (∫ y : ℝ, HH ((0 : ℝ) + (y : ℂ) * I) / ((0 : ℝ) + (y : ℂ) * I - (u : ℂ))) = HH (u : ℂ) := by
    rcases re_D_diff_right_bdd with ⟨C_D, _, hCD⟩
    have hcap : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ y : ℝ, 2 ≤ |y| →
        ‖HH ((s : ℂ) + (y : ℂ) * I) / ((s : ℂ) + (y : ℂ) * I - (u : ℂ))‖ ≤
          (Real.exp (1 + m * (Real.log T + C_D)) * (4 : ℝ) ^ m) * (|y| ^ m * Real.exp (-(y ^ 2))) := by
      intro s hs y hy
      rw [norm_div]
      have hden : 1 ≤ ‖(s : ℂ) + (y : ℂ) * I - (u : ℂ)‖ := by
        have := Complex.abs_im_le_norm ((s : ℂ) + (y : ℂ) * I - (u : ℂ))
        simp at this; linarith
      refine (div_le_self (norm_nonneg _) hden).trans ?_
      have h1m : (1 : ℂ) - ((s : ℂ) + (y : ℂ) * I) = ((1 - s : ℝ) : ℂ) + ((-y : ℝ) : ℂ) * I := by
        push_cast; ring
      simp only [HH, norm_mul, norm_W_win s y, Complex.norm_exp, h1m]
      have hDle : ((m : ℂ) * D (((1 - s : ℝ) : ℂ) + ((-y : ℝ) : ℂ) * I)).re ≤ m * (Real.log T + C_D) := by
        simp only [mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero]
        have h1 := (abs_le.mp (hCD (1 - s) (-y) (by linarith [hs.2]) (by linarith [hs.1]))).2
        have h2 : Real.log (A_edge (-y)) ≤ Real.log T := Real.log_le_log (A_edge_pos _) (A_edge_le_T _)
        exact mul_le_mul_of_nonneg_left (by linarith) P.hm.le
      have hZ_ge : 1 / (4 * |y|) ≤ (Z (((1 - s : ℝ) : ℂ) + ((-y : ℝ) : ℂ) * I)).re := by
        have h := re_Z_vert_ge (s := 1 - s) (y := -y) (by linarith [hs.2]) (by linarith [hs.1]) (by rwa [abs_neg])
        rwa [abs_neg] at h
      have hZ_lo_pos : 0 < 1 / (4 * |y|) := by positivity
      have hf_le : ‖laplaceComplex m P.μ (Z (((1 - s : ℝ) : ℂ) + ((-y : ℝ) : ℂ) * I))‖ ≤ (4 : ℝ) ^ m * |y| ^ m := by
        have h1 := (P.toCrossingPair.norm_laplaceComplex_μ_le (lt_of_lt_of_le hZ_lo_pos hZ_ge)).trans
          (P.f_le_rpow (lt_of_lt_of_le hZ_lo_pos hZ_ge))
        have h2 : ((Z (((1 - s : ℝ) : ℂ) + ((-y : ℝ) : ℂ) * I)).re) ^ (-m) ≤ (1 / (4 * |y|)) ^ (-m) := by
          rw [Real.rpow_neg (lt_of_lt_of_le hZ_lo_pos hZ_ge).le, Real.rpow_neg hZ_lo_pos.le]
          exact inv_anti₀ (Real.rpow_pos_of_pos hZ_lo_pos m) (Real.rpow_le_rpow hZ_lo_pos.le hZ_ge P.hm.le)
        have h3 : (1 / (4 * |y|)) ^ (-m) = (4 : ℝ) ^ m * |y| ^ m := by
          rw [one_div, Real.inv_rpow (by positivity), Real.rpow_neg (by positivity), inv_inv,
              Real.mul_rpow (by norm_num) (abs_nonneg y)]
        exact (h1.trans h2).trans_eq h3
      have hs2 : s ^ 2 ≤ 1 := by nlinarith [hs.1, hs.2]
      calc Real.exp (s ^ 2 - y ^ 2) * Real.exp (((m : ℂ) * D (((1 - s : ℝ) : ℂ) + ((-y : ℝ) : ℂ) * I)).re) *
            ‖laplaceComplex m P.μ (Z (((1 - s : ℝ) : ℂ) + ((-y : ℝ) : ℂ) * I))‖
          ≤ Real.exp (1 - y ^ 2) * Real.exp (m * (Real.log T + C_D)) * ((4 : ℝ) ^ m * |y| ^ m) :=
            mul_le_mul (mul_le_mul (Real.exp_le_exp.mpr (by linarith)) (Real.exp_le_exp.mpr hDle)
              (Real.exp_pos _).le (Real.exp_pos _).le) hf_le (norm_nonneg _) (by positivity)
        _ = (Real.exp (1 + m * (Real.log T + C_D)) * (4 : ℝ) ^ m) * (|y| ^ m * Real.exp (-(y ^ 2))) := by
            rw [show Real.exp (1 - y ^ 2) = Real.exp 1 * Real.exp (-(y ^ 2)) by
              rw [← Real.exp_add, sub_eq_add_neg], Real.exp_add]; ring
    have hlim : Tendsto (fun Y : ℝ =>
        (Real.exp (1 + m * (Real.log T + C_D)) * (4 : ℝ) ^ m) * (Y ^ m * Real.exp (-(Y ^ 2))) * |(1 : ℝ) - 0|)
        atTop (𝓝 0) := by
      simpa using ((tendsto_rpow_mul_exp_neg_sq_atTop m).const_mul _).mul_const |(1 : ℝ) - 0|
    have hpi_cast : ((1 / (2 * Real.pi) : ℝ) : ℂ) = 1 / (2 * (Real.pi : ℂ)) := by push_cast; rfl
    rw [hpi_cast]
    refine vertical_shift_strip_pole (a := 0) (b := 1) (z₀ := (u : ℂ))
      (by simpa using hu0) (by simpa using hu1) hHH_diff hHH_int_left hHH_int_right ?_ ?_
    · refine squeeze_zero_norm' ?_ hlim
      filter_upwards [eventually_ge_atTop (2 : ℝ)] with Y hY
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun s hs => ?_
      rw [Set.uIoc_of_le zero_le_one] at hs
      have h1 := hcap s ⟨hs.1.le, hs.2⟩ Y (by rw [abs_of_pos (by linarith)]; exact hY)
      rwa [abs_of_pos (by linarith)] at h1
    · refine squeeze_zero_norm' ?_ hlim
      filter_upwards [eventually_ge_atTop (2 : ℝ)] with Y hY
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun s hs => ?_
      rw [Set.uIoc_of_le zero_le_one] at hs
      have h1 := hcap s ⟨hs.1.le, hs.2⟩ (-Y) (by rw [abs_neg, abs_of_pos (by linarith)]; exact hY)
      rwa [abs_neg, abs_of_pos (by linarith), neg_sq] at h1
  -- Step 2: Decompose the right-edge integral using eq. (42) (`HH = W (exp(m D) G(Z) - exp(m D(1-w)))`)
  -- and split `G(Z) = ∫_{[0, p)} + ∫_{[p, 1]} + ∫_{(1, ∞)}`!
  let F_low : ℝ × ℝ → ℂ := fun p =>
    W_win (1 + (p.1 : ℂ) * I) *
      Complex.exp ((m : ℂ) * (D (1 + (p.1 : ℂ) * I) - (p.2 : ℂ) * Z (1 + (p.1 : ℂ) * I))) /
        (1 + (p.1 : ℂ) * I - (u : ℂ))
  have hF_low_cont : Continuous F_low := by
    have hl : Continuous (fun p : ℝ × ℝ => (1 : ℂ) + (p.1 : ℂ) * I) :=
      continuous_const.add ((Complex.continuous_ofReal.comp continuous_fst).mul continuous_const)
    have hmem : ∀ p : ℝ × ℝ, (1 : ℂ) + (p.1 : ℂ) * I ∈ U_strip := fun _ => by simp [U_strip]
    refine ((W_win_differentiable.continuous.comp hl).mul (Complex.continuous_exp.comp
      (continuous_const.mul ((D_differentiableOn.continuousOn.comp_continuous hl hmem).sub
        ((Complex.continuous_ofReal.comp continuous_snd).mul
          (Z_differentiableOn.continuousOn.comp_continuous hl hmem)))))).div
      (hl.sub continuous_const) fun p h => ?_
    have := congrArg Complex.re h; simp at this; linarith
  have hF_low_norm : ∀ y x : ℝ, ‖F_low (y, x)‖ ≤
      (1 / δ) * Real.exp (1 - y ^ 2) * (A_edge y) ^ m * Real.exp (-(m * A_edge y * x)) := by
    intro y x
    simp only [F_low, norm_div, norm_mul,
      show (1 : ℂ) + (y : ℂ) * I = ((1 : ℝ) : ℂ) + (y : ℂ) * I by simp, norm_W_win 1 y, one_pow, Complex.norm_exp]
    have h1 : ((1 : ℝ) : ℂ) + (y : ℂ) * I = 1 + (y : ℂ) * I := by simp
    rw [h1]
    have hden : δ ≤ ‖1 + (y : ℂ) * I - (u : ℂ)‖ := by
      have := Complex.abs_re_le_norm (1 + (y : ℂ) * I - (u : ℂ))
      simp only [sub_re, add_re, one_re, mul_re, ofReal_re, I_re, I_im, ofReal_im, mul_zero,
        mul_one, sub_zero, add_zero, abs_of_pos (sub_pos.mpr hu1)] at this
      exact (min_le_right u (1 - u)).trans this
    have hre : ((m : ℂ) * (D (1 + (y : ℂ) * I) - (x : ℂ) * Z (1 + (y : ℂ) * I))).re =
        m * Real.log (A_edge y) + -(m * A_edge y * x) := by
      simp only [mul_re, sub_re, ofReal_re, ofReal_im, zero_mul, sub_zero, re_D_right y]
      have hZre : (Z (1 + (y : ℂ) * I)).re = A_edge y := by
        rw [Z_right y]; simp [mul_re, add_re, ofReal_re, ofReal_im, I_re, I_im]
      rw [hZre]; ring
    rw [hre, Real.exp_add, mul_comm m (Real.log (A_edge y)), ← Real.rpow_def_of_pos (A_edge_pos y)]
    calc Real.exp (1 - y ^ 2) * ((A_edge y) ^ m * Real.exp (-(m * A_edge y * x))) / ‖1 + (y : ℂ) * I - (u : ℂ)‖
        ≤ Real.exp (1 - y ^ 2) * ((A_edge y) ^ m * Real.exp (-(m * A_edge y * x))) / δ :=
          div_le_div_of_nonneg_left (by positivity [A_edge_pos y]) hδ hden
      _ = (1 / δ) * Real.exp (1 - y ^ 2) * (A_edge y) ^ m * Real.exp (-(m * A_edge y * x)) := by ring
  have hFlow_int_prod : Integrable F_low (volume.prod (P.ν.restrict (Set.Ico (0 : ℝ) pCrit))) := by
    have : SigmaFinite (P.ν.restrict (Set.Ico (0 : ℝ) pCrit)) := inferInstance
    rw [integrable_prod_iff hF_low_cont.aestronglyMeasurable]
    have hfin : P.ν (Set.Ico (0 : ℝ) pCrit) < ⊤ :=
      lt_of_le_of_lt (measure_mono Set.Ico_subset_Icc_self) (P.toCrossingPair.measure_Icc_lt_top 0 pCrit)
    constructor
    · refine Eventually.of_forall fun y => ?_
      refine (integrableOn_const (C := (1 / δ) * Real.exp (1 - y ^ 2) * T ^ m) (hs := hfin.ne)).mono'
        (hF_low_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ico] with x hx
      have h1 := hF_low_norm y x
      have hexp1 : Real.exp (-(m * A_edge y * x)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg (mul_nonneg P.hm.le (A_edge_pos y).le) hx.1))
      have hAT : (A_edge y) ^ m ≤ T ^ m := Real.rpow_le_rpow (A_edge_pos y).le (A_edge_le_T y) P.hm.le
      calc ‖F_low (y, x)‖
          ≤ (1 / δ) * Real.exp (1 - y ^ 2) * (A_edge y) ^ m * Real.exp (-(m * A_edge y * x)) := h1
        _ ≤ (1 / δ) * Real.exp (1 - y ^ 2) * T ^ m * 1 :=
            mul_le_mul (mul_le_mul_of_nonneg_left hAT (by positivity)) hexp1 (Real.exp_pos _).le (by positivity [T_pos])
        _ = (1 / δ) * Real.exp (1 - y ^ 2) * T ^ m := mul_one _
    · have hdom : Integrable (fun y : ℝ =>
          ((1 / δ) * T ^ m * P.ν.real (Set.Ico (0 : ℝ) pCrit) * Real.exp 1) * Real.exp (-1 * y ^ 2)) volume :=
        (integrable_exp_neg_mul_sq one_pos).const_mul _
      refine hdom.mono' hF_low_cont.aestronglyMeasurable.norm.integral_prod_right' (Eventually.of_forall fun y => ?_)
      rw [Real.norm_of_nonneg (integral_nonneg fun x => norm_nonneg _)]
      have hbd_y : (∫ x in Set.Ico (0 : ℝ) pCrit, ‖F_low (y, x)‖ ∂P.ν) ≤
          ∫ _ in Set.Ico (0 : ℝ) pCrit, ((1 / δ) * Real.exp (1 - y ^ 2) * T ^ m) ∂P.ν := by
        refine setIntegral_mono_on
          ((integrableOn_const (C := (1 / δ) * Real.exp (1 - y ^ 2) * T ^ m) (hs := hfin.ne)).mono'
            (hF_low_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
            (by
              filter_upwards [ae_restrict_mem measurableSet_Ico] with x hx
              have h1 := hF_low_norm y x
              have hexp1 : Real.exp (-(m * A_edge y * x)) ≤ 1 :=
                Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg (mul_nonneg P.hm.le (A_edge_pos y).le) hx.1))
              have hAT : (A_edge y) ^ m ≤ T ^ m := Real.rpow_le_rpow (A_edge_pos y).le (A_edge_le_T y) P.hm.le
              calc ‖F_low (y, x)‖
                  ≤ (1 / δ) * Real.exp (1 - y ^ 2) * (A_edge y) ^ m * Real.exp (-(m * A_edge y * x)) := h1
                _ ≤ (1 / δ) * Real.exp (1 - y ^ 2) * T ^ m * 1 :=
                    mul_le_mul (mul_le_mul_of_nonneg_left hAT (by positivity)) hexp1 (Real.exp_pos _).le (by positivity [T_pos])
                _ = (1 / δ) * Real.exp (1 - y ^ 2) * T ^ m := mul_one _)).norm
          (integrableOn_const (hs := hfin.ne)) measurableSet_Ico fun x hx => ?_
        have h1 := hF_low_norm y x
        have hexp1 : Real.exp (-(m * A_edge y * x)) ≤ 1 :=
          Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg (mul_nonneg P.hm.le (A_edge_pos y).le) hx.1))
        have hAT : (A_edge y) ^ m ≤ T ^ m := Real.rpow_le_rpow (A_edge_pos y).le (A_edge_le_T y) P.hm.le
        calc ‖F_low (y, x)‖
            ≤ (1 / δ) * Real.exp (1 - y ^ 2) * (A_edge y) ^ m * Real.exp (-(m * A_edge y * x)) := h1
          _ ≤ (1 / δ) * Real.exp (1 - y ^ 2) * T ^ m * 1 :=
              mul_le_mul (mul_le_mul_of_nonneg_left hAT (by positivity)) hexp1 (Real.exp_pos _).le (by positivity [T_pos])
          _ = (1 / δ) * Real.exp (1 - y ^ 2) * T ^ m := mul_one _
      refine hbd_y.trans_eq ?_
      rw [setIntegral_const, smul_eq_mul,
          show Real.exp (1 - y ^ 2) = Real.exp 1 * Real.exp (-1 * y ^ 2) by
            rw [← Real.exp_add]; congr 1; ring]
      ring
  have hJ_int : IntegrableOn (fun x : ℝ => ((1 / (2 * Real.pi) : ℝ) : ℂ) * ∫ y : ℝ, F_low (y, x))
      (Set.Ico (0 : ℝ) pCrit) P.ν := (hFlow_int_prod.integral_prod_right).const_mul _
  refine ⟨hJ_int, ?_⟩
  have hswap := MeasureTheory.integral_integral_swap (f := fun y x => F_low (y, x)) hFlow_int_prod
  -- Rewrite `HH(u) - ∫_{[0, p)} J(x) dν` as right-edge remainder minus left-edge integral!
  have hrem_y : ∀ y : ℝ, HH ((1 : ℝ) + (y : ℂ) * I) / ((1 : ℝ) + (y : ℂ) * I - (u : ℂ)) -
      (∫ x in Set.Ico (0 : ℝ) pCrit, F_low (y, x) ∂P.ν) =
      (W_win (1 + (y : ℂ) * I) * Complex.exp ((m : ℂ) * D (1 + (y : ℂ) * I)) *
        (∫ x in Set.Ici pCrit, Complex.exp (-(m : ℂ) * Z (1 + (y : ℂ) * I) * (x : ℂ)) ∂P.ν) -
      W_win (1 + (y : ℂ) * I) * Complex.exp ((m : ℂ) * D (1 - (1 + (y : ℂ) * I)))) /
        (1 + (y : ℂ) * I - (u : ℂ)) := by
    intro y
    rw [ofReal_one]
    have hcr := P.toCrossingPair.scaled_crossing_identity (C := 1) one_pos
      (re_Z_pos_on_strip (w := 1 + (y : ℂ) * I) (by simp) (by simp))
      (D_sub_D_one_sub_eq_log_Z_on_strip (w := 1 + (y : ℂ) * I) (by simp) (by simp))
    simp only [div_one, ofReal_one, one_mul, Real.one_rpow] at hcr
    have hHH_eq : HH (1 + (y : ℂ) * I) =
        W_win (1 + (y : ℂ) * I) * Complex.exp ((m : ℂ) * D (1 + (y : ℂ) * I)) *
          laplaceComplex m P.ν (Z (1 + (y : ℂ) * I)) -
        W_win (1 + (y : ℂ) * I) * Complex.exp ((m : ℂ) * D (1 - (1 + (y : ℂ) * I))) := by
      simp only [HH]
      linear_combination -W_win (1 + (y : ℂ) * I) * hcr
    have hG_split : laplaceComplex m P.ν (Z (1 + (y : ℂ) * I)) =
        (∫ x in Set.Ico (0 : ℝ) pCrit, Complex.exp (-(m : ℂ) * Z (1 + (y : ℂ) * I) * (x : ℂ)) ∂P.ν) +
        (∫ x in Set.Ici pCrit, Complex.exp (-(m : ℂ) * Z (1 + (y : ℂ) * I) * (x : ℂ)) ∂P.ν) := by
      have hint_G : Integrable (fun x : ℝ => Complex.exp (-(m : ℂ) * Z (1 + (y : ℂ) * I) * (x : ℂ))) P.ν := by
        have hZpos : 0 < (Z (1 + (y : ℂ) * I)).re := re_Z_pos_on_strip (by simp) (by simp)
        refine (P.hν_int (Z (1 + (y : ℂ) * I)).re hZpos).mono'
          (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).aestronglyMeasurable
          (Eventually.of_forall fun x => ?_)
        rw [Complex.norm_exp]
        have hre : (-(m : ℂ) * Z (1 + (y : ℂ) * I) * (x : ℂ)).re = -(m * (Z (1 + (y : ℂ) * I)).re * x) := by
          simp [mul_re, ofReal_re, ofReal_im]
        rw [hre]
      unfold laplaceComplex
      have huniv : (Set.univ : Set ℝ) = Set.Iio (0 : ℝ) ∪ Set.Ici (0 : ℝ) := Set.Iio_union_Ici.symm
      have h0 : (∫ x : ℝ, Complex.exp (-(m : ℂ) * Z (1 + (y : ℂ) * I) * (x : ℂ)) ∂P.ν) =
          ∫ x in Set.Ici (0 : ℝ), Complex.exp (-(m : ℂ) * Z (1 + (y : ℂ) * I) * (x : ℂ)) ∂P.ν := by
        rw [← setIntegral_univ, huniv,
            setIntegral_union (s := Set.Iio (0 : ℝ)) (t := Set.Ici (0 : ℝ))
              (Set.disjoint_left.mpr fun _ h1 h2 => not_le.mpr h1 h2)
              measurableSet_Ici hint_G.integrableOn hint_G.integrableOn,
            Measure.restrict_eq_zero.mpr P.hν_supp, integral_zero_measure, zero_add]
      have hsplit : Set.Ici (0 : ℝ) = Set.Ico (0 : ℝ) pCrit ∪ Set.Ici pCrit := by
        ext x; simp only [Set.mem_Ici, Set.mem_union, Set.mem_Ico]
        constructor
        · intro hx
          by_cases h : x < pCrit
          · exact Or.inl ⟨hx, h⟩
          · exact Or.inr (le_of_not_gt h)
        · rintro (⟨hx, _⟩ | hx)
          · exact hx
          · exact le_trans pCrit_pos.le hx
      have hdisj : Disjoint (Set.Ico (0 : ℝ) pCrit) (Set.Ici pCrit) :=
        Set.disjoint_left.mpr fun _ h1 h2 => not_le.mpr h1.2 h2
      rw [h0, hsplit, setIntegral_union hdisj measurableSet_Ici hint_G.integrableOn hint_G.integrableOn]
    have hlow_eq : (∫ x in Set.Ico (0 : ℝ) pCrit, F_low (y, x) ∂P.ν) =
        (W_win (1 + (y : ℂ) * I) * Complex.exp ((m : ℂ) * D (1 + (y : ℂ) * I)) *
          (∫ x in Set.Ico (0 : ℝ) pCrit, Complex.exp (-(m : ℂ) * Z (1 + (y : ℂ) * I) * (x : ℂ)) ∂P.ν)) /
            (1 + (y : ℂ) * I - (u : ℂ)) := by
      rw [mul_div_right_comm, ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ico fun x _ => ?_
      simp only [F_low]
      rw [div_mul_eq_mul_div, mul_assoc (W_win _), ← Complex.exp_add]
      congr 3; ring
    rw [hHH_eq, hG_split, hlow_eq]
    ring
  -- Bound the norm of the right-edge remainder `R_y y` pointwise!
  let R_y : ℝ → ℂ := fun y =>
    HH ((1 : ℝ) + (y : ℂ) * I) / ((1 : ℝ) + (y : ℂ) * I - (u : ℂ)) -
      ∫ x in Set.Ico (0 : ℝ) pCrit, F_low (y, x) ∂P.ν
  have hRy_int : Integrable R_y volume := hHH_int_right.sub hFlow_int_prod.integral_prod_left
  have hRy_norm : ∀ y : ℝ, ‖R_y y‖ ≤
      (1 / δ) * Real.exp (1 - y ^ 2) * (1 + H_m P pCrit + 2) := by
    intro y
    change ‖HH ((1 : ℝ) + (y : ℂ) * I) / ((1 : ℝ) + (y : ℂ) * I - (u : ℂ)) -
        ∫ x in Set.Ico (0 : ℝ) pCrit, F_low (y, x) ∂P.ν‖ ≤ _
    rw [hrem_y y, norm_div]
    have hden : δ ≤ ‖1 + (y : ℂ) * I - (u : ℂ)‖ := by
      have := Complex.abs_re_le_norm (1 + (y : ℂ) * I - (u : ℂ))
      simp only [sub_re, add_re, one_re, mul_re, ofReal_re, I_re, I_im, ofReal_im, mul_zero,
        mul_one, sub_zero, add_zero, abs_of_pos (sub_pos.mpr hu1)] at this
      exact (min_le_right u (1 - u)).trans this
    -- Bound numerator: `‖W * exp(m D) * ∫_{[p, ∞)}‖ + ‖W * exp(m D(-iy))‖`!
    have hW_norm : ‖W_win (1 + (y : ℂ) * I)‖ = Real.exp (1 - y ^ 2) := by
      rw [show (1 : ℂ) + (y : ℂ) * I = ((1 : ℝ) : ℂ) + (y : ℂ) * I by simp, norm_W_win 1 y, one_pow]
    have hD_norm : ‖Complex.exp ((m : ℂ) * D (1 + (y : ℂ) * I))‖ = (A_edge y) ^ m := by
      rw [Complex.norm_exp]
      have hre : ((m : ℂ) * D (1 + (y : ℂ) * I)).re = m * Real.log (A_edge y) := by
        simp [mul_re, ofReal_re, ofReal_im, re_D_right y]
      rw [hre, mul_comm, ← Real.rpow_def_of_pos (A_edge_pos y)]
    have hD1_norm : ‖Complex.exp ((m : ℂ) * D (1 - (1 + (y : ℂ) * I)))‖ ≤ 1 := by
      rw [show (1 : ℂ) - (1 + (y : ℂ) * I) = ((-y : ℝ) : ℂ) * I by push_cast; ring, Complex.norm_exp]
      have hre : ((m : ℂ) * D (((-y : ℝ) : ℂ) * I)).re ≤ 0 := by
        simp only [mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero, re_D_left (-y), neg_sq]
        have : 0 ≤ Real.log (1 + y ^ 2) := Real.log_nonneg (by nlinarith)
        nlinarith [P.hm]
      exact Real.exp_le_one_iff.mpr hre
    have htail_ge_p : (A_edge y) ^ m *
        ‖∫ x in Set.Ici pCrit, Complex.exp (-(m : ℂ) * Z (1 + (y : ℂ) * I) * (x : ℂ)) ∂P.ν‖ ≤
        H_m P pCrit + 2 := by
      have hZre : (Z (1 + (y : ℂ) * I)).re = A_edge y := by
        rw [Z_right y]; simp [mul_re, add_re, ofReal_re, ofReal_im, I_re, I_im]
      have hint_r : Integrable (fun x : ℝ => Real.exp (-(m * A_edge y * x))) P.ν :=
        P.hν_int (A_edge y) (A_edge_pos y)
      have hnorm_le : ‖∫ x in Set.Ici pCrit, Complex.exp (-(m : ℂ) * Z (1 + (y : ℂ) * I) * (x : ℂ)) ∂P.ν‖ ≤
          ∫ x in Set.Ici pCrit, Real.exp (-(m * A_edge y * x)) ∂P.ν := by
        refine (norm_integral_le_integral_norm _).trans_eq ?_
        refine setIntegral_congr_fun measurableSet_Ici fun x _ => ?_
        rw [Complex.norm_exp]
        have hre : (-(m : ℂ) * Z (1 + (y : ℂ) * I) * (x : ℂ)).re = -(m * A_edge y * x) := by
          simp [mul_re, ofReal_re, ofReal_im, hZre]
        rw [hre]
      have hsp : Set.Ici pCrit = Set.Ico pCrit 1 ∪ Set.Ici 1 := by
        ext x; simp only [Set.mem_Ici, Set.mem_union, Set.mem_Ico]
        constructor
        · intro hx
          by_cases h : x < 1
          · exact Or.inl ⟨hx, h⟩
          · exact Or.inr (le_of_not_gt h)
        · rintro (⟨hx, _⟩ | hx)
          · exact hx
          · exact le_trans hp_lt1.le hx
      have hdj : Disjoint (Set.Ico pCrit 1) (Set.Ici (1 : ℝ)) :=
        Set.disjoint_left.mpr fun _ h1 h2 => not_le.mpr h1.2 h2
      have hsplit_int : (∫ x in Set.Ici pCrit, Real.exp (-(m * A_edge y * x)) ∂P.ν) =
          (∫ x in Set.Ico pCrit 1, Real.exp (-(m * A_edge y * x)) ∂P.ν) +
          (∫ x in Set.Ici (1 : ℝ), Real.exp (-(m * A_edge y * x)) ∂P.ν) := by
        rw [hsp, setIntegral_union hdj measurableSet_Ici hint_r.integrableOn hint_r.integrableOn]
      have h1 : (A_edge y) ^ m * (∫ x in Set.Ico pCrit 1, Real.exp (-(m * A_edge y * x)) ∂P.ν) ≤ H_m P pCrit := by
        rw [← integral_const_mul]
        have hint_H := integrableOn_exp_mul_rpow P (a := pCrit) (b := 1) pCrit_pos
        calc (∫ x in Set.Ico pCrit 1, (A_edge y) ^ m * Real.exp (-(m * A_edge y * x)) ∂P.ν)
            ≤ ∫ x in Set.Ico pCrit 1, (Real.exp 1 * x) ^ (-m) ∂P.ν := by
              refine setIntegral_mono_on (hint_r.integrableOn.const_mul _)
                (IntegrableOn.mono_set hint_H Set.Ico_subset_Icc_self) measurableSet_Ico fun x hx => ?_
              have hp := price_bound (A_edge_pos y) (lt_of_lt_of_le pCrit_pos hx.1) one_pos P.hm.le
              simp only [div_one, Real.one_rpow, one_mul] at hp
              rwa [show -(m * A_edge y * x) = -m * x * A_edge y by ring]
          _ ≤ ∫ x in Set.Icc pCrit 1, (Real.exp 1 * x) ^ (-m) ∂P.ν := by
              refine setIntegral_mono_set hint_H ?_ (Eventually.of_forall Set.Ico_subset_Icc_self)
              filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
              exact Real.rpow_nonneg (mul_nonneg (Real.exp_pos 1).le (le_trans pCrit_pos.le hx.1)) _
      have h2 := P.dual_tail_bound (b := A_edge y) (A_edge_pos y)
      calc (A_edge y) ^ m * ‖∫ x in Set.Ici pCrit, Complex.exp (-(m : ℂ) * Z (1 + (y : ℂ) * I) * (x : ℂ)) ∂P.ν‖
          ≤ (A_edge y) ^ m * (∫ x in Set.Ici pCrit, Real.exp (-(m * A_edge y * x)) ∂P.ν) :=
            mul_le_mul_of_nonneg_left hnorm_le (Real.rpow_pos_of_pos (A_edge_pos y) m).le
        _ = (A_edge y) ^ m * (∫ x in Set.Ico pCrit 1, Real.exp (-(m * A_edge y * x)) ∂P.ν) +
            (A_edge y) ^ m * (∫ x in Set.Ici (1 : ℝ), Real.exp (-(m * A_edge y * x)) ∂P.ν) := by
            rw [hsplit_int]; ring
        _ ≤ H_m P pCrit + 2 := add_le_add h1 h2
    have hnum_le : ‖W_win (1 + (y : ℂ) * I) * Complex.exp ((m : ℂ) * D (1 + (y : ℂ) * I)) *
          (∫ x in Set.Ici pCrit, Complex.exp (-(m : ℂ) * Z (1 + (y : ℂ) * I) * (x : ℂ)) ∂P.ν) -
        W_win (1 + (y : ℂ) * I) * Complex.exp ((m : ℂ) * D (1 - (1 + (y : ℂ) * I)))‖ ≤
        Real.exp (1 - y ^ 2) * (1 + H_m P pCrit + 2) := by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_mul, norm_mul, norm_mul, hW_norm, hD_norm, mul_assoc]
      have h1 := mul_le_mul_of_nonneg_left htail_ge_p (Real.exp_pos (1 - y ^ 2)).le
      have h2 : Real.exp (1 - y ^ 2) * ‖Complex.exp ((m : ℂ) * D (1 - (1 + (y : ℂ) * I)))‖ ≤
          Real.exp (1 - y ^ 2) * 1 := mul_le_mul_of_nonneg_left hD1_norm (Real.exp_pos _).le
      linarith
    calc ‖_‖ / ‖1 + (y : ℂ) * I - (u : ℂ)‖
        ≤ (Real.exp (1 - y ^ 2) * (1 + H_m P pCrit + 2)) / δ :=
          div_le_div₀ (by positivity [H_m_nonneg P pCrit_pos.le]) hnum_le hδ hden
      _ = (1 / δ) * Real.exp (1 - y ^ 2) * (1 + H_m P pCrit + 2) := by ring
  -- Combine left-edge integral and right-edge remainder `R_y`!
  have hdiff_id : W_win (u : ℂ) * Complex.exp ((m : ℂ) * D (u : ℂ)) * ((P.toCrossingPair.R (1 / Zreal u) : ℝ) : ℂ) -
      ∫ x in Set.Ico (0 : ℝ) pCrit, ((1 / (2 * Real.pi) : ℝ) : ℂ) * (∫ y : ℝ, F_low (y, x)) ∂P.ν =
      ((1 / (2 * Real.pi) : ℝ) : ℂ) * (∫ y : ℝ, R_y y) -
      ((1 / (2 * Real.pi) : ℝ) : ℂ) * (∫ y : ℝ, HH ((0 : ℝ) + (y : ℂ) * I) / ((0 : ℝ) + (y : ℂ) * I - (u : ℂ))) := by
    rw [← hHH_u, ← hpole_HH, integral_const_mul, ← hswap]
    have hsub_int : (∫ y : ℝ, R_y y) =
        (∫ y : ℝ, HH ((1 : ℝ) + (y : ℂ) * I) / ((1 : ℝ) + (y : ℂ) * I - (u : ℂ))) -
        (∫ y : ℝ, ∫ x in Set.Ico (0 : ℝ) pCrit, F_low (y, x) ∂P.ν) :=
      integral_sub hHH_int_right hFlow_int_prod.integral_prod_left
    rw [hsub_int]; ring
  change ‖W_win (u : ℂ) * Complex.exp ((m : ℂ) * D (u : ℂ)) * ((P.toCrossingPair.R (1 / Zreal u) : ℝ) : ℂ) -
    ∫ x in Set.Ico (0 : ℝ) pCrit, ((1 / (2 * Real.pi) : ℝ) : ℂ) * (∫ y : ℝ, F_low (y, x)) ∂P.ν‖ ≤ _
  rw [hdiff_id]
  have hB_left : ‖((1 / (2 * Real.pi) : ℝ) : ℂ) *
      (∫ y : ℝ, HH ((0 : ℝ) + (y : ℂ) * I) / ((0 : ℝ) + (y : ℂ) * I - (u : ℂ)))‖ ≤ C_win / δ := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have hdom : Integrable (fun y : ℝ => (1 / δ) * Real.exp (-(y ^ 2))) volume := by
      rw [show (fun y : ℝ => (1 / δ) * Real.exp (-(y ^ 2))) = fun y : ℝ => (1 / δ) * Real.exp (-1 * y ^ 2) by
        ext y; ring_nf]
      exact (integrable_exp_neg_mul_sq one_pos).const_mul _
    have h1 : ‖∫ y : ℝ, HH ((0 : ℝ) + (y : ℂ) * I) / ((0 : ℝ) + (y : ℂ) * I - (u : ℂ))‖ ≤
        (1 / δ) * ∫ y : ℝ, Real.exp (-(y ^ 2)) := by
      rw [← integral_const_mul]
      refine (norm_integral_le_integral_norm _).trans (integral_mono hHH_int_left.norm hdom fun y => ?_)
      rw [norm_div]
      have hden : δ ≤ ‖((0 : ℝ) : ℂ) + (y : ℂ) * I - (u : ℂ)‖ := by
        have := Complex.abs_re_le_norm (((0 : ℝ) : ℂ) + (y : ℂ) * I - (u : ℂ))
        simp only [sub_re, add_re, ofReal_re, mul_re, I_re, I_im, ofReal_im, mul_zero, mul_one,
          sub_zero, add_zero, zero_sub, abs_neg, abs_of_pos hu0] at this
        exact (min_le_left u (1 - u)).trans this
      exact (div_le_div₀ (Real.exp_pos _).le (hHH_left y) hδ hden).trans_eq (by ring)
    calc 1 / (2 * Real.pi) * ‖∫ y : ℝ, HH ((0 : ℝ) + (y : ℂ) * I) / ((0 : ℝ) + (y : ℂ) * I - (u : ℂ))‖
        ≤ 1 / (2 * Real.pi) * ((1 / δ) * ∫ y : ℝ, Real.exp (-(y ^ 2))) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = ((1 / (2 * Real.pi)) * ∫ y : ℝ, Real.exp (-(y ^ 2))) / δ := by ring
      _ ≤ C_win / δ := div_le_div_of_nonneg_right integral_exp_neg_sq_div_two_pi_le hδ.le
  have hB_right : ‖((1 / (2 * Real.pi) : ℝ) : ℂ) * (∫ y : ℝ, R_y y)‖ ≤ (C_win / δ) * (3 + H_m P pCrit) := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have hdom : Integrable (fun y : ℝ => ((1 / δ) * (1 + H_m P pCrit + 2)) * Real.exp (1 - y ^ 2)) volume := by
      rw [show (fun y : ℝ => ((1 / δ) * (1 + H_m P pCrit + 2)) * Real.exp (1 - y ^ 2)) =
        fun y : ℝ => ((1 / δ) * (1 + H_m P pCrit + 2) * Real.exp 1) * Real.exp (-1 * y ^ 2) by
          ext y; rw [show Real.exp (1 - y ^ 2) = Real.exp 1 * Real.exp (-1 * y ^ 2) by
            rw [← Real.exp_add]; congr 1; ring]; ring]
      exact (integrable_exp_neg_mul_sq one_pos).const_mul _
    have h1 := (norm_integral_le_integral_norm _).trans
      (integral_mono hRy_int.norm hdom fun y => (hRy_norm y).trans_eq (by ring))
    rw [integral_const_mul] at h1
    calc 1 / (2 * Real.pi) * ‖∫ y : ℝ, R_y y‖
        ≤ 1 / (2 * Real.pi) * (((1 / δ) * (1 + H_m P pCrit + 2)) * ∫ y : ℝ, Real.exp (1 - y ^ 2)) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = (((1 / (2 * Real.pi)) * ∫ y : ℝ, Real.exp (1 - y ^ 2)) / δ) * (3 + H_m P pCrit) := by ring
      _ = (C_win / δ) * (3 + H_m P pCrit) := by rw [integral_exp_one_sub_sq]
  refine (norm_sub_le _ _).trans ?_
  linarith [show (C_win / δ) * (3 + H_m P pCrit) + C_win / δ = (C_win / δ) * (4 + H_m P pCrit) by ring]

/-! ### 3. **Proposition 3 (Reconstruction with a moving cutoff, eq. (41))** -/

theorem reconstruction_moving_cutoff {u_min u_max : ℝ}
    (hmin : 0 < u_min) (hle : u_min ≤ u_max) (hmax : u_max < 1) :
    ∀ ε : ℝ, 0 < ε → ∃ M₀ : ℝ, 0 < M₀ ∧
      ∀ {m q : ℝ} (P : NormalizedCrossingPair m q), M₀ ≤ m → ∀ u ∈ Set.Icc u_min u_max,
        |P.toCrossingPair.R (1 / Zreal u) -
          ∫ x in Set.Ico (0 : ℝ) (Preal u), Real.exp (-(m * x * Zreal u)) ∂P.ν| ≤
          Real.exp (-m * Dreal u + ε * m) := by
  intro ε hε
  rcases uniform_strip_bounds with ⟨M_st, hMst, hbd⟩
  rcases dual_envelope_bound (ε / 2) (half_pos hε) with ⟨M_env, hMenv, henv⟩
  set δ₀ : ℝ := min u_min (1 - u_max)
  have hδ₀ : 0 < δ₀ := lt_min hmin (sub_pos.mpr hmax)
  -- Prefactor `(C_win / δ₀) * 5 + m * C_win * exp((1 + pCrit) * M_st)` is `≤ exp((ε / 2) * m)` for large `m`!
  set K_pre : ℝ := (C_win / δ₀) * 5 + C_win * Real.exp ((1 + pCrit) * M_st)
  have hKpre_pos : 0 < K_pre := by positivity [C_win_pos]
  have hlim : Tendsto (fun m : ℝ => K_pre * (m * Real.exp (-((ε / 2) * m)))) atTop (𝓝 0) := by
    have h1 := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
    simp only [pow_one] at h1
    have h2 := (h1.comp (tendsto_id.atTop_mul_const (half_pos hε))).div_const (ε / 2)
    rw [zero_div] at h2
    have h3 := h2.const_mul K_pre
    rw [mul_zero] at h3
    refine h3.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with m _
    simp only [Function.comp_def, id_eq, show -(m * (ε / 2)) = -((ε / 2) * m) by ring]
    field_simp [(half_pos hε).ne']
  rw [Metric.tendsto_atTop] at hlim
  rcases hlim 1 one_pos with ⟨M_pre, hMpre⟩
  set M₀ : ℝ := max (max M_env M_pre) (max (1 / δ₀) 1)
  have hM₀_pos : 0 < M₀ := lt_of_lt_of_le zero_lt_one (le_trans (le_max_right _ _) (le_max_right _ _))
  refine ⟨M₀, hM₀_pos, fun {m q} P hm u hu => ?_⟩
  have hm_ge1 : 1 ≤ m := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hm
  have hm_pos : 0 < m := lt_of_lt_of_le zero_lt_one hm_ge1
  have hm_env : M_env ≤ m := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hm
  have hm_pre : M_pre ≤ m := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hm
  have hm_δ : 1 / δ₀ ≤ m := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hm
  have hu0 : 0 < u := lt_of_lt_of_le hmin hu.1
  have hu1 : u < 1 := lt_of_le_of_lt hu.2 hmax
  have hδ_le : δ₀ ≤ min u (1 - u) := le_min (le_trans (min_le_left _ _) hu.1)
    (le_trans (min_le_right _ _) (by linarith [hu.2]))
  have hm_u : 1 / m ≤ min u (1 - u) := by
    have h1 : 1 / m ≤ δ₀ := by rwa [div_le_iff₀ hm_pos, mul_comm, ← div_le_iff₀ hδ₀]
    exact h1.trans hδ_le
  -- Combine `HH_cauchy_representation` + `single_x_pole_shift` integrated over `[0, pCrit)`!
  have ⟨hJ_int, hCauchy⟩ := HH_cauchy_representation P hu0 hu1
  let J : ℝ → ℂ := fun x => ((1 / (2 * Real.pi) : ℝ) : ℂ) *
    ∫ y : ℝ, W_win (1 + (y : ℂ) * I) *
      Complex.exp ((m : ℂ) * (D (1 + (y : ℂ) * I) - (x : ℂ) * Z (1 + (y : ℂ) * I))) /
        (1 + (y : ℂ) * I - (u : ℂ))
  let Res : ℝ → ℂ := Set.indicator (Set.Ico (0 : ℝ) (Preal u))
    (fun x => W_win (u : ℂ) * Complex.exp ((m : ℂ) * (D (u : ℂ) - (x : ℂ) * Z (u : ℂ))))
  have hPu_lt : Preal u < pCrit := by
    rw [← Preal_one]; exact Preal_strictMono ⟨hu0.le, hu1.le⟩ ⟨zero_le_one, le_rfl⟩ hu1
  have hPu_sub : Set.Ico (0 : ℝ) (Preal u) ⊆ Set.Ico (0 : ℝ) pCrit :=
    fun x hx => ⟨hx.1, lt_trans hx.2 hPu_lt⟩
  have hfin_p : P.ν (Set.Ico (0 : ℝ) pCrit) < ⊤ :=
    lt_of_le_of_lt (measure_mono Set.Ico_subset_Icc_self) (P.toCrossingPair.measure_Icc_lt_top 0 pCrit)
  have hRes_int : IntegrableOn Res (Set.Ico (0 : ℝ) pCrit) P.ν := by
    have hcont : Continuous (fun x : ℝ => W_win (u : ℂ) *
        Complex.exp ((m : ℂ) * (D (u : ℂ) - (x : ℂ) * Z (u : ℂ)))) :=
      continuous_const.mul (Complex.continuous_exp.comp
        (continuous_const.mul (continuous_const.sub (Complex.continuous_ofReal.mul continuous_const))))
    refine (integrableOn_const (C := ‖W_win (u : ℂ)‖ * Real.exp (m * Dreal u)) (hs := hfin_p.ne)).mono'
      (hcont.aestronglyMeasurable.indicator measurableSet_Ico) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ico] with x hx
    by_cases hxu : x ∈ Set.Ico (0 : ℝ) (Preal u)
    · simp only [Res, Set.indicator_of_mem hxu, norm_mul, Complex.norm_exp]
      have hDu_eq : D (u : ℂ) = (Dreal u : ℂ) := D_ofReal_eq (by linarith) (by linarith)
      have hre : ((m : ℂ) * (D (u : ℂ) - (x : ℂ) * Z (u : ℂ))).re = m * (Dreal u - x * Zreal u) := by
        rw [hDu_eq, Z_ofReal_eq u]; simp [mul_re, sub_re, ofReal_re, ofReal_im]
      rw [hre]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (norm_nonneg _)
      have : 0 ≤ x * Zreal u := mul_nonneg hx.1 (Zreal_pos hu0.le hu1.le).le
      nlinarith [hm_pos]
    · simp only [Res, Set.indicator_of_notMem hxu, norm_zero]; positivity
  -- Evaluate `∫_{[0, p)} Res(x) dν = W(u) exp(m D(u)) * ∫_{[0, P(u))} exp(-m x Z(u)) dν`!
  have hRes_eval : (∫ x in Set.Ico (0 : ℝ) pCrit, Res x ∂P.ν) =
      W_win (u : ℂ) * Complex.exp ((m : ℂ) * D (u : ℂ)) *
        ((∫ x in Set.Ico (0 : ℝ) (Preal u), Real.exp (-(m * x * Zreal u)) ∂P.ν : ℝ) : ℂ) := by
    have hind_int : (∫ x in Set.Ico (0 : ℝ) pCrit, Res x ∂P.ν) =
        ∫ x in Set.Ico (0 : ℝ) (Preal u), W_win (u : ℂ) *
          Complex.exp ((m : ℂ) * (D (u : ℂ) - (x : ℂ) * Z (u : ℂ))) ∂P.ν := by
      simp only [Res]
      rw [MeasureTheory.setIntegral_indicator measurableSet_Ico, Set.inter_eq_right.mpr hPu_sub]
    rw [hind_int]
    have hfac : (fun x : ℝ => W_win (u : ℂ) * Complex.exp ((m : ℂ) * (D (u : ℂ) - (x : ℂ) * Z (u : ℂ)))) =
        fun x : ℝ => (W_win (u : ℂ) * Complex.exp ((m : ℂ) * D (u : ℂ))) *
          ((Real.exp (-(m * x * Zreal u)) : ℝ) : ℂ) := by
      ext x
      rw [Z_ofReal_eq u, Complex.ofReal_exp, mul_assoc, ← Complex.exp_add]
      congr 2; push_cast; ring
    rw [hfac, integral_const_mul]
    congr 1
    have hint_real : IntegrableOn (fun x : ℝ => Real.exp (-(m * x * Zreal u))) (Set.Ico (0 : ℝ) (Preal u)) P.ν := by
      have hfin_u : P.ν (Set.Ico (0 : ℝ) (Preal u)) < ⊤ := lt_of_le_of_lt (measure_mono hPu_sub) hfin_p
      refine (integrableOn_const (C := 1) (hs := hfin_u.ne)).mono'
        (Real.continuous_exp.comp (continuous_const.mul continuous_id |>.mul continuous_const).neg).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ico] with x hx
      rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
      have : 0 ≤ m * x * Zreal u := mul_nonneg (mul_nonneg hm_pos.le hx.1) (Zreal_pos hu0.le hu1.le).le
      linarith
    exact Complex.ofRealCLM.integral_comp_comm hint_real
  -- Bound `∫_{[0, p)} ‖J x - Res x‖ dν` via `single_x_pole_shift` + `dual_envelope_bound`!
  have hB_int : IntegrableOn (fun x : ℝ => Real.exp (-(m * B_rate x))) (Set.Icc 0 pCrit) P.ν := by
    have hcont : ContinuousOn (fun x : ℝ => Real.exp (-(m * B_rate x))) (Set.Icc 0 pCrit) :=
      Real.continuous_exp.continuousOn.comp (continuousOn_const.mul B_rate_continuousOn).neg (mapsTo_univ _ _)
    rcases isCompact_Icc.exists_bound_of_continuousOn hcont with ⟨M_b, hMb⟩
    exact (integrableOn_const (C := M_b) (hs := (P.toCrossingPair.measure_Icc_lt_top 0 pCrit).ne)).mono'
      (hcont.aestronglyMeasurable measurableSet_Icc)
      (by filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx; exact hMb x hx)
  have hshift_tot : ‖(∫ x in Set.Ico (0 : ℝ) pCrit, J x ∂P.ν) -
      (∫ x in Set.Ico (0 : ℝ) pCrit, Res x ∂P.ν)‖ ≤
      m * C_win * Real.exp ((1 + pCrit) * M_st) *
        (∫ x in Set.Icc (0 : ℝ) pCrit, Real.exp (-(m * B_rate x)) ∂P.ν) := by
    rw [← integral_sub hJ_int hRes_int]
    calc ‖∫ x in Set.Ico (0 : ℝ) pCrit, (J x - Res x) ∂P.ν‖
        ≤ ∫ x in Set.Ico (0 : ℝ) pCrit, ‖J x - Res x‖ ∂P.ν := norm_integral_le_integral_norm _
      _ ≤ ∫ x in Set.Ico (0 : ℝ) pCrit,
            (m * C_win * Real.exp ((1 + pCrit) * M_st)) * Real.exp (-(m * B_rate x)) ∂P.ν := by
          refine setIntegral_mono_on (hJ_int.sub hRes_int).norm
            ((IntegrableOn.mono_set hB_int Set.Ico_subset_Icc_self).const_mul _) measurableSet_Ico fun x hx => ?_
          exact single_x_pole_shift hMst hbd hm_pos hu0 hu1 hm_u hx.1 hx.2
      _ = (m * C_win * Real.exp ((1 + pCrit) * M_st)) *
            ∫ x in Set.Ico (0 : ℝ) pCrit, Real.exp (-(m * B_rate x)) ∂P.ν := integral_const_mul _ _
      _ ≤ (m * C_win * Real.exp ((1 + pCrit) * M_st)) *
            ∫ x in Set.Icc (0 : ℝ) pCrit, Real.exp (-(m * B_rate x)) ∂P.ν :=
          mul_le_mul_of_nonneg_left
            (setIntegral_mono_set hB_int (Eventually.of_forall fun _ => (Real.exp_pos _).le)
              (Eventually.of_forall Set.Ico_subset_Icc_self))
            (by positivity [C_win_pos])
  -- Triangle inequality + `dual_envelope_bound`!
  have henv_m := henv P hm_env
  have hB_nn : 0 ≤ ∫ x in Set.Icc (0 : ℝ) pCrit, Real.exp (-(m * B_rate x)) ∂P.ν :=
    setIntegral_nonneg measurableSet_Icc fun _ _ => (Real.exp_pos _).le
  have hH_nn : 0 ≤ H_m P pCrit := H_m_nonneg P pCrit_pos.le
  have hB_le_env : (∫ x in Set.Icc (0 : ℝ) pCrit, Real.exp (-(m * B_rate x)) ∂P.ν) ≤ Real.exp ((ε / 2) * m) := by
    change _ + H_m P pCrit ≤ _ at henv_m; linarith only [henv_m, hH_nn]
  have hH_le_env : H_m P pCrit ≤ Real.exp ((ε / 2) * m) := by
    change _ + H_m P pCrit ≤ _ at henv_m; linarith only [henv_m, hB_nn]
  have hexp_ge1 : 1 ≤ Real.exp ((ε / 2) * m) := Real.one_le_exp (by positivity)
  have htot_norm : ‖W_win (u : ℂ) * Complex.exp ((m : ℂ) * D (u : ℂ)) *
        ((P.toCrossingPair.R (1 / Zreal u) -
          ∫ x in Set.Ico (0 : ℝ) (Preal u), Real.exp (-(m * x * Zreal u)) ∂P.ν : ℝ) : ℂ)‖ ≤
      Real.exp (ε * m) := by
    have hrew : W_win (u : ℂ) * Complex.exp ((m : ℂ) * D (u : ℂ)) *
        ((P.toCrossingPair.R (1 / Zreal u) -
          ∫ x in Set.Ico (0 : ℝ) (Preal u), Real.exp (-(m * x * Zreal u)) ∂P.ν : ℝ) : ℂ) =
        (W_win (u : ℂ) * Complex.exp ((m : ℂ) * D (u : ℂ)) * ((P.toCrossingPair.R (1 / Zreal u) : ℝ) : ℂ) -
          ∫ x in Set.Ico (0 : ℝ) pCrit, J x ∂P.ν) +
        ((∫ x in Set.Ico (0 : ℝ) pCrit, J x ∂P.ν) - ∫ x in Set.Ico (0 : ℝ) pCrit, Res x ∂P.ν) := by
      rw [hRes_eval]; push_cast; ring
    rw [hrew]
    have hδ_div : C_win / min u (1 - u) ≤ C_win / δ₀ := div_le_div_of_nonneg_left C_win_pos.le hδ₀ hδ_le
    have hC1 : (C_win / min u (1 - u)) * (4 + H_m P pCrit) ≤ ((C_win / δ₀) * 5) * Real.exp ((ε / 2) * m) := by
      have h4H : 4 + H_m P pCrit ≤ 5 * Real.exp ((ε / 2) * m) := by linarith only [hH_le_env, hexp_ge1]
      calc (C_win / min u (1 - u)) * (4 + H_m P pCrit)
          ≤ (C_win / δ₀) * (5 * Real.exp ((ε / 2) * m)) :=
            mul_le_mul hδ_div h4H (by linarith only [hH_nn]) (by positivity [C_win_pos])
        _ = ((C_win / δ₀) * 5) * Real.exp ((ε / 2) * m) := by ring
    have hC2 : m * C_win * Real.exp ((1 + pCrit) * M_st) *
        (∫ x in Set.Icc (0 : ℝ) pCrit, Real.exp (-(m * B_rate x)) ∂P.ν) ≤
        (m * (C_win * Real.exp ((1 + pCrit) * M_st))) * Real.exp ((ε / 2) * m) := by
      rw [show m * C_win * Real.exp ((1 + pCrit) * M_st) = m * (C_win * Real.exp ((1 + pCrit) * M_st)) by ring]
      exact mul_le_mul_of_nonneg_left hB_le_env (by positivity [C_win_pos])
    have hpre_le : (C_win / δ₀) * 5 + m * (C_win * Real.exp ((1 + pCrit) * M_st)) ≤ K_pre * m := by
      simp only [K_pre]
      have h1 : (C_win / δ₀) * 5 ≤ (C_win / δ₀) * 5 * m := by
        have := mul_le_mul_of_nonneg_left hm_ge1 (show 0 ≤ (C_win / δ₀) * 5 by positivity [C_win_pos])
        linarith
      linarith
    have hsmall : K_pre * m ≤ Real.exp ((ε / 2) * m) := by
      have h := hMpre m hm_pre
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h
      have h1 := mul_le_mul_of_nonneg_right h.le (Real.exp_pos ((ε / 2) * m)).le
      rw [mul_assoc, mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one, one_mul] at h1
      exact h1
    calc ‖(W_win (u : ℂ) * Complex.exp ((m : ℂ) * D (u : ℂ)) * ((P.toCrossingPair.R (1 / Zreal u) : ℝ) : ℂ) -
            ∫ x in Set.Ico (0 : ℝ) pCrit, J x ∂P.ν) +
          ((∫ x in Set.Ico (0 : ℝ) pCrit, J x ∂P.ν) - ∫ x in Set.Ico (0 : ℝ) pCrit, Res x ∂P.ν)‖
        ≤ ‖W_win (u : ℂ) * Complex.exp ((m : ℂ) * D (u : ℂ)) * ((P.toCrossingPair.R (1 / Zreal u) : ℝ) : ℂ) -
            ∫ x in Set.Ico (0 : ℝ) pCrit, J x ∂P.ν‖ +
          ‖(∫ x in Set.Ico (0 : ℝ) pCrit, J x ∂P.ν) - ∫ x in Set.Ico (0 : ℝ) pCrit, Res x ∂P.ν‖ :=
          norm_add_le _ _
      _ ≤ (C_win / min u (1 - u)) * (4 + H_m P pCrit) +
          m * C_win * Real.exp ((1 + pCrit) * M_st) *
            (∫ x in Set.Icc (0 : ℝ) pCrit, Real.exp (-(m * B_rate x)) ∂P.ν) := add_le_add hCauchy hshift_tot
      _ ≤ ((C_win / δ₀) * 5) * Real.exp ((ε / 2) * m) +
          (m * (C_win * Real.exp ((1 + pCrit) * M_st))) * Real.exp ((ε / 2) * m) := add_le_add hC1 hC2
      _ = ((C_win / δ₀) * 5 + m * (C_win * Real.exp ((1 + pCrit) * M_st))) * Real.exp ((ε / 2) * m) := by ring
      _ ≤ (K_pre * m) * Real.exp ((ε / 2) * m) := mul_le_mul_of_nonneg_right hpre_le (Real.exp_pos _).le
      _ ≤ Real.exp ((ε / 2) * m) * Real.exp ((ε / 2) * m) :=
          mul_le_mul_of_nonneg_right hsmall (Real.exp_pos _).le
      _ = Real.exp (ε * m) := by rw [← Real.exp_add]; congr 1; ring
  -- Divide out `‖W(u) exp(m D(u))‖ = exp(u^2) exp(m D(u)) ≥ exp(m D(u))`!
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs] at htot_norm
  have hWu_ge1 : 1 ≤ ‖W_win (u : ℂ)‖ := by
    have h1 := norm_W_win u 0
    simp only [ofReal_zero, zero_mul, add_zero, zero_pow two_ne_zero, sub_zero] at h1
    rw [h1]; exact Real.one_le_exp (sq_nonneg u)
  have hDu_norm : ‖Complex.exp ((m : ℂ) * D (u : ℂ))‖ = Real.exp (m * Dreal u) := by
    rw [Complex.norm_exp, D_ofReal_eq (by linarith) (by linarith)]
    simp [mul_re, ofReal_re, ofReal_im]
  rw [hDu_norm] at htot_norm
  have hprod_ge : Real.exp (m * Dreal u) * |P.toCrossingPair.R (1 / Zreal u) -
      ∫ x in Set.Ico (0 : ℝ) (Preal u), Real.exp (-(m * x * Zreal u)) ∂P.ν| ≤ Real.exp (ε * m) := by
    have h1 : Real.exp (m * Dreal u) ≤ ‖W_win (u : ℂ)‖ * Real.exp (m * Dreal u) := by
      have := mul_le_mul_of_nonneg_right hWu_ge1 (Real.exp_pos (m * Dreal u)).le
      rwa [one_mul] at this
    exact (mul_le_mul_of_nonneg_right h1 (abs_nonneg _)).trans htot_norm
  have hmul := mul_le_mul_of_nonneg_left hprod_ge (Real.exp_pos (-m * Dreal u)).le
  rw [← mul_assoc, ← Real.exp_add, show -m * Dreal u + m * Dreal u = 0 by ring, Real.exp_zero, one_mul,
      ← Real.exp_add] at hmul
  exact hmul

end HermiteBeyondPiSq
