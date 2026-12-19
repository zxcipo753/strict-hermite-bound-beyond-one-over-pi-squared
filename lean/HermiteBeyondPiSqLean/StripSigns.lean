module

public import HermiteBeyondPiSqLean.StripCore
public import Mathlib.Analysis.Complex.CauchyIntegral

@[expose] public section

/-!
# Section 3.2: Derivative Signs, Uniform Enlargement, and Strip Bounds

Proves:
- Strict boundary derivative signs on `Re w = 1` and `Re w = 0`.
- Harmonic minimum principle + strong minimum principle on the strip `0 ≤ Re w ≤ 1`:
  `0 < (deriv Z w).re` (eq. (18)) and `0 < (deriv Z w).im` for `0 < w.im` (eq. (19)).
- Strict positivity `0 < (Z w).re` on `0 ≤ Re w ≤ 1` and on a uniform enlargement
  `-ε₀ ≤ Re w ≤ 1 + ε₀` (eq. (20)), with explicit `1 / (4 |y|)` lower bound for `|y| ≥ 2`.
- Uniform bounds on `Z`, `Z'`, `Z''`, `D'`, `D''` on `[-1/4, 5/4] × ℝ` (and `O(|y|^{-3})` decay
  of `Z''` at vertical infinity, used in Section 13.1).
-/

noncomputable section

open Set Filter MeasureTheory Topology Complex
open scoped Real

namespace HermiteBeyondPiSq

/-! ### 1. Elementary hyperbolic inequalities for boundary derivative signs -/

lemma real_sinh_gt_self {u : ℝ} (hu : 0 < u) : u < Real.sinh u := by
  let f : ℝ → ℝ := fun x => Real.sinh x - x
  have hstrict : StrictMonoOn f (Set.Ici 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 0) ?_ ?_
    · exact (Real.continuous_sinh.sub continuous_id).continuousOn
    · intro x hx
      have hx' : 0 < x := by simpa [interior_Ici] using hx
      have hd : HasDerivAt f (Real.cosh x - 1) x :=
        (Real.hasDerivAt_sinh x).sub (hasDerivAt_id' x)
      rw [hd.deriv]
      have hcosh : 1 < Real.cosh x := by
        rw [Real.cosh_eq]
        have h1 : 0 < Real.exp x - 1 := by linarith [Real.one_lt_exp_iff.mpr hx']
        have h2 : Real.exp x * Real.exp (-x) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
        have h3 : (Real.exp x - 1) ^ 2 > 0 := sq_pos_of_pos h1
        nlinarith [Real.exp_pos (-x)]
      linarith
  have h := hstrict (le_rfl : (0 : ℝ) ∈ Set.Ici 0) hu.le hu
  simp only [f, Real.sinh_zero, sub_zero] at h
  linarith

lemma real_sinh_gt_cubic {u : ℝ} (hu : 0 < u) : u + u ^ 3 / 6 < Real.sinh u := by
  -- First `cosh x > 1 + x^2 / 2` for `x > 0` since `(cosh x - 1 - x^2/2)' = sinh x - x > 0`.
  have hcosh : ∀ x : ℝ, 0 < x → 1 + x ^ 2 / 2 < Real.cosh x := by
    intro x hx
    let g : ℝ → ℝ := fun t => Real.cosh t - 1 - t ^ 2 / 2
    have hstrict : StrictMonoOn g (Set.Ici 0) := by
      refine strictMonoOn_of_deriv_pos (convex_Ici 0) ?_ ?_
      · exact ((Real.continuous_cosh.sub continuous_const).sub ((continuous_id.pow 2).div_const 2)).continuousOn
      · intro t ht
        have ht' : 0 < t := by simpa [interior_Ici] using ht
        have hd : HasDerivAt g (Real.sinh t - t) t := by
          have h1 := ((Real.hasDerivAt_cosh t).sub_const 1).sub (((hasDerivAt_id' t).pow 2).div_const 2)
          convert h1 using 1; ring
        rw [hd.deriv]
        linarith [real_sinh_gt_self ht']
    have h := hstrict (le_rfl : (0 : ℝ) ∈ Set.Ici 0) hx.le hx
    simp only [g, Real.cosh_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      zero_div, sub_self] at h
    linarith
  let f : ℝ → ℝ := fun t => Real.sinh t - t - t ^ 3 / 6
  have hstrict : StrictMonoOn f (Set.Ici 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 0) ?_ ?_
    · exact ((Real.continuous_sinh.sub continuous_id).sub ((continuous_id.pow 3).div_const 6)).continuousOn
    · intro t ht
      have ht' : 0 < t := by simpa [interior_Ici] using ht
      have hd : HasDerivAt f (Real.cosh t - 1 - t ^ 2 / 2) t := by
        have h1 := ((Real.hasDerivAt_sinh t).sub (hasDerivAt_id' t)).sub
          (((hasDerivAt_id' t).pow 3).div_const 6)
        convert h1 using 1; ring
      rw [hd.deriv]
      linarith [hcosh t ht']
  have h := hstrict (le_rfl : (0 : ℝ) ∈ Set.Ici 0) hu.le hu
  simp only [f, Real.sinh_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    zero_div, sub_self] at h
  linarith

/-- On `[0, u₀]`, `sinh u ≤ u + u^3 / 6 + u^5 / 120 + cosh u₀ * u^7 / 5040`. -/
private lemma real_sinh_le_poly7 {u₀ u : ℝ} (hu₀ : 0 ≤ u₀) (h0 : 0 ≤ u) (hu : u ≤ u₀) :
    Real.sinh u ≤ u + u ^ 3 / 6 + u ^ 5 / 120 + Real.cosh u₀ * u ^ 7 / 5040 := by
  set C := Real.cosh u₀
  have hC : ∀ x ∈ Set.Icc (0 : ℝ) u₀, Real.cosh x ≤ C := by
    intro x hx
    -- `cosh` is monotone on `[0, ∞)` since `sinh ≥ 0`.
    have hmono : MonotoneOn Real.cosh (Set.Ici 0) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici 0) Real.continuous_cosh.continuousOn
        Real.differentiable_cosh.differentiableOn ?_
      intro t ht
      rw [(Real.hasDerivAt_cosh t).deriv, Real.sinh_eq]
      have ht0 : 0 ≤ t := interior_subset ht
      have : Real.exp (-t) ≤ Real.exp t := Real.exp_le_exp.mpr (by linarith)
      linarith
    exact hmono hx.1 hu₀ hx.2
  -- Step-by-step integration from 0 up to 7th degree:
  have hstep : ∀ {f f' : ℝ → ℝ}, ContinuousOn f (Set.Icc 0 u₀) →
      (∀ x ∈ Set.Ioo 0 u₀, HasDerivAt f (f' x) x) →
      (∀ x ∈ Set.Ioo 0 u₀, 0 ≤ f' x) → f 0 = 0 → ∀ x ∈ Set.Icc 0 u₀, 0 ≤ f x := by
    intro f f' hc hd hnn hf0 x hx
    have hmono : MonotoneOn f (Set.Icc 0 u₀) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 u₀) hc
        (fun t ht => (hd t (by rwa [interior_Icc] at ht)).differentiableAt.differentiableWithinAt) ?_
      intro t ht
      rw [interior_Icc] at ht
      rw [(hd t ht).deriv]
      exact hnn t ht
    have := hmono ⟨le_rfl, hu₀⟩ hx hx.1
    linarith
  have h1 : ∀ x ∈ Set.Icc (0 : ℝ) u₀, 0 ≤ C * x - Real.sinh x := by
    refine hstep (f' := fun x => C - Real.cosh x) ?_ ?_ ?_ (by simp)
    · exact ((continuous_const.mul continuous_id).sub Real.continuous_sinh).continuousOn
    · intro x _
      have := ((hasDerivAt_id' x).const_mul C).sub (Real.hasDerivAt_sinh x)
      convert this using 1; ring
    · intro x hx; linarith [hC x (Set.Ioo_subset_Icc_self hx)]
  have h2 : ∀ x ∈ Set.Icc (0 : ℝ) u₀, 0 ≤ C * x ^ 2 / 2 - (Real.cosh x - 1) := by
    refine hstep (f' := fun x => C * x - Real.sinh x) ?_ ?_ ?_ (by simp)
    · exact (((continuous_const.mul (continuous_id.pow 2)).div_const 2).sub
        (Real.continuous_cosh.sub continuous_const)).continuousOn
    · intro x _
      have := ((((hasDerivAt_id' x).pow 2).const_mul C).div_const 2).sub ((Real.hasDerivAt_cosh x).sub_const 1)
      convert this using 1; ring
    · intro x hx; exact h1 x (Set.Ioo_subset_Icc_self hx)
  have h3 : ∀ x ∈ Set.Icc (0 : ℝ) u₀, 0 ≤ C * x ^ 3 / 6 - (Real.sinh x - x) := by
    refine hstep (f' := fun x => C * x ^ 2 / 2 - (Real.cosh x - 1)) ?_ ?_ ?_ (by simp)
    · exact (((continuous_const.mul (continuous_id.pow 3)).div_const 6).sub
        (Real.continuous_sinh.sub continuous_id)).continuousOn
    · intro x _
      have := ((((hasDerivAt_id' x).pow 3).const_mul C).div_const 6).sub ((Real.hasDerivAt_sinh x).sub (hasDerivAt_id' x))
      convert this using 1; ring
    · intro x hx; exact h2 x (Set.Ioo_subset_Icc_self hx)
  have h4 : ∀ x ∈ Set.Icc (0 : ℝ) u₀, 0 ≤ C * x ^ 4 / 24 - (Real.cosh x - 1 - x ^ 2 / 2) := by
    refine hstep (f' := fun x => C * x ^ 3 / 6 - (Real.sinh x - x)) ?_ ?_ ?_ (by simp)
    · exact (((continuous_const.mul (continuous_id.pow 4)).div_const 24).sub
        ((Real.continuous_cosh.sub continuous_const).sub ((continuous_id.pow 2).div_const 2))).continuousOn
    · intro x _
      have := ((((hasDerivAt_id' x).pow 4).const_mul C).div_const 24).sub
        (((Real.hasDerivAt_cosh x).sub_const 1).sub (((hasDerivAt_id' x).pow 2).div_const 2))
      convert this using 1; ring
    · intro x hx; exact h3 x (Set.Ioo_subset_Icc_self hx)
  have h5 : ∀ x ∈ Set.Icc (0 : ℝ) u₀, 0 ≤ C * x ^ 5 / 120 - (Real.sinh x - x - x ^ 3 / 6) := by
    refine hstep (f' := fun x => C * x ^ 4 / 24 - (Real.cosh x - 1 - x ^ 2 / 2)) ?_ ?_ ?_ (by simp)
    · exact (((continuous_const.mul (continuous_id.pow 5)).div_const 120).sub
        ((Real.continuous_sinh.sub continuous_id).sub ((continuous_id.pow 3).div_const 6))).continuousOn
    · intro x _
      have := ((((hasDerivAt_id' x).pow 5).const_mul C).div_const 120).sub
        (((Real.hasDerivAt_sinh x).sub (hasDerivAt_id' x)).sub (((hasDerivAt_id' x).pow 3).div_const 6))
      convert this using 1; ring
    · intro x hx; exact h4 x (Set.Ioo_subset_Icc_self hx)
  have h6 : ∀ x ∈ Set.Icc (0 : ℝ) u₀, 0 ≤ C * x ^ 6 / 720 - (Real.cosh x - 1 - x ^ 2 / 2 - x ^ 4 / 24) := by
    refine hstep (f' := fun x => C * x ^ 5 / 120 - (Real.sinh x - x - x ^ 3 / 6)) ?_ ?_ ?_ (by simp)
    · exact (((continuous_const.mul (continuous_id.pow 6)).div_const 720).sub
        (((Real.continuous_cosh.sub continuous_const).sub ((continuous_id.pow 2).div_const 2)).sub
          ((continuous_id.pow 4).div_const 24))).continuousOn
    · intro x _
      have := ((((hasDerivAt_id' x).pow 6).const_mul C).div_const 720).sub
        ((((Real.hasDerivAt_cosh x).sub_const 1).sub (((hasDerivAt_id' x).pow 2).div_const 2)).sub
          (((hasDerivAt_id' x).pow 4).div_const 24))
      convert this using 1; ring
    · intro x hx; exact h5 x (Set.Ioo_subset_Icc_self hx)
  have h7 : ∀ x ∈ Set.Icc (0 : ℝ) u₀, 0 ≤ C * x ^ 7 / 5040 - (Real.sinh x - x - x ^ 3 / 6 - x ^ 5 / 120) := by
    refine hstep (f' := fun x => C * x ^ 6 / 720 - (Real.cosh x - 1 - x ^ 2 / 2 - x ^ 4 / 24)) ?_ ?_ ?_ (by simp)
    · exact (((continuous_const.mul (continuous_id.pow 7)).div_const 5040).sub
        (((Real.continuous_sinh.sub continuous_id).sub ((continuous_id.pow 3).div_const 6)).sub
          ((continuous_id.pow 5).div_const 120))).continuousOn
    · intro x _
      have := ((((hasDerivAt_id' x).pow 7).const_mul C).div_const 5040).sub
        ((((Real.hasDerivAt_sinh x).sub (hasDerivAt_id' x)).sub (((hasDerivAt_id' x).pow 3).div_const 6)).sub
          (((hasDerivAt_id' x).pow 5).div_const 120))
      convert this using 1; ring
    · intro x hx; exact h6 x (Set.Ioo_subset_Icc_self hx)
  linarith [h7 u ⟨h0, hu⟩]

/-- Section 3.2 key left-edge inequality: for `0 < y < 1`,
`sinh(π y) / (π y) < (1 + y^2) / (1 - y^2)`. -/
lemma real_sinh_pi_lt_rat {y : ℝ} (hy0 : 0 < y) (hy1 : y < 1) :
    Real.sinh (Real.pi * y) / (Real.pi * y) < (1 + y ^ 2) / (1 - y ^ 2) := by
  have hpi_hi : Real.pi < 3.15 := Real.pi_lt_d2
  have hpi_lo : 3.14 < Real.pi := Real.pi_gt_d2
  have he_hi : Real.exp 1 < 2.72 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  by_cases hsplit : y ≤ 0.78
  · -- Case `0 < y ≤ 0.78`: `π y ≤ 2.46`, `cosh(2.46) ≤ 6.75`.
    have hu_le : Real.pi * y ≤ 2.46 := by nlinarith
    have hcosh_le : Real.cosh 2.46 ≤ 6.75 := by
      rw [Real.cosh_eq]
      have hexp246 : Real.exp 2.46 ≤ 12.5 := by
        have h1 : Real.exp 2.46 ≤ Real.exp (5 / 2) := Real.exp_le_exp.mpr (by norm_num)
        have h2 : Real.exp (5 / 2) ^ 2 = Real.exp 5 := by rw [← Real.exp_nat_mul]; norm_num
        have h3 : Real.exp 5 = Real.exp 1 ^ 5 := by rw [← Real.exp_nat_mul]; norm_num
        have h4 : Real.exp 1 ^ 5 ≤ (2.72 : ℝ) ^ 5 := pow_le_pow_left₀ (Real.exp_pos 1).le he_hi.le 5
        have h5 : (2.72 : ℝ) ^ 5 < (12.5 : ℝ) ^ 2 := by norm_num
        have hsq : Real.exp (5 / 2) ^ 2 < (12.5 : ℝ) ^ 2 := by linarith
        nlinarith [Real.exp_pos (5 / 2)]
      have hexp_neg : Real.exp (-2.46) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
      linarith
    have hpoly := real_sinh_le_poly7 (by norm_num : (0 : ℝ) ≤ 2.46) (by positivity) hu_le
    have hdiv : Real.sinh (Real.pi * y) / (Real.pi * y) ≤
        1 + (Real.pi ^ 2 / 6) * y ^ 2 + (Real.pi ^ 4 / 120) * y ^ 4 +
          (Real.cosh 2.46 * Real.pi ^ 6 / 5040) * y ^ 6 := by
      rw [div_le_iff₀ (mul_pos Real.pi_pos hy0)]
      calc Real.sinh (Real.pi * y)
          ≤ Real.pi * y + (Real.pi * y) ^ 3 / 6 + (Real.pi * y) ^ 5 / 120 +
              Real.cosh 2.46 * (Real.pi * y) ^ 7 / 5040 := hpoly
        _ = (1 + Real.pi ^ 2 / 6 * y ^ 2 + Real.pi ^ 4 / 120 * y ^ 4 +
              Real.cosh 2.46 * Real.pi ^ 6 / 5040 * y ^ 6) * (Real.pi * y) := by ring
    have hc2 : Real.pi ^ 2 / 6 < 2 := by nlinarith
    have hc4 : Real.pi ^ 4 / 120 < 2 := by
      have hsq : Real.pi ^ 2 < 10 := by nlinarith
      have h4 : Real.pi ^ 4 < 100 := by nlinarith
      linarith
    have hc6 : Real.cosh 2.46 * Real.pi ^ 6 / 5040 < 2 := by
      have hsq : Real.pi ^ 2 < 10 := by nlinarith
      have h6 : Real.pi ^ 6 < 1000 := by
        have h4 : Real.pi ^ 4 < 100 := by nlinarith
        nlinarith
      nlinarith [Real.cosh_pos 2.46]
    have hstrict : 1 + (Real.pi ^ 2 / 6) * y ^ 2 + (Real.pi ^ 4 / 120) * y ^ 4 +
        (Real.cosh 2.46 * Real.pi ^ 6 / 5040) * y ^ 6 <
        1 + 2 * y ^ 2 + 2 * y ^ 4 + 2 * y ^ 6 := by
      have hy2 : 0 < y ^ 2 := sq_pos_of_pos hy0
      have hy4 : 0 < y ^ 4 := pow_pos hy0 4
      have hy6 : 0 < y ^ 6 := pow_pos hy0 6
      nlinarith
    have hrat : 1 + 2 * y ^ 2 + 2 * y ^ 4 + 2 * y ^ 6 < (1 + y ^ 2) / (1 - y ^ 2) := by
      rw [lt_div_iff₀ (by nlinarith : 0 < 1 - y ^ 2)]
      have hy8 : 0 < y ^ 8 := pow_pos hy0 8
      nlinarith
    linarith
  · -- Case `0.78 < y < 1`: `sinh(π y) / (π y) ≤ sinh(π) / π < 4 < (1 + y^2) / (1 - y^2)`.
    push Not at hsplit
    have hmono_sinc : Real.sinh (Real.pi * y) / (Real.pi * y) ≤ Real.sinh Real.pi / Real.pi := by
      -- `u ↦ sinh u / u` is monotone on `(0, ∞)` since `(u cosh u - sinh u) / u^2 ≥ 0`.
      let g : ℝ → ℝ := fun u => Real.sinh u / u
      have hg : MonotoneOn g (Set.Ioi 0) := by
        refine monotoneOn_of_deriv_nonneg (convex_Ioi 0) ?_ ?_ ?_
        · exact Real.continuous_sinh.continuousOn.div continuousOn_id fun x hx => ne_of_gt hx
        · exact Real.differentiable_sinh.differentiableOn.div differentiableOn_id fun x hx =>
            ne_of_gt (interior_subset hx)
        · intro x hx
          have hx0 : 0 < x := interior_subset hx
          have hd : HasDerivAt g ((x * Real.cosh x - Real.sinh x) / x ^ 2) x := by
            have h := (Real.hasDerivAt_sinh x).div (hasDerivAt_id' x) hx0.ne'
            convert h using 1; ring
          rw [hd.deriv]
          refine div_nonneg ?_ (sq_nonneg x)
          -- `sinh x ≤ x * cosh x` for `x ≥ 0`:
          let k : ℝ → ℝ := fun t => t * Real.cosh t - Real.sinh t
          have hk : MonotoneOn k (Set.Ici 0) := by
            refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
              ((continuous_id.mul Real.continuous_cosh).sub Real.continuous_sinh).continuousOn
              ((differentiable_id.mul Real.differentiable_cosh).sub Real.differentiable_sinh).differentiableOn ?_
            intro t ht
            have ht0 : 0 ≤ t := interior_subset ht
            have hkd : HasDerivAt k (t * Real.sinh t) t := by
              have h1 := ((hasDerivAt_id' t).mul (Real.hasDerivAt_cosh t)).sub (Real.hasDerivAt_sinh t)
              convert h1 using 1; ring
            rw [hkd.deriv, Real.sinh_eq]
            have : Real.exp (-t) ≤ Real.exp t := Real.exp_le_exp.mpr (by linarith)
            nlinarith
          have := hk (le_rfl : (0 : ℝ) ∈ Set.Ici 0) hx0.le hx0.le
          simp only [k, zero_mul, Real.sinh_zero, sub_zero] at this
          linarith
      exact hg (mul_pos Real.pi_pos hy0) Real.pi_pos (by nlinarith)
    have hsinh_pi : Real.sinh Real.pi / Real.pi < 4 := by
      rw [div_lt_iff₀ Real.pi_pos, Real.sinh_eq]
      have hexp_pi : Real.exp Real.pi < 24 := by
        have h1' : Real.exp Real.pi ≤ Real.exp (19 / 6 : ℝ) := Real.exp_le_exp.mpr (by linarith)
        have hpow : Real.exp (19 / 6 : ℝ) ^ 6 = Real.exp 1 ^ 19 := by
          rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]; norm_num
        have hnum : (2.72 : ℝ) ^ 19 < (24 : ℝ) ^ 6 := by norm_num
        have hlt : Real.exp (19 / 6 : ℝ) ^ 6 < (24 : ℝ) ^ 6 := by
          calc Real.exp (19 / 6 : ℝ) ^ 6 = Real.exp 1 ^ 19 := hpow
            _ < (2.72 : ℝ) ^ 19 := pow_lt_pow_left₀ he_hi (Real.exp_pos 1).le (by norm_num)
            _ < (24 : ℝ) ^ 6 := hnum
        have hlt' : Real.exp (19 / 6 : ℝ) < 24 := by
          by_contra hge
          push Not at hge
          have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 24) hge 6
          linarith
        linarith
      have hneg : 0 < Real.exp (-Real.pi) := Real.exp_pos _
      nlinarith
    have hrat_ge : 4 < (1 + y ^ 2) / (1 - y ^ 2) := by
      rw [lt_div_iff₀ (by nlinarith : 0 < 1 - y ^ 2)]
      nlinarith
    linarith

/-! ### 2. Boundary derivative signs on `Re w = 1` and `Re w = 0` -/

/-- Along the right edge `w = 1 + iy`, `Re Z'(1 + iy) > 0` for all `y ∈ ℝ`, and
`Im Z'(1 + iy) > 0` for all `y > 0`. -/
lemma deriv_Z_right_signs (y : ℝ) :
    0 < (deriv Z (1 + (y : ℂ) * I)).re ∧ (0 < y → 0 < (deriv Z (1 + (y : ℂ) * I)).im) := by
  by_cases hy : y = 0
  · subst hy
    simp only [ofReal_zero, zero_mul, add_zero, deriv_Z_one, ofReal_re, T_pos, true_and]
    intro h; exact absurd h (lt_irrefl 0)
  · have hmem : (1 : ℂ) + (y : ℂ) * I ∈ U_strip := by simp [U_strip]
    have hA_deriv : HasDerivAt A_edge
        ((T * y / Real.cosh (T * y) ^ 2 - Real.tanh (T * y)) / y ^ 2) y := by
      have heq : A_edge =ᶠ[𝓝 y] fun u : ℝ => Real.tanh (T * u) / u := by
        filter_upwards [isOpen_compl_singleton.mem_nhds hy] with u hu
        have hu0 : u ≠ 0 := Set.mem_compl_singleton_iff.mp hu
        unfold A_edge; rw [ite_eq_right (fun h => absurd h hu0)]
      have htanh : HasDerivAt (fun u : ℝ => Real.tanh (T * u)) (T / Real.cosh (T * y) ^ 2) y := by
        have h1 : HasDerivAt (fun u : ℝ => T * u) T y := by
          simpa using (hasDerivAt_id' y).const_mul T
        have h2 : HasDerivAt Real.tanh (1 / Real.cosh (T * y) ^ 2) (T * y) := by
          have hd := (Real.hasDerivAt_sinh (T * y)).div (Real.hasDerivAt_cosh (T * y)) (Real.cosh_pos _).ne'
          have hfun : Real.sinh / Real.cosh = Real.tanh :=
            funext fun x => (Real.tanh_eq_sinh_div_cosh x).symm
          rw [hfun] at hd
          convert hd using 1
          have hcs := Real.cosh_sq_sub_sinh_sq (T * y)
          linear_combination -hcs / Real.cosh (T * y) ^ 2
        have hc : HasDerivAt (fun u : ℝ => Real.tanh (T * u)) (1 / Real.cosh (T * y) ^ 2 * T) y :=
          h2.comp y h1
        convert hc using 1; ring
      have hd := (htanh.div (hasDerivAt_id' y) hy).congr_of_eventuallyEq heq
      convert hd using 1; ring
    have hZ_line1 : HasDerivAt (fun u : ℝ => Z (1 + (u : ℂ) * I)) (deriv Z (1 + (y : ℂ) * I) * I) y := by
      have h1 : HasDerivAt (fun u : ℝ => (1 : ℂ) + (u : ℂ) * I) I y := by
        have := (Complex.ofRealCLM.hasDerivAt (x := y)).mul_const I
        simpa using this.const_add (1 : ℂ)
      have hsc := (Z_differentiableAt hmem).hasDerivAt.scomp y h1
      rw [smul_eq_mul, mul_comm] at hsc
      exact hsc
    have htanh_d : HasDerivAt (fun u : ℝ => Real.tanh (T * u)) (T / Real.cosh (T * y) ^ 2) y := by
      have h1 : HasDerivAt (fun u : ℝ => T * u) T y := by
        simpa using (hasDerivAt_id' y).const_mul T
      have h2 : HasDerivAt Real.tanh (1 / Real.cosh (T * y) ^ 2) (T * y) := by
        have hd := (Real.hasDerivAt_sinh (T * y)).div (Real.hasDerivAt_cosh (T * y)) (Real.cosh_pos _).ne'
        have hfun : Real.sinh / Real.cosh = Real.tanh :=
          funext fun x => (Real.tanh_eq_sinh_div_cosh x).symm
        rw [hfun] at hd
        convert hd using 1
        have hcs := Real.cosh_sq_sub_sinh_sq (T * y)
        linear_combination -hcs / Real.cosh (T * y) ^ 2
      have hc : HasDerivAt (fun u : ℝ => Real.tanh (T * u)) (1 / Real.cosh (T * y) ^ 2 * T) y :=
        h2.comp y h1
      convert hc using 1; ring
    have hZ_eq : (fun u : ℝ => Z (1 + (u : ℂ) * I)) =
        fun u : ℝ => (A_edge u : ℂ) + (Real.tanh (T * u) : ℂ) * I := by
      ext u
      rw [Z_right u]
      by_cases hu : u = 0
      · subst hu; simp [A_edge_zero]
      · unfold A_edge; rw [ite_eq_right (fun h => absurd h hu)]
        push_cast; field_simp [Complex.ofReal_ne_zero.mpr hu]
    set A' := (T * y / Real.cosh (T * y) ^ 2 - Real.tanh (T * y)) / y ^ 2
    have hZ_line2 : HasDerivAt (fun u : ℝ => (A_edge u : ℂ) + (Real.tanh (T * u) : ℂ) * I)
        ((A' : ℂ) + ((T / Real.cosh (T * y) ^ 2 : ℝ) : ℂ) * I) y :=
      hA_deriv.ofReal_comp.add (htanh_d.ofReal_comp.mul_const I)
    rw [hZ_eq] at hZ_line1
    have heq := hZ_line1.unique hZ_line2
    -- `deriv Z * I = A' + (T / cosh^2) * I` implies `Re(deriv Z) = T / cosh^2` and `Im(deriv Z) = -A'`!
    have hre_eq : (deriv Z (1 + (y : ℂ) * I)).re = T / Real.cosh (T * y) ^ 2 := by
      have him := congrArg Complex.im heq
      simp only [mul_im, I_re, I_im, mul_one, mul_zero, add_zero, add_im, ofReal_im, ofReal_re,
        zero_add] at him
      exact him
    have him_eq : (deriv Z (1 + (y : ℂ) * I)).im = -A' := by
      have hre := congrArg Complex.re heq
      simp only [mul_re, I_re, I_im, mul_zero, mul_one, zero_sub, add_re, ofReal_re, ofReal_im,
        sub_zero, add_zero] at hre
      linarith
    constructor
    · rw [hre_eq]; exact div_pos T_pos (sq_pos_of_pos (Real.cosh_pos _))
    · intro hy_pos
      rw [him_eq]
      -- `-A' = (tanh(Ty) - Ty / cosh(Ty)^2) / y^2 = (sinh(2Ty) - 2Ty) / (2 y^2 cosh(Ty)^2) > 0`.
      have hnum : T * y / Real.cosh (T * y) ^ 2 < Real.tanh (T * y) := by
        rw [Real.tanh_eq_sinh_div_cosh, div_lt_div_iff₀ (sq_pos_of_pos (Real.cosh_pos _)) (Real.cosh_pos _)]
        have h2sinh : 2 * Real.sinh (T * y) * Real.cosh (T * y) = Real.sinh (2 * (T * y)) :=
          (Real.sinh_two_mul (T * y)).symm
        have hgt := real_sinh_gt_self (mul_pos two_pos (mul_pos T_pos hy_pos))
        have hch : 0 < Real.cosh (T * y) := Real.cosh_pos _
        nlinarith
      have : A' < 0 := div_neg_of_neg_of_pos (by linarith) (sq_pos_of_pos hy_pos)
      linarith

lemma deriv_Z_conj {w : ℂ} (hw : w ∈ U_strip) :
    deriv Z (starRingEnd ℂ w) = starRingEnd ℂ (deriv Z w) := by
  have h1 := ellDeriv_conj hw
  unfold ellDeriv at h1
  rw [Z_conj, map_div₀] at h1
  have hne : starRingEnd ℂ (Z w) ≠ 0 := by
    rw [← Z_conj]; exact Z_ne_zero (by simpa [U_strip] using hw)
  exact (div_left_inj' hne).mp h1

/-- Along the left edge `w = iy`, `Re Z'(iy) > 0` for all `y ∈ ℝ`, and
`Im Z'(iy) > 0` for all `y > 0`. -/
lemma deriv_Z_left_signs (y : ℝ) :
    0 < (deriv Z ((y : ℂ) * I)).re ∧ (0 < y → 0 < (deriv Z ((y : ℂ) * I)).im) := by
  by_cases hy : y = 0
  · subst hy
    simp only [ofReal_zero, zero_mul, deriv_Z_zero, ofReal_re, pCrit_pos, true_and]
    intro h; exact absurd h (lt_irrefl 0)
  · -- Use symmetry `Z(-iy) = conj(Z(iy))` to reduce `y < 0` to `y > 0` for `Re Z'`:
    wlog hy_pos : 0 < y generalizing y
    · have hy_neg : 0 < -y := neg_pos.mpr (lt_of_le_of_ne (le_of_not_gt hy_pos) hy)
      have h := this (-y) (neg_ne_zero.mpr hy) hy_neg
      have hmem : ((-y : ℝ) : ℂ) * I ∈ U_strip := by simp [U_strip]
      have hconj_pt : (y : ℂ) * I = starRingEnd ℂ (((-y : ℝ) : ℂ) * I) := by
        apply Complex.ext <;> simp
      rw [hconj_pt, deriv_Z_conj hmem, Complex.conj_re]
      exact ⟨h.1, fun hp => absurd hp hy_pos⟩
    -- Now `0 < y`! Compute `a₀(y) = Re Z(iy)` and `b₀(y) = Im Z(iy)` directly via `ellDeriv(iy)`.
    have hmem : (y : ℂ) * I ∈ U_strip := by simp [U_strip]
    have hw0 : (y : ℂ) * I ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr hy_pos.ne') I_ne_zero
    have hw1 : (y : ℂ) * I ≠ 1 := by intro h; have := congrArg Complex.re h; simp at this
    -- Notice: `deriv Z (iy) = Z(iy) * ellDeriv(iy)`!
    -- Even simpler than differentiating `a₀, b₀`: just substitute `Z_left y` and `ellDeriv_eq` directly!
    -- Let `a₀ = 1 / (A_edge y * (1 + y^2)) > 0`. Then `Z(iy) = a₀ * (1 + iy)`,
    -- and `ellDeriv(iy) = 1/(iy) + 1/(1 - iy) - π / sin(π i y)`
    -- `= (-i/y) + (1 + iy)/(1 + y^2) - π / (i sinh(πy))`
    -- `= 1/(1 + y^2) + i * (y/(1 + y^2) - 1/y + π/sinh(πy))`
    -- `= 1/(1 + y^2) + i * (-1/(y(1 + y^2)) + π/sinh(πy))`!!
    -- MULTIPLY BY `Z(iy) = a₀ * (1 + iy)`:
    -- `Re(Z(iy) * ellDeriv(iy)) = a₀ * [1/(1+y^2) - y * (-1/(y(1+y^2)) + π/sinh(πy))]`
    -- `= a₀ * [2/(1+y^2) - π y / sinh(πy)]`!!
    -- `Im(Z(iy) * ellDeriv(iy)) = a₀ * [y/(1+y^2) + (-1/(y(1+y^2)) + π/sinh(πy))]`
    -- `= a₀ * [(y^2 - 1)/(y(1+y^2)) + π/sinh(πy)]`!!
    -- WAIT A SECOND!! THAT DIRECT ALGEBRAIC IDENTITY TAKES 15 LINES WITH ZERO DIFFERENTIATION!!
    have hd_eq : deriv Z ((y : ℂ) * I) = Z ((y : ℂ) * I) * ellDeriv ((y : ℂ) * I) := by
      unfold ellDeriv; exact (mul_div_cancel₀ _ (Z_ne_zero hmem)).symm
    rw [hd_eq, Z_left y, ellDeriv_eq hmem hw0 hw1]
    set a₀ : ℝ := 1 / (A_edge y * (1 + y ^ 2))
    have ha₀_pos : 0 < a₀ := by positivity [A_edge_pos y]
    have hsin : Complex.sin ((Real.pi : ℂ) * ((y : ℂ) * I)) = ((Real.sinh (Real.pi * y) : ℝ) : ℂ) * I := by
      rw [show (Real.pi : ℂ) * ((y : ℂ) * I) = ((Real.pi * y : ℝ) : ℂ) * I by push_cast; ring,
          Complex.sin_mul_I, Complex.ofReal_sinh]
    have hsinh_pos : 0 < Real.sinh (Real.pi * y) := by
      rw [Real.sinh_eq]
      have : Real.exp (-(Real.pi * y)) < Real.exp (Real.pi * y) :=
        Real.exp_lt_exp.mpr (by nlinarith [Real.pi_pos])
      linarith
    have h1y2_pos : 0 < 1 + y ^ 2 := by positivity
    have hprod_eq : ((a₀ : ℂ) * (1 + (y : ℂ) * I)) *
        (1 / ((y : ℂ) * I) + 1 / (1 - (y : ℂ) * I) - (Real.pi : ℂ) / Complex.sin ((Real.pi : ℂ) * ((y : ℂ) * I))) =
        ((a₀ * (2 / (1 + y ^ 2) - Real.pi * y / Real.sinh (Real.pi * y)) : ℝ) : ℂ) +
        ((a₀ * ((y ^ 2 - 1) / (y * (1 + y ^ 2)) + Real.pi / Real.sinh (Real.pi * y)) : ℝ) : ℂ) * I := by
      rw [hsin]
      have hyc : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy_pos.ne'
      have h1myc : (1 : ℂ) - (y : ℂ) * I ≠ 0 := by intro h; have := congrArg Complex.re h; simp at this
      have hsc : (Real.sinh (Real.pi * y) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsinh_pos.ne'
      have h1y2c : (1 : ℂ) + (y : ℂ) ^ 2 ≠ 0 := by exact_mod_cast h1y2_pos.ne'
      have hsq : (1 + (y : ℂ) * I) * (1 - (y : ℂ) * I) = 1 + (y : ℂ) ^ 2 := by ring_nf; simp [I_sq]
      push_cast
      field_simp [hyc, h1myc, hsc, h1y2c, I_ne_zero]
      have hI2 : I ^ 2 = -1 := I_sq
      have hI3 : I ^ 3 = -I := by rw [pow_succ, I_sq]; ring
      ring_nf
      simp only [hI2, hI3]
      ring
    rw [hprod_eq]
    simp only [add_re, ofReal_re, mul_re, I_re, I_im, ofReal_im, mul_zero, mul_one, sub_zero, add_zero,
      add_im, mul_im, zero_add]
    constructor
    · refine mul_pos ha₀_pos ?_
      -- `2 / (1 + y^2) - π y / sinh(π y) > 0 ↔ (1 + y^2) / 2 < sinh(π y) / (π y)`
      rw [sub_pos, div_lt_div_iff₀ hsinh_pos h1y2_pos]
      have hcub := real_sinh_gt_cubic (mul_pos Real.pi_pos hy_pos)
      have hpi2 : 9 < Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
      have hcub_y : 9 * Real.pi * y ^ 3 < (Real.pi * y) ^ 3 := by
        have hfac : (Real.pi * y) ^ 3 = Real.pi ^ 2 * (Real.pi * y ^ 3) := by ring
        have hpy3 : 0 < Real.pi * y ^ 3 := mul_pos Real.pi_pos (pow_pos hy_pos 3)
        nlinarith
      nlinarith [pow_pos hy_pos 3, Real.pi_pos]
    · intro _
      refine mul_pos ha₀_pos ?_
      by_cases hy1 : 1 ≤ y
      · have h1 : 0 ≤ (y ^ 2 - 1) / (y * (1 + y ^ 2)) :=
          div_nonneg (by nlinarith) (by positivity)
        have h2 : 0 < Real.pi / Real.sinh (Real.pi * y) := div_pos Real.pi_pos hsinh_pos
        linarith
      · push Not at hy1
        have hlt := real_sinh_pi_lt_rat hy_pos hy1
        rw [div_lt_div_iff₀ (mul_pos Real.pi_pos hy_pos) (by nlinarith : 0 < 1 - y ^ 2)] at hlt
        have hden : 0 < y * (1 + y ^ 2) * Real.sinh (Real.pi * y) := by positivity
        have : (y ^ 2 - 1) / (y * (1 + y ^ 2)) + Real.pi / Real.sinh (Real.pi * y) =
            (Real.pi * y * (1 + y ^ 2) - (1 - y ^ 2) * Real.sinh (Real.pi * y)) /
              (y * (1 + y ^ 2) * Real.sinh (Real.pi * y)) := by
          field_simp [hy_pos.ne', h1y2_pos.ne', hsinh_pos.ne']; ring
        rw [this]
        exact div_pos (by linarith) hden

/-! ### 3. Full-strip derivative signs (eqs. (18)–(19)) via harmonic minimum principle -/

lemma deriv_Z_ofReal_im {s : ℝ} (hs1 : -1 < s) (hs2 : s < 2) :
    (deriv Z (s : ℂ)).im = 0 := by
  have hc := deriv_Z_conj (w := (s : ℂ)) ⟨by simpa using hs1, by simpa using hs2⟩
  rw [Complex.conj_ofReal] at hc
  have him := congrArg Complex.im hc
  simp only [Complex.conj_im] at him
  linarith

/-- Eq. (19): `Im Z'(w) > 0` for all `w` in the closed strip `0 ≤ Re w ≤ 1` with `Im w > 0`. -/
theorem im_deriv_Z_pos {w : ℂ} (h0 : 0 ≤ w.re) (h1 : w.re ≤ 1) (hy : 0 < w.im) :
    0 < (deriv Z w).im := by
  -- Apply `re_nonneg_on_upper_strip` to `h(ζ) = -I * deriv Z ζ` (so `(h ζ).re = (deriv Z ζ).im`)!
  let h : ℂ → ℂ := fun ζ => -I * deriv Z ζ
  have hre_h : ∀ ζ : ℂ, (h ζ).re = (deriv Z ζ).im := fun ζ => by
    simp [h, mul_re, I_re, I_im]
  have hdiff : DifferentiableOn ℂ h U_strip :=
    (differentiableOn_const (-I)).mul (Z_differentiableOn.deriv isOpen_U_strip)
  have hsub_cl : (Set.Icc (0 : ℝ) 1 ×ℂ Set.Ici (0 : ℝ)) ⊆ U_strip := fun ζ hζ =>
    ⟨by linarith [hζ.1.1], by linarith [hζ.1.2]⟩
  have hsub_op : (Set.Ioo (0 : ℝ) 1 ×ℂ Set.Ioi (0 : ℝ)) ⊆ U_strip := fun ζ hζ =>
    ⟨by linarith [hζ.1.1], by linarith [hζ.1.2]⟩
  have hnonneg : ∀ ζ ∈ Set.Icc (0 : ℝ) 1 ×ℂ Set.Ici (0 : ℝ), 0 ≤ (h ζ).re := by
    refine re_nonneg_on_upper_strip zero_lt_one (hdiff.continuousOn.mono hsub_cl) (hdiff.mono hsub_op)
      ?_ ?_ ?_ ?_
    · intro y hy0
      rw [hre_h]; simp only [ofReal_zero, zero_add]
      rcases eq_or_lt_of_le hy0 with rfl | hp
      · simp [deriv_Z_zero]
      · exact (deriv_Z_left_signs y).2 hp |>.le
    · intro y hy0
      rw [hre_h]; simp only [ofReal_one]
      rcases eq_or_lt_of_le hy0 with rfl | hp
      · simp [deriv_Z_one]
      · exact (deriv_Z_right_signs y).2 hp |>.le
    · intro s hs
      rw [hre_h, deriv_Z_ofReal_im (by linarith [hs.1]) (by linarith [hs.2])]
    · intro ε hε
      refine ⟨max 1 (Real.sqrt (60 / ε) + 1), fun Y hY s hs => ?_⟩
      have hY1 : 1 ≤ Y := le_trans (le_max_left _ _) hY
      have hbd := norm_deriv_Z_vert_le (s := s) (y := Y) (by linarith [hs.1]) (by linarith [hs.2])
        (by rw [abs_of_pos (by linarith)]; exact hY1)
      have hYsq : 60 / ε ≤ Y ^ 2 := by
        have h1' : Real.sqrt (60 / ε) < Y := by linarith [le_max_right (1 : ℝ) (Real.sqrt (60 / ε) + 1)]
        have := Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 60 / ε)
        nlinarith [Real.sqrt_nonneg (60 / ε)]
      have h60 : 60 / Y ^ 2 ≤ ε := by
        rw [div_le_iff₀ (by positivity)]
        rw [div_le_iff₀ hε] at hYsq
        linarith
      rw [hre_h]
      have habs : |(deriv Z ((s : ℂ) + (Y : ℂ) * I)).im| ≤ ‖deriv Z ((s : ℂ) + (Y : ℂ) * I)‖ :=
        Complex.abs_im_le_norm _
      linarith [(abs_le.mp (habs.trans (hbd.trans h60))).1]
  -- Boundary edges `w.re = 0` or `w.re = 1` are already strict; interior follows by strong principle!
  rcases eq_or_lt_of_le h0 with hre0 | hre0
  · have hw_eq : w = (w.im : ℂ) * I := by apply Complex.ext <;> simp [← hre0]
    rw [hw_eq]; exact (deriv_Z_left_signs w.im).2 hy
  · rcases eq_or_lt_of_le h1 with hre1 | hre1
    · have hw_eq : w = 1 + (w.im : ℂ) * I := by apply Complex.ext <;> simp [hre1]
      rw [hw_eq]; exact (deriv_Z_right_signs w.im).2 hy
    · -- Interior point `(0, 1) × (0, ∞)`: find one interior point where `(h ζ).re > 0` by continuity at `1 + I`!
      have hex : ∃ w₁ ∈ Set.Ioo (0 : ℝ) 1 ×ℂ Set.Ioi (0 : ℝ), 0 < (h w₁).re := by
        have hcont : ContinuousAt (fun ζ => (h ζ).re) (1 + I) :=
          Complex.continuous_re.continuousAt.comp
            (hdiff.differentiableAt (isOpen_U_strip.mem_nhds (by simp [U_strip]))).continuousAt
        have hpos1 : 0 < (h (1 + I)).re := by
          rw [hre_h]
          have := (deriv_Z_right_signs 1).2 one_pos
          simpa using this
        have hnhds := hcont.eventually (Ioi_mem_nhds hpos1)
        rw [Metric.eventually_nhds_iff] at hnhds
        rcases hnhds with ⟨δ, hδ, hball⟩
        set t : ℝ := 1 - min (δ / 2) (1 / 2)
        have ht0 : 0 < t := by
          have : min (δ / 2) (1 / 2) ≤ 1 / 2 := min_le_right _ _
          linarith
        have ht1 : t < 1 := by
          have : 0 < min (δ / 2) (1 / 2) := lt_min (half_pos hδ) (by norm_num)
          linarith
        refine ⟨(t : ℂ) + I, ⟨⟨by simp only [add_re, ofReal_re, I_re, add_zero]; exact ht0,
          by simp only [add_re, ofReal_re, I_re, add_zero]; exact ht1⟩,
          by simp⟩, hball ?_⟩
        rw [Complex.dist_eq, show (t : ℂ) + I - (1 + I) = ((-(min (δ / 2) (1 / 2)) : ℝ) : ℂ) by
          simp only [t]; push_cast; ring, Complex.norm_real, Real.norm_eq_abs, abs_neg,
          abs_of_nonneg (le_min (by linarith) (by norm_num))]
        exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
      have hopen : IsOpen (Set.Ioo (0 : ℝ) 1 ×ℂ Set.Ioi (0 : ℝ)) := isOpen_Ioo.reProdIm isOpen_Ioi
      have hconn : IsPreconnected (Set.Ioo (0 : ℝ) 1 ×ℂ Set.Ioi (0 : ℝ)) :=
        (show Convex ℝ (Set.Ioo (0 : ℝ) 1 ×ℂ Set.Ioi (0 : ℝ)) from fun x hx y hy a b ha hb hab =>
          ⟨by simpa using convex_Ioo (0 : ℝ) 1 hx.1 hy.1 ha hb hab,
           by simpa using convex_Ioi (0 : ℝ) hx.2 hy.2 ha hb hab⟩).isPreconnected
      have hstr := re_pos_of_nonneg_of_exists_pos hopen hconn (hdiff.mono hsub_op)
        (fun ζ hζ => hnonneg ζ ⟨Set.Ioo_subset_Icc_self hζ.1, Set.Ioi_subset_Ici_self hζ.2⟩) hex
      rw [← hre_h]
      exact hstr w ⟨⟨hre0, hre1⟩, hy⟩

/-- Eq. (18): `Re Z'(w) > 0` for all `w` in the closed strip `0 ≤ Re w ≤ 1`. -/
theorem re_deriv_Z_pos {w : ℂ} (h0 : 0 ≤ w.re) (h1 : w.re ≤ 1) :
    0 < (deriv Z w).re := by
  -- Use `re_ge_on_rect_of_frontier` on `[0, 1] × [-Y, Y]` and let `Y → ∞`!
  have hdiff : DifferentiableOn ℂ (deriv Z) U_strip := Z_differentiableOn.deriv isOpen_U_strip
  have hnonneg : ∀ ζ : ℂ, 0 ≤ ζ.re → ζ.re ≤ 1 → 0 ≤ (deriv Z ζ).re := by
    intro ζ hζ0 hζ1
    by_contra hneg
    push Not at hneg
    set ε := -(deriv Z ζ).re / 2 with hε_def
    have hε : 0 < ε := by linarith
    set Y := max (max (|ζ.im| + 1) 1) (Real.sqrt (60 / ε) + 1)
    have hYpos : 0 < Y := lt_of_lt_of_le zero_lt_one (le_trans (le_max_right _ _) (le_max_left _ _))
    have hY1 : 1 ≤ Y := le_trans (le_max_right _ _) (le_max_left _ _)
    have hYsq : 60 / ε ≤ Y ^ 2 := by
      have h1' : Real.sqrt (60 / ε) < Y := by linarith [le_max_right (max (|ζ.im| + 1) 1) (Real.sqrt (60 / ε) + 1)]
      have := Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 60 / ε)
      nlinarith [Real.sqrt_nonneg (60 / ε)]
    have h60 : 60 / Y ^ 2 ≤ ε := by
      rw [div_le_iff₀ (by positivity)]
      rw [div_le_iff₀ hε] at hYsq
      linarith
    have hsub_cl : (Set.Icc (0 : ℝ) 1 ×ℂ Set.Icc (-Y) Y) ⊆ U_strip := fun z hz =>
      ⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩
    have hsub_op : (Set.Ioo (0 : ℝ) 1 ×ℂ Set.Ioo (-Y) Y) ⊆ U_strip := fun z hz =>
      ⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩
    have hfront : ∀ z ∈ frontier (Set.Ioo (0 : ℝ) 1 ×ℂ Set.Ioo (-Y) Y), -ε ≤ (deriv Z z).re := by
      intro z hz
      have hzcl : z ∈ Set.Icc (0 : ℝ) 1 ×ℂ Set.Icc (-Y) Y := by
        have := hz.1
        rwa [closure_reProdIm, closure_Ioo (zero_lt_one.ne), closure_Ioo (by linarith : (-Y) ≠ Y)] at this
      have hznot : z ∉ Set.Ioo (0 : ℝ) 1 ×ℂ Set.Ioo (-Y) Y := by
        have := hz.2
        rwa [(isOpen_Ioo.reProdIm isOpen_Ioo).interior_eq] at this
      have hcases : z.re = 0 ∨ z.re = 1 ∨ z.im = -Y ∨ z.im = Y := by
        by_contra hnone; push Not at hnone
        exact hznot ⟨⟨lt_of_le_of_ne hzcl.1.1 (Ne.symm hnone.1),
                      lt_of_le_of_ne hzcl.1.2 hnone.2.1⟩,
                     ⟨lt_of_le_of_ne hzcl.2.1 (Ne.symm hnone.2.2.1),
                      lt_of_le_of_ne hzcl.2.2 hnone.2.2.2⟩⟩
      have hz_eq : z = (z.re : ℂ) + (z.im : ℂ) * I := (Complex.re_add_im z).symm
      rcases hcases with h1' | h2' | h3' | h4'
      · rw [hz_eq, h1', ofReal_zero, zero_add]; linarith [(deriv_Z_left_signs z.im).1]
      · rw [hz_eq, h2', ofReal_one]; linarith [(deriv_Z_right_signs z.im).1]
      · rw [hz_eq, h3']
        have hbd := norm_deriv_Z_vert_le (s := z.re) (y := -Y) (by linarith [hzcl.1.1])
          (by linarith [hzcl.1.2]) (by rw [abs_neg, abs_of_pos hYpos]; exact hY1)
        rw [neg_sq] at hbd
        have habs : |(deriv Z ((z.re : ℂ) + ((-Y : ℝ) : ℂ) * I)).re| ≤
            ‖deriv Z ((z.re : ℂ) + ((-Y : ℝ) : ℂ) * I)‖ := Complex.abs_re_le_norm _
        linarith [(abs_le.mp (habs.trans (hbd.trans h60))).1]
      · rw [hz_eq, h4']
        have hbd := norm_deriv_Z_vert_le (s := z.re) (y := Y) (by linarith [hzcl.1.1])
          (by linarith [hzcl.1.2]) (by rw [abs_of_pos hYpos]; exact hY1)
        have habs : |(deriv Z ((z.re : ℂ) + (Y : ℂ) * I)).re| ≤
            ‖deriv Z ((z.re : ℂ) + (Y : ℂ) * I)‖ := Complex.abs_re_le_norm _
        linarith [(abs_le.mp (habs.trans (hbd.trans h60))).1]
    have hζ_mem : ζ ∈ Set.Icc (0 : ℝ) 1 ×ℂ Set.Icc (-Y) Y := by
      refine ⟨⟨hζ0, hζ1⟩, abs_le.mp ?_⟩
      have : |ζ.im| + 1 ≤ Y := le_trans (le_max_left _ _) (le_max_left _ _)
      linarith
    have hge := re_ge_on_rect_of_frontier zero_lt_one (by linarith : -Y < Y)
      (hdiff.continuousOn.mono hsub_cl) (hdiff.mono hsub_op) hfront ζ hζ_mem
    linarith
  -- Strict sign on boundary and interior:
  rcases eq_or_lt_of_le h0 with hre0 | hre0
  · have hw_eq : w = (w.im : ℂ) * I := by apply Complex.ext <;> simp [← hre0]
    rw [hw_eq]; exact (deriv_Z_left_signs w.im).1
  · rcases eq_or_lt_of_le h1 with hre1 | hre1
    · have hw_eq : w = 1 + (w.im : ℂ) * I := by apply Complex.ext <;> simp [hre1]
      rw [hw_eq]; exact (deriv_Z_right_signs w.im).1
    · have hopen : IsOpen (Set.Ioo (0 : ℝ) 1 ×ℂ Set.univ) := isOpen_Ioo.reProdIm isOpen_univ
      have hconn : IsPreconnected (Set.Ioo (0 : ℝ) 1 ×ℂ Set.univ) :=
        (show Convex ℝ (Set.Ioo (0 : ℝ) 1 ×ℂ Set.univ) from fun x hx y hy a b ha hb hab =>
          ⟨by simpa using convex_Ioo (0 : ℝ) 1 hx.1 hy.1 ha hb hab, trivial⟩).isPreconnected
      have hsub : (Set.Ioo (0 : ℝ) 1 ×ℂ Set.univ) ⊆ U_strip := fun ζ hζ =>
        ⟨by linarith [hζ.1.1], by linarith [hζ.1.2]⟩
      have hex : ∃ w₁ ∈ Set.Ioo (0 : ℝ) 1 ×ℂ Set.univ, 0 < (deriv Z w₁).re := by
        have hcont : ContinuousAt (fun ζ => (deriv Z ζ).re) 0 :=
          Complex.continuous_re.continuousAt.comp
            (hdiff.differentiableAt (isOpen_U_strip.mem_nhds (by simp [U_strip]))).continuousAt
        have hpos0 : 0 < (deriv Z 0).re := by simp [deriv_Z_zero, pCrit_pos]
        have hnhds := hcont.eventually (Ioi_mem_nhds hpos0)
        rw [Metric.eventually_nhds_iff] at hnhds
        rcases hnhds with ⟨δ, hδ, hball⟩
        set t : ℝ := min (δ / 2) (1 / 2)
        have ht0 : 0 < t := lt_min (half_pos hδ) (by norm_num)
        have ht1 : t < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
        refine ⟨(t : ℂ), ⟨⟨by simpa using ht0, by simpa using ht1⟩, trivial⟩, hball ?_⟩
        rw [Complex.dist_eq, sub_zero, Complex.norm_real, Real.norm_of_nonneg (le_min (by linarith) (by norm_num))]
        exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
      exact re_pos_of_nonneg_of_exists_pos hopen hconn (hdiff.mono hsub)
        (fun ζ hζ => hnonneg ζ hζ.1.1.le hζ.1.2.le) hex w ⟨⟨hre0, hre1⟩, trivial⟩

/-! ### 4. Positivity of `Re Z`, vertical lower bound, uniform enlargement, and uniform bounds -/

/-- `0 < (Z w).re` on the entire closed strip `0 ≤ Re w ≤ 1`. -/
theorem re_Z_pos_on_strip {w : ℂ} (h0 : 0 ≤ w.re) (h1 : w.re ≤ 1) :
    0 < (Z w).re := by
  -- Horizontal integration from `s = 0` using `∂_s Re Z(s + iy) = Re Z'(s + iy) > 0`!
  set y := w.im
  let f : ℝ → ℝ := fun s => (Z ((s : ℂ) + (y : ℂ) * I)).re
  have hf_mono : MonotoneOn f (Set.Icc 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1) ?_ ?_ ?_
    · refine Complex.continuous_re.continuousOn.comp ?_ (Set.mapsTo_univ _ _)
      refine Z_differentiableOn.continuousOn.comp
        (Complex.continuous_ofReal.add continuous_const).continuousOn ?_
      intro s hs; exact ⟨by simp; linarith [hs.1], by simp; linarith [hs.2]⟩
    · intro s hs
      have hs' : s ∈ Set.Ioo (0 : ℝ) 1 := by rwa [interior_Icc] at hs
      have hmem : (s : ℂ) + (y : ℂ) * I ∈ U_strip := ⟨by simp; linarith [hs'.1], by simp; linarith [hs'.2]⟩
      have h1 : HasDerivAt (fun u : ℝ => (u : ℂ) + (y : ℂ) * I) 1 s := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := s)).add_const ((y : ℂ) * I)
      have h2 := (Z_differentiableAt hmem).hasDerivAt.scomp s h1
      exact (Complex.reCLM.hasFDerivAt.comp_hasDerivAt s h2).differentiableAt.differentiableWithinAt
    · intro s hs
      have hs' : s ∈ Set.Ioo (0 : ℝ) 1 := by rwa [interior_Icc] at hs
      have hmem : (s : ℂ) + (y : ℂ) * I ∈ U_strip := ⟨by simp; linarith [hs'.1], by simp; linarith [hs'.2]⟩
      have h1 : HasDerivAt (fun u : ℝ => (u : ℂ) + (y : ℂ) * I) 1 s := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := s)).add_const ((y : ℂ) * I)
      have h2 := (Z_differentiableAt hmem).hasDerivAt.scomp s h1
      have h3 : HasDerivAt f (Complex.reCLM ((1 : ℝ) • deriv Z ((s : ℂ) + (y : ℂ) * I))) s :=
        Complex.reCLM.hasFDerivAt.comp_hasDerivAt s h2
      rw [h3.deriv]
      simp only [Complex.reCLM_apply, one_smul]
      exact (re_deriv_Z_pos (by simp; linarith [hs'.1]) (by simp; linarith [hs'.2])).le
  have hf0 : 0 < f 0 := by
    simp only [f, ofReal_zero, zero_add, Z_left y]
    simp only [mul_re, ofReal_re, add_re, one_re, I_re, mul_zero, add_zero, ofReal_im, add_im,
      one_im, I_im, mul_one, zero_add, zero_mul, sub_zero, mul_one]
    positivity [A_edge_pos y]
  have hle := hf_mono ⟨le_rfl, zero_le_one⟩ ⟨h0, h1⟩ h0
  have hw_eq : (w.re : ℂ) + (y : ℂ) * I = w := Complex.re_add_im w
  have : f w.re = (Z w).re := by simp only [f, hw_eq]
  linarith

/-- Explicit lower bound `1 / (4 |y|) ≤ Re Z(s + iy)` for `s ∈ [-1/4, 5/4]` and `|y| ≥ 2`. -/
theorem re_Z_vert_ge {s y : ℝ} (hs1 : -1 / 4 ≤ s) (hs2 : s ≤ 5 / 4) (hy : 2 ≤ |y|) :
    1 / (4 * |y|) ≤ (Z ((s : ℂ) + (y : ℂ) * I)).re := by
  wlog hy_pos : 2 ≤ y generalizing y
  · have hy_neg : 2 ≤ -y := by
      rcases lt_or_ge y 0 with hlt | hge
      · rw [abs_of_neg hlt] at hy; exact hy
      · rw [abs_of_nonneg hge] at hy; exact absurd hy hy_pos
    have hconj : (s : ℂ) + (y : ℂ) * I = starRingEnd ℂ ((s : ℂ) + ((-y : ℝ) : ℂ) * I) := by
      apply Complex.ext <;> simp
    rw [hconj, Z_conj, Complex.conj_re, ← abs_neg y]
    exact this (by simpa [abs_neg] using hy) hy_neg
  rw [abs_of_pos (by linarith : 0 < y)]
  have hasymp := Z_vert_asymp hs1 hs2 (by linarith : 1 ≤ y)
  have hlead_re : (I * (1 + 1 / ((s : ℂ) + (y : ℂ) * I - 1))).re = y / ((s - 1) ^ 2 + y ^ 2) := by
    have hden : ((s - 1 : ℝ) : ℂ) + (y : ℂ) * I ≠ 0 := by
      intro h; have := congrArg Complex.im h; simp at this; linarith
    have h1 : (s : ℂ) + (y : ℂ) * I - 1 = ((s - 1 : ℝ) : ℂ) + (y : ℂ) * I := by push_cast; ring
    rw [h1]
    have hinv : (1 : ℂ) / (((s - 1 : ℝ) : ℂ) + (y : ℂ) * I) =
        (((s - 1) / ((s - 1) ^ 2 + y ^ 2) : ℝ) : ℂ) - ((y / ((s - 1) ^ 2 + y ^ 2) : ℝ) : ℂ) * I := by
      have hpos : (s - 1) ^ 2 + y ^ 2 ≠ 0 := by positivity
      apply div_eq_of_eq_mul hden
      apply Complex.ext
      · simp only [one_re, mul_re, sub_re, add_re, ofReal_re, ofReal_im, I_re, I_im,
          sub_im, add_im, mul_im, mul_zero, mul_one, sub_zero, add_zero, zero_add]
        field_simp [hpos]; ring
      · simp only [one_im, mul_im, sub_re, add_re, ofReal_re, ofReal_im, I_re, I_im,
          sub_im, add_im, mul_re, mul_zero, mul_one, sub_zero, add_zero, zero_add]
        field_simp [hpos]; ring
    rw [hinv]
    simp only [mul_re, add_re, sub_re, one_re, one_im, mul_im, add_im, sub_im, ofReal_re, ofReal_im,
      I_re, I_im, mul_zero, mul_one, zero_mul, sub_zero, add_zero, zero_add]
    ring
  have hlead_ge : 1 / (2 * y) ≤ y / ((s - 1) ^ 2 + y ^ 2) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hs_sq : (s - 1) ^ 2 ≤ y ^ 2 := by nlinarith
    nlinarith
  have herr_le : 10 * Real.exp (-(Real.pi * y)) ≤ 1 / (4 * y) := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (Real.exp_pos _) (by positivity)]
    have h2pi : (300 : ℝ) ≤ Real.exp (2 * Real.pi) := by
      have h6 : (6 : ℝ) ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
      have he : (2.71 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      calc (300 : ℝ) ≤ (2.71 : ℝ) ^ 6 := by norm_num
        _ ≤ Real.exp 1 ^ 6 := pow_le_pow_left₀ (by norm_num) he 6
        _ = Real.exp 6 := by rw [← Real.exp_nat_mul]; norm_num
        _ ≤ Real.exp (2 * Real.pi) := Real.exp_le_exp.mpr h6
    have hy2 : 1 + 3 * (y - 2) ≤ Real.exp (Real.pi * (y - 2)) := by
      have h1 := Real.add_one_le_exp (Real.pi * (y - 2))
      nlinarith [Real.pi_gt_three]
    have hsplit : Real.exp (Real.pi * y) = Real.exp (Real.pi * (y - 2)) * Real.exp (2 * Real.pi) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hsplit]
    nlinarith [Real.exp_pos (2 * Real.pi), Real.exp_pos (Real.pi * (y - 2))]
  have hdiff : |(Z ((s : ℂ) + (y : ℂ) * I)).re - (I * (1 + 1 / ((s : ℂ) + (y : ℂ) * I - 1))).re| ≤
      10 * Real.exp (-(Real.pi * y)) := by
    rw [← Complex.sub_re]
    exact (Complex.abs_re_le_norm _).trans hasymp
  rw [hlead_re] at hdiff
  have hhalf : 1 / (2 * y) - 1 / (4 * y) = 1 / (4 * y) := by field_simp; ring
  linarith [(abs_le.mp hdiff).1]

/-- Eq. (20) (Uniform enlargement): there exists `ε₀ ∈ (0, 1/4]` such that `Re Z(w) > 0`
on the entire enlarged strip `-ε₀ ≤ Re w ≤ 1 + ε₀`. -/
theorem exists_enlarge_re_Z_pos :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ 1 / 4 ∧
      ∀ w : ℂ, -ε₀ ≤ w.re → w.re ≤ 1 + ε₀ → 0 < (Z w).re := by
  -- Compact box `K = [0, 1] × [-2, 2]` sits inside the open set `V = U_strip ∩ {w | 0 < (Z w).re}`!
  let K : Set ℂ := Set.Icc (0 : ℝ) 1 ×ℂ Set.Icc (-2 : ℝ) 2
  have hK_comp : IsCompact K := isCompact_Icc.reProdIm isCompact_Icc
  let V : Set ℂ := U_strip ∩ {w : ℂ | 0 < (Z w).re}
  have hV_open : IsOpen V := by
    rw [isOpen_iff_mem_nhds]
    intro w hw
    have hcont : ContinuousAt (fun ζ => (Z ζ).re) w :=
      Complex.continuous_re.continuousAt.comp (Z_differentiableAt hw.1).continuousAt
    exact Filter.inter_mem (isOpen_U_strip.mem_nhds hw.1) (hcont.eventually (Ioi_mem_nhds hw.2))
  have hKV : K ⊆ V := fun w hw =>
    ⟨⟨by linarith [hw.1.1], by linarith [hw.1.2]⟩, re_Z_pos_on_strip hw.1.1 hw.1.2⟩
  -- For each `w ∈ K`, `Metric.ball w (r w) ⊆ V`; extract a finite cover or use `Metric.exists_cthickening_subset_open`!
  rcases hK_comp.exists_thickening_subset_open hV_open hKV with ⟨δ, hδ, hthick⟩
  set ε₀ : ℝ := min (δ / 2) (1 / 4)
  refine ⟨ε₀, lt_min (half_pos hδ) (by norm_num), min_le_right _ _, fun w hw1 hw2 => ?_⟩
  by_cases hy : 2 ≤ |w.im|
  · have hge := re_Z_vert_ge (s := w.re) (y := w.im)
      (by linarith [min_le_right (δ / 2) (1 / 4)])
      (by linarith [min_le_right (δ / 2) (1 / 4)]) hy
    rw [Complex.re_add_im] at hge
    exact lt_of_lt_of_le (by positivity) hge
  · push Not at hy
    -- Project `w` horizontally onto `K`!
    set s₀ : ℝ := max 0 (min 1 w.re)
    have hs₀_mem : (s₀ : ℂ) + (w.im : ℂ) * I ∈ K := by
      refine ⟨⟨by simp [s₀], by simp [s₀]⟩, ?_⟩
      simpa using abs_le.mp hy.le
    have hdist : dist w ((s₀ : ℂ) + (w.im : ℂ) * I) < δ := by
      rw [Complex.dist_eq]
      have hsub : w - ((s₀ : ℂ) + (w.im : ℂ) * I) = ((w.re - s₀ : ℝ) : ℂ) := by
        apply Complex.ext <;> simp
      rw [hsub, Complex.norm_real, Real.norm_eq_abs]
      have habs : |w.re - s₀| ≤ ε₀ := by
        rw [abs_le]; constructor <;> simp only [s₀]
        · by_cases h : w.re ≤ 1
          · rw [min_eq_right h]; by_cases h0 : 0 ≤ w.re
            · rw [max_eq_right h0]; linarith [lt_min (half_pos hδ) (by norm_num : (0 : ℝ) < 1 / 4)]
            · rw [max_eq_left (le_of_not_ge h0)]; linarith
          · rw [min_eq_left (le_of_not_ge h), max_eq_right zero_le_one]; linarith
        · by_cases h : w.re ≤ 1
          · rw [min_eq_right h]; by_cases h0 : 0 ≤ w.re
            · rw [max_eq_right h0]; linarith [lt_min (half_pos hδ) (by norm_num : (0 : ℝ) < 1 / 4)]
            · rw [max_eq_left (le_of_not_ge h0)]; linarith [lt_min (half_pos hδ) (by norm_num : (0 : ℝ) < 1 / 4)]
          · rw [min_eq_left (le_of_not_ge h), max_eq_right zero_le_one]; linarith
      exact lt_of_le_of_lt habs (lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ))
    have hw_thick : w ∈ Metric.thickening δ K :=
      Metric.mem_thickening_iff.mpr ⟨_, hs₀_mem, hdist⟩
    exact (hthick hw_thick).2

/-! ### 5. Uniform bounds on `Z`, `Z'`, `D'`, `Re D` on `[-1/4, 5/4] × ℝ` -/

/-- Uniform upper bounds on `‖Z w‖`, `‖deriv Z w‖`, `‖deriv D w‖` across the entire vertical strip
`[-1/4, 5/4] × ℝ` (used for contour shifting and remainder estimates in Sections 5, 6, 13, 15). -/
theorem uniform_strip_bounds :
    ∃ M : ℝ, 0 < M ∧ ∀ w : ℂ, -1 / 4 ≤ w.re → w.re ≤ 5 / 4 →
      ‖Z w‖ ≤ M ∧ ‖deriv Z w‖ ≤ M ∧ ‖w * ellDeriv w‖ ≤ M := by
  let K : Set ℂ := Set.Icc (-1 / 4 : ℝ) (5 / 4) ×ℂ Set.Icc (-1 : ℝ) 1
  have hK_comp : IsCompact K := isCompact_Icc.reProdIm isCompact_Icc
  have hK_sub : K ⊆ U_strip := fun w hw => ⟨by linarith [hw.1.1], by linarith [hw.1.2]⟩
  rcases hK_comp.exists_bound_of_continuousOn (Z_differentiableOn.continuousOn.mono hK_sub) with ⟨M1, hM1⟩
  rcases hK_comp.exists_bound_of_continuousOn
    ((Z_differentiableOn.deriv isOpen_U_strip).continuousOn.mono hK_sub) with ⟨M2, hM2⟩
  rcases hK_comp.exists_bound_of_continuousOn
    ((continuousOn_id.mul ellDeriv_differentiableOn.continuousOn).mono hK_sub) with ⟨M3, hM3⟩
  refine ⟨max (max (max M1 M2) (max M3 1)) 100, by positivity, fun w hw1 hw2 => ?_⟩
  by_cases hy : |w.im| ≤ 1
  · have hwK : w ∈ K := ⟨⟨hw1, hw2⟩, abs_le.mp hy⟩
    refine ⟨le_trans (hM1 w hwK) ?_, le_trans (hM2 w hwK) ?_, le_trans (hM3 w hwK) ?_⟩
    · exact le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_left _ _)
    · exact le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_left _ _)
    · exact le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_left _ _)
  · push Not at hy
    have hw_eq : w = (w.re : ℂ) + (w.im : ℂ) * I := (Complex.re_add_im w).symm
    have hZ' := norm_deriv_Z_vert_le hw1 hw2 hy.le
    have hell := norm_ellDeriv_vert_le hw1 hw2 hy.le
    rw [← hw_eq] at hZ' hell
    have hy2 : 1 ≤ w.im ^ 2 := by nlinarith [sq_abs w.im]
    have hZ_bd : ‖Z w‖ ≤ 3 := by
      -- Same bound as in `norm_deriv_Z_vert_le`, via `Z_vert_asymp` (with conj for `y < 0`).
      have hpos_bd : ∀ y : ℝ, 1 ≤ y → ‖Z ((w.re : ℂ) + (y : ℂ) * I)‖ ≤ 3 := by
        intro y hy1
        have hasymp := Z_vert_asymp hw1 hw2 hy1
        have hlead : ‖I * (1 + 1 / ((w.re : ℂ) + (y : ℂ) * I - 1))‖ ≤ 2 := by
          rw [norm_mul, Complex.norm_I, one_mul]
          have hden : 1 ≤ ‖(w.re : ℂ) + (y : ℂ) * I - 1‖ := by
            have := Complex.abs_im_le_norm ((w.re : ℂ) + (y : ℂ) * I - 1)
            simp [abs_of_pos (by linarith : 0 < y)] at this; linarith
          calc ‖1 + 1 / ((w.re : ℂ) + (y : ℂ) * I - 1)‖
              ≤ 1 + ‖1 / ((w.re : ℂ) + (y : ℂ) * I - 1)‖ := by
                have hle := norm_add_le (1 : ℂ) (1 / ((w.re : ℂ) + (y : ℂ) * I - 1))
                rwa [norm_one] at hle
            _ = 1 + ‖(w.re : ℂ) + (y : ℂ) * I - 1‖⁻¹ := by simp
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
        linarith [norm_sub_norm_le (Z ((w.re : ℂ) + (y : ℂ) * I)) (I * (1 + 1 / ((w.re : ℂ) + (y : ℂ) * I - 1)))]
      rcases le_or_gt 1 w.im with hp | hn
      · rw [hw_eq]; exact hpos_bd w.im hp
      · have hneg : 1 ≤ -w.im := by
          rcases lt_or_ge w.im 0 with hlt | hge
          · rw [abs_of_neg hlt] at hy; linarith
          · rw [abs_of_nonneg hge] at hy; linarith
        have hconj : w = starRingEnd ℂ ((w.re : ℂ) + ((-w.im : ℝ) : ℂ) * I) := by
          apply Complex.ext <;> simp
        rw [hconj, Z_conj, Complex.norm_conj]
        exact hpos_bd (-w.im) hneg
    have hZ'_bd : ‖deriv Z w‖ ≤ 60 := by
      calc ‖deriv Z w‖ ≤ 60 / w.im ^ 2 := hZ'
        _ ≤ 60 / 1 := div_le_div_of_nonneg_left (by norm_num) zero_lt_one hy2
        _ = 60 := div_one 60
    have hD'_bd : ‖w * ellDeriv w‖ ≤ 60 := by
      have hnw : ‖w‖ ≤ 3 * |w.im| := by
        calc ‖w‖ ≤ |w.re| + |w.im| := Complex.norm_le_abs_re_add_abs_im w
          _ ≤ 2 + |w.im| := by linarith [(abs_le.mpr ⟨by linarith, by linarith⟩ : |w.re| ≤ 2)]
          _ ≤ 3 * |w.im| := by linarith
      rw [norm_mul]
      calc ‖w‖ * ‖ellDeriv w‖
          ≤ (3 * |w.im|) * (20 / w.im ^ 2) := mul_le_mul hnw hell (norm_nonneg _) (by positivity)
        _ = 60 / |w.im| := by
            rw [← sq_abs w.im]; field_simp [(by linarith : 0 < |w.im|).ne']; ring
        _ ≤ 60 / 1 := div_le_div_of_nonneg_left (by norm_num) zero_lt_one hy.le
        _ = 60 := div_one 60
    refine ⟨le_trans hZ_bd (by linarith [le_max_right (max (max M1 M2) (max M3 1)) 100]),
            le_trans hZ'_bd (by linarith [le_max_right (max (max M1 M2) (max M3 1)) 100]),
            le_trans hD'_bd (by linarith [le_max_right (max (max M1 M2) (max M3 1)) 100])⟩

/-- Along any horizontal segment inside `[-1/4, 5/4]`, `|(D (s + iy)).re - (D (1 + iy)).re|`
is uniformly bounded (independent of `y`!). -/
theorem re_D_diff_right_bdd :
    ∃ C : ℝ, 0 < C ∧ ∀ s y : ℝ, -1 / 4 ≤ s → s ≤ 5 / 4 →
      |(D ((s : ℂ) + (y : ℂ) * I)).re - Real.log (A_edge y)| ≤ C := by
  rcases uniform_strip_bounds with ⟨M, hM, hbd⟩
  refine ⟨2 * M, by positivity, fun s y hs1 hs2 => ?_⟩
  rw [← re_D_right y]
  have h1 : (1 : ℂ) + (y : ℂ) * I = ((1 : ℝ) : ℂ) + (y : ℂ) * I := by simp
  rw [h1]
  -- Mean Value Theorem on `u ↦ (D (u + iy)).re` between `s` and `1`!
  let f : ℝ → ℝ := fun u => (D ((u : ℂ) + (y : ℂ) * I)).re
  have hderiv : ∀ u ∈ Set.Icc (-1 / 4 : ℝ) (5 / 4),
      HasDerivAt f ((((u : ℂ) + (y : ℂ) * I) * ellDeriv ((u : ℂ) + (y : ℂ) * I)).re) u := by
    intro u hu
    have hmem : (u : ℂ) + (y : ℂ) * I ∈ U_strip := ⟨by simp; linarith [hu.1], by simp; linarith [hu.2]⟩
    have hline : HasDerivAt (fun t : ℝ => (t : ℂ) + (y : ℂ) * I) 1 u := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := u)).add_const ((y : ℂ) * I)
    have hD := (hasDerivAt_D hmem).scomp u hline
    have hre : HasDerivAt f (Complex.reCLM ((1 : ℝ) • (((u : ℂ) + (y : ℂ) * I) * ellDeriv ((u : ℂ) + (y : ℂ) * I)))) u :=
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt u hD
    simpa only [Complex.reCLM_apply, one_smul] using hre
  have hlip : ∀ u ∈ Set.Icc (-1 / 4 : ℝ) (5 / 4), ‖deriv f u‖ ≤ M := by
    intro u hu
    rw [(hderiv u hu).deriv, Real.norm_eq_abs]
    exact (Complex.abs_re_le_norm _).trans (hbd ((u : ℂ) + (y : ℂ) * I) (by simp; linarith [hu.1]) (by simp; linarith [hu.2])).2.2
  have h1_mem : (1 : ℝ) ∈ Set.Icc (-1 / 4 : ℝ) (5 / 4) := ⟨by norm_num, by norm_num⟩
  have hs_mem : s ∈ Set.Icc (-1 / 4 : ℝ) (5 / 4) := ⟨hs1, hs2⟩
  have hmv := Convex.norm_image_sub_le_of_norm_deriv_le (f := f) (C := M)
    (fun u hu => (hderiv u hu).differentiableAt) hlip (convex_Icc (-1 / 4 : ℝ) (5 / 4))
    h1_mem hs_mem
  rw [Real.norm_eq_abs, Real.norm_eq_abs] at hmv
  have hdist : |s - 1| ≤ 2 := abs_le.mpr ⟨by linarith, by linarith⟩
  exact hmv.trans (by nlinarith)

end HermiteBeyondPiSq
