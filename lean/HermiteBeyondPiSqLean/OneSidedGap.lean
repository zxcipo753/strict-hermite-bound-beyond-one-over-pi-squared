module

public import HermiteBeyondPiSqLean.Reconstruction

@[expose] public section

/-!
# Section 7: Proof of the One-Sided Gap Bound (Proposition 1)

Proves:
- `no_normalized_crossing_pair_above_pCrit`: for every `δ > 0`, there exists `M₀ > 0` such that
  NO `NormalizedCrossingPair m q` can have `m ≥ M₀` and `q ≥ pCrit + δ`.
- **Proposition 1** (`prop_oneSidedGap : Prop_OneSidedGap`): along every sequence of normalized
  crossing pairs with `m_k → ∞`, `limsup_{k → ∞} q_k ≤ pCrit = 2 / π`.
-/

noncomputable section

open Set Filter MeasureTheory Topology Complex
open scoped Real

namespace HermiteBeyondPiSq

/-- Intermediate value theorem for `Zreal` on `[0, 1]`: every `z ∈ (pCrit, T)` has a unique
`u ∈ (0, 1)` with `Zreal u = z`. -/
lemma exists_Zreal_eq {z : ℝ} (hlo : pCrit < z) (hhi : z < T) :
    ∃ u ∈ Set.Ioo (0 : ℝ) 1, Zreal u = z := by
  have h := intermediate_value_Icc (a := (0 : ℝ)) (b := 1) zero_le_one Zreal_continuousOn
  rw [Zreal_zero, Zreal_one] at h
  rcases h ⟨hlo.le, hhi.le⟩ with ⟨u, hu, hZu⟩
  refine ⟨u, ⟨?_, ?_⟩, hZu⟩
  · rcases eq_or_lt_of_le hu.1 with rfl | hpos
    · rw [Zreal_zero] at hZu; linarith
    · exact hpos
  · rcases eq_or_lt_of_le hu.2 with rfl | hlt
    · rw [Zreal_one] at hZu; linarith
    · exact hlt

/-- **Uniform One-Sided Gap Theorem**: for every `δ > 0`, there exists `M₀ > 0` such that
NO `NormalizedCrossingPair m q` exists with `m ≥ M₀` and `q ≥ pCrit + δ`. -/
theorem no_normalized_crossing_pair_above_pCrit {δ : ℝ} (hδ : 0 < δ) :
    ∃ M₀ : ℝ, 0 < M₀ ∧
      ∀ {m q : ℝ}, M₀ ≤ m → pCrit + δ ≤ q → IsEmpty (NormalizedCrossingPair m q) := by
  have hp_lt1 : pCrit < 1 := by
    unfold pCrit; rw [div_lt_one Real.pi_pos]; linarith [Real.pi_gt_three]
  have h1_lt_T : 1 < T := by unfold T; linarith [Real.pi_gt_three]
  -- Step 1: Choose `max(1, 1/(p + δ)) < t₁ < T` and `p < t₂ < 1`.
  have h1pd_lt_T : 1 / (pCrit + δ) < T := by
    rw [div_lt_iff₀ (by linarith [pCrit_pos])]
    have : pCrit * T = 1 := pCrit_mul_T
    nlinarith [T_pos]
  let t₁ : ℝ := (max 1 (1 / (pCrit + δ)) + T) / 2
  have ht₁_gt1 : 1 < t₁ := by
    have hmax : max 1 (1 / (pCrit + δ)) < T := max_lt h1_lt_T h1pd_lt_T
    have hge1 : 1 ≤ max 1 (1 / (pCrit + δ)) := le_max_left _ _
    dsimp only [t₁]; linarith
  have ht₁_gt_inv : 1 / (pCrit + δ) < t₁ := by
    have hmax : max 1 (1 / (pCrit + δ)) < T := max_lt h1_lt_T h1pd_lt_T
    have hge : 1 / (pCrit + δ) ≤ max 1 (1 / (pCrit + δ)) := le_max_right _ _
    dsimp only [t₁]; linarith
  have ht₁_lt_T : t₁ < T := by
    have hmax : max 1 (1 / (pCrit + δ)) < T := max_lt h1_lt_T h1pd_lt_T
    dsimp only [t₁]; linarith
  have ht₁_pos : 0 < t₁ := lt_trans zero_lt_one ht₁_gt1
  let t₂ : ℝ := (pCrit + 1) / 2
  have ht₂_gt_p : pCrit < t₂ := by dsimp only [t₂]; linarith
  have ht₂_lt1 : t₂ < 1 := by dsimp only [t₂]; linarith
  have ht₂_pos : 0 < t₂ := lt_trans pCrit_pos ht₂_gt_p
  -- Locate `u₁ < u₂` in `(0, 1)` with `Zreal u₁ = 1 / t₁` and `Zreal u₂ = 1 / t₂`:
  have h1t1_lo : pCrit < 1 / t₁ := by
    rw [lt_div_iff₀ ht₁_pos]
    have : pCrit * T = 1 := pCrit_mul_T
    nlinarith [pCrit_pos]
  have h1t1_hi : 1 / t₁ < T := by
    have h1 : 1 / t₁ < 1 := (div_lt_one ht₁_pos).mpr ht₁_gt1
    linarith
  have h1t2_lo : pCrit < 1 / t₂ := by
    have h1 : 1 < 1 / t₂ := (one_lt_div ht₂_pos).mpr ht₂_lt1
    linarith
  have h1t2_hi : 1 / t₂ < T := by
    rw [div_lt_iff₀ ht₂_pos]
    have : pCrit * T = 1 := pCrit_mul_T
    nlinarith [T_pos]
  rcases exists_Zreal_eq h1t1_lo h1t1_hi with ⟨u₁, hu₁, hZu₁⟩
  rcases exists_Zreal_eq h1t2_lo h1t2_hi with ⟨u₂, hu₂, hZu₂⟩
  have hu₁_lt_u₂ : u₁ < u₂ := by
    have hZlt : Zreal u₁ < Zreal u₂ := by
      rw [hZu₁, hZu₂]
      exact one_div_lt_one_div_of_lt ht₂_pos (lt_trans ht₂_lt1 ht₁_gt1)
    by_contra hge
    push Not at hge
    have := Zreal_strictMono.monotoneOn ⟨hu₂.1.le, hu₂.2.le⟩ ⟨hu₁.1.le, hu₁.2.le⟩ hge
    linarith
  -- Step 2: Exponential rates `c₁`, `c₂`, cutoff `x₀`, and `c_rem`:
  have hprod_gt1 : 1 < (pCrit + δ) * t₁ := by
    have := mul_lt_mul_of_pos_left ht₁_gt_inv (show 0 < pCrit + δ by linarith [pCrit_pos])
    rwa [mul_one_div_cancel (by linarith [pCrit_pos] : pCrit + δ ≠ 0)] at this
  set c₁ : ℝ := rateIPlus ((pCrit + δ) * t₁)
  have hc₁ : 0 < c₁ := rateIPlus_pos hprod_gt1
  have hDu₁_pos : 0 < Dreal u₁ := Dreal_pos hu₁.1 hu₁.2.le
  set c₂ : ℝ := min c₁ (Dreal u₁) / 2
  have hc₂ : 0 < c₂ := half_pos (lt_min hc₁ hDu₁_pos)
  have hPu₁_pos : 0 < Preal u₁ := Preal_pos hu₁.1 hu₁.2.le
  have hZu₁_pos : 0 < Zreal u₁ := Zreal_pos hu₁.1.le hu₁.2.le
  set x₀ : ℝ := min (Preal u₁ / 2) (c₂ / (4 * Zreal u₁))
  have hx₀_pos : 0 < x₀ := lt_min (half_pos hPu₁_pos) (div_pos hc₂ (by positivity))
  have hx₀_lt_Pu₁ : x₀ < Preal u₁ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hPu₁_pos)
  have hx₀_lt_pCrit : x₀ < pCrit :=
    lt_trans hx₀_lt_Pu₁ (by rw [← Preal_one]; exact Preal_strictMono ⟨hu₁.1.le, hu₁.2.le⟩ ⟨zero_le_one, le_rfl⟩ hu₁.2)
  have hx₀Z : x₀ * Zreal u₁ ≤ c₂ / 4 := by
    calc x₀ * Zreal u₁ ≤ (c₂ / (4 * Zreal u₁)) * Zreal u₁ :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) hZu₁_pos.le
      _ = c₂ / 4 := by field_simp [hZu₁_pos.ne']
  have hsx₀_pos : 0 < s_of_x x₀ := by
    have := s_of_x_strictMono ⟨le_rfl, pCrit_pos.le⟩ ⟨hx₀_pos.le, hx₀_lt_pCrit.le⟩ hx₀_pos
    rwa [s_of_x_zero] at this
  have hsx₀_le1 : s_of_x x₀ ≤ 1 := (s_of_x_mem hx₀_pos.le hx₀_lt_pCrit.le).2
  have hDsx₀_pos : 0 < Dreal (s_of_x x₀) := Dreal_pos hsx₀_pos hsx₀_le1
  set c_rem : ℝ := min (min (Dreal u₁) (Dreal (s_of_x x₀))) (c₂ / 2)
  have hc_rem : 0 < c_rem := lt_min (lt_min hDu₁_pos hDsx₀_pos) (half_pos hc₂)
  -- Step 3: Collect thresholds from Proposition 3 (on `[u₁, u₂]`) and Proposition 2!
  rcases reconstruction_moving_cutoff hu₁.1 hu₁_lt_u₂.le hu₂.2 (c_rem / 2) (half_pos hc_rem) with
    ⟨M_rec, hMrec, hrec⟩
  rcases dual_envelope_bound (c_rem / 2) (half_pos hc_rem) with ⟨M_env, hMenv, henv⟩
  -- Thresholds for `exp(-a m)` to beat constants `2`, `1/12`, etc.
  set log_t2 : ℝ := -Real.log t₂
  have hlog_t2 : 0 < log_t2 := neg_pos.mpr (Real.log_neg ht₂_pos ht₂_lt1)
  set c_all : ℝ := min (min (c_rem / 2) c₁) log_t2
  have hc_all : 0 < c_all := lt_min (lt_min (half_pos hc_rem) hc₁) hlog_t2
  set M_exp : ℝ := max (Real.log 12 / c_all + 1) (2 * Real.log 2 / c₂ + 1)
  set M₀ : ℝ := max (max M_rec M_env) (max M_exp 1)
  have hM₀_pos : 0 < M₀ := lt_of_lt_of_le zero_lt_one (le_trans (le_max_right _ _) (le_max_right _ _))
  refine ⟨M₀, hM₀_pos, fun {m q} hm hq => ⟨fun P => ?_⟩⟩
  have hm_rec : M_rec ≤ m := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hm
  have hm_env : M_env ≤ m := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hm
  have hm_exp : M_exp ≤ m := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hm
  have hm_pos : 0 < m := lt_of_lt_of_le hM₀_pos hm
  have h2_le_exp : 2 ≤ Real.exp ((c₂ / 2) * m) := by
    have h1 : 2 * Real.log 2 / c₂ < m := by linarith [le_max_right (Real.log 12 / c_all + 1) (2 * Real.log 2 / c₂ + 1)]
    have h2 : Real.log 2 < (c₂ / 2) * m := by
      have := mul_lt_mul_of_pos_left h1 hc₂
      rw [mul_div_cancel₀ _ hc₂.ne'] at this; linarith
    calc (2 : ℝ) = Real.exp (Real.log 2) := (Real.exp_log two_pos).symm
      _ ≤ Real.exp ((c₂ / 2) * m) := Real.exp_le_exp.mpr h2.le
  have h12_le_exp : 12 ≤ Real.exp (c_all * m) := by
    have h1 : Real.log 12 / c_all < m := by linarith [le_max_left (Real.log 12 / c_all + 1) (2 * Real.log 2 / c₂ + 1)]
    have h2 : Real.log 12 < c_all * m := by
      have := mul_lt_mul_of_pos_left h1 hc_all
      rwa [mul_div_cancel₀ _ hc_all.ne'] at this
    calc (12 : ℝ) = Real.exp (Real.log 12) := (Real.exp_log (by norm_num)).symm
      _ ≤ Real.exp (c_all * m) := Real.exp_le_exp.mpr h2.le
  have hexp_call : Real.exp (-(c_all * m)) ≤ 1 / 12 := by
    rw [Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (by norm_num) h12_le_exp
  -- Step 4: Low-energy mass bound `ν([0, x₀]) ≤ exp(-(c₂ / 2) m)` (eq. (44))!
  have hR_t1 : P.toCrossingPair.R t₁ ≤ Real.exp (-(c₁ * m)) := by
    have h1 := P.R_le_exp_neg_rateIPlus ht₁_pos
    have hmono : c₁ ≤ rateIPlus (q * t₁) :=
      rateIPlus_mono (by linarith : (0 : ℝ) < (pCrit + δ) * t₁)
        (mul_pos (by linarith [pCrit_pos]) ht₁_pos)
        (mul_le_mul_of_nonneg_right hq ht₁_pos.le)
    refine h1.trans (Real.exp_le_exp.mpr ?_)
    have := mul_le_mul_of_nonneg_left hmono hm_pos.le
    linarith
  have hlow_mass : P.ν.real (Set.Icc (0 : ℝ) x₀) ≤ Real.exp (-(c₂ / 2 * m)) := by
    have hrec1 := hrec P hm_rec u₁ ⟨le_rfl, hu₁_lt_u₂.le⟩
    rw [hZu₁, one_div_one_div] at hrec1
    have hint_ub : (∫ x in Set.Ico (0 : ℝ) (Preal u₁), Real.exp (-(m * x * Zreal u₁)) ∂P.ν) ≤
        Real.exp (-(c₂ * m)) := by
      have h1 : (∫ x in Set.Ico (0 : ℝ) (Preal u₁), Real.exp (-(m * x * Zreal u₁)) ∂P.ν) ≤
          P.toCrossingPair.R t₁ + Real.exp (-m * Dreal u₁ + (c_rem / 2) * m) := by
        rw [hZu₁]
        linarith [(abs_le.mp hrec1).1]
      have hc1_ge : 2 * c₂ ≤ c₁ := by simp only [c₂]; linarith [min_le_left c₁ (Dreal u₁)]
      have hDu1_ge : 2 * c₂ ≤ Dreal u₁ := by simp only [c₂]; linarith [min_le_right c₁ (Dreal u₁)]
      have hcrem_le : c_rem ≤ c₂ / 2 := min_le_right _ _
      have ht1_le : P.toCrossingPair.R t₁ ≤ Real.exp (-(3 * c₂ / 2 * m)) := by
        refine hR_t1.trans (Real.exp_le_exp.mpr ?_)
        have := mul_le_mul_of_nonneg_right (show 3 * c₂ / 2 ≤ c₁ by linarith) hm_pos.le
        linarith
      have herr_le : Real.exp (-m * Dreal u₁ + (c_rem / 2) * m) ≤ Real.exp (-(3 * c₂ / 2 * m)) := by
        refine Real.exp_le_exp.mpr ?_
        have := mul_le_mul_of_nonneg_right (show 3 * c₂ / 2 ≤ Dreal u₁ - c_rem / 2 by linarith) hm_pos.le
        linarith
      calc (∫ x in Set.Ico (0 : ℝ) (Preal u₁), Real.exp (-(m * x * Zreal u₁)) ∂P.ν)
          ≤ 2 * Real.exp (-(3 * c₂ / 2 * m)) := by linarith
        _ ≤ Real.exp ((c₂ / 2) * m) * Real.exp (-(3 * c₂ / 2 * m)) :=
            mul_le_mul_of_nonneg_right h2_le_exp (Real.exp_pos _).le
        _ = Real.exp (-(c₂ * m)) := by rw [← Real.exp_add]; congr 1; ring
    have hfin_u1 : P.ν (Set.Ico (0 : ℝ) (Preal u₁)) < ⊤ :=
      lt_of_le_of_lt (measure_mono (show Set.Ico (0 : ℝ) (Preal u₁) ⊆ Set.Icc (0 : ℝ) pCrit from
        fun x hx => ⟨hx.1, hx.2.le.trans (Preal_le_pCrit hu₁.1.le hu₁.2.le)⟩))
        (P.toCrossingPair.measure_Icc_lt_top 0 pCrit)
    have hint_u1 : IntegrableOn (fun x : ℝ => Real.exp (-(m * x * Zreal u₁))) (Set.Ico 0 (Preal u₁)) P.ν := by
      refine (integrableOn_const (C := 1) (hs := hfin_u1.ne)).mono'
        (Real.continuous_exp.comp (continuous_const.mul continuous_id |>.mul continuous_const).neg).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ico] with x hx
      rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
      have : 0 ≤ m * x * Zreal u₁ := mul_nonneg (mul_nonneg hm_pos.le hx.1) hZu₁_pos.le
      linarith
    have hsub_x0 : Set.Icc (0 : ℝ) x₀ ⊆ Set.Ico (0 : ℝ) (Preal u₁) :=
      fun x hx => ⟨hx.1, lt_of_le_of_lt hx.2 hx₀_lt_Pu₁⟩
    have hlb : Real.exp (-(c₂ / 4 * m)) * P.ν.real (Set.Icc (0 : ℝ) x₀) ≤
        ∫ x in Set.Ico (0 : ℝ) (Preal u₁), Real.exp (-(m * x * Zreal u₁)) ∂P.ν := by
      have h1 : Real.exp (-(c₂ / 4 * m)) * P.ν.real (Set.Icc (0 : ℝ) x₀) =
          ∫ _ in Set.Icc (0 : ℝ) x₀, Real.exp (-(c₂ / 4 * m)) ∂P.ν := by
        rw [setIntegral_const, smul_eq_mul, mul_comm]
      rw [h1]
      calc (∫ _ in Set.Icc (0 : ℝ) x₀, Real.exp (-(c₂ / 4 * m)) ∂P.ν)
          ≤ ∫ x in Set.Icc (0 : ℝ) x₀, Real.exp (-(m * x * Zreal u₁)) ∂P.ν := by
            refine setIntegral_mono_on (integrableOn_const (hs := (P.toCrossingPair.measure_Icc_lt_top 0 x₀).ne))
              (IntegrableOn.mono_set hint_u1 hsub_x0) measurableSet_Icc fun x hx => Real.exp_le_exp.mpr ?_
            have hxZ : x * Zreal u₁ ≤ c₂ / 4 :=
              (mul_le_mul_of_nonneg_right hx.2 hZu₁_pos.le).trans hx₀Z
            have := mul_le_mul_of_nonneg_left hxZ hm_pos.le
            linarith
        _ ≤ ∫ x in Set.Ico (0 : ℝ) (Preal u₁), Real.exp (-(m * x * Zreal u₁)) ∂P.ν :=
            setIntegral_mono_set hint_u1 (Eventually.of_forall fun _ => (Real.exp_pos _).le)
              (Eventually.of_forall hsub_x0)
    have hmul := mul_le_mul_of_nonneg_left (hlb.trans hint_ub) (Real.exp_pos (c₂ / 4 * m)).le
    rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul, ← Real.exp_add] at hmul
    refine hmul.trans (Real.exp_le_exp.mpr ?_)
    have : c₂ / 4 * m + -(c₂ * m) = -(3 * c₂ / 4 * m) := by ring
    rw [this]; nlinarith [hc₂, hm_pos]
  -- Step 5: Uniform bound `R(t) ≤ 3 * exp(-(c_rem / 2) m)` for all `t ∈ [t₂, t₁]` (eq. (46))!
  have hR_compact : ∀ t ∈ Set.Icc t₂ t₁, P.toCrossingPair.R t ≤ 3 * Real.exp (-(c_rem / 2 * m)) := by
    intro t ht
    have ht_pos : 0 < t := lt_of_lt_of_le ht₂_pos ht.1
    have h1t_lo : pCrit < 1 / t := by
      have : 1 / t₁ ≤ 1 / t := one_div_le_one_div_of_le ht_pos ht.2
      linarith
    have h1t_hi : 1 / t < T := by
      have : 1 / t ≤ 1 / t₂ := one_div_le_one_div_of_le ht₂_pos ht.1
      linarith
    rcases exists_Zreal_eq h1t_lo h1t_hi with ⟨u, hu, hZu⟩
    have hu_mem : u ∈ Set.Icc u₁ u₂ := by
      constructor
      · by_contra hlt; push Not at hlt
        have h1 := Zreal_strictMono ⟨hu.1.le, hu.2.le⟩ ⟨hu₁.1.le, hu₁.2.le⟩ hlt
        rw [hZu, hZu₁] at h1
        have h2 : 1 / t₁ ≤ 1 / t := one_div_le_one_div_of_le ht_pos ht.2
        linarith
      · by_contra hgt; push Not at hgt
        have h1 := Zreal_strictMono ⟨hu₂.1.le, hu₂.2.le⟩ ⟨hu.1.le, hu.2.le⟩ hgt
        rw [hZu, hZu₂] at h1
        have h2 : 1 / t ≤ 1 / t₂ := one_div_le_one_div_of_le ht₂_pos ht.1
        linarith
    have hrec_u := hrec P hm_rec u hu_mem
    rw [hZu, one_div_one_div] at hrec_u
    have hZu_pos : 0 < Zreal u := Zreal_pos hu.1.le hu.2.le
    have hPu_le_p : Preal u ≤ pCrit := Preal_le_pCrit hu.1.le hu.2.le
    -- Split `∫_{[0, P(u))} exp(-m x Z(u)) dν ≤ ν([0, x₀]) + ∫_{(x₀, P(u))} exp(-m x Z(u)) dν`:
    have hfin_Pu : P.ν (Set.Ico (0 : ℝ) (Preal u)) < ⊤ :=
      lt_of_le_of_lt (measure_mono (show Set.Ico (0 : ℝ) (Preal u) ⊆ Set.Icc (0 : ℝ) pCrit from
        fun x hx => ⟨hx.1, hx.2.le.trans hPu_le_p⟩))
        (P.toCrossingPair.measure_Icc_lt_top 0 pCrit)
    have hint_Pu : IntegrableOn (fun x : ℝ => Real.exp (-(m * x * Zreal u))) (Set.Ico 0 (Preal u)) P.ν := by
      refine (integrableOn_const (C := 1) (hs := hfin_Pu.ne)).mono'
        (Real.continuous_exp.comp (continuous_const.mul continuous_id |>.mul continuous_const).neg).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ico] with x hx
      rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
      have : 0 ≤ m * x * Zreal u := mul_nonneg (mul_nonneg hm_pos.le hx.1) hZu_pos.le
      linarith
    have hB_int : IntegrableOn (fun x : ℝ => Real.exp (-(m * B_rate x))) (Set.Icc 0 pCrit) P.ν := by
      have hcont : ContinuousOn (fun x : ℝ => Real.exp (-(m * B_rate x))) (Set.Icc 0 pCrit) :=
        Real.continuous_exp.continuousOn.comp (continuousOn_const.mul B_rate_continuousOn).neg (mapsTo_univ _ _)
      rcases isCompact_Icc.exists_bound_of_continuousOn hcont with ⟨M_b, hMb⟩
      exact (integrableOn_const (C := M_b) (hs := (P.toCrossingPair.measure_Icc_lt_top 0 pCrit).ne)).mono'
        (hcont.aestronglyMeasurable measurableSet_Icc)
        (by filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx; exact hMb x hx)
    have henv_m := henv P hm_env
    have hB_env : (∫ x in Set.Icc (0 : ℝ) pCrit, Real.exp (-(m * B_rate x)) ∂P.ν) ≤ Real.exp ((c_rem / 2) * m) := by
      have hH_nn : 0 ≤ H_m P pCrit := H_m_nonneg P pCrit_pos.le
      change _ + H_m P pCrit ≤ _ at henv_m; linarith only [henv_m, hH_nn]
    have hI_ub : (∫ x in Set.Ico (0 : ℝ) (Preal u), Real.exp (-(m * x * Zreal u)) ∂P.ν) ≤
        2 * Real.exp (-(c_rem / 2 * m)) := by
      have hPu_gt : x₀ < Preal u :=
        lt_of_lt_of_le hx₀_lt_Pu₁ (Preal_strictMono.monotoneOn ⟨hu₁.1.le, hu₁.2.le⟩ ⟨hu.1.le, hu.2.le⟩ hu_mem.1)
      have hsp : Set.Ico (0 : ℝ) (Preal u) = Set.Icc (0 : ℝ) x₀ ∪ Set.Ioo x₀ (Preal u) := by
        ext x; simp only [Set.mem_Ico, Set.mem_union, Set.mem_Icc, Set.mem_Ioo]
        constructor
        · intro hx
          by_cases h : x ≤ x₀
          · exact Or.inl ⟨hx.1, h⟩
          · exact Or.inr ⟨lt_of_not_ge h, hx.2⟩
        · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
          · exact ⟨h1, lt_of_le_of_lt h2 hPu_gt⟩
          · exact ⟨le_trans hx₀_pos.le h1.le, h2⟩
      have hdj : Disjoint (Set.Icc (0 : ℝ) x₀) (Set.Ioo x₀ (Preal u)) :=
        Set.disjoint_left.mpr fun _ h1 h2 => not_lt.mpr h1.2 h2.1
      rw [hsp, setIntegral_union hdj measurableSet_Ioo
        (IntegrableOn.mono_set hint_Pu fun x hx => ⟨hx.1, lt_of_le_of_lt hx.2 hPu_gt⟩)
        (IntegrableOn.mono_set hint_Pu fun x hx => ⟨le_trans hx₀_pos.le hx.1.le, hx.2⟩)]
      -- Part A: `∫_{[0, x₀]} exp(-m x Z(u)) dν ≤ ν([0, x₀]) ≤ exp(-(c_rem / 2) m)`
      have hA : (∫ x in Set.Icc (0 : ℝ) x₀, Real.exp (-(m * x * Zreal u)) ∂P.ν) ≤
          Real.exp (-(c_rem / 2 * m)) := by
        have h1 : (∫ x in Set.Icc (0 : ℝ) x₀, Real.exp (-(m * x * Zreal u)) ∂P.ν) ≤
            ∫ _ in Set.Icc (0 : ℝ) x₀, (1 : ℝ) ∂P.ν := by
          refine setIntegral_mono_on
            (IntegrableOn.mono_set hint_Pu fun x hx => ⟨hx.1, lt_of_le_of_lt hx.2 hPu_gt⟩)
            (integrableOn_const (hs := (P.toCrossingPair.measure_Icc_lt_top 0 x₀).ne))
            measurableSet_Icc fun x hx => Real.exp_le_one_iff.mpr ?_
          have : 0 ≤ m * x * Zreal u := mul_nonneg (mul_nonneg hm_pos.le hx.1) hZu_pos.le
          linarith
        rw [setIntegral_const, smul_eq_mul, mul_one] at h1
        have hcrem_le : c_rem / 2 ≤ c₂ / 2 := by linarith [min_le_right (min (Dreal u₁) (Dreal (s_of_x x₀))) (c₂ / 2)]
        exact h1.trans (hlow_mass.trans (Real.exp_le_exp.mpr
          (by have := mul_le_mul_of_nonneg_right hcrem_le hm_pos.le; linarith)))
      -- Part B: On `(x₀, P(u))`, eq. (45) gives `B(x) - x Z(u) ≤ -D(s_{x₀}) ≤ -c_rem`!
      have hB : (∫ x in Set.Ioo x₀ (Preal u), Real.exp (-(m * x * Zreal u)) ∂P.ν) ≤
          Real.exp (-(c_rem / 2 * m)) := by
        have hsub_p : Set.Ioo x₀ (Preal u) ⊆ Set.Icc (0 : ℝ) pCrit :=
          fun x hx => ⟨le_trans hx₀_pos.le hx.1.le, hx.2.le.trans hPu_le_p⟩
        have hpt : ∀ x ∈ Set.Ioo x₀ (Preal u),
            Real.exp (-(m * x * Zreal u)) ≤ Real.exp (-(c_rem * m)) * Real.exp (-(m * B_rate x)) := by
          intro x hx
          rw [← Real.exp_add]
          refine Real.exp_le_exp.mpr ?_
          have hx0 : 0 ≤ x := le_trans hx₀_pos.le hx.1.le
          have hxp : x ≤ pCrit := hx.2.le.trans hPu_le_p
          have hsx := s_of_x_mem hx0 hxp
          have hB_eq := B_rate_eq hx0 hxp
          have hsx_lt_u : s_of_x x < u := (s_of_x_lt_iff hx0 hxp hu.1.le hu.2.le).mpr hx.2
          have hZ_lt : Zreal (s_of_x x) < Zreal u := Zreal_strictMono hsx ⟨hu.1.le, hu.2.le⟩ hsx_lt_u
          have hsx0_lt : s_of_x x₀ < s_of_x x := s_of_x_strictMono ⟨hx₀_pos.le, hx₀_lt_pCrit.le⟩ ⟨hx0, hxp⟩ hx.1
          have hD_lt : Dreal (s_of_x x₀) < Dreal (s_of_x x) :=
            Dreal_strictMono ⟨hsx₀_pos.le, hsx₀_le1⟩ hsx hsx0_lt
          have hdiff : B_rate x - x * Zreal u ≤ -c_rem := by
            have h1 : B_rate x - x * Zreal u = -Dreal (s_of_x x) + x * (Zreal (s_of_x x) - Zreal u) := by
              rw [hB_eq]; ring
            have h2 : x * (Zreal (s_of_x x) - Zreal u) ≤ 0 :=
              mul_nonpos_of_nonneg_of_nonpos hx0 (sub_nonpos.mpr hZ_lt.le)
            have h3 : c_rem ≤ Dreal (s_of_x x₀) :=
              le_trans (min_le_left _ _) (min_le_right _ _)
            linarith
          have hmul := mul_le_mul_of_nonneg_left hdiff hm_pos.le
          linarith
        calc (∫ x in Set.Ioo x₀ (Preal u), Real.exp (-(m * x * Zreal u)) ∂P.ν)
            ≤ ∫ x in Set.Ioo x₀ (Preal u), Real.exp (-(c_rem * m)) * Real.exp (-(m * B_rate x)) ∂P.ν :=
              setIntegral_mono_on
                (IntegrableOn.mono_set hint_Pu fun x hx => ⟨le_trans hx₀_pos.le hx.1.le, hx.2⟩)
                ((IntegrableOn.mono_set hB_int hsub_p).const_mul _) measurableSet_Ioo hpt
          _ = Real.exp (-(c_rem * m)) * ∫ x in Set.Ioo x₀ (Preal u), Real.exp (-(m * B_rate x)) ∂P.ν :=
              integral_const_mul _ _
          _ ≤ Real.exp (-(c_rem * m)) * ∫ x in Set.Icc (0 : ℝ) pCrit, Real.exp (-(m * B_rate x)) ∂P.ν :=
              mul_le_mul_of_nonneg_left
                (setIntegral_mono_set hB_int (Eventually.of_forall fun _ => (Real.exp_pos _).le)
                  (Eventually.of_forall hsub_p))
                (Real.exp_pos _).le
          _ ≤ Real.exp (-(c_rem * m)) * Real.exp ((c_rem / 2) * m) :=
              mul_le_mul_of_nonneg_left hB_env (Real.exp_pos _).le
          _ = Real.exp (-(c_rem / 2 * m)) := by rw [← Real.exp_add]; congr 1; ring
      linarith
    have herr_u : Real.exp (-m * Dreal u + (c_rem / 2) * m) ≤ Real.exp (-(c_rem / 2 * m)) := by
      refine Real.exp_le_exp.mpr ?_
      have hDu_ge : Dreal u₁ ≤ Dreal u := Dreal_strictMono.monotoneOn ⟨hu₁.1.le, hu₁.2.le⟩ ⟨hu.1.le, hu.2.le⟩ hu_mem.1
      have hcrem_le : c_rem ≤ Dreal u₁ := le_trans (min_le_left _ _) (min_le_left _ _)
      have := mul_le_mul_of_nonneg_right (show c_rem ≤ Dreal u by linarith) hm_pos.le
      linarith
    have hR_le := (abs_le.mp hrec_u).2
    rw [← hZu] at hR_le
    linarith
  -- Step 6: Global upper bound `R(t) ≤ 1 / 2` for ALL `t > 0`, contradicting `⨆ R(t) = 1`!
  have hR_all : ∀ t : Set.Ioi (0 : ℝ), (t : ℝ) ^ m * laplaceReal m P.μ (t : ℝ) ≤ 1 / 2 := by
    rintro ⟨t, ht⟩
    change P.toCrossingPair.R t ≤ 1 / 2
    by_cases h1 : t ≤ t₂
    · -- Case `0 < t ≤ t₂`: `R(t) ≤ G(1/t) ≤ G(1/t₂) = t₂^m + R(t₂)`!
      have hGt : P.toCrossingPair.R t ≤ laplaceReal m P.ν (1 / t) := by
        rw [P.toCrossingPair.R_eq_dual ht]; linarith [Real.rpow_pos_of_pos ht m]
      have hmono_G : laplaceReal m P.ν (1 / t) ≤ laplaceReal m P.ν (1 / t₂) := by
        have h1t : 1 / t₂ ≤ 1 / t := one_div_le_one_div_of_le ht h1
        unfold laplaceReal
        refine integral_mono_ae (P.hν_int (1 / t) (one_div_pos.mpr ht))
          (P.hν_int (1 / t₂) (one_div_pos.mpr ht₂_pos)) ?_
        filter_upwards [P.toCrossingPair.ae_nonneg_ν] with x hx
        refine Real.exp_le_exp.mpr ?_
        have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1t hm_pos.le) hx
        linarith
      have hG_t2 : laplaceReal m P.ν (1 / t₂) = t₂ ^ m + P.toCrossingPair.R t₂ := by
        linarith [P.toCrossingPair.R_eq_dual ht₂_pos]
      have ht2_pow : t₂ ^ m ≤ Real.exp (-(c_all * m)) := by
        rw [Real.rpow_def_of_pos ht₂_pos]
        refine Real.exp_le_exp.mpr ?_
        have hca : c_all ≤ log_t2 := min_le_right _ _
        have hmul := mul_le_mul_of_nonneg_right hca hm_pos.le
        simp only [log_t2] at hmul
        linarith only [hmul]
      have hR_t2 : P.toCrossingPair.R t₂ ≤ 3 * Real.exp (-(c_all * m)) := by
        refine (hR_compact t₂ ⟨le_rfl, (lt_trans ht₂_lt1 ht₁_gt1).le⟩).trans ?_
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
        have hca : c_all ≤ c_rem / 2 := le_trans (min_le_left _ _) (min_le_left _ _)
        have hmul := mul_le_mul_of_nonneg_right hca hm_pos.le
        linarith only [hmul]
      linarith only [hGt, hmono_G, hG_t2, ht2_pow, hR_t2, hexp_call]
    · push Not at h1
      by_cases h2 : t ≤ t₁
      · -- Case `t₂ < t ≤ t₁`:
        have hR := hR_compact t ⟨h1.le, h2⟩
        have hca : c_all ≤ c_rem / 2 := le_trans (min_le_left _ _) (min_le_left _ _)
        have hexp : Real.exp (-(c_rem / 2 * m)) ≤ Real.exp (-(c_all * m)) :=
          Real.exp_le_exp.mpr (by have hmul := mul_le_mul_of_nonneg_right hca hm_pos.le; linarith only [hmul])
        linarith only [hR, hexp, hexp_call]
      · -- Case `t₁ < t`:
        push Not at h2
        have hR : P.toCrossingPair.R t ≤ Real.exp (-(m * rateIPlus (q * t))) :=
          P.R_le_exp_neg_rateIPlus ht
        have hmono : c₁ ≤ rateIPlus (q * t) :=
          rateIPlus_mono (lt_trans zero_lt_one hprod_gt1) (mul_pos P.hq ht)
            (mul_le_mul hq h2.le ht₁_pos.le P.hq.le)
        have hca : c_all ≤ c₁ := le_trans (min_le_left _ _) (min_le_right _ _)
        have hexp : Real.exp (-(m * rateIPlus (q * t))) ≤ Real.exp (-(c_all * m)) :=
          Real.exp_le_exp.mpr (by have hmul := mul_le_mul_of_nonneg_right (hca.trans hmono) hm_pos.le; linarith only [hmul])
        linarith only [hR, hexp, hexp_call]
  have hsup_le : (⨆ t : Set.Ioi (0 : ℝ), (t : ℝ) ^ m * laplaceReal m P.μ (t : ℝ)) ≤ 1 / 2 :=
    ciSup_le hR_all
  rw [P.hnorm] at hsup_le
  linarith only [hsup_le]

/-- **Proposition 1 (One-sided gap, eq. (47))**: Along every sequence of normalized crossing pairs
with `m_k → ∞`, `limsup_{k → ∞} q_k ≤ p = 2 / π`. -/
theorem prop_oneSidedGap : Prop_OneSidedGap := by
  intro m q hP hm_top
  -- For every `δ > 0`, eventually `q k ≤ pCrit + δ`, and `0 < q k` for all `k`!
  have hq_pos : ∀ k : ℕ, 0 < q k := fun k => (Classical.choice (hP k)).hq
  have hev_le : ∀ δ : ℝ, 0 < δ → ∀ᶠ k : ℕ in atTop, q k ≤ pCrit + δ := by
    intro δ hδ
    rcases no_normalized_crossing_pair_above_pCrit hδ with ⟨M₀, _, hno⟩
    filter_upwards [hm_top.eventually (eventually_ge_atTop M₀)] with k hk
    by_contra hgt
    push Not at hgt
    exact (hno hk hgt.le).false (Classical.choice (hP k))
  have hcob : Filter.IsCoboundedUnder (· ≤ ·) atTop q :=
    Filter.isCoboundedUnder_le_of_le atTop (x := 0) fun k => (hq_pos k).le
  -- Therefore `limsup q atTop ≤ pCrit + δ` for every `δ > 0`, hence `≤ pCrit`!
  by_contra hgt
  push Not at hgt
  let δ := (limsup q atTop - pCrit) / 2
  have hδ : 0 < δ := by dsimp only [δ]; linarith
  have hle : limsup q atTop ≤ pCrit + δ :=
    Filter.limsup_le_of_le hcob (hev_le δ hδ)
  dsimp only [δ] at hle; linarith

end HermiteBeyondPiSq
