module

public import HermiteBeyondPiSqLean.TiltedPrimal

@[expose] public section

/-!
# Section 14: High Dual Energies Without a Sign Assumption

Proves eq. (75): for `x_ε = pCrit - ε^(3/4)`, every sufficiently small fixed `ε > 0`,
and all sufficiently large `m ≥ M_high(ε)`, uniformly over ALL `NormalizedCrossingPair m q`,
\[
  \int_{[x_\varepsilon, \infty)} |K_{m,\varepsilon}(x)| \, d\nu(x) \le e^{-\kappa \varepsilon m / 2}.
\]
The proof uses NO sign assumption on `K_{m,ε}` on `[x_ε, ∞)`: it combines `abs_K_tilt_le`
(the `exp(-κ ε m)` right-line damping from `Re ψ(1 + iy) = -κ`), the tangent excess bound
`E(x) = O(ε^(9/8))` on `[x_ε, pCrit]`, `price_bound` on `[x_ε, 1]`, `dual_tail_bound` on `(1, ∞)`,
and Proposition 2 (`dual_envelope_bound`).
-/

noncomputable section

open Set Filter MeasureTheory Topology Complex
open scoped Real

namespace HermiteBeyondPiSq

/-- High-energy cutoff `x_ε = pCrit - ε^(3/4)` (Section 14). -/
def xCutoff (ε : ℝ) : ℝ := pCrit - ε ^ (3 / 4 : ℝ)

lemma xCutoff_ge_half_pCrit {ε : ℝ} (hε0 : 0 ≤ ε) (hε : ε ≤ (pCrit / 2) ^ (4 / 3 : ℝ)) :
    pCrit / 2 ≤ xCutoff ε := by
  unfold xCutoff
  have h1 : ε ^ (3 / 4 : ℝ) ≤ pCrit / 2 := by
    have h := Real.rpow_le_rpow hε0 hε (by norm_num : (0 : ℝ) ≤ 3 / 4)
    rw [← Real.rpow_mul (half_pos pCrit_pos).le, show (4 / 3 : ℝ) * (3 / 4) = 1 by norm_num, Real.rpow_one] at h
    exact h
  linarith

lemma xCutoff_lt_pCrit {ε : ℝ} (hε0 : 0 < ε) : xCutoff ε < pCrit := by
  unfold xCutoff
  linarith [Real.rpow_pos_of_pos hε0 (3 / 4 : ℝ)]

/-- **Section 14 headline theorem (eq. (75))**: for every sufficiently small fixed `ε > 0`,
there exists `M_high > 0` such that for every `NormalizedCrossingPair m q` with `m ≥ M_high`,
`∫ x in Set.Ici (xCutoff ε), |K_tilt m ε x| ∂P.ν ≤ Real.exp (-(kappaTilt * ε * m / 2))`. -/
theorem tilted_high_energy_bound :
    ∃ ε_high : ℝ, 0 < ε_high ∧ ε_high ≤ epsMax ∧
      ∀ ε : ℝ, 0 < ε → ε ≤ ε_high →
        ∃ M_high : ℝ, 0 < M_high ∧
          ∀ {m q : ℝ} (P : NormalizedCrossingPair m q), M_high ≤ m →
            (∫ x in Set.Ici (xCutoff ε), |K_tilt m ε x| ∂P.ν) ≤
              Real.exp (-(kappaTilt * ε * m / 2)) := by
  have hp_pos : 0 < pCrit := pCrit_pos
  have hkap_pos : 0 < kappaTilt := kappaTilt_pos
  have hCwin_pos : 0 < C_win := C_win_pos
  have hp_lt1 : pCrit < 1 := by
    unfold pCrit; rw [div_lt_one Real.pi_pos]; linarith [Real.pi_gt_three]
  let ε_high : ℝ := min (min epsMax ((pCrit / 2) ^ (4 / 3 : ℝ))) ((kappaTilt * pCrit / 24) ^ (8 : ℕ))
  have hεh_pos : 0 < ε_high := lt_min (lt_min epsMax_pos (Real.rpow_pos_of_pos (half_pos pCrit_pos) _))
    (pow_pos (div_pos (mul_pos kappaTilt_pos pCrit_pos) (by norm_num)) 8)
  refine ⟨ε_high, hεh_pos, (min_le_left _ _).trans (min_le_left _ _), fun ε hε0 hε => ?_⟩
  have hε_max : ε ≤ epsMax := hε.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hε_cut : ε ≤ (pCrit / 2) ^ (4 / 3 : ℝ) := hε.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hε_exc : ε ≤ (kappaTilt * pCrit / 24) ^ (8 : ℕ) := hε.trans (min_le_right _ _)
  have hx_ge : pCrit / 2 ≤ xCutoff ε := xCutoff_ge_half_pCrit hε0.le hε_cut
  have hx_pos : 0 < xCutoff ε := lt_of_lt_of_le (half_pos pCrit_pos) hx_ge
  have hx_lt : xCutoff ε < pCrit := xCutoff_lt_pCrit hε0
  -- Show `(4 / pCrit) * ε^(9/8) ≤ kappaTilt * ε / 6`!
  have hexc_small : (4 / pCrit) * ε ^ (9 / 8 : ℝ) ≤ kappaTilt * ε / 6 := by
    have h18 : ε ^ (1 / 8 : ℝ) ≤ kappaTilt * pCrit / 24 := by
      have h := Real.rpow_le_rpow hε0.le hε_exc (by norm_num : (0 : ℝ) ≤ 1 / 8)
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity : 0 ≤ kappaTilt * pCrit / 24),
        show ((8 : ℕ) : ℝ) * (1 / 8 : ℝ) = 1 by norm_num, Real.rpow_one] at h
      exact h
    have hsplit : ε ^ (9 / 8 : ℝ) = ε * ε ^ (1 / 8 : ℝ) := by
      rw [← Real.rpow_one_add' hε0.le (by norm_num : (1 : ℝ) + 1 / 8 ≠ 0)]; congr 1; norm_num
    rw [hsplit]
    have hmul := mul_le_mul_of_nonneg_left h18 (mul_nonneg (div_nonneg (by norm_num : (0 : ℝ) ≤ 4) hp_pos.le) hε0.le)
    have hrew : (4 / pCrit) * ε * (kappaTilt * pCrit / 24) = kappaTilt * ε / 6 := by
      field_simp [pCrit_pos.ne']; ring
    linarith
  -- Apply Proposition 2 (`dual_envelope_bound`) at tolerance `kappaTilt * ε / 6`:
  rcases dual_envelope_bound (kappaTilt * ε / 6) (by positivity) with ⟨M_env, hM_env, henv⟩
  let M_high : ℝ := max M_env ((3 * C_win + 1) / (kappaTilt * ε / 6))
  refine ⟨M_high, lt_of_lt_of_le hM_env (le_max_left _ _), fun {m q} P hm => ?_⟩
  have : SigmaFinite P.ν := P.toCrossingPair.sigmaFinite_ν
  have hm_env : M_env ≤ m := le_trans (le_max_left _ _) hm
  have hm_pos : 0 < m := P.hm
  have hK_int : Integrable (fun x : ℝ => |K_tilt m ε x|) P.ν :=
    (P.tilted_crossing_bound hε0.le hε_max).1.abs
  -- Step 1: Split `Set.Ici (xCutoff ε) = Set.Icc (xCutoff ε) pCrit ∪ Set.Ioc pCrit 1 ∪ Set.Ioi 1`:
  have hsplit1 : Set.Ici (xCutoff ε) = Set.Icc (xCutoff ε) 1 ∪ Set.Ioi (1 : ℝ) := by
    ext x; simp only [Set.mem_Ici, Set.mem_union, Set.mem_Icc, Set.mem_Ioi]
    constructor
    · intro hx; by_cases h1 : x ≤ 1
      · exact Or.inl ⟨hx, h1⟩
      · exact Or.inr (lt_of_not_ge h1)
    · rintro (⟨hx, _⟩ | hx)
      · exact hx
      · linarith
  have hdisj1 : Disjoint (Set.Icc (xCutoff ε) 1) (Set.Ioi (1 : ℝ)) :=
    Set.disjoint_left.mpr fun _ h1 h2 => not_lt.mpr h1.2 h2
  have hsplit2 : Set.Icc (xCutoff ε) 1 = Set.Icc (xCutoff ε) pCrit ∪ Set.Ioc pCrit 1 := by
    ext x; simp only [Set.mem_Icc, Set.mem_union, Set.mem_Ioc]
    constructor
    · intro hx; by_cases hp : x ≤ pCrit
      · exact Or.inl ⟨hx.1, hp⟩
      · exact Or.inr ⟨lt_of_not_ge hp, hx.2⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact ⟨h1, h2.trans hp_lt1.le⟩
      · exact ⟨by linarith, h2⟩
  have hdisj2 : Disjoint (Set.Icc (xCutoff ε) pCrit) (Set.Ioc pCrit 1) :=
    Set.disjoint_left.mpr fun _ h1 h2 => not_lt.mpr h1.2 h2.1
  rw [hsplit1, setIntegral_union hdisj1 measurableSet_Ioi hK_int.integrableOn hK_int.integrableOn,
    hsplit2, setIntegral_union hdisj2 measurableSet_Ioc hK_int.integrableOn hK_int.integrableOn]
  -- Helper: pointwise `|K_tilt m ε x| ≤ C_win * exp(-κ ε m) * (e x)^(-m)` for all `x > 0`:
  have hA_cont : Continuous A_edge := by
    have : A_edge = fun y : ℝ => (Z (1 + (y : ℂ) * I)).re := by
      ext y; rw [Z_right y]; simp [mul_re, add_re, ofReal_re, ofReal_im, I_re, I_im]
    rw [this]
    exact Complex.continuous_re.comp (Z_differentiableOn.continuousOn.comp_continuous
      (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)) fun _ => by simp [U_strip])
  have hpt_price : ∀ x : ℝ, 0 < x →
      |K_tilt m ε x| ≤ C_win * Real.exp (-(kappaTilt * ε * m)) * (Real.exp 1 * x) ^ (-m) := by
    intro x hx
    have h1 := abs_K_tilt_le (m := m) (ε := ε) hm_pos.le hx.le
    have hdom : Integrable (fun y : ℝ => Real.exp (1 - y ^ 2) * (Real.exp 1 * x) ^ (-m)) volume := by
      have hrew : (fun y : ℝ => Real.exp (1 - y ^ 2) * (Real.exp 1 * x) ^ (-m)) =
          fun y : ℝ => (Real.exp 1 * (Real.exp 1 * x) ^ (-m)) * Real.exp (-1 * y ^ 2) := by
        ext y; rw [show Real.exp (1 - y ^ 2) = Real.exp 1 * Real.exp (-1 * y ^ 2) by
          rw [← Real.exp_add]; congr 1; ring]; ring
      rw [hrew]; exact (integrable_exp_neg_mul_sq one_pos).const_mul _
    have hint_l : Integrable (fun y : ℝ => Real.exp (1 - y ^ 2) * (A_edge y) ^ m *
        Real.exp (-m * x * A_edge y)) volume := by
      have hcont : Continuous (fun y : ℝ => Real.exp (1 - y ^ 2) * (A_edge y) ^ m *
          Real.exp (-m * x * A_edge y)) :=
        ((Real.continuous_exp.comp (continuous_const.sub (continuous_id.pow 2))).mul
          (hA_cont.rpow_const fun y => Or.inl (A_edge_pos y).ne')).mul
          (Real.continuous_exp.comp (continuous_const.mul hA_cont))
      refine hdom.mono' hcont.aestronglyMeasurable (Eventually.of_forall fun y => ?_)
      rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (Real.exp_pos _).le (Real.rpow_pos_of_pos (A_edge_pos y) m).le)
        (Real.exp_pos _).le), mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
      have hp := price_bound (A_edge_pos y) hx one_pos hm_pos.le
      simpa [div_one, Real.one_rpow, one_mul] using hp
    have hmono : (∫ y : ℝ, Real.exp (1 - y ^ 2) * (A_edge y) ^ m * Real.exp (-m * x * A_edge y)) ≤
        ∫ y : ℝ, Real.exp (1 - y ^ 2) * (Real.exp 1 * x) ^ (-m) := by
      refine integral_mono hint_l hdom fun y => ?_
      rw [mul_assoc]; refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
      have hp := price_bound (A_edge_pos y) hx one_pos hm_pos.le
      simpa [div_one, Real.one_rpow, one_mul] using hp
    calc |K_tilt m ε x|
        ≤ Real.exp (-(kappaTilt * ε * m)) * (1 / (2 * Real.pi)) *
            ∫ y : ℝ, Real.exp (1 - y ^ 2) * (Real.exp 1 * x) ^ (-m) :=
          h1.trans (mul_le_mul_of_nonneg_left hmono (by positivity))
      _ = Real.exp (-(kappaTilt * ε * m)) * ((1 / (2 * Real.pi)) * ∫ y : ℝ, Real.exp (1 - y ^ 2)) *
            (Real.exp 1 * x) ^ (-m) := by rw [integral_mul_const]; ring
      _ = C_win * Real.exp (-(kappaTilt * ε * m)) * (Real.exp 1 * x) ^ (-m) := by
          rw [integral_exp_one_sub_sq]; ring
  -- Part A: `[x_ε, pCrit]` using `E_excess_le_rpow`:
  have hpartA : (∫ x in Set.Icc (xCutoff ε) pCrit, |K_tilt m ε x| ∂P.ν) ≤
      C_win * Real.exp (-(kappaTilt * ε * m)) * Real.exp ((kappaTilt * ε / 6) * m) *
        ∫ x in Set.Icc (0 : ℝ) pCrit, Real.exp (-(m * B_rate x)) ∂P.ν := by
    have hptA : ∀ x ∈ Set.Icc (xCutoff ε) pCrit,
        |K_tilt m ε x| ≤ C_win * Real.exp (-(kappaTilt * ε * m)) * Real.exp ((kappaTilt * ε / 6) * m) *
          Real.exp (-(m * B_rate x)) := by
      intro x hx
      have hx0 : 0 < x := lt_of_lt_of_le hx_pos hx.1
      have h1 := hpt_price x hx0
      have hex_eq : (Real.exp 1 * x) ^ (-m) = Real.exp (m * E_excess x) * Real.exp (-(m * B_rate x)) := by
        rw [Real.rpow_def_of_pos (mul_pos (Real.exp_pos 1) hx0),
          Real.log_mul (Real.exp_pos 1).ne' hx0.ne', Real.log_exp, ← Real.exp_add]
        congr 1; unfold E_excess; ring
      have hexc_bd : E_excess x ≤ kappaTilt * ε / 6 := by
        have h2 := E_excess_le_rpow (le_trans hx_ge hx.1) hx.2
        have h3 : (pCrit - x) ^ (3 / 2 : ℝ) ≤ ε ^ (9 / 8 : ℝ) := by
          have hsub : pCrit - x ≤ ε ^ (3 / 4 : ℝ) := by unfold xCutoff at hx; linarith [hx.1]
          have hr := Real.rpow_le_rpow (sub_nonneg.mpr hx.2) hsub (by norm_num : (0 : ℝ) ≤ 3 / 2)
          rwa [← Real.rpow_mul hε0.le, show (3 / 4 : ℝ) * (3 / 2) = 9 / 8 by norm_num] at hr
        have h4 : (4 / pCrit) * (pCrit - x) ^ (3 / 2 : ℝ) ≤ (4 / pCrit) * ε ^ (9 / 8 : ℝ) :=
          mul_le_mul_of_nonneg_left h3 (by positivity)
        linarith
      have hexp_le : Real.exp (m * E_excess x) ≤ Real.exp ((kappaTilt * ε / 6) * m) :=
        Real.exp_le_exp.mpr (by nlinarith)
      rw [hex_eq] at h1
      calc |K_tilt m ε x|
          ≤ C_win * Real.exp (-(kappaTilt * ε * m)) * (Real.exp (m * E_excess x) * Real.exp (-(m * B_rate x))) := h1
        _ ≤ C_win * Real.exp (-(kappaTilt * ε * m)) * (Real.exp ((kappaTilt * ε / 6) * m) * Real.exp (-(m * B_rate x))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hexp_le (Real.exp_pos _).le) (by positivity)
        _ = C_win * Real.exp (-(kappaTilt * ε * m)) * Real.exp ((kappaTilt * ε / 6) * m) *
            Real.exp (-(m * B_rate x)) := by ring
    have hB_int : IntegrableOn (fun x : ℝ => Real.exp (-(m * B_rate x))) (Set.Icc 0 pCrit) P.ν := by
      have hcont : ContinuousOn (fun x : ℝ => Real.exp (-(m * B_rate x))) (Set.Icc 0 pCrit) :=
        Real.continuous_exp.continuousOn.comp (continuousOn_const.mul B_rate_continuousOn).neg (mapsTo_univ _ _)
      rcases isCompact_Icc.exists_bound_of_continuousOn hcont with ⟨M_b, hMb⟩
      exact (integrableOn_const (C := M_b) (hs := (P.toCrossingPair.measure_Icc_lt_top 0 pCrit).ne)).mono'
        (hcont.aestronglyMeasurable measurableSet_Icc)
        (by filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx; exact hMb x hx)
    have hsubA : Set.Icc (xCutoff ε) pCrit ⊆ Set.Icc 0 pCrit := fun x hx => ⟨le_trans hx_pos.le hx.1, hx.2⟩
    calc (∫ x in Set.Icc (xCutoff ε) pCrit, |K_tilt m ε x| ∂P.ν)
        ≤ ∫ x in Set.Icc (xCutoff ε) pCrit,
            C_win * Real.exp (-(kappaTilt * ε * m)) * Real.exp ((kappaTilt * ε / 6) * m) *
              Real.exp (-(m * B_rate x)) ∂P.ν :=
          setIntegral_mono_on hK_int.integrableOn ((hB_int.mono_set hsubA).const_mul _) measurableSet_Icc hptA
      _ = C_win * Real.exp (-(kappaTilt * ε * m)) * Real.exp ((kappaTilt * ε / 6) * m) *
            ∫ x in Set.Icc (xCutoff ε) pCrit, Real.exp (-(m * B_rate x)) ∂P.ν := integral_const_mul _ _
      _ ≤ C_win * Real.exp (-(kappaTilt * ε * m)) * Real.exp ((kappaTilt * ε / 6) * m) *
            ∫ x in Set.Icc (0 : ℝ) pCrit, Real.exp (-(m * B_rate x)) ∂P.ν :=
          mul_le_mul_of_nonneg_left
            (setIntegral_mono_set hB_int (Eventually.of_forall fun _ => (Real.exp_pos _).le)
              (Eventually.of_forall hsubA)) (by positivity)
  -- Part B: `(pCrit, 1]` using `hpt_price`:
  have hpartB : (∫ x in Set.Ioc pCrit 1, |K_tilt m ε x| ∂P.ν) ≤
      C_win * Real.exp (-(kappaTilt * ε * m)) * Real.exp ((kappaTilt * ε / 6) * m) *
        ∫ x in Set.Icc pCrit 1, (Real.exp 1 * x) ^ (-m) ∂P.ν := by
    have hint_B := integrableOn_exp_mul_rpow P (a := pCrit) (b := 1) pCrit_pos
    have hexp1 : (1 : ℝ) ≤ Real.exp ((kappaTilt * ε / 6) * m) := Real.one_le_exp (by positivity)
    calc (∫ x in Set.Ioc pCrit 1, |K_tilt m ε x| ∂P.ν)
        ≤ ∫ x in Set.Ioc pCrit 1, C_win * Real.exp (-(kappaTilt * ε * m)) * (Real.exp 1 * x) ^ (-m) ∂P.ν :=
          setIntegral_mono_on hK_int.integrableOn
            ((hint_B.mono_set Set.Ioc_subset_Icc_self).const_mul _) measurableSet_Ioc
            (fun x hx => hpt_price x (lt_trans pCrit_pos hx.1))
      _ = C_win * Real.exp (-(kappaTilt * ε * m)) *
            ∫ x in Set.Ioc pCrit 1, (Real.exp 1 * x) ^ (-m) ∂P.ν := integral_const_mul _ _
      _ ≤ C_win * Real.exp (-(kappaTilt * ε * m)) *
            ∫ x in Set.Icc pCrit 1, (Real.exp 1 * x) ^ (-m) ∂P.ν := by
          refine mul_le_mul_of_nonneg_left (setIntegral_mono_set hint_B ?_ (Eventually.of_forall Set.Ioc_subset_Icc_self))
            (by positivity)
          filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
          exact Real.rpow_nonneg (mul_nonneg (Real.exp_pos 1).le (le_trans pCrit_pos.le hx.1)) _
      _ ≤ C_win * Real.exp (-(kappaTilt * ε * m)) * Real.exp ((kappaTilt * ε / 6) * m) *
            ∫ x in Set.Icc pCrit 1, (Real.exp 1 * x) ^ (-m) ∂P.ν := by
          have hnn : 0 ≤ ∫ x in Set.Icc pCrit 1, (Real.exp 1 * x) ^ (-m) ∂P.ν :=
            setIntegral_nonneg measurableSet_Icc fun x hx =>
              Real.rpow_nonneg (mul_nonneg (Real.exp_pos 1).le (le_trans pCrit_pos.le hx.1)) _
          have h1 : C_win * Real.exp (-(kappaTilt * ε * m)) ≤
              C_win * Real.exp (-(kappaTilt * ε * m)) * Real.exp ((kappaTilt * ε / 6) * m) := by
            nlinarith [mul_pos C_win_pos (Real.exp_pos (-(kappaTilt * ε * m)))]
          exact mul_le_mul_of_nonneg_right h1 hnn
  -- Part C: `(1, ∞)` via Fubini + `dual_tail_bound`:
  have hpartC : (∫ x in Set.Ioi (1 : ℝ), |K_tilt m ε x| ∂P.ν) ≤
      2 * C_win * Real.exp (-(kappaTilt * ε * m)) := by
    let G : ℝ × ℝ → ℝ := fun p =>
      Real.exp (1 - p.1 ^ 2) * (A_edge p.1) ^ m * Real.exp (-(m * A_edge p.1 * p.2))
    have hG_cont : Continuous G :=
      ((Real.continuous_exp.comp (continuous_const.sub (continuous_fst.pow 2))).mul
        ((hA_cont.comp continuous_fst).rpow_const fun p => Or.inl (A_edge_pos p.1).ne')).mul
        (Real.continuous_exp.comp ((continuous_const.mul (hA_cont.comp continuous_fst)).mul continuous_snd).neg)
    have hG_nn : ∀ p : ℝ × ℝ, 0 ≤ G p := fun p =>
      mul_nonneg (mul_nonneg (Real.exp_pos _).le (Real.rpow_pos_of_pos (A_edge_pos p.1) m).le) (Real.exp_pos _).le
    have : SigmaFinite (P.ν.restrict (Set.Ici (1 : ℝ))) := inferInstance
    have hG_int : Integrable G (volume.prod (P.ν.restrict (Set.Ici (1 : ℝ)))) := by
      rw [integrable_prod_iff hG_cont.aestronglyMeasurable]
      refine ⟨Eventually.of_forall fun y =>
        ((P.hν_int (A_edge y) (A_edge_pos y)).const_mul (Real.exp (1 - y ^ 2) * (A_edge y) ^ m)).integrableOn, ?_⟩
      have hdom : Integrable (fun y : ℝ => 2 * Real.exp (1 - y ^ 2)) volume := by
        have hrew : (fun y : ℝ => 2 * Real.exp (1 - y ^ 2)) = fun y : ℝ => (2 * Real.exp 1) * Real.exp (-1 * y ^ 2) := by
          ext y; rw [show Real.exp (1 - y ^ 2) = Real.exp 1 * Real.exp (-1 * y ^ 2) by
            rw [← Real.exp_add]; congr 1; ring]; ring
        rw [hrew]; exact (integrable_exp_neg_mul_sq one_pos).const_mul _
      refine hdom.mono' hG_cont.aestronglyMeasurable.norm.integral_prod_right' (Eventually.of_forall fun y => ?_)
      rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
      have hnorm_eq : (fun x : ℝ => ‖G (y, x)‖) = fun x : ℝ =>
          (Real.exp (1 - y ^ 2) * (A_edge y) ^ m) * Real.exp (-(m * A_edge y * x)) := by
        ext x; rw [Real.norm_of_nonneg (hG_nn (y, x))]
      rw [hnorm_eq, integral_const_mul, mul_assoc]
      exact (mul_le_mul_of_nonneg_left (P.dual_tail_bound (A_edge_pos y)) (Real.exp_pos _).le).trans_eq (mul_comm _ _)
    have hpt_gt1 : ∀ x ∈ Set.Ioi (1 : ℝ),
        |K_tilt m ε x| ≤ Real.exp (-(kappaTilt * ε * m)) * (1 / (2 * Real.pi)) * ∫ y : ℝ, G (y, x) := by
      intro x hx
      have h1 := abs_K_tilt_le (m := m) (ε := ε) (x := x) hm_pos.le (by linarith [hx.out])
      refine h1.trans_eq ?_
      congr 1; refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      simp only [G]; congr 2; ring
    have hRHS_int : Integrable (fun x : ℝ => Real.exp (-(kappaTilt * ε * m)) * (1 / (2 * Real.pi)) * ∫ y : ℝ, G (y, x))
        (P.ν.restrict (Set.Ici (1 : ℝ))) := (hG_int.integral_prod_right).const_mul _
    have hswap := MeasureTheory.integral_integral_swap (f := fun y x => G (y, x)) hG_int
    have hdom2 : Integrable (fun y : ℝ => 2 * Real.exp (1 - y ^ 2)) volume := by
      have hrew : (fun y : ℝ => 2 * Real.exp (1 - y ^ 2)) = fun y : ℝ => (2 * Real.exp 1) * Real.exp (-1 * y ^ 2) := by
        ext y; rw [show Real.exp (1 - y ^ 2) = Real.exp 1 * Real.exp (-1 * y ^ 2) by
          rw [← Real.exp_add]; congr 1; ring]; ring
      rw [hrew]; exact (integrable_exp_neg_mul_sq one_pos).const_mul _
    have hinner : ∀ y : ℝ, (∫ x in Set.Ici (1 : ℝ), G (y, x) ∂P.ν) ≤ 2 * Real.exp (1 - y ^ 2) := fun y => by
      dsimp only [G]; rw [integral_const_mul, mul_assoc]
      exact (mul_le_mul_of_nonneg_left (P.dual_tail_bound (A_edge_pos y)) (Real.exp_pos _).le).trans_eq (mul_comm _ _)
    calc (∫ x in Set.Ioi (1 : ℝ), |K_tilt m ε x| ∂P.ν)
        ≤ ∫ x in Set.Ioi (1 : ℝ), (Real.exp (-(kappaTilt * ε * m)) * (1 / (2 * Real.pi)) * ∫ y : ℝ, G (y, x)) ∂P.ν :=
          setIntegral_mono_on hK_int.integrableOn (IntegrableOn.mono_set hRHS_int Set.Ioi_subset_Ici_self)
            measurableSet_Ioi hpt_gt1
      _ ≤ ∫ x in Set.Ici (1 : ℝ), (Real.exp (-(kappaTilt * ε * m)) * (1 / (2 * Real.pi)) * ∫ y : ℝ, G (y, x)) ∂P.ν :=
          setIntegral_mono_set hRHS_int
            (Eventually.of_forall fun x => mul_nonneg (by positivity) (integral_nonneg fun y => hG_nn (y, x)))
            (Eventually.of_forall Set.Ioi_subset_Ici_self)
      _ = Real.exp (-(kappaTilt * ε * m)) * (1 / (2 * Real.pi)) *
            ∫ x in Set.Ici (1 : ℝ), (∫ y : ℝ, G (y, x)) ∂P.ν := integral_const_mul _ _
      _ = Real.exp (-(kappaTilt * ε * m)) * (1 / (2 * Real.pi)) *
            ∫ y : ℝ, (∫ x in Set.Ici (1 : ℝ), G (y, x) ∂P.ν) := by rw [← hswap]
      _ ≤ Real.exp (-(kappaTilt * ε * m)) * (1 / (2 * Real.pi)) * ∫ y : ℝ, 2 * Real.exp (1 - y ^ 2) :=
          mul_le_mul_of_nonneg_left (integral_mono hG_int.integral_prod_left hdom2 hinner) (by positivity)
      _ = 2 * Real.exp (-(kappaTilt * ε * m)) * ((1 / (2 * Real.pi)) * ∫ y : ℝ, Real.exp (1 - y ^ 2)) := by
          rw [integral_const_mul]; ring
      _ = 2 * C_win * Real.exp (-(kappaTilt * ε * m)) := by rw [integral_exp_one_sub_sq]; ring
  -- Combine Parts A + B + C with Proposition 2 (`henv`) and absorb `3 * C_win ≤ exp((κ ε / 6) m)`!
  have henv_P := henv P hm_env
  have hexp_ge1 : (1 : ℝ) ≤ Real.exp ((kappaTilt * ε / 3) * m) := Real.one_le_exp (by positivity)
  have hAB : (∫ x in Set.Icc (xCutoff ε) pCrit, |K_tilt m ε x| ∂P.ν) +
      (∫ x in Set.Ioc pCrit 1, |K_tilt m ε x| ∂P.ν) ≤
      C_win * Real.exp (-(kappaTilt * ε * m)) * Real.exp ((kappaTilt * ε / 3) * m) := by
    have hmul := mul_le_mul_of_nonneg_left henv_P
      (show 0 ≤ C_win * Real.exp (-(kappaTilt * ε * m)) * Real.exp ((kappaTilt * ε / 6) * m) by positivity)
    have hadd : Real.exp ((kappaTilt * ε / 6) * m) * Real.exp ((kappaTilt * ε / 6) * m) =
        Real.exp ((kappaTilt * ε / 3) * m) := by rw [← Real.exp_add]; congr 1; ring
    linarith [hpartA, hpartB, show C_win * Real.exp (-(kappaTilt * ε * m)) *
      Real.exp ((kappaTilt * ε / 6) * m) * Real.exp ((kappaTilt * ε / 6) * m) =
      C_win * Real.exp (-(kappaTilt * ε * m)) * Real.exp ((kappaTilt * ε / 3) * m) by rw [mul_assoc, hadd]]
  have hC_le : 2 * C_win * Real.exp (-(kappaTilt * ε * m)) ≤
      2 * C_win * Real.exp (-(kappaTilt * ε * m)) * Real.exp ((kappaTilt * ε / 3) * m) := by
    nlinarith [mul_pos C_win_pos (Real.exp_pos (-(kappaTilt * ε * m)))]
  have habsorb : 3 * C_win * Real.exp (-(kappaTilt * ε * m)) * Real.exp ((kappaTilt * ε / 3) * m) ≤
      Real.exp (-(kappaTilt * ε * m / 2)) := by
    have hbig : 3 * C_win ≤ Real.exp ((kappaTilt * ε / 6) * m) := by
      have hm2 : (3 * C_win + 1) / (kappaTilt * ε / 6) ≤ m := le_trans (le_max_right _ _) hm
      have h1 : 3 * C_win + 1 ≤ (kappaTilt * ε / 6) * m := by
        have := (div_le_iff₀ (by positivity : 0 < kappaTilt * ε / 6)).mp hm2; linarith
      linarith [Real.add_one_le_exp ((kappaTilt * ε / 6) * m)]
    have hmul := mul_le_mul_of_nonneg_right hbig
      (mul_nonneg (Real.exp_pos (-(kappaTilt * ε * m))).le (Real.exp_pos ((kappaTilt * ε / 3) * m)).le)
    have hrhs_eq : Real.exp ((kappaTilt * ε / 6) * m) *
        (Real.exp (-(kappaTilt * ε * m)) * Real.exp ((kappaTilt * ε / 3) * m)) =
        Real.exp (-(kappaTilt * ε * m / 2)) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    linarith
  linarith

end HermiteBeyondPiSq
