module

public import HermiteBeyondPiSqLean.TiltedLowEnergy

@[expose] public section

/-!
# Section 16: The Strict Contradiction — Headline Theorem (C)

Combines:
- `exists_hermiteEqualitySeq` (Section 10, eq. (52)),
- `tilted_primal_bound` (Section 13, eq. (74)),
- `tilted_high_energy_bound` (Section 14, eq. (75)),
- `tilted_low_energy_pos` (Section 15, eq. (76)),
- `tilted_zero_lower` (Section 15.2, eq. (82))

to prove:
- **`thm_C : Thm_C`**: `limsup_{n → ∞} γ_n / n < 1 / π²`.
- **`thm_C_eventually : Thm_C_eventually`**: `∃ δ > 0, ∀ᶠ n, γ_n ≤ (1 / π² - δ) n`.
-/

noncomputable section

open Set Filter MeasureTheory Topology
open scoped Real

namespace HermiteBeyondPiSq

/-- **HEADLINE THEOREM (C)** (eq. (85) / `thm:lattice`):
`limsup_{n → ∞} γ_n / n < 1 / π²`. -/
theorem thm_C : Thm_C := by
  by_contra hnot
  rcases exists_hermiteEqualitySeq hnot with ⟨S⟩
  rcases tilted_primal_bound with ⟨ε_primal, hεpr_pos, hεpr_max, hprimal⟩
  rcases tilted_high_energy_bound with ⟨ε_high, hεhi_pos, _, hhigh⟩
  rcases tilted_low_energy_pos with ⟨ε_low, hεlo_pos, _, hlow⟩
  rcases tilted_zero_lower with ⟨ε_zero, hεz_pos, _, hzero⟩
  -- Fix ONE small `ε > 0` satisfying all 6 parameter constraints simultaneously!
  let ε_kap : ℝ := kappaTilt / (2 * (1 / 2 + 2 * tauTilt))
  let ε_cut : ℝ := (pCrit / 2) ^ (4 / 3 : ℝ)
  have hεkap_pos : 0 < ε_kap := div_pos kappaTilt_pos (by linarith [tauTilt_pos])
  have hεcut_pos : 0 < ε_cut := Real.rpow_pos_of_pos (half_pos pCrit_pos) _
  let ε : ℝ := min (min (min ε_primal ε_high) (min ε_low ε_zero)) (min ε_kap ε_cut)
  have hε0 : 0 < ε := lt_min (lt_min (lt_min hεpr_pos hεhi_pos) (lt_min hεlo_pos hεz_pos)) (lt_min hεkap_pos hεcut_pos)
  have hε_pr : ε ≤ ε_primal := ((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_left _ _)
  have hε_hi : ε ≤ ε_high := ((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_right _ _)
  have hε_lo : ε ≤ ε_low := ((min_le_left _ _).trans (min_le_right _ _)).trans (min_le_left _ _)
  have hε_z : ε ≤ ε_zero := ((min_le_left _ _).trans (min_le_right _ _)).trans (min_le_right _ _)
  have hε_kap : ε ≤ ε_kap := (min_le_right _ _).trans (min_le_left _ _)
  have hε_cut : ε ≤ ε_cut := (min_le_right _ _).trans (min_le_right _ _)
  have hε_max : ε ≤ epsMax := hε_pr.trans hεpr_max
  have hx_pos : 0 < xCutoff ε := lt_of_lt_of_le (half_pos pCrit_pos) (xCutoff_ge_half_pCrit hε0.le hε_cut)
  -- Check `(1/2 + 2τ) ε² ≤ κ ε / 2`:
  have hkap_dom : (1 / 2 + 2 * tauTilt) * ε ^ 2 ≤ kappaTilt * ε / 2 := by
    have h1 : ε * (2 * (1 / 2 + 2 * tauTilt)) ≤ kappaTilt :=
      (le_div_iff₀ (by linarith [tauTilt_pos])).mp hε_kap
    have h2 := mul_le_mul_of_nonneg_left h1 hε0.le
    linarith
  -- Specialize all 4 bounds at this fixed `ε > 0`:
  rcases hprimal ε hε0 hε_pr with ⟨δ_q, M_primal, hδq_pos, _, hprimal_k⟩
  rcases hhigh ε hε0 hε_hi with ⟨M_high, _, hhigh_k⟩
  rcases hlow ε hε0 hε_lo with ⟨M_low, _, hlow_k⟩
  rcases hzero ε hε0 hε_z with ⟨M_zero, _, hzero_k⟩
  -- Pick `k` sufficiently large along `S`:
  let M_all : ℝ := max (max (max M_primal M_high) (max M_low M_zero)) (2 / (tauTilt * ε ^ 2) + 1)
  have hm_top : Tendsto (fun k : ℕ => (S.n k : ℝ) / 2) atTop atTop := by
    have hcast : Tendsto (fun k : ℕ => (S.n k : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp S.hn_top
    simpa only [div_eq_mul_inv] using hcast.atTop_mul_const (by norm_num : (0 : ℝ) < (2 : ℝ)⁻¹)
  have hev_m : ∀ᶠ k : ℕ in atTop, M_all ≤ (S.n k : ℝ) / 2 := hm_top.eventually_ge_atTop M_all
  have hev_q : ∀ᶠ k : ℕ in atTop,
      |Real.pi * (lambda1 (S.L k)) ^ 2 / ((S.n k : ℝ) / 2) - pCrit| ≤ δ_q := by
    have h := Metric.tendsto_atTop.mp S.hq_lim δ_q hδq_pos
    rcases h with ⟨K, hK⟩
    exact Filter.eventually_atTop.mpr ⟨K, fun k hk => by simpa [Real.dist_eq] using (hK k hk).le⟩
  have hev_nu0 : ∀ᶠ k : ℕ in atTop,
      -(tauTilt / 2) * ε ^ 2 ≤ Real.log ((covol (S.L k))⁻¹) / ((S.n k : ℝ) / 2) := by
    have hpos : 0 < (tauTilt / 2) * ε ^ 2 := mul_pos (half_pos tauTilt_pos) (sq_pos_of_pos hε0)
    have h := Metric.tendsto_atTop.mp S.hlog_nu0 ((tauTilt / 2) * ε ^ 2) hpos
    rcases h with ⟨K, hK⟩
    exact Filter.eventually_atTop.mpr ⟨K, fun k hk => by
      have h1 := hK k hk
      rw [Real.dist_eq, sub_zero] at h1
      linarith [(abs_lt.mp h1).1]⟩
  rcases (hev_m.and (hev_q.and hev_nu0)).exists with ⟨k, hm_all, hq_cl, hlog_lb⟩
  set m : ℝ := (S.n k : ℝ) / 2
  set P := S.toNormalizedPair k
  have hm_pr : M_primal ≤ m := (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans hm_all
  have hm_hi : M_high ≤ m := (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans hm_all
  have hm_lo : M_low ≤ m := (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_left _ _)).trans hm_all
  have hm_z : M_zero ≤ m := (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_left _ _)).trans hm_all
  have hm_big : 2 / (tauTilt * ε ^ 2) + 1 ≤ m := (le_max_right _ _).trans hm_all
  have hm_pos : 0 < m := by dsimp only [m]; have := S.hn k; positivity
  have hK_int : Integrable (fun x : ℝ => K_tilt m ε x) P.ν :=
    (P.tilted_crossing_bound hε0.le hε_max).1
  -- Lower bound (eq. (83)): `exp(-m (1/2 + τ) ε²) ≤ ∫_{[0, xCutoff ε)} K_{m,ε} dν`:
  have hlow_int : Real.exp (-(m * (1 / 2 + tauTilt) * ε ^ 2)) ≤
      ∫ x in Set.Ico (0 : ℝ) (xCutoff ε), K_tilt m ε x ∂P.ν := by
    have h0_sub : {(0 : ℝ)} ⊆ Set.Ico (0 : ℝ) (xCutoff ε) := by
      intro x hx; rw [Set.mem_singleton_iff] at hx; subst hx; exact ⟨le_rfl, hx_pos⟩
    have hK_nn_Ico : ∀ x ∈ Set.Ico (0 : ℝ) (xCutoff ε), 0 ≤ K_tilt m ε x := fun x hx =>
      (hlow_k m hm_lo x ⟨hx.1, hx.2.le⟩).le
    have hmono := setIntegral_mono_set hK_int.integrableOn
      (by filter_upwards [ae_restrict_mem measurableSet_Ico] with x hx; exact hK_nn_Ico x hx)
      (Eventually.of_forall h0_sub)
    have hsing : (∫ x in {(0 : ℝ)}, K_tilt m ε x ∂P.ν) = P.ν.real {(0 : ℝ)} * K_tilt m ε 0 := by
      have hcongr : (∫ x in {(0 : ℝ)}, K_tilt m ε x ∂P.ν) =
          ∫ _ in {(0 : ℝ)}, K_tilt m ε 0 ∂P.ν :=
        setIntegral_congr_fun (measurableSet_singleton (0 : ℝ)) fun x hx => by
          rw [Set.mem_singleton_iff.mp hx]
      rw [hcongr, setIntegral_const, smul_eq_mul]
    have hnu0_eq : P.ν.real {(0 : ℝ)} = (covol (S.L k))⁻¹ :=
      latticeCrossingPair_nu_zero (S.hn k) (S.hL k)
    have hnu0_lb : Real.exp (-(m * (tauTilt / 2) * ε ^ 2)) ≤ (covol (S.L k))⁻¹ := by
      have hcov_pos : 0 < (covol (S.L k))⁻¹ := inv_pos.mpr (covol_pos (S.hL k))
      rw [← Real.exp_log hcov_pos]
      refine Real.exp_le_exp.mpr ?_
      have h1 := (le_div_iff₀ hm_pos).mp hlog_lb
      linarith
    have hK0_lb : Real.exp (-(m * (1 / 2 + tauTilt / 2) * ε ^ 2)) ≤ K_tilt m ε 0 := hzero_k m hm_z
    calc Real.exp (-(m * (1 / 2 + tauTilt) * ε ^ 2))
        = Real.exp (-(m * (tauTilt / 2) * ε ^ 2)) * Real.exp (-(m * (1 / 2 + tauTilt / 2) * ε ^ 2)) := by
            rw [← Real.exp_add]; congr 1; ring
      _ ≤ (covol (S.L k))⁻¹ * K_tilt m ε 0 :=
            mul_le_mul hnu0_lb hK0_lb (Real.exp_pos _).le (inv_pos.mpr (covol_pos (S.hL k))).le
      _ = ∫ x in {(0 : ℝ)}, K_tilt m ε x ∂P.ν := by rw [hsing, hnu0_eq]
      _ ≤ ∫ x in Set.Ico (0 : ℝ) (xCutoff ε), K_tilt m ε x ∂P.ν := hmono
  -- Upper bound (eq. (84)): `∫_{[0, xCutoff ε)} K_{m,ε} dν ≤ 2 exp(-m (1/2 + 2τ) ε²)`:
  have hupp_int : (∫ x in Set.Ico (0 : ℝ) (xCutoff ε), K_tilt m ε x ∂P.ν) ≤
      2 * Real.exp (-(m * (1 / 2 + 2 * tauTilt) * ε ^ 2)) := by
    have hsplit : (∫ x : ℝ, K_tilt m ε x ∂P.ν) =
        (∫ x in Set.Ico (0 : ℝ) (xCutoff ε), K_tilt m ε x ∂P.ν) +
        (∫ x in Set.Ici (xCutoff ε), K_tilt m ε x ∂P.ν) := by
      have hunion : Set.Ici (0 : ℝ) = Set.Ico (0 : ℝ) (xCutoff ε) ∪ Set.Ici (xCutoff ε) := by
        ext x; simp only [Set.mem_Ici, Set.mem_union, Set.mem_Ico]
        constructor
        · intro hx; by_cases hlt : x < xCutoff ε
          · exact Or.inl ⟨hx, hlt⟩
          · exact Or.inr (le_of_not_gt hlt)
        · rintro (⟨h1, _⟩ | h2)
          · exact h1
          · linarith
      have hdisj : Disjoint (Set.Ico (0 : ℝ) (xCutoff ε)) (Set.Ici (xCutoff ε)) :=
        Set.disjoint_left.mpr fun _ h1 h2 => not_lt.mpr h2 h1.2
      have hIci_eq : (∫ x : ℝ, K_tilt m ε x ∂P.ν) = ∫ x in Set.Ici (0 : ℝ), K_tilt m ε x ∂P.ν := by
        symm
        refine setIntegral_eq_integral_of_ae_compl_eq_zero ?_
        filter_upwards [P.toCrossingPair.ae_nonneg_ν] with x hx hxc
        exact False.elim (hxc hx)
      rw [hIci_eq, hunion, setIntegral_union hdisj measurableSet_Ici hK_int.integrableOn hK_int.integrableOn]
    have h1 : |∫ x : ℝ, K_tilt m ε x ∂P.ν| ≤ Real.exp (-(m * (1 / 2 + 2 * tauTilt) * ε ^ 2)) :=
      hprimal_k (S.hn k) (S.hL k) (S.hnorm k) hm_pr hq_cl
    have h2 : (∫ x in Set.Ici (xCutoff ε), |K_tilt m ε x| ∂P.ν) ≤ Real.exp (-(kappaTilt * ε * m / 2)) :=
      hhigh_k P hm_hi
    have h2' : Real.exp (-(kappaTilt * ε * m / 2)) ≤ Real.exp (-(m * (1 / 2 + 2 * tauTilt) * ε ^ 2)) := by
      refine Real.exp_le_exp.mpr ?_
      have := mul_le_mul_of_nonneg_left hkap_dom hm_pos.le
      linarith
    have h3 : |∫ x in Set.Ici (xCutoff ε), K_tilt m ε x ∂P.ν| ≤
        ∫ x in Set.Ici (xCutoff ε), |K_tilt m ε x| ∂P.ν :=
      abs_integral_le_integral_abs
    linarith [(abs_le.mp h1).2, (abs_le.mp h3).1]
  -- Contradiction: `exp(m τ ε²) ≤ 2 < 3 ≤ 1 + m τ ε² ≤ exp(m τ ε²)`!
  have hcomb := hlow_int.trans hupp_int
  have hmul := mul_le_mul_of_nonneg_right hcomb (Real.exp_pos (m * (1 / 2 + 2 * tauTilt) * ε ^ 2)).le
  conv_lhs at hmul => rw [← Real.exp_add]
  conv_rhs at hmul => rw [mul_assoc, ← Real.exp_add]
  have hexp_lhs : -(m * (1 / 2 + tauTilt) * ε ^ 2) + m * (1 / 2 + 2 * tauTilt) * ε ^ 2 = m * tauTilt * ε ^ 2 := by ring
  have hexp_rhs : -(m * (1 / 2 + 2 * tauTilt) * ε ^ 2) + m * (1 / 2 + 2 * tauTilt) * ε ^ 2 = 0 := by ring
  rw [hexp_lhs, hexp_rhs, Real.exp_zero, mul_one] at hmul
  have hbig : 2 < Real.exp (m * tauTilt * ε ^ 2) := by
    have htau_eps : 0 < tauTilt * ε ^ 2 := mul_pos tauTilt_pos (sq_pos_of_pos hε0)
    have h1 : 2 + tauTilt * ε ^ 2 ≤ m * (tauTilt * ε ^ 2) := by
      have h := mul_le_mul_of_nonneg_right hm_big htau_eps.le
      have hrew : (2 / (tauTilt * ε ^ 2) + 1) * (tauTilt * ε ^ 2) = 2 + tauTilt * ε ^ 2 := by
        rw [add_mul, div_mul_cancel₀ _ htau_eps.ne', one_mul]
      linarith
    linarith [Real.add_one_le_exp (m * tauTilt * ε ^ 2)]
  linarith

/-- **HEADLINE THEOREM (C) (eventual strict saving form)**:
`∃ δ > 0, ∀ᶠ n, γ_n ≤ (1 / π² - δ) n`. -/
theorem thm_C_eventually : Thm_C_eventually := by
  have hlt : limsup (fun n : ℕ => hermiteConst n / (n : ℝ)) atTop < 1 / Real.pi ^ 2 := thm_C
  let δ : ℝ := (1 / Real.pi ^ 2 - limsup (fun n : ℕ => hermiteConst n / (n : ℝ)) atTop) / 2
  have hδ : 0 < δ := by dsimp only [δ]; linarith
  have hbdd : Filter.IsBoundedUnder (· ≤ ·) atTop (fun n : ℕ => hermiteConst n / (n : ℝ)) := by
    rcases crossingPair_r_sq_rho_le one_pos with ⟨N₀, hN₀, hcross⟩
    refine ⟨1 / Real.pi ^ 2 + 1, Filter.eventually_map.mpr ?_⟩
    filter_upwards [Filter.eventually_ge_atTop N₀] with n hn
    have hn1 : 1 ≤ n := le_trans hN₀ hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
    rw [div_le_iff₀ hn_pos]; unfold hermiteConst
    refine csSup_le ⟨_, stdLattice n, stdLattice_isFullRank n, rfl⟩ ?_
    rintro _ ⟨L, hL, rfl⟩; rw [← div_le_iff₀ hn_pos]
    have := hcross n hn (lambda1_pos hn1 hL) (inv_pos.mpr (covol_pos hL))
      (latticeCrossingPair hn1 hL) (latticeCrossingPair_nu_zero hn1 hL).ge
    rwa [Real.inv_rpow (covol_pos hL).le, ← div_eq_mul_inv] at this
  have hlt' : limsup (fun n : ℕ => hermiteConst n / (n : ℝ)) atTop < 1 / Real.pi ^ 2 - δ := by
    dsimp only [δ]; linarith
  have hev := Filter.eventually_lt_of_limsup_lt hlt' hbdd
  refine ⟨δ, hδ, ?_⟩
  filter_upwards [hev, Filter.eventually_ge_atTop 1] with n hn_lt hn1
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  exact ((div_lt_iff₀ hn_pos).mp hn_lt).le

end HermiteBeyondPiSq
