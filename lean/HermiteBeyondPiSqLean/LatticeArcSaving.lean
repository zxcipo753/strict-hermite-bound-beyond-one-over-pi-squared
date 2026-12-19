module

public import HermiteBeyondPiSqLean.CohnElkiesCone

@[expose] public section

/-!
# Equality-Sequence Extraction & Lattice Boundary-Arc Saving (Sections 10–11)

Proves:
1. Basic bounds on `hermiteConst n` (`1 ≤ γ_n`, `BddAbove`, non-strict `limsup γ_n / n ≤ 1 / π²`).
2. `exists_hermiteEqualitySeq`: assuming `¬ Thm_C`, extracts a sequence of dimensions `n_k → ∞`
   and normalized full-rank lattices `L_k ⊂ ℝ^{n_k}` (`(latticeCrossingPair hn_k hL_k).supM = 1`)
   with `q_k → p = 2/π` and `log(d_k⁻¹) / m_k → 0` (eq. (52)).
3. `lattice_arc_contract`: three-group disjoint partition of the signed two-point Poisson identity
   yielding the finite-dimensional contraction inequality (eq. (58)).
4. `lattice_arc_saving`: explicit boundary-arc estimates on `arcI = {y : 5/2 ≤ |y| ≤ 3}` yielding
   fixed `η > 0, ε₁ > 0, M_arc` such that `(Re z)^m |f(z)| ≤ exp(-η m)` for `z = Z(1 + ε - iy)`,
   `|ε| ≤ ε₁`, `y ∈ arcI`, `q ≥ 3/5`, `m ≥ M_arc` (eq. (59)).
-/

noncomputable section

open Set Filter MeasureTheory Topology Complex
open scoped Real RealInnerProductSpace

namespace HermiteBeyondPiSq

/-! ### 1. Basic Bounds & Non-Strict Hermite Bound (Section 10) -/

/-- Every full-rank lattice `L ⊂ ℝ^n` satisfies `(λ₁(L))² / covol(L)^(2/n) ≤ (B_CE n 1)^(2/n)`. -/
lemma lattice_hermite_ratio_le {n : ℕ} (hn : 1 ≤ n) {L : Submodule ℤ (Euc n)}
    (hL : IsFullRankLattice L) :
    (lambda1 L) ^ 2 / (covol L) ^ (2 / (n : ℝ)) ≤ (B_CE n 1) ^ (2 / (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hr : 0 < lambda1 L := lambda1_pos hn hL
  have hd : 0 < covol L := covol_pos hL
  have hB1 : (1 : ℝ) ≤ B_CE n 1 := by simpa using B_CE_ge_inv_pow hn one_pos
  have hpow_le : (lambda1 L) ^ n / covol L ≤ B_CE n 1 := by
    have hsep : ∀ v ∈ L, ∀ x ∈ ({(0 : Euc n)} : Finset (Euc n)), ∀ y ∈ ({(0 : Euc n)} : Finset (Euc n)),
        (v ≠ 0 ∨ x ≠ y) → lambda1 L ≤ ‖(v : Euc n) + x - y‖ := by
      intro v hv x hx y hy hdisj
      rw [Finset.mem_singleton.mp hx, Finset.mem_singleton.mp hy] at hdisj ⊢
      have hv0 : v ≠ 0 := hdisj.resolve_right (not_not.mpr rfl)
      simpa using lambda1_le_norm hv hv0
    have hinv_le : (covol L)⁻¹ ≤ B_CE n (lambda1 L) := by
      unfold B_CE
      rcases exists_twoGaussianWitness hn hr with ⟨g₀, _, hg₀⟩
      refine le_csInf ⟨_, g₀, hg₀, rfl⟩ ?_
      rintro _ ⟨g, hg, rfl⟩
      have hbd := ce_periodic_density_bound hL (Finset.singleton_nonempty (0 : Euc n)) hg hsep
      simpa using hbd
    rw [B_CE_one_eq_mul_B_CE hn hr, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left hinv_le (pow_nonneg hr.le n)
  have hrpow := Real.rpow_le_rpow (by positivity) hpow_le (show 0 ≤ 2 / (n : ℝ) by positivity)
  have hlhs : ((lambda1 L) ^ n / covol L) ^ (2 / (n : ℝ)) =
      (lambda1 L) ^ 2 / (covol L) ^ (2 / (n : ℝ)) := by
    rw [Real.div_rpow (pow_nonneg hr.le n) hd.le, ← Real.rpow_natCast,
      ← Real.rpow_mul hr.le, mul_div_cancel₀ _ hn_pos.ne', Real.rpow_two]
  rwa [hlhs] at hrpow

lemma hermiteConst_bddAbove {n : ℕ} (hn : 1 ≤ n) :
    BddAbove {c : ℝ | ∃ (L : Submodule ℤ (Euc n)), IsFullRankLattice L ∧
      c = (lambda1 L) ^ 2 / (covol L) ^ (2 / (n : ℝ))} :=
  ⟨(B_CE n 1) ^ (2 / (n : ℝ)), by rintro _ ⟨L, hL, rfl⟩; exact lattice_hermite_ratio_le hn hL⟩

lemma hermiteConst_ge_one {n : ℕ} (hn : 1 ≤ n) : 1 ≤ hermiteConst n := by
  unfold hermiteConst
  refine le_trans ?_ (le_csSup (hermiteConst_bddAbove hn) ⟨stdLattice n, stdLattice_isFullRank n, rfl⟩)
  rw [lambda1_stdLattice hn, covol_stdLattice, one_pow, Real.one_rpow, div_one]

/-- Non-strict Hermite constant upper bound (Section 10): `limsup_{n → ∞} γ_n / n ≤ 1 / π²`. -/
lemma hermiteConst_div_n_limsup_le :
    limsup (fun n : ℕ => hermiteConst n / (n : ℝ)) atTop ≤ 1 / Real.pi ^ 2 := by
  have hcob : Filter.IsCoboundedUnder (· ≤ ·) atTop (fun n : ℕ => hermiteConst n / (n : ℝ)) := by
    refine Filter.isCoboundedUnder_le_of_eventually_le atTop (x := 0) ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    exact div_nonneg (le_trans zero_le_one (hermiteConst_ge_one hn)) (Nat.cast_nonneg n)
  have hev : ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop, hermiteConst n / (n : ℝ) ≤ 1 / Real.pi ^ 2 + δ := by
    intro δ hδ
    rcases crossingPair_r_sq_rho_le hδ with ⟨N₀, hN₀, hcross⟩
    filter_upwards [Filter.eventually_ge_atTop N₀] with n hn
    have hn1 : 1 ≤ n := le_trans hN₀ hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
    rw [div_le_iff₀ hn_pos]
    unfold hermiteConst
    refine csSup_le ⟨_, stdLattice n, stdLattice_isFullRank n, rfl⟩ ?_
    rintro _ ⟨L, hL, rfl⟩
    rw [← div_le_iff₀ hn_pos]
    have hr : 0 < lambda1 L := lambda1_pos hn1 hL
    have hd : 0 < covol L := covol_pos hL
    let P := latticeCrossingPair hn1 hL
    have hρ : 0 < (covol L)⁻¹ := inv_pos.mpr hd
    have hρ_le : (covol L)⁻¹ ≤ P.ν.real {(0 : ℝ)} := (latticeCrossingPair_nu_zero hn1 hL).ge
    have hbd := hcross n hn hr hρ P hρ_le
    rwa [Real.inv_rpow hd.le, ← div_eq_mul_inv] at hbd
  by_contra hgt; push Not at hgt
  let δ := (limsup (fun n : ℕ => hermiteConst n / (n : ℝ)) atTop - 1 / Real.pi ^ 2) / 2
  have hδ : 0 < δ := by dsimp only [δ]; linarith
  have hle := Filter.limsup_le_of_le hcob (hev δ hδ)
  dsimp only [δ] at hle; linarith

/-! ### 2. Scaling & Normalization of `latticeCrossingPair`, and Equality-Sequence Extraction (eq. (52)) -/

/-- Rescaling a lattice `L` by `s > 0` scales the `supM` of `latticeCrossingPair` by `s^(-n)`. -/
lemma latticeCrossingPair_scale_supM {n : ℕ} (hn : 1 ≤ n) {L : Submodule ℤ (Euc n)}
    (hL : IsFullRankLattice L) {s : ℝ} (hs : 0 < s) :
    (latticeCrossingPair hn (scaleLattice_isFullRank hL hs.ne')).supM =
      s ^ (-(n : ℝ)) * (latticeCrossingPair hn hL).supM := by
  let m : ℝ := (n : ℝ) / 2
  have hm : 0 < m := by dsimp only [m]; positivity
  let Ls := scaleLattice s L
  have hLs : IsFullRankLattice Ls := scaleLattice_isFullRank hL hs.ne'
  let P := latticeCrossingPair hn hL
  let Ps := latticeCrossingPair hn hLs
  -- Relate `laplaceReal m Ps.μ t = laplaceReal m P.μ (s^2 * t)` for all `t > 0`!
  have hlap_eq : ∀ t : ℝ, 0 < t →
      laplaceReal m Ps.μ t = laplaceReal m P.μ (s ^ 2 * t) := by
    intro t ht
    have h1 := latticeCrossingPair_theta_eq hn hLs (z := (t : ℂ)) (by rw [Complex.ofReal_re]; exact ht)
    have h2 := latticeCrossingPair_theta_eq hn hL (z := ((s ^ 2 * t : ℝ) : ℂ))
      (by rw [Complex.ofReal_re]; exact mul_pos (sq_pos_of_pos hs) ht)
    have hre1 : 1 + laplaceReal m Ps.μ t =
        ∑' v : Ls, Real.exp (-Real.pi * t * ‖(v : Euc n)‖ ^ 2) := by
      have hlap_c : laplaceComplex m Ps.μ (t : ℂ) = ((laplaceReal m Ps.μ t : ℝ) : ℂ) :=
        Ps.laplaceComplex_ofReal_μ ht
      have hfn : (fun v : Ls => Complex.exp (-Real.pi * (t : ℂ) * (‖(v : Euc n)‖ ^ 2 : ℂ))) =
          fun v : Ls => ((Real.exp (-Real.pi * t * ‖(v : Euc n)‖ ^ 2) : ℝ) : ℂ) := by
        ext v; rw [Complex.ofReal_exp]; congr 1; push_cast; ring
      change 1 + laplaceComplex m Ps.μ (t : ℂ) = _ at h1
      rw [hlap_c, hfn, ← Complex.ofReal_tsum] at h1
      have := congrArg Complex.re h1
      simpa only [Complex.add_re, Complex.one_re, Complex.ofReal_re] using this
    have hre2 : 1 + laplaceReal m P.μ (s ^ 2 * t) =
        ∑' u : L, Real.exp (-Real.pi * (s ^ 2 * t) * ‖(u : Euc n)‖ ^ 2) := by
      have hlap_c : laplaceComplex m P.μ ((s ^ 2 * t : ℝ) : ℂ) =
          ((laplaceReal m P.μ (s ^ 2 * t) : ℝ) : ℂ) :=
        P.laplaceComplex_ofReal_μ (mul_pos (sq_pos_of_pos hs) ht)
      have hfn : (fun u : L => Complex.exp (-Real.pi * ((s ^ 2 * t : ℝ) : ℂ) * (‖(u : Euc n)‖ ^ 2 : ℂ))) =
          fun u : L => ((Real.exp (-Real.pi * (s ^ 2 * t) * ‖(u : Euc n)‖ ^ 2) : ℝ) : ℂ) := by
        ext u; rw [Complex.ofReal_exp]; congr 1; push_cast; ring
      change 1 + laplaceComplex m P.μ ((s ^ 2 * t : ℝ) : ℂ) = _ at h2
      rw [hlap_c, hfn, ← Complex.ofReal_tsum] at h2
      have := congrArg Complex.re h2
      simpa only [Complex.add_re, Complex.one_re, Complex.ofReal_re] using this
    -- Bijection `L ≃ Ls` via `u ↦ s • u`:
    let eL : L ≃ Ls :=
      { toFun := fun u => ⟨s • (u : Euc n), by
          rw [mem_scaleLattice_iff hs.ne', inv_smul_smul₀ hs.ne']; exact u.2⟩
        invFun := fun v => ⟨s⁻¹ • (v : Euc n), (mem_scaleLattice_iff hs.ne' _).mp v.2⟩
        left_inv := fun u => Subtype.ext (inv_smul_smul₀ hs.ne' _)
        right_inv := fun v => Subtype.ext (smul_inv_smul₀ hs.ne' _) }
    have hsum_eq : (∑' v : Ls, Real.exp (-Real.pi * t * ‖(v : Euc n)‖ ^ 2)) =
        ∑' u : L, Real.exp (-Real.pi * (s ^ 2 * t) * ‖(u : Euc n)‖ ^ 2) := by
      rw [← eL.tsum_eq]
      refine tsum_congr fun u => ?_
      change Real.exp (-Real.pi * t * ‖s • (u : Euc n)‖ ^ 2) = _
      rw [norm_smul, Real.norm_of_nonneg hs.le, mul_pow]
      congr 1; ring
    linarith
  -- Now compare `⨆ t : Set.Ioi 0, t^m * laplaceReal m Ps.μ t`:
  change Ps.supM = s ^ (-(n : ℝ)) * P.supM
  unfold CrossingPair.supM
  have hpow_s : s ^ (-(n : ℝ)) = (s ^ 2) ^ (-m) := by
    dsimp only [m]
    rw [show s ^ 2 = s ^ (2 : ℝ) by rw [Real.rpow_two], ← Real.rpow_mul hs.le]
    congr 1; ring
  have hterm : ∀ t : Set.Ioi (0 : ℝ),
      Ps.R (t : ℝ) = s ^ (-(n : ℝ)) * P.R (s ^ 2 * (t : ℝ)) := fun t => by
    unfold CrossingPair.R
    change (t : ℝ) ^ m * laplaceReal m Ps.μ (t : ℝ) =
      s ^ (-(n : ℝ)) * ((s ^ 2 * (t : ℝ)) ^ m * laplaceReal m P.μ (s ^ 2 * (t : ℝ)))
    rw [hlap_eq t.1 t.2, Real.mul_rpow (sq_nonneg s) t.2.le, hpow_s, ← mul_assoc, ← mul_assoc,
      ← Real.rpow_add (sq_pos_of_pos hs), neg_add_cancel, Real.rpow_zero, one_mul]
  let φ : Set.Ioi (0 : ℝ) ≃ Set.Ioi (0 : ℝ) :=
    { toFun := fun t => ⟨s ^ 2 * t.1, mul_pos (sq_pos_of_pos hs) t.2⟩
      invFun := fun u => ⟨(s ^ 2)⁻¹ * u.1, mul_pos (inv_pos.mpr (sq_pos_of_pos hs)) u.2⟩
      left_inv := fun t => Subtype.ext (by field_simp [hs.ne'])
      right_inv := fun u => Subtype.ext (by field_simp [hs.ne']) }
  have hsn : 0 < s ^ (-(n : ℝ)) := Real.rpow_pos_of_pos hs _
  apply le_antisymm
  · refine ciSup_le fun t => ?_
    rw [hterm t]
    exact mul_le_mul_of_nonneg_left (le_ciSup P.R_bddAbove (φ t)) hsn.le
  · rw [← le_div_iff₀' hsn]
    refine ciSup_le fun u => ?_
    rw [le_div_iff₀' hsn]
    have h1 := le_ciSup Ps.R_bddAbove (φ.symm u)
    rw [hterm (φ.symm u)] at h1
    have hφ : s ^ 2 * (φ.symm u).1 = u.1 := congrArg Subtype.val (φ.apply_symm_apply u)
    rwa [hφ] at h1

/-- Normalized lattice equality sequence contradicting `Thm_C` (Section 10, eq. (52)). -/
structure HermiteEqualitySeq where
  n : ℕ → ℕ
  hn : ∀ k : ℕ, 1 ≤ n k
  hn_top : Tendsto n atTop atTop
  L : ∀ k : ℕ, Submodule ℤ (Euc (n k))
  hL : ∀ k : ℕ, IsFullRankLattice (L k)
  hnorm : ∀ k : ℕ, (latticeCrossingPair (hn k) (hL k)).supM = 1
  hq_lim : Tendsto (fun k : ℕ => Real.pi * (lambda1 (L k)) ^ 2 / ((n k : ℝ) / 2)) atTop (𝓝 pCrit)
  hlog_nu0 : Tendsto (fun k : ℕ => Real.log ((covol (L k))⁻¹) / ((n k : ℝ) / 2)) atTop (𝓝 0)

/-- Every `k` in a `HermiteEqualitySeq` gives a `NormalizedCrossingPair` directly. -/
def HermiteEqualitySeq.toNormalizedPair (S : HermiteEqualitySeq) (k : ℕ) :
    NormalizedCrossingPair ((S.n k : ℝ) / 2)
      (Real.pi * (lambda1 (S.L k)) ^ 2 / ((S.n k : ℝ) / 2)) :=
  { toCrossingPair := latticeCrossingPair (S.hn k) (S.hL k)
    hnorm := S.hnorm k }

/-- If `¬ Thm_C`, then a normalized lattice equality sequence `HermiteEqualitySeq` exists! -/
lemma exists_hermiteEqualitySeq (hnot : ¬ Thm_C) : Nonempty HermiteEqualitySeq := by
  unfold Thm_C at hnot
  push Not at hnot
  have hlimsup_eq : limsup (fun n : ℕ => hermiteConst n / (n : ℝ)) atTop = 1 / Real.pi ^ 2 :=
    le_antisymm hermiteConst_div_n_limsup_le hnot
  have hcob : Filter.IsCoboundedUnder (· ≤ ·) atTop (fun n : ℕ => hermiteConst n / (n : ℝ)) := by
    refine Filter.isCoboundedUnder_le_of_eventually_le atTop (x := 0) ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    exact div_nonneg (le_trans zero_le_one (hermiteConst_ge_one hn)) (Nat.cast_nonneg n)
  -- For every `k : ℕ` and `N : ℕ`, there exists `n ≥ max N 1` with `1 / π² - 1 / (k + 1) < γ_n / n`:
  have hfreq_step : ∀ (k N : ℕ), ∃ n : ℕ, max N 1 ≤ n ∧
      1 / Real.pi ^ 2 - 1 / ((k : ℝ) + 1) < hermiteConst n / (n : ℝ) := by
    intro k N
    have hlt : 1 / Real.pi ^ 2 - 1 / ((k : ℝ) + 1) <
        limsup (fun n : ℕ => hermiteConst n / (n : ℝ)) atTop := by
      rw [hlimsup_eq]
      have hpos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
      linarith
    have hfreq := Filter.frequently_lt_of_lt_limsup hcob hlt
    rcases (hfreq.and_eventually (Filter.eventually_ge_atTop (max N 1))).exists with ⟨n, hgn, hge⟩
    exact ⟨n, hge, hgn⟩
  -- Build strictly increasing `seqRec : ℕ → ℕ` recursively:
  have hex_seq : ∃ seqRec : ℕ → ℕ,
      (∀ k : ℕ, 1 ≤ seqRec k ∧
        1 / Real.pi ^ 2 - 1 / ((k : ℝ) + 1) < hermiteConst (seqRec k) / (seqRec k : ℝ)) ∧
      StrictMono seqRec := by
    let f : ℕ → ℕ :=
      Nat.rec (motive := fun _ => ℕ) (hfreq_step 0 1).choose fun k prev => (hfreq_step (k + 1) (prev + 1)).choose
    refine ⟨f, fun k => ?_, strictMono_nat_of_lt_succ fun k => ?_⟩
    · cases k with
      | zero =>
          exact ⟨le_trans (le_max_right _ _) (hfreq_step 0 1).choose_spec.1,
            (hfreq_step 0 1).choose_spec.2⟩
      | succ k =>
          exact ⟨le_trans (le_max_right _ _) (hfreq_step (k + 1) (f k + 1)).choose_spec.1,
            (hfreq_step (k + 1) (f k + 1)).choose_spec.2⟩
    · have h := (hfreq_step (k + 1) (f k + 1)).choose_spec.1
      exact lt_of_lt_of_le (Nat.lt_succ_self (f k)) (le_trans (le_max_left _ _) h)
  rcases hex_seq with ⟨seqRec, hseq_spec, hseq_strict⟩
  -- For each `k`, choose a unit-covolume full-rank lattice `L_unit k` with `(λ₁)² / n_k > 1/π² - 1/(k+1)`:
  have hex_unit : ∀ k : ℕ, ∃ (Lu : Submodule ℤ (Euc (seqRec k))),
      IsFullRankLattice Lu ∧ covol Lu = 1 ∧
        1 / Real.pi ^ 2 - 1 / ((k : ℝ) + 1) < (lambda1 Lu) ^ 2 / (seqRec k : ℝ) := by
    intro k
    have hn1 : 1 ≤ seqRec k := (hseq_spec k).1
    have hn_pos : (0 : ℝ) < (seqRec k : ℝ) := Nat.cast_pos.mpr hn1
    have hlt_sup : (1 / Real.pi ^ 2 - 1 / ((k : ℝ) + 1)) * (seqRec k : ℝ) < hermiteConst (seqRec k) :=
      (lt_div_iff₀ hn_pos).mp (hseq_spec k).2
    have hne : {c : ℝ | ∃ (L : Submodule ℤ (Euc (seqRec k))), IsFullRankLattice L ∧
        c = (lambda1 L) ^ 2 / (covol L) ^ (2 / (seqRec k : ℝ))}.Nonempty :=
      ⟨_, stdLattice (seqRec k), stdLattice_isFullRank (seqRec k), rfl⟩
    rcases exists_lt_of_lt_csSup hne hlt_sup with ⟨_, ⟨L0, hL0, rfl⟩, hgt⟩
    have hd0 : 0 < covol L0 := covol_pos hL0
    let s : ℝ := (covol L0) ^ (-(1 / (seqRec k : ℝ)))
    have hs : 0 < s := Real.rpow_pos_of_pos hd0 _
    let Lu := scaleLattice s L0
    have hLu : IsFullRankLattice Lu := scaleLattice_isFullRank hL0 hs.ne'
    have hcov_u : covol Lu = 1 := by
      dsimp only [Lu]
      rw [covol_scaleLattice hL0 hs, show s ^ seqRec k = (covol L0)⁻¹ by
        dsimp only [s]
        rw [← Real.rpow_natCast, ← Real.rpow_mul hd0.le, show -(1 / (seqRec k : ℝ)) * (seqRec k : ℝ) = -1 by
          field_simp [hn_pos.ne'], Real.rpow_neg_one], inv_mul_cancel₀ hd0.ne']
    have hlam_u : (lambda1 Lu) ^ 2 = (lambda1 L0) ^ 2 / (covol L0) ^ (2 / (seqRec k : ℝ)) := by
      dsimp only [Lu]
      rw [lambda1_scaleLattice hn1 hL0 hs, mul_pow, show s ^ 2 = ((covol L0) ^ (2 / (seqRec k : ℝ)))⁻¹ by
        dsimp only [s]
        rw [← Real.rpow_two, ← Real.rpow_mul hd0.le, ← Real.rpow_neg hd0.le]
        congr 1; ring, div_eq_mul_inv, mul_comm]
      rw [div_eq_mul_inv]
    refine ⟨Lu, hLu, hcov_u, ?_⟩
    rw [hlam_u, lt_div_iff₀ hn_pos]
    exact hgt
  choose Lu hLu hLu_cov hLu_gt using hex_unit
  -- Scale each `Lu k` by `M_k ^ (1 / n_k)` to normalize `supM = 1`!
  let M : ℕ → ℝ := fun k => (latticeCrossingPair (hseq_spec k).1 (hLu k)).supM
  have hM_ge1 : ∀ k : ℕ, 1 ≤ M k := fun k => by
    have h1 := (latticeCrossingPair (hseq_spec k).1 (hLu k)).ν_zero_le_supM
    rwa [latticeCrossingPair_nu_zero (hseq_spec k).1 (hLu k), hLu_cov k, inv_one] at h1
  have hM_pos : ∀ k : ℕ, 0 < M k := fun k => lt_of_lt_of_le one_pos (hM_ge1 k)
  let Lnorm : ∀ k : ℕ, Submodule ℤ (Euc (seqRec k)) :=
    fun k => scaleLattice ((M k) ^ (1 / (seqRec k : ℝ))) (Lu k)
  have hLnorm : ∀ k : ℕ, IsFullRankLattice (Lnorm k) := fun k =>
    scaleLattice_isFullRank (hLu k) (Real.rpow_pos_of_pos (hM_pos k) _).ne'
  have hLnorm_cov : ∀ k : ℕ, covol (Lnorm k) = M k := fun k => by
    have hn_pos : (0 : ℝ) < (seqRec k : ℝ) := Nat.cast_pos.mpr (hseq_spec k).1
    dsimp only [Lnorm]
    rw [covol_scaleLattice (hLu k) (Real.rpow_pos_of_pos (hM_pos k) _), hLu_cov k, mul_one,
      ← Real.rpow_natCast, ← Real.rpow_mul (hM_pos k).le, one_div_mul_cancel hn_pos.ne', Real.rpow_one]
  have hLnorm_supM : ∀ k : ℕ, (latticeCrossingPair (hseq_spec k).1 (hLnorm k)).supM = 1 := fun k => by
    have hn_pos : (0 : ℝ) < (seqRec k : ℝ) := Nat.cast_pos.mpr (hseq_spec k).1
    dsimp only [Lnorm]
    rw [latticeCrossingPair_scale_supM (hseq_spec k).1 (hLu k) (Real.rpow_pos_of_pos (hM_pos k) _),
      ← Real.rpow_mul (hM_pos k).le, show (1 / (seqRec k : ℝ)) * -(seqRec k : ℝ) = -1 by
        field_simp [hn_pos.ne'], Real.rpow_neg_one]
    exact inv_mul_cancel₀ (hM_pos k).ne'
  -- Compute `q_orig k → pCrit` and squeeze `q_k = M_k^(1/m_k) * q_orig k → pCrit` via Proposition 1!
  let q_orig : ℕ → ℝ := fun k => Real.pi * (lambda1 (Lu k)) ^ 2 / ((seqRec k : ℝ) / 2)
  let q_norm : ℕ → ℝ := fun k => Real.pi * (lambda1 (Lnorm k)) ^ 2 / ((seqRec k : ℝ) / 2)
  have hq_rel : ∀ k : ℕ, q_norm k = (M k) ^ (1 / ((seqRec k : ℝ) / 2)) * q_orig k := fun k => by
    have hn_pos : (0 : ℝ) < (seqRec k : ℝ) := Nat.cast_pos.mpr (hseq_spec k).1
    dsimp only [q_norm, q_orig, Lnorm]
    rw [lambda1_scaleLattice (hseq_spec k).1 (hLu k) (Real.rpow_pos_of_pos (hM_pos k) _), mul_pow,
      ← Real.rpow_two, ← Real.rpow_mul (hM_pos k).le,
      show 1 / (seqRec k : ℝ) * 2 = 1 / ((seqRec k : ℝ) / 2) by field_simp [hn_pos.ne']]
    ring
  have hq_ge : ∀ k : ℕ, q_orig k ≤ q_norm k := fun k => by
    rw [hq_rel k]
    have hpow : (1 : ℝ) ≤ (M k) ^ (1 / ((seqRec k : ℝ) / 2)) :=
      Real.one_le_rpow (hM_ge1 k) (by have : (0 : ℝ) < (seqRec k : ℝ) := Nat.cast_pos.mpr (hseq_spec k).1; positivity)
    have hq0_nn : 0 ≤ q_orig k := by
      have : (0 : ℝ) < (seqRec k : ℝ) := Nat.cast_pos.mpr (hseq_spec k).1
      dsimp only [q_orig]; positivity
    nlinarith
  have hq_orig_lim : Tendsto q_orig atTop (𝓝 pCrit) := by
    -- Lower bound: `q_orig k = 2π * ((λ₁(Lu k))^2 / n_k) > 2π * (1/π² - 1/(k+1)) → 2/π = pCrit`.
    -- Upper bound: `q_orig k ≤ 2π * (γ_{n_k} / n_k)` with `limsup ≤ 2π * (1/π²) = pCrit`.
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hδ : 0 < ε / (2 * Real.pi) := div_pos hε (by positivity)
    -- Eventual upper bound `γ_n / n < 1/π² + ε/(2π)` from `hermiteConst_div_n_limsup_le`:
    have hbdd_γ : Filter.IsBoundedUnder (· ≤ ·) atTop (fun n : ℕ => hermiteConst n / (n : ℝ)) := by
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
    have hev_ub := Filter.eventually_lt_of_limsup_lt
      (lt_of_le_of_lt hermiteConst_div_n_limsup_le (show 1 / Real.pi ^ 2 < 1 / Real.pi ^ 2 + ε / (2 * Real.pi) by linarith))
      hbdd_γ
    rcases Filter.eventually_atTop.mp (hseq_strict.tendsto_atTop.eventually hev_ub) with ⟨K₁, hK₁⟩
    let K₂ : ℕ := Nat.ceil (2 * Real.pi / ε) + 1
    refine ⟨max K₁ K₂, fun k hk => ?_⟩
    have hn1 : 1 ≤ seqRec k := (hseq_spec k).1
    have hn_pos : (0 : ℝ) < (seqRec k : ℝ) := Nat.cast_pos.mpr hn1
    have hq_rew : q_orig k = 2 * Real.pi * ((lambda1 (Lu k)) ^ 2 / (seqRec k : ℝ)) := by
      dsimp only [q_orig]; field_simp [hn_pos.ne']
    have h2pi_p : 2 * Real.pi * (1 / Real.pi ^ 2) = pCrit := by
      unfold pCrit; field_simp [Real.pi_pos.ne']
    have hle_γ : (lambda1 (Lu k)) ^ 2 / (seqRec k : ℝ) ≤ hermiteConst (seqRec k) / (seqRec k : ℝ) := by
      refine div_le_div_of_nonneg_right ?_ hn_pos.le
      unfold hermiteConst
      have hmem := le_csSup (hermiteConst_bddAbove hn1) ⟨Lu k, hLu k, rfl⟩
      rwa [hLu_cov k, Real.one_rpow, div_one] at hmem
    have hub_k : hermiteConst (seqRec k) / (seqRec k : ℝ) < 1 / Real.pi ^ 2 + ε / (2 * Real.pi) :=
      hK₁ k (le_trans (le_max_left _ _) hk)
    have hlo_k : 1 / Real.pi ^ 2 - ε / (2 * Real.pi) < (lambda1 (Lu k)) ^ 2 / (seqRec k : ℝ) := by
      have hk2 : 2 * Real.pi / ε < (k : ℝ) + 1 := by
        have h1 : (K₂ : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr (le_trans (le_max_right _ _) hk)
        have h2 : 2 * Real.pi / ε < (K₂ : ℝ) := by dsimp only [K₂]; push_cast; linarith [Nat.le_ceil (2 * Real.pi / ε)]
        linarith
      have hinv_lt : 1 / ((k : ℝ) + 1) < ε / (2 * Real.pi) := by
        rw [div_lt_div_iff₀ (by positivity) (by positivity), one_mul]
        linarith [(div_lt_iff₀ hε).mp hk2]
      linarith [hLu_gt k]
    rw [Real.dist_eq, hq_rew, ← h2pi_p, abs_lt]
    have hmul_hi : 2 * Real.pi * ((lambda1 (Lu k)) ^ 2 / (seqRec k : ℝ)) <
        2 * Real.pi * (1 / Real.pi ^ 2 + ε / (2 * Real.pi)) :=
      mul_lt_mul_of_pos_left (lt_of_le_of_lt hle_γ hub_k) (by positivity)
    have hmul_lo : 2 * Real.pi * (1 / Real.pi ^ 2 - ε / (2 * Real.pi)) <
        2 * Real.pi * ((lambda1 (Lu k)) ^ 2 / (seqRec k : ℝ)) :=
      mul_lt_mul_of_pos_left hlo_k (by positivity)
    have hc1 : 2 * Real.pi * (1 / Real.pi ^ 2 + ε / (2 * Real.pi)) = 2 * Real.pi * (1 / Real.pi ^ 2) + ε := by
      field_simp [Real.pi_pos.ne']
    have hc2 : 2 * Real.pi * (1 / Real.pi ^ 2 - ε / (2 * Real.pi)) = 2 * Real.pi * (1 / Real.pi ^ 2) - ε := by
      field_simp [Real.pi_pos.ne']
    exact ⟨by linarith, by linarith⟩
  -- Apply `no_normalized_crossing_pair_above_pCrit` to get `q_norm → pCrit`!
  have hq_norm_lim : Tendsto q_norm atTop (𝓝 pCrit) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    rcases no_normalized_crossing_pair_above_pCrit (half_pos hε) with ⟨M₀, hno⟩
    rcases Metric.tendsto_atTop.mp hq_orig_lim (ε / 2) (half_pos hε) with ⟨K₁, hK₁⟩
    have hm_top : Tendsto (fun k : ℕ => (seqRec k : ℝ) / 2) atTop atTop := by
      simpa [div_eq_mul_inv] using
        (tendsto_natCast_atTop_atTop.comp hseq_strict.tendsto_atTop).atTop_mul_const (by norm_num : (0 : ℝ) < 2⁻¹)
    rcases Filter.eventually_atTop.mp (hm_top.eventually_ge_atTop M₀) with ⟨K₂, hK₂⟩
    refine ⟨max K₁ K₂, fun k hk => ?_⟩
    have hm_ge : M₀ ≤ (seqRec k : ℝ) / 2 := hK₂ k (le_trans (le_max_right _ _) hk)
    have hq_ub : q_norm k < pCrit + ε / 2 := by
      by_contra hge; push Not at hge
      exact (hno.2 hm_ge hge).false ⟨latticeCrossingPair (hseq_spec k).1 (hLnorm k), hLnorm_supM k⟩
    have hq0_close : |q_orig k - pCrit| < ε / 2 := by
      simpa [Real.dist_eq] using hK₁ k (le_trans (le_max_left _ _) hk)
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith [(abs_lt.mp hq0_close).1, hq_ge k], by linarith⟩
  -- Deduce `log((covol (Lnorm k))⁻¹) / ((seqRec k)/2) = -log(q_norm k / q_orig k) → 0`!
  have hlog_lim : Tendsto (fun k : ℕ => Real.log ((covol (Lnorm k))⁻¹) / ((seqRec k : ℝ) / 2)) atTop (𝓝 0) := by
    have hrat_lim : Tendsto (fun k : ℕ => q_norm k / q_orig k) atTop (𝓝 (pCrit / pCrit)) :=
      hq_norm_lim.div hq_orig_lim pCrit_pos.ne'
    rw [div_self pCrit_pos.ne'] at hrat_lim
    have hlog_rat : Tendsto (fun k : ℕ => -Real.log (q_norm k / q_orig k)) atTop (𝓝 (-Real.log 1)) :=
      (Real.continuousAt_log one_ne_zero).tendsto.comp hrat_lim |>.neg
    rw [Real.log_one, neg_zero] at hlog_rat
    refine hlog_rat.congr' ?_
    filter_upwards with k
    have hn_pos : (0 : ℝ) < (seqRec k : ℝ) := Nat.cast_pos.mpr (hseq_spec k).1
    have hq0_pos : 0 < q_orig k := by
      dsimp only [q_orig]; have := lambda1_pos (hseq_spec k).1 (hLu k); positivity
    rw [hLnorm_cov k, hq_rel k, mul_div_cancel_right₀ _ hq0_pos.ne',
      Real.log_rpow (hM_pos k), Real.log_inv]
    ring
  exact ⟨⟨seqRec, fun k => (hseq_spec k).1, hseq_strict.tendsto_atTop, Lnorm, hLnorm,
    hLnorm_supM, hq_norm_lim, hlog_lim⟩⟩

/-! ### 3. Three Disjoint Groups & Finite-Dimensional Lattice Contraction (Section 11.2, eq. (58)) -/

/-- Lattice theta function `Θ_L(z) = ∑_{v ∈ L} exp(-π z ‖v‖²)`. -/
def thetaLat {n : ℕ} (L : Submodule ℤ (Euc n)) (z : ℂ) : ℂ :=
  ∑' v : L, Complex.exp (-Real.pi * z * (‖(v : Euc n)‖ ^ 2 : ℂ))

/-- Dual theta density `G_L(t) = d⁻¹ ∑_{w ∈ L*} exp(-π t ‖w‖²)`. -/
def G_dual {n : ℕ} (L : Submodule ℤ (Euc n)) (t : ℝ) : ℝ :=
  (covol L)⁻¹ * ∑' w : dualLattice L, Real.exp (-Real.pi * t * ‖(w : Euc n)‖ ^ 2)

lemma norm_thetaLat_conj {n : ℕ} {L : Submodule ℤ (Euc n)} (hL : IsFullRankLattice L)
    {z : ℂ} (hz : 0 < z.re) :
    ‖thetaLat L (starRingEnd ℂ z)‖ = ‖thetaLat L z‖ := by
  have hsum : Summable (fun v : L => Complex.exp (-Real.pi * z * (‖(v : Euc n)‖ ^ 2 : ℂ))) := by
    refine Summable.of_norm_bounded (summable_exp_neg_mul_norm_sq_lattice hL (mul_pos Real.pi_pos hz) 0) fun v => ?_
    rw [Complex.norm_exp]
    have hre : (-Real.pi * z * (‖(v : Euc n)‖ ^ 2 : ℂ)).re = -(Real.pi * z.re) * ‖(v : Euc n) + 0‖ ^ 2 := by
      simp [mul_re, re_ofReal_sq, im_ofReal_sq, ofReal_re, ofReal_im]
    rw [hre]
  have hconj : thetaLat L (starRingEnd ℂ z) = starRingEnd ℂ (thetaLat L z) := by
    unfold thetaLat
    rw [Complex.conj_tsum]
    refine tsum_congr fun v => ?_
    rw [← Complex.exp_conj]
    congr 1
    simp [map_mul, map_neg, map_pow, Complex.conj_ofReal]
  rw [hconj, Complex.norm_conj]

lemma normalized_lattice_theta_le {n : ℕ} (hn : 1 ≤ n) {L : Submodule ℤ (Euc n)}
    (hL : IsFullRankLattice L) (hnorm : (latticeCrossingPair hn hL).supM = 1)
    {t : ℝ} (ht : 0 < t) :
    t ^ ((n : ℝ) / 2) * ∑' v : L, Real.exp (-Real.pi * t * ‖(v : Euc n)‖ ^ 2) ≤
      1 + t ^ ((n : ℝ) / 2) := by
  let P := latticeCrossingPair hn hL
  have h1 := latticeCrossingPair_theta_eq hn hL (z := (t : ℂ)) (by rw [Complex.ofReal_re]; exact ht)
  have hre : 1 + laplaceReal ((n : ℝ) / 2) P.μ t =
      ∑' v : L, Real.exp (-Real.pi * t * ‖(v : Euc n)‖ ^ 2) := by
    have hlap_c : laplaceComplex ((n : ℝ) / 2) P.μ (t : ℂ) =
        ((laplaceReal ((n : ℝ) / 2) P.μ t : ℝ) : ℂ) := P.laplaceComplex_ofReal_μ ht
    have hfn : (fun v : L => Complex.exp (-Real.pi * (t : ℂ) * (‖(v : Euc n)‖ ^ 2 : ℂ))) =
        fun v : L => ((Real.exp (-Real.pi * t * ‖(v : Euc n)‖ ^ 2) : ℝ) : ℂ) := by
      ext v; rw [Complex.ofReal_exp]; congr 1; push_cast; ring
    change 1 + laplaceComplex ((n : ℝ) / 2) P.μ (t : ℂ) = _ at h1
    rw [hlap_c, hfn, ← Complex.ofReal_tsum] at h1
    have h := congrArg Complex.re h1
    simpa only [Complex.add_re, Complex.one_re, Complex.ofReal_re] using h
  have hbd : t ^ ((n : ℝ) / 2) * laplaceReal ((n : ℝ) / 2) P.μ t ≤ 1 := by
    change P.R t ≤ 1
    rw [← hnorm]
    exact le_ciSup P.R_bddAbove ⟨t, ht⟩
  rw [← hre, mul_add, mul_one]; linarith

lemma normalized_lattice_G_dual_le {n : ℕ} (hn : 1 ≤ n) {L : Submodule ℤ (Euc n)}
    (hL : IsFullRankLattice L) (hnorm : (latticeCrossingPair hn hL).supM = 1)
    {t : ℝ} (ht : 0 < t) :
    G_dual L t ≤ 1 + t ^ (-((n : ℝ) / 2)) := by
  have hpois := lattice_gaussian_poisson_real hL (one_div_pos.mpr ht)
  have hpow : (1 / t) ^ (-((n : ℝ) / 2)) = t ^ ((n : ℝ) / 2) := by
    rw [one_div, Real.inv_rpow ht.le, ← Real.rpow_neg ht.le, neg_neg]
  have hdiv : ∀ w : dualLattice L,
      Real.exp (-Real.pi * ‖(w : Euc n)‖ ^ 2 / (1 / t)) =
        Real.exp (-Real.pi * t * ‖(w : Euc n)‖ ^ 2) := fun w => by
    congr 1; field_simp [ht.ne']
  simp_rw [hpow, hdiv] at hpois
  have hG_eq : G_dual L t = t ^ (-((n : ℝ) / 2)) *
      ∑' v : L, Real.exp (-Real.pi * (1 / t) * ‖(v : Euc n)‖ ^ 2) := by
    unfold G_dual
    rw [hpois]
    have hmul : t ^ (-((n : ℝ) / 2)) * t ^ ((n : ℝ) / 2) = 1 := by
      rw [← Real.rpow_add ht, neg_add_cancel, Real.rpow_zero]
    calc (covol L)⁻¹ * ∑' w : dualLattice L, Real.exp (-Real.pi * t * ‖(w : Euc n)‖ ^ 2)
        = (t ^ (-((n : ℝ) / 2)) * t ^ ((n : ℝ) / 2)) *
          ((covol L)⁻¹ * ∑' w : dualLattice L, Real.exp (-Real.pi * t * ‖(w : Euc n)‖ ^ 2)) := by
            rw [hmul, one_mul]
      _ = t ^ (-((n : ℝ) / 2)) *
          ((covol L)⁻¹ * t ^ ((n : ℝ) / 2) * ∑' w : dualLattice L, Real.exp (-Real.pi * t * ‖(w : Euc n)‖ ^ 2)) := by
            ring
  rw [hG_eq]
  have h1 := normalized_lattice_theta_le hn hL hnorm (one_div_pos.mpr ht)
  have hpow2 : (1 / t) ^ ((n : ℝ) / 2) = t ^ (-((n : ℝ) / 2)) := by
    rw [one_div, Real.inv_rpow ht.le, ← Real.rpow_neg ht.le]
  rwa [hpow2] at h1

/-- **Finite-dimensional lattice contraction inequality (Section 11.2, eq. (58))**:
for any normalized full-rank lattice `L ⊂ ℝ^n` (`n ≥ 1`, `m = n / 2`), `0 < a < 1/2`, `0 < b < 1`,
`1 < λ₀ < 1/(2a)`, and `0 < δ < min (b/2) (1 - b)`:
`a^(2m) |Θ_L(a + ib)|^2 ≤ s^m G_L(λ) + s^m + B₀^(2m) + (1 + s^m) G_L(λ₀) exp(-m q (λ - λ₀) δ^2)`. -/
theorem lattice_arc_contract {n : ℕ} (hn : 1 ≤ n) {L : Submodule ℤ (Euc n)}
    (hL : IsFullRankLattice L) (hnorm : (latticeCrossingPair hn hL).supM = 1)
    {a b lam0 δ : ℝ} (ha0 : 0 < a) (_ha1 : a < 1 / 2) (hb0 : 0 < b) (_hb1 : b < 1)
    (hlam0_gt : 1 < lam0) (hlam0_lt : lam0 < 1 / (2 * a))
    (hδ0 : 0 < δ) (hδ_b : δ < b / 2) (hδ_1 : δ < 1 - b) :
    let m : ℝ := (n : ℝ) / 2
    let s : ℝ := a / 2
    let lam : ℝ := 1 / (2 * a)
    let B0 : ℝ := b + δ
    let r : ℝ := lambda1 L
    let q : ℝ := Real.pi * r ^ 2 / m
    a ^ (2 * m) * ‖thetaLat L ((a : ℂ) + (b : ℂ) * I)‖ ^ 2 ≤
      s ^ m * G_dual L lam + s ^ m + B0 ^ (2 * m) +
        (1 + s ^ m) * G_dual L lam0 * Real.exp (-(m * q * (lam - lam0) * δ ^ 2)) := by
  intro m s lam B0 r q
  have hm : 0 < m := by dsimp only [m]; positivity
  have hs : 0 < s := by dsimp only [s]; positivity
  have hlam : 0 < lam := by dsimp only [lam]; positivity
  have hB0 : 0 < B0 := by dsimp only [B0]; linarith
  have hr : 0 < r := lambda1_pos hn hL
  have hd : 0 < covol L := covol_pos hL
  let T : L × dualLattice L → ℝ := fun p =>
    Real.exp (-Real.pi * a * ‖(p.1 : Euc n)‖ ^ 2 / 2 -
      Real.pi * ‖(p.2 : Euc n) - b • (p.1 : Euc n)‖ ^ 2 / (2 * a))
  have hT_nn : ∀ p, 0 ≤ T p := fun _ => (Real.exp_pos _).le
  -- Step 1: Apply `lattice_two_point_identity` and triangle inequality:
  have htwo := lattice_two_point_identity hL ha0 b
  have hT_sum : Summable T := htwo.1
  have hnorm_le : a ^ (2 * m) * ‖thetaLat L ((a : ℂ) + (b : ℂ) * I)‖ ^ 2 ≤
      (s ^ m / covol L) * ∑' p : L × dualLattice L, T p := by
    have hpref : a ^ (2 * m) * ((2 * a) ^ (-m) / covol L) = s ^ m / covol L := by
      dsimp only [s]
      have hpow : a ^ (2 * m) * (2 * a) ^ (-m) = (a / 2) ^ m := by
        rw [Real.mul_rpow two_pos.le ha0.le, Real.div_rpow ha0.le two_pos.le,
          Real.rpow_neg two_pos.le, div_eq_mul_inv]
        have ha_add : a ^ (2 * m) * a ^ (-m) = a ^ m := by
          rw [← Real.rpow_add ha0]; congr 1; ring
        calc a ^ (2 * m) * ((2 ^ m)⁻¹ * a ^ (-m)) = (a ^ (2 * m) * a ^ (-m)) * (2 ^ m)⁻¹ := by ring
          _ = a ^ m * (2 ^ m)⁻¹ := by rw [ha_add]
      rw [← mul_div_assoc, hpow]
    have htsum_abs : ∑' p : L × dualLattice L,
        ((-1 : ℝ) ^ (dualPairingInt p.1 p.2)) * T p ≤ ∑' p : L × dualLattice L, T p := by
      refine Summable.tsum_le_tsum (fun p => ?_) ?_ hT_sum
      · have habs : |(-1 : ℝ) ^ (dualPairingInt p.1 p.2)| = 1 := by
          rw [abs_zpow, abs_neg, abs_one, one_zpow]
        have hle1 : (-1 : ℝ) ^ (dualPairingInt p.1 p.2) ≤ 1 := (le_abs_self _).trans habs.le
        nlinarith [hT_nn p]
      · refine Summable.of_norm_bounded hT_sum fun p => ?_
        rw [Real.norm_eq_abs, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul,
          abs_of_nonneg (hT_nn p)]
    have htheta_eq : ‖thetaLat L ((a : ℂ) + (b : ℂ) * I)‖ ^ 2 =
        ((2 * a) ^ (-m) / covol L) * ∑' p : L × dualLattice L, ((-1 : ℝ) ^ (dualPairingInt p.1 p.2)) * T p :=
      htwo.2
    rw [htheta_eq, ← mul_assoc, hpref]
    exact mul_le_mul_of_nonneg_left htsum_abs (by positivity)
  -- Step 2: Partition `L × dualLattice L` into three disjoint groups:
  classical
  let g1 : L × dualLattice L → ℝ := fun p => if (p.1 : Euc n) = 0 then T p else 0
  let g2 : L × dualLattice L → ℝ := fun p =>
    if (p.1 : Euc n) ≠ 0 ∧ ‖(p.2 : Euc n) - b • (p.1 : Euc n)‖ < δ * r then T p else 0
  let g3 : L × dualLattice L → ℝ := fun p =>
    if (p.1 : Euc n) ≠ 0 ∧ δ * r ≤ ‖(p.2 : Euc n) - b • (p.1 : Euc n)‖ then T p else 0
  have hpart : ∀ p, T p = g1 p + g2 p + g3 p := fun p => by
    dsimp only [g1, g2, g3]
    by_cases hv : (p.1 : Euc n) = 0
    · simp [hv]
    · by_cases hlt : ‖(p.2 : Euc n) - b • (p.1 : Euc n)‖ < δ * r
      · simp [hv, hlt, not_le.mpr hlt]
      · simp [hv, hlt, le_of_not_gt hlt]
  have hg1_sum : Summable g1 := Summable.of_nonneg_of_le
    (fun p => by dsimp only [g1]; split_ifs <;> [exact hT_nn p; exact le_rfl])
    (fun p => by dsimp only [g1]; split_ifs <;> [exact le_rfl; exact hT_nn p]) hT_sum
  have hg2_sum : Summable g2 := Summable.of_nonneg_of_le
    (fun p => by dsimp only [g2]; split_ifs <;> [exact hT_nn p; exact le_rfl])
    (fun p => by dsimp only [g2]; split_ifs <;> [exact le_rfl; exact hT_nn p]) hT_sum
  have hg3_sum : Summable g3 := Summable.of_nonneg_of_le
    (fun p => by dsimp only [g3]; split_ifs <;> [exact hT_nn p; exact le_rfl])
    (fun p => by dsimp only [g3]; split_ifs <;> [exact le_rfl; exact hT_nn p]) hT_sum
  have hsplit : ∑' p, T p = (∑' p, g1 p) + (∑' p, g2 p) + (∑' p, g3 p) := by
    simp_rw [hpart]
    rw [(hg1_sum.add hg2_sum).tsum_add hg3_sum, hg1_sum.tsum_add hg2_sum]
  -- Group I (`v = 0`): `(s^m / d) ∑ g1 = s^m * G_dual L lam`!
  have hG1 : (s ^ m / covol L) * ∑' p, g1 p = s ^ m * G_dual L lam := by
    have htsum1 : ∑' p : L × dualLattice L, g1 p =
        ∑' w : dualLattice L, Real.exp (-Real.pi * lam * ‖(w : Euc n)‖ ^ 2) := by
      rw [hg1_sum.tsum_prod, tsum_eq_single (0 : L)]
      · refine tsum_congr fun w => ?_
        simp only [g1, ZeroMemClass.coe_zero, ↓reduceIte, T, norm_zero, zero_pow two_ne_zero,
          mul_zero, zero_div, zero_sub, smul_zero, sub_zero, lam]
        congr 1; field_simp [ha0.ne']
      · intro v hv
        simp [g1, hv]
    rw [htsum1]; unfold G_dual; ring
  -- Group II (`v ≠ 0`, `‖w - b • v‖ < δ * r`): `(s^m / d) ∑ g2 ≤ s^m + B0^(2m)`!
  have hG2 : (s ^ m / covol L) * ∑' p, g2 p ≤ s ^ m + B0 ^ (2 * m) := by
    -- Sum over `w : dualLattice L` first: for each `w`, at most ONE `v : L` contributes!
    have hswap : ∑' p : L × dualLattice L, g2 p = ∑' w : dualLattice L, ∑' v : L, g2 (v, w) := by
      rw [← (Equiv.prodComm (dualLattice L) L).tsum_eq]
      exact hg2_sum.prod_symm.tsum_prod
    have hinner_w : ∀ w : dualLattice L,
        ∑' v : L, g2 (v, w) ≤ Real.exp (-Real.pi * (s / B0 ^ 2) * ‖(w : Euc n)‖ ^ 2) := by
      intro w
      by_cases hex : ∃ v : L, (v : Euc n) ≠ 0 ∧ ‖(w : Euc n) - b • (v : Euc n)‖ < δ * r
      · rcases hex with ⟨v0, hv0_ne, hv0_lt⟩
        have huniq : ∀ v : L, v ≠ v0 → g2 (v, w) = 0 := by
          intro v hv_ne
          dsimp only [g2]
          refine ite_eq_right_iff.mpr ?_
          rintro ⟨_, hv_lt⟩
          exfalso
          have hdiff_mem : (v : Euc n) - (v0 : Euc n) ∈ L := L.sub_mem v.2 v0.2
          have hdiff_ne : (v : Euc n) - (v0 : Euc n) ≠ 0 := sub_ne_zero.mpr (fun h => hv_ne (Subtype.ext h))
          have hnorm_diff : r ≤ ‖(v : Euc n) - (v0 : Euc n)‖ := lambda1_le_norm hdiff_mem hdiff_ne
          have htri : b * ‖(v : Euc n) - (v0 : Euc n)‖ ≤
              ‖(w : Euc n) - b • (v : Euc n)‖ + ‖(w : Euc n) - b • (v0 : Euc n)‖ := by
            have h1 : b • ((v : Euc n) - (v0 : Euc n)) =
                ((w : Euc n) - b • (v0 : Euc n)) - ((w : Euc n) - b • (v : Euc n)) := by
              rw [smul_sub]; abel
            have h2 := norm_sub_le ((w : Euc n) - b • (v0 : Euc n)) ((w : Euc n) - b • (v : Euc n))
            rw [← h1, norm_smul, Real.norm_of_nonneg hb0.le] at h2
            linarith
          have hbr : b * r ≤ b * ‖(v : Euc n) - (v0 : Euc n)‖ := mul_le_mul_of_nonneg_left hnorm_diff hb0.le
          nlinarith
        rw [tsum_eq_single v0 huniq]
        have hg2_eq : g2 (v0, w) = T (v0, w) := by
          dsimp only [g2]; split_ifs with h
          · rfl
          · exact (h ⟨hv0_ne, hv0_lt⟩).elim
        rw [hg2_eq]; dsimp only [T]
        -- Bound `‖w‖ ≤ b ‖v0‖ + δ r ≤ B0 ‖v0‖`!
        have hv0_ge : r ≤ ‖(v0 : Euc n)‖ := lambda1_le_norm v0.2 hv0_ne
        have hw_le : ‖(w : Euc n)‖ ≤ B0 * ‖(v0 : Euc n)‖ := by
          have htri : ‖(w : Euc n)‖ ≤ ‖(w : Euc n) - b • (v0 : Euc n)‖ + b * ‖(v0 : Euc n)‖ := by
            have := norm_add_le ((w : Euc n) - b • (v0 : Euc n)) (b • (v0 : Euc n))
            rw [sub_add_cancel, norm_smul, Real.norm_of_nonneg hb0.le] at this
            exact this
          dsimp only [B0]; nlinarith
        have hw_sq : ‖(w : Euc n)‖ ^ 2 / B0 ^ 2 ≤ ‖(v0 : Euc n)‖ ^ 2 := by
          rw [div_le_iff₀ (sq_pos_of_pos hB0)]
          have hsq := pow_le_pow_left₀ (norm_nonneg _) hw_le 2
          rw [mul_pow] at hsq; linarith
        refine Real.exp_le_exp.mpr ?_
        have hdrop : 0 ≤ Real.pi * ‖(w : Euc n) - b • (v0 : Euc n)‖ ^ 2 / (2 * a) := by positivity
        have hmul_s : Real.pi * (s / B0 ^ 2) * ‖(w : Euc n)‖ ^ 2 ≤ Real.pi * a * ‖(v0 : Euc n)‖ ^ 2 / 2 := by
          dsimp only [s]
          have h1 := mul_le_mul_of_nonneg_left hw_sq (mul_pos Real.pi_pos (half_pos ha0)).le
          have hrew1 : Real.pi * (a / 2) * (‖(w : Euc n)‖ ^ 2 / B0 ^ 2) =
              Real.pi * (a / 2 / B0 ^ 2) * ‖(w : Euc n)‖ ^ 2 := by ring
          have hrew2 : Real.pi * (a / 2) * ‖(v0 : Euc n)‖ ^ 2 = Real.pi * a * ‖(v0 : Euc n)‖ ^ 2 / 2 := by ring
          linarith
        linarith
      · push Not at hex
        have hall0 : ∀ v : L, g2 (v, w) = 0 := fun v => by
          dsimp only [g2]; refine ite_eq_right_iff.mpr ?_; rintro ⟨h1, h2⟩; exact (not_le_of_gt h2 (hex v h1)).elim
        simp only [hall0, tsum_zero]; exact (Real.exp_pos _).le
    have hsum_w : Summable (fun w : dualLattice L => ∑' v : L, g2 (v, w)) :=
      (hg2_sum.prod_symm.hasSum.prod_fiberwise fun w => (hg2_sum.prod_symm.prod_factor w).hasSum).summable
    have hsum_ub : Summable (fun w : dualLattice L => Real.exp (-Real.pi * (s / B0 ^ 2) * ‖(w : Euc n)‖ ^ 2)) := by
      have := summable_exp_neg_mul_norm_sq_lattice (dualLattice_isFullRank hL)
        (mul_pos Real.pi_pos (div_pos hs (sq_pos_of_pos hB0))) 0
      simpa only [add_zero, neg_mul] using this
    have hle_G : (s ^ m / covol L) * ∑' p, g2 p ≤ s ^ m * G_dual L (s / B0 ^ 2) := by
      rw [hswap]
      have hts := hsum_w.tsum_le_tsum hinner_w hsum_ub
      unfold G_dual
      have hrew : (s ^ m / covol L) * ∑' w : dualLattice L, Real.exp (-Real.pi * (s / B0 ^ 2) * ‖(w : Euc n)‖ ^ 2) =
          s ^ m * ((covol L)⁻¹ * ∑' w : dualLattice L, Real.exp (-Real.pi * (s / B0 ^ 2) * ‖(w : Euc n)‖ ^ 2)) := by
        rw [div_eq_mul_inv]; ring
      rw [← hrew]
      exact mul_le_mul_of_nonneg_left hts (by positivity)
    have hG_bd := normalized_lattice_G_dual_le hn hL hnorm (div_pos hs (sq_pos_of_pos hB0))
    have hpow_B0 : s ^ m * (s / B0 ^ 2) ^ (-m) = B0 ^ (2 * m) := by
      rw [Real.div_rpow hs.le (sq_nonneg B0), Real.rpow_neg hs.le, Real.rpow_neg (sq_nonneg B0),
        div_inv_eq_mul, ← mul_assoc, mul_inv_cancel₀ (Real.rpow_pos_of_pos hs m).ne', one_mul,
        show B0 ^ 2 = B0 ^ (2 : ℝ) by rw [Real.rpow_two], ← Real.rpow_mul hB0.le]
    calc (s ^ m / covol L) * ∑' p, g2 p
        ≤ s ^ m * G_dual L (s / B0 ^ 2) := hle_G
      _ ≤ s ^ m * (1 + (s / B0 ^ 2) ^ (-m)) := mul_le_mul_of_nonneg_left hG_bd (by positivity)
      _ = s ^ m + s ^ m * (s / B0 ^ 2) ^ (-m) := by ring
      _ = s ^ m + B0 ^ (2 * m) := by rw [hpow_B0]
  -- Group III (`v ≠ 0`, `‖w - b • v‖ ≥ δ * r`): `(s^m / d) ∑ g3 ≤ (1 + s^m) G_L(λ₀) exp(-m q (λ - λ₀) δ^2)`!
  have hG3 : (s ^ m / covol L) * ∑' p, g3 p ≤
      (1 + s ^ m) * G_dual L lam0 * Real.exp (-(m * q * (lam - lam0) * δ ^ 2)) := by
    have hiter : ∑' p : L × dualLattice L, g3 p = ∑' v : L, ∑' w : dualLattice L, g3 (v, w) :=
      hg3_sum.tsum_prod
    have hinner_v : ∀ v : L,
        ∑' w : dualLattice L, g3 (v, w) ≤
          Real.exp (-(m * q * (lam - lam0) * δ ^ 2)) *
            Real.exp (-Real.pi * s * ‖(v : Euc n)‖ ^ 2) * (covol L * G_dual L lam0) := by
      intro v
      have hterm_w : ∀ w : dualLattice L,
          g3 (v, w) ≤ Real.exp (-(m * q * (lam - lam0) * δ ^ 2)) *
            Real.exp (-Real.pi * s * ‖(v : Euc n)‖ ^ 2) *
              Real.exp (-Real.pi * lam0 * ‖(w : Euc n) - b • (v : Euc n)‖ ^ 2) := by
        intro w
        dsimp only [g3]
        split_ifs with hcond
        · rcases hcond with ⟨_, hge⟩
          dsimp only [T]
          rw [← Real.exp_add, ← Real.exp_add]
          refine Real.exp_le_exp.mpr ?_
          have hmq : m * q = Real.pi * r ^ 2 := by dsimp only [q]; field_simp [hm.ne']
          have hsq_ge : (δ * r) ^ 2 ≤ ‖(w : Euc n) - b • (v : Euc n)‖ ^ 2 :=
            pow_le_pow_left₀ (by positivity) hge 2
          have hdiff : 0 < lam - lam0 := sub_pos.mpr hlam0_lt
          have hmul_d : Real.pi * (lam - lam0) * (δ * r) ^ 2 ≤
              Real.pi * (lam - lam0) * ‖(w : Euc n) - b • (v : Euc n)‖ ^ 2 :=
            mul_le_mul_of_nonneg_left hsq_ge (by positivity)
          have hrew1 : m * q * (lam - lam0) * δ ^ 2 = Real.pi * (lam - lam0) * (δ * r) ^ 2 := by
            rw [hmq]; ring
          have hrew2 : Real.pi * ‖(w : Euc n) - b • (v : Euc n)‖ ^ 2 / (2 * a) =
              Real.pi * lam * ‖(w : Euc n) - b • (v : Euc n)‖ ^ 2 := by
            dsimp only [lam]; field_simp [ha0.ne']
          have hrew3 : Real.pi * a * ‖(v : Euc n)‖ ^ 2 / 2 = Real.pi * s * ‖(v : Euc n)‖ ^ 2 := by
            dsimp only [s]; ring
          linarith
        · positivity
      have hsum_w : Summable (fun w : dualLattice L => g3 (v, w)) := hg3_sum.prod_factor v
      have hsum_shift : Summable (fun w : dualLattice L =>
          Real.exp (-Real.pi * lam0 * ‖(w : Euc n) - b • (v : Euc n)‖ ^ 2)) := by
        have := summable_exp_neg_mul_norm_sq_lattice (dualLattice_isFullRank hL)
          (mul_pos Real.pi_pos (lt_trans zero_lt_one hlam0_gt)) (-(b • (v : Euc n)))
        simpa only [sub_eq_add_neg, neg_mul] using this
      have hts := hsum_w.tsum_le_tsum hterm_w (hsum_shift.mul_left _)
      rw [tsum_mul_left] at hts
      have hshift_le : ∑' w : dualLattice L, Real.exp (-Real.pi * lam0 * ‖(w : Euc n) - b • (v : Euc n)‖ ^ 2) ≤
          ∑' w : dualLattice L, Real.exp (-Real.pi * lam0 * ‖(w : Euc n)‖ ^ 2) :=
        le_of_mul_le_mul_left
          (lattice_shifted_dual_theta_le hL (lt_trans zero_lt_one hlam0_gt) (b • (v : Euc n)))
          (inv_pos.mpr hd)
      have hG_eq : covol L * G_dual L lam0 =
          ∑' w : dualLattice L, Real.exp (-Real.pi * lam0 * ‖(w : Euc n)‖ ^ 2) := by
        unfold G_dual; rw [← mul_assoc, mul_inv_cancel₀ hd.ne', one_mul]
      rw [← hG_eq] at hshift_le
      exact hts.trans (mul_le_mul_of_nonneg_left hshift_le (by positivity))
    have hsum_v : Summable (fun v : L => ∑' w : dualLattice L, g3 (v, w)) :=
      (hg3_sum.hasSum.prod_fiberwise fun v => (hg3_sum.prod_factor v).hasSum).summable
    have hsum_v_ub : Summable (fun v : L => Real.exp (-Real.pi * s * ‖(v : Euc n)‖ ^ 2)) := by
      have := summable_exp_neg_mul_norm_sq_lattice hL (mul_pos Real.pi_pos hs) 0
      simpa only [add_zero, neg_mul] using this
    have hsum_v_le : ∑' v : L, ∑' w : dualLattice L, g3 (v, w) ≤
        Real.exp (-(m * q * (lam - lam0) * δ ^ 2)) * (covol L * G_dual L lam0) *
          ∑' v : L, Real.exp (-Real.pi * s * ‖(v : Euc n)‖ ^ 2) := by
      have h1 := hsum_v.tsum_le_tsum hinner_v
        ((hsum_v_ub.mul_left _).mul_right _)
      have hrew : (∑' v : L, Real.exp (-(m * q * (lam - lam0) * δ ^ 2)) *
            Real.exp (-Real.pi * s * ‖(v : Euc n)‖ ^ 2) * (covol L * G_dual L lam0)) =
          Real.exp (-(m * q * (lam - lam0) * δ ^ 2)) * (covol L * G_dual L lam0) *
            ∑' v : L, Real.exp (-Real.pi * s * ‖(v : Euc n)‖ ^ 2) := by
        rw [← tsum_mul_left]; refine tsum_congr fun v => by ring
      rwa [hrew] at h1
    rw [hiter]
    have htheta_s := normalized_lattice_theta_le hn hL hnorm hs
    have hG_nn : 0 ≤ G_dual L lam0 := by
      unfold G_dual; exact mul_nonneg (inv_nonneg.mpr hd.le) (tsum_nonneg fun _ => (Real.exp_pos _).le)
    calc (s ^ m / covol L) * ∑' v : L, ∑' w : dualLattice L, g3 (v, w)
        ≤ (s ^ m / covol L) * (Real.exp (-(m * q * (lam - lam0) * δ ^ 2)) * (covol L * G_dual L lam0) *
            ∑' v : L, Real.exp (-Real.pi * s * ‖(v : Euc n)‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left hsum_v_le (by positivity)
      _ = (s ^ m * ∑' v : L, Real.exp (-Real.pi * s * ‖(v : Euc n)‖ ^ 2)) *
            G_dual L lam0 * Real.exp (-(m * q * (lam - lam0) * δ ^ 2)) := by
          field_simp [hd.ne']
      _ ≤ (1 + s ^ m) * G_dual L lam0 * Real.exp (-(m * q * (lam - lam0) * δ ^ 2)) := by
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right htheta_s hG_nn) (Real.exp_pos _).le
  -- Combine Groups I, II, III!
  rw [hsplit, mul_add, mul_add] at hnorm_le
  linarith

/-! ### 4. Boundary-Arc Numerical Estimates & Uniform Arc Saving (Section 11.3, eq. (59)) -/

/-- The fixed boundary arc `I_arc = {y ∈ ℝ : 5/2 ≤ |y| ≤ 3}` (Section 11.3). -/
def arcI : Set ℝ := {y : ℝ | 5 / 2 ≤ |y| ∧ |y| ≤ 3}

lemma isCompact_arcI : IsCompact arcI := by
  have heq : arcI = Set.Icc (-3 : ℝ) (-(5 / 2 : ℝ)) ∪ Set.Icc (5 / 2 : ℝ) 3 := by
    ext y
    simp only [arcI, Set.mem_ofPred_eq, Set.mem_union, Set.mem_Icc]
    rcases le_total 0 y with hy | hy
    · rw [abs_of_nonneg hy]; constructor <;> intro h <;> [exact Or.inr h; rcases h with h | h <;> [linarith; exact h]]
    · rw [abs_of_nonpos hy]; constructor <;> intro h <;> [exact Or.inl ⟨by linarith, by linarith⟩;
        rcases h with h | h <;> [exact ⟨by linarith, by linarith⟩; linarith]]
  rw [heq]; exact isCompact_Icc.union isCompact_Icc

/-- Explicit real and imaginary part bounds on `Z(1 - iy)` for `y ∈ arcI`:
`0 < Re Z(1 - iy) < 0.4` and `0.999 < |Im Z(1 - iy)| < 0.99985`. -/
lemma Z_right_arc_bounds {y : ℝ} (hy : y ∈ arcI) :
    0 < (Z (1 - (y : ℂ) * I)).re ∧ (Z (1 - (y : ℂ) * I)).re < 2 / 5 ∧
    999 / 1000 < |(Z (1 - (y : ℂ) * I)).im| ∧ |(Z (1 - (y : ℂ) * I)).im| < 99985 / 100000 := by
  have hy_lo : 5 / 2 ≤ |y| := hy.1
  have hy_hi : |y| ≤ 3 := hy.2
  have hy_ne : y ≠ 0 := by intro h; subst h; simp at hy_lo; norm_num at hy_lo
  have h1m : (1 : ℂ) - (y : ℂ) * I = 1 + ((-y : ℝ) : ℂ) * I := by push_cast; ring
  rw [h1m, Z_right (-y), A_edge_neg]
  have hre : ((A_edge y : ℂ) * (1 + ((-y : ℝ) : ℂ) * I)).re = A_edge y := by
    simp [mul_re, ofReal_re, ofReal_im]
  have him : ((A_edge y : ℂ) * (1 + ((-y : ℝ) : ℂ) * I)).im = -A_edge y * y := by
    simp [mul_im, ofReal_re, ofReal_im]
  rw [hre, him]
  have hA_eq : A_edge y = Real.tanh (T * |y|) / |y| := by
    unfold A_edge
    rw [ite_eq_right (fun h => absurd h hy_ne)]
    rcases lt_or_gt_of_ne hy_ne with hneg | hpos
    · rw [abs_of_neg hneg, mul_neg, Real.tanh_neg, neg_div_neg_eq]
    · rw [abs_of_pos hpos]
  have hAy_abs : |-A_edge y * y| = Real.tanh (T * |y|) := by
    rw [neg_mul, abs_neg, abs_mul, abs_of_pos (A_edge_pos y), hA_eq,
      div_mul_cancel₀ _ (by linarith : |y| ≠ 0)]
  rw [hAy_abs]
  -- Bound `tanh(T |y|) = 1 - 2 / (exp(2 T |y|) + 1) = 1 - 2 / (exp(π |y|) + 1)`:
  have htanh_eq : Real.tanh (T * |y|) = 1 - 2 / (Real.exp (Real.pi * |y|) + 1) := by
    have h2T : 2 * (T * |y|) = Real.pi * |y| := by unfold T; ring
    rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
    have hexp_pos : 0 < Real.exp (T * |y|) := Real.exp_pos _
    have hexp_sq : Real.exp (T * |y|) ^ 2 = Real.exp (Real.pi * |y|) := by
      rw [sq, ← Real.exp_add, show T * |y| + T * |y| = 2 * (T * |y|) by ring, h2T]
    have hneg_e : Real.exp (-(T * |y|)) = (Real.exp (T * |y|))⁻¹ := Real.exp_neg _
    rw [hneg_e]
    have hden1 : Real.exp (T * |y|) + (Real.exp (T * |y|))⁻¹ ≠ 0 := by positivity
    have hden2 : Real.exp (Real.pi * |y|) + 1 ≠ 0 := by positivity
    field_simp [hexp_pos.ne', hden1, hden2]
    rw [mul_comm |y| Real.pi, ← hexp_sq]; ring
  -- Lower bound `exp(π |y|) > 2001`:
  have hexp_gt : (2001 : ℝ) < Real.exp (Real.pi * |y|) := by
    have hpi : (31415 / 10000 : ℝ) < Real.pi := by linarith [Real.pi_gt_d4]
    have harg : (7 : ℝ) + 85 / 100 < Real.pi * |y| := by nlinarith
    have he_gt : (2718 / 1000 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have h7 : (2718 / 1000 : ℝ) ^ (7 : ℕ) < Real.exp 7 := by
      have := pow_lt_pow_left₀ he_gt (by norm_num) (by norm_num : 7 ≠ 0)
      rwa [← Real.exp_nat_mul, mul_one] at this
    have h085 : (185 / 100 : ℝ) ≤ Real.exp (85 / 100 : ℝ) := by
      have := Real.add_one_le_exp (85 / 100 : ℝ); linarith
    have hprod : (2001 : ℝ) < Real.exp (7 + 85 / 100 : ℝ) := by
      rw [Real.exp_add]
      have : (2001 : ℝ) < (2718 / 1000 : ℝ) ^ (7 : ℕ) * (185 / 100 : ℝ) := by norm_num
      have hmul : (2718 / 1000 : ℝ) ^ (7 : ℕ) * (185 / 100 : ℝ) < Real.exp 7 * Real.exp (85 / 100 : ℝ) :=
        lt_of_lt_of_le (mul_lt_mul_of_pos_right h7 (by norm_num))
          (mul_le_mul_of_nonneg_left h085 (Real.exp_pos 7).le)
      linarith
    exact lt_trans hprod (Real.exp_lt_exp.mpr harg)
  -- Upper bound `exp(π |y|) < 13000`:
  have hexp_lt : Real.exp (Real.pi * |y|) < (13000 : ℝ) := by
    have hpi : Real.pi < (31416 / 10000 : ℝ) := by linarith [Real.pi_lt_d4]
    have harg : Real.pi * |y| < (9 : ℝ) + 17 / 40 := by nlinarith
    have he_lt : Real.exp 1 < (27183 / 10000 : ℝ) := by linarith [Real.exp_one_lt_d9]
    have h9 : Real.exp 9 < (27183 / 10000 : ℝ) ^ (9 : ℕ) := by
      have := pow_lt_pow_left₀ he_lt (Real.exp_pos 1).le (by norm_num : 9 ≠ 0)
      rwa [← Real.exp_nat_mul, mul_one] at this
    have h17 : Real.exp (17 / 40 : ℝ) ≤ (160 / 143 : ℝ) ^ (4 : ℕ) := by
      have h1 : (143 / 160 : ℝ) ≤ Real.exp (-(17 / 160 : ℝ)) := by
        have := Real.add_one_le_exp (-(17 / 160 : ℝ)); linarith
      have h2 : Real.exp (17 / 160 : ℝ) ≤ (160 / 143 : ℝ) := by
        rw [Real.exp_neg] at h1
        have := inv_anti₀ (by norm_num : (0 : ℝ) < 143 / 160) h1
        rwa [inv_inv, inv_div] at this
      have h4 := pow_le_pow_left₀ (Real.exp_pos _).le h2 4
      rwa [← Real.exp_nat_mul, show ((4 : ℕ) : ℝ) * (17 / 160 : ℝ) = 17 / 40 by norm_num] at h4
    have hprod : Real.exp (9 + 17 / 40 : ℝ) < (13000 : ℝ) := by
      rw [Real.exp_add]
      have hnum : (27183 / 10000 : ℝ) ^ (9 : ℕ) * (160 / 143 : ℝ) ^ (4 : ℕ) < 13000 := by norm_num
      have hmul : Real.exp 9 * Real.exp (17 / 40 : ℝ) <
          (27183 / 10000 : ℝ) ^ (9 : ℕ) * (160 / 143 : ℝ) ^ (4 : ℕ) :=
        lt_of_le_of_lt (mul_le_mul_of_nonneg_left h17 (Real.exp_pos 9).le)
          (mul_lt_mul_of_pos_right h9 (by positivity))
      linarith
    exact lt_trans (Real.exp_lt_exp.mpr harg) hprod
  have htanh_lt1 : Real.tanh (T * |y|) < 1 := by
    rw [htanh_eq]
    have hpos : 0 < 2 / (Real.exp (Real.pi * |y|) + 1) := by positivity
    linarith
  have htanh_gt : 999 / 1000 < Real.tanh (T * |y|) := by
    rw [htanh_eq]
    have : 2 / (Real.exp (Real.pi * |y|) + 1) < 1 / 1000 := by
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
    linarith
  have htanh_lt : Real.tanh (T * |y|) < 99985 / 100000 := by
    rw [htanh_eq]
    have : 15 / 100000 < 2 / (Real.exp (Real.pi * |y|) + 1) := by
      rw [div_lt_div_iff₀ (by norm_num) (by positivity)]; linarith
    linarith
  refine ⟨A_edge_pos y, ?_, htanh_gt, htanh_lt⟩
  rw [hA_eq, div_lt_iff₀ (by linarith)]
  have : (1 : ℝ) ≤ (2 / 5 : ℝ) * |y| := by linarith
  linarith

/-- Open-neighborhood enlargement of the arc bounds: there exists `ε₁ ∈ (0, 1/4]` such that
for all `|ε| ≤ ε₁` and `y ∈ arcI`, `z = Z(1 + ε - iy)` satisfies `0 < z.re < 2/5` and
`0.999 < |z.im| < 0.99985`. -/
lemma exists_arc_neighborhood :
    ∃ ε₁ : ℝ, 0 < ε₁ ∧ ε₁ ≤ 1 / 4 ∧ ∀ ε y : ℝ, |ε| ≤ ε₁ → y ∈ arcI →
      let z := Z (((1 + ε : ℝ) : ℂ) - (y : ℂ) * I)
      0 < z.re ∧ z.re < 2 / 5 ∧ 999 / 1000 < |z.im| ∧ |z.im| < 99985 / 100000 := by
  let U_open : Set (ℝ × ℝ) :=
    {p : ℝ × ℝ | -1 / 2 < p.1 ∧ p.1 < 1 / 2 ∧
      let z := Z (((1 + p.1 : ℝ) : ℂ) - (p.2 : ℂ) * I)
      0 < z.re ∧ z.re < 2 / 5 ∧ 999 / 1000 < |z.im| ∧ |z.im| < 99985 / 100000}
  have hcont_Z : ContinuousOn (fun p : ℝ × ℝ => Z (((1 + p.1 : ℝ) : ℂ) - (p.2 : ℂ) * I))
      ({p : ℝ × ℝ | -1 / 2 < p.1 ∧ p.1 < 1 / 2}) := by
    refine Z_differentiableOn.continuousOn.comp ?_ ?_
    · exact ((Complex.continuous_ofReal.comp (continuous_const.add continuous_fst)).sub
        ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const)).continuousOn
    · intro p hp
      simp only [U_strip, Set.mem_ofPred_eq, Complex.sub_re, Complex.ofReal_re, Complex.mul_re,
        Complex.I_re, Complex.I_im, Complex.ofReal_im, mul_zero, zero_mul, sub_zero]
      exact ⟨by linarith [hp.1], by linarith [hp.2]⟩
  have hU_open : IsOpen U_open := by
    let B : Set (ℝ × ℝ) := {p : ℝ × ℝ | -1 / 2 < p.1 ∧ p.1 < 1 / 2}
    have hB_open : IsOpen B :=
      (isOpen_lt continuous_const continuous_fst).inter (isOpen_lt continuous_fst continuous_const)
    let f : ℝ × ℝ → ℂ := fun p => Z (((1 + p.1 : ℝ) : ℂ) - (p.2 : ℂ) * I)
    have hf_cont : ∀ p ∈ B, ContinuousAt f p := fun p hp =>
      (hcont_Z p hp).continuousAt (hB_open.mem_nhds hp)
    rw [isOpen_iff_mem_nhds]
    intro p hp
    have hpB : p ∈ B := ⟨hp.1, hp.2.1⟩
    have hre_cont : ContinuousAt (fun q => (f q).re) p := Complex.continuous_re.continuousAt.comp (hf_cont p hpB)
    have him_cont : ContinuousAt (fun q => |(f q).im|) p :=
      continuous_abs.continuousAt.comp (Complex.continuous_im.continuousAt.comp (hf_cont p hpB))
    have h1 : B ∈ 𝓝 p := hB_open.mem_nhds hpB
    have h2 : (fun q => (f q).re) ⁻¹' Set.Ioo 0 (2 / 5) ∈ 𝓝 p :=
      hre_cont.preimage_mem_nhds (Ioo_mem_nhds hp.2.2.1 hp.2.2.2.1)
    have h3 : (fun q => |(f q).im|) ⁻¹' Set.Ioo (999 / 1000) (99985 / 100000) ∈ 𝓝 p :=
      him_cont.preimage_mem_nhds (Ioo_mem_nhds hp.2.2.2.2.1 hp.2.2.2.2.2)
    filter_upwards [h1, h2, h3] with q hqB hqre hqim
    exact ⟨hqB.1, hqB.2, hqre.1, hqre.2, hqim.1, hqim.2⟩
  have hslice : ({(0 : ℝ)} : Set ℝ) ×ˢ arcI ⊆ U_open := by
    rintro ⟨ε, y⟩ ⟨hε, hy⟩
    rw [Set.mem_singleton_iff] at hε; subst hε
    have hz := Z_right_arc_bounds hy
    refine ⟨by norm_num, by norm_num, ?_⟩
    simpa only [add_zero, Complex.ofReal_one] using hz
  -- Compact cover on `arcI`:
  have hnhds_cover : ∀ y ∈ arcI, ∃ r : ℝ, 0 < r ∧ ∀ ε y' : ℝ, |ε| < r → |y' - y| < r → (ε, y') ∈ U_open := by
    intro y hy
    rcases Metric.isOpen_iff.mp hU_open (0, y) (hslice ⟨rfl, hy⟩) with ⟨r, hr, hsub⟩
    refine ⟨r, hr, fun ε y' hε hy' => hsub ?_⟩
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
    exact ⟨by simpa [Real.dist_eq] using hε, by simpa [Real.dist_eq] using hy'⟩
  choose rfun hrfun_pos hrfun_mem using hnhds_cover
  have hopen_cov : ∀ y ∈ arcI, ∃ U : Set ℝ, IsOpen U ∧ y ∈ U ∧ ∃ δ > 0, ∀ ε y' : ℝ, |ε| ≤ δ → y' ∈ U → (ε, y') ∈ U_open := by
    intro y hy
    refine ⟨Metric.ball y (rfun y hy), Metric.isOpen_ball, Metric.mem_ball_self (hrfun_pos y hy),
      rfun y hy / 2, half_pos (hrfun_pos y hy), fun ε y' hε hy' => ?_⟩
    exact hrfun_mem y hy ε y' (lt_of_le_of_lt hε (half_lt_self (hrfun_pos y hy)))
      (by simpa [Metric.mem_ball, Real.dist_eq] using hy')
  choose Ufun hUfun_open hUfun_mem δfun hδfun_pos hδfun_mem using hopen_cov
  rcases isCompact_arcI.elim_finite_subcover (fun y : arcI => Ufun y.1 y.2)
    (fun y => hUfun_open y.1 y.2)
    (fun y hy => Set.mem_iUnion.mpr ⟨⟨y, hy⟩, hUfun_mem y hy⟩) with ⟨F, hF_cov⟩
  let ε₁ : ℝ := min (1 / 4) (F.inf' (by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hmem : (3 : ℝ) ∈ arcI := by simp [arcI]; norm_num
    have := hF_cov hmem
    simp [hemp] at this) (fun y => δfun y.1 y.2))
  have hF_ne : F.Nonempty := by
    by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hmem : (3 : ℝ) ∈ arcI := by simp [arcI]; norm_num
    have := hF_cov hmem; simp [hemp] at this
  have hε₁_pos : 0 < ε₁ := lt_min (by norm_num) ((Finset.lt_inf'_iff hF_ne).mpr fun y _ => hδfun_pos y.1 y.2)
  refine ⟨ε₁, hε₁_pos, min_le_left _ _, fun ε y hε hy => ?_⟩
  rcases Set.mem_iUnion.mp (hF_cov hy) with ⟨y0, hy0⟩
  rcases Set.mem_iUnion.mp hy0 with ⟨hy0F, hy_in⟩
  have hε_le : |ε| ≤ δfun y0.1 y0.2 := hε.trans ((min_le_right _ _).trans (Finset.inf'_le _ hy0F))
  have hmemU := hδfun_mem y0.1 y0.2 ε y hε_le hy_in
  exact hmemU.2.2

/-- **Uniform Boundary-Arc Saving (Section 11.3, eq. (59))**:
There exist fixed `η > 0`, `ε₁ ∈ (0, 1/4]`, and `M_arc ≥ 1` such that for every normalized
full-rank lattice `L ⊂ ℝ^n` with `m = n / 2 ≥ M_arc` and `q = π λ₁(L)² / m ≥ 3/5`,
every `|ε| ≤ ε₁`, and every `y ∈ arcI = {5/2 ≤ |y| ≤ 3}`:
`(Re Z(1 + ε - iy))^m * ‖f(Z(1 + ε - iy))‖ ≤ exp(-η m)`. -/
theorem lattice_arc_saving :
    ∃ (η ε₁ M_arc : ℝ), 0 < η ∧ 0 < ε₁ ∧ ε₁ ≤ 1 / 4 ∧ 1 ≤ M_arc ∧
      ∀ {n : ℕ} (hn : 1 ≤ n) {L : Submodule ℤ (Euc n)} (hL : IsFullRankLattice L),
        (latticeCrossingPair hn hL).supM = 1 →
        M_arc ≤ (n : ℝ) / 2 →
        (3 / 5 : ℝ) ≤ Real.pi * (lambda1 L) ^ 2 / ((n : ℝ) / 2) →
        ∀ ε y : ℝ, |ε| ≤ ε₁ → y ∈ arcI →
          let z := Z (((1 + ε : ℝ) : ℂ) - (y : ℂ) * I)
          z.re ^ ((n : ℝ) / 2) * ‖laplaceComplex ((n : ℝ) / 2) (latticeCrossingPair hn hL).μ z‖ ≤
            Real.exp (-(η * ((n : ℝ) / 2))) := by
  rcases exists_arc_neighborhood with ⟨ε₁, hε₁_pos, hε₁_le, harc⟩
  -- Pick `η := 1 / 10^12` and `M_arc := 10^13` (generous margin over `c₀ = 12 / 10^12`!):
  let η : ℝ := 1 / 10 ^ 12
  let M_arc : ℝ := 10 ^ 13
  refine ⟨η, ε₁, M_arc, by positivity, hε₁_pos, hε₁_le, by norm_num, ?_⟩
  intro n hn L hL hnorm hm_ge hq_ge ε y hε hy z
  let m : ℝ := (n : ℝ) / 2
  have hm : 0 < m := by dsimp only [m]; positivity
  have hm1 : 1 ≤ m := le_trans (by norm_num : (1 : ℝ) ≤ M_arc) hm_ge
  have hz := harc ε y hε hy
  let a : ℝ := z.re
  let b : ℝ := |z.im|
  have ha0 : 0 < a := hz.1
  have ha_lt : a < 2 / 5 := hz.2.1
  have ha_half : a < 1 / 2 := by linarith
  have hb_gt : 999 / 1000 < b := hz.2.2.1
  have hb_lt : b < 99985 / 100000 := hz.2.2.2
  have hb0 : 0 < b := by linarith
  have hb1 : b < 1 := by linarith
  -- Apply `lattice_arc_contract` with `δ = 10^(-5)` and `λ₀ = 105 / 100`!
  let δ : ℝ := 1 / 10 ^ 5
  let lam0 : ℝ := 105 / 100
  have hlam0_gt : 1 < lam0 := by dsimp only [lam0]; norm_num
  have hlam0_lt : lam0 < 1 / (2 * a) := by
    dsimp only [lam0]; rw [lt_div_iff₀ (by positivity)]; linarith
  have hδ0 : 0 < δ := by dsimp only [δ]; positivity
  have hδ_b : δ < b / 2 := by dsimp only [δ]; linarith
  have hδ_1 : δ < 1 - b := by dsimp only [δ]; linarith
  have hcon := lattice_arc_contract hn hL hnorm ha0 ha_half hb0 hb1 hlam0_gt hlam0_lt hδ0 hδ_b hδ_1
  -- Relate `‖thetaLat L z‖ = ‖thetaLat L (a + b * I)‖` (via conjugation if `z.im < 0`)!
  have htheta_eq : ‖thetaLat L z‖ = ‖thetaLat L ((a : ℂ) + (b : ℂ) * I)‖ := by
    rcases le_total 0 z.im with him | him
    · have hz_eq : z = (a : ℂ) + (b : ℂ) * I := by
        apply Complex.ext <;> simp [a, b, abs_of_nonneg him]
      rw [hz_eq]
    · have hz_eq : starRingEnd ℂ z = (a : ℂ) + (b : ℂ) * I := by
        apply Complex.ext <;> simp [a, b, abs_of_nonpos him]
      rw [← norm_thetaLat_conj hL ha0, hz_eq]
  -- Bound each of the 4 terms on the RHS of `hcon` by `2 * exp(-(4 * η * m))` (total `≤ 7 * exp(-(4 * η * m))`)!
  let s : ℝ := a / 2
  let lam : ℝ := 1 / (2 * a)
  let B0 : ℝ := b + δ
  let q : ℝ := Real.pi * (lambda1 L) ^ 2 / m
  have hs_lt : s < 1 / 5 := by dsimp only [s]; linarith
  have hlam_gt : 5 / 4 < lam := by dsimp only [lam]; rw [lt_div_iff₀ (by positivity)]; linarith
  have hB0_lt : B0 < 99986 / 100000 := by dsimp only [B0, δ]; linarith
  have hG_lam : G_dual L lam ≤ 2 := by
    have h1 := normalized_lattice_G_dual_le hn hL hnorm (by positivity : 0 < lam)
    have h2 : lam ^ (-((n : ℝ) / 2)) ≤ 1 := by
      rw [Real.rpow_neg (by positivity)]
      exact inv_le_one_of_one_le₀ (Real.one_le_rpow (by linarith) hm.le)
    calc G_dual L lam ≤ 1 + lam ^ (-((n : ℝ) / 2)) := h1
      _ ≤ 1 + 1 := add_le_add le_rfl h2
      _ = 2 := by norm_num
  have hG_lam0 : G_dual L lam0 ≤ 2 := by
    have h1 := normalized_lattice_G_dual_le hn hL hnorm (by positivity : 0 < lam0)
    have h2 : lam0 ^ (-((n : ℝ) / 2)) ≤ 1 := by
      rw [Real.rpow_neg (by positivity)]
      exact inv_le_one_of_one_le₀ (Real.one_le_rpow hlam0_gt.le hm.le)
    calc G_dual L lam0 ≤ 1 + lam0 ^ (-((n : ℝ) / 2)) := h1
      _ ≤ 1 + 1 := add_le_add le_rfl h2
      _ = 2 := by norm_num
  -- Key exponential comparison: `4 * η = 4 / 10^12`:
  have hs_exp : s ^ m ≤ Real.exp (-(4 * η * m)) := by
    have h1 : s ≤ Real.exp (-(4 * η)) := by
      have h1m : 1 - 4 * η ≤ Real.exp (-(4 * η)) := by
        have := Real.add_one_le_exp (-(4 * η)); linarith
      have h5 : s < 1 - 4 * η := by dsimp only [η]; linarith
      linarith
    have hpow := Real.rpow_le_rpow (by positivity) h1 hm.le
    rwa [← Real.exp_mul, show -(4 * η) * m = -(4 * η * m) by ring] at hpow
  have hB0_exp : B0 ^ (2 * m) ≤ Real.exp (-(4 * η * m)) := by
    have h1 : B0 ≤ Real.exp (-(2 * η)) := by
      have h1m : 1 - 2 * η ≤ Real.exp (-(2 * η)) := by
        have := Real.add_one_le_exp (-(2 * η)); linarith
      have hle : B0 ≤ 1 - 2 * η := by dsimp only [η]; linarith
      linarith
    have hpow := Real.rpow_le_rpow (by positivity) h1 (by positivity : 0 ≤ 2 * m)
    rwa [← Real.exp_mul, show -(2 * η) * (2 * m) = -(4 * η * m) by ring] at hpow
  have hG3_exp : Real.exp (-(m * q * (lam - lam0) * δ ^ 2)) ≤ Real.exp (-(4 * η * m)) := by
    refine Real.exp_le_exp.mpr ?_
    have h1 : 4 * η ≤ q * (lam - lam0) * δ ^ 2 := by
      have hq35 : (3 / 5 : ℝ) ≤ q := hq_ge
      have hdiff : (1 / 5 : ℝ) ≤ lam - lam0 := by dsimp only [lam0]; linarith
      have hmul : (3 / 5 : ℝ) * (1 / 5 : ℝ) ≤ q * (lam - lam0) :=
        mul_le_mul hq35 hdiff (by norm_num) (by positivity)
      have hmul2 := mul_le_mul_of_nonneg_right hmul (sq_nonneg δ)
      dsimp only [η, δ] at hmul2 ⊢; linarith
    have := mul_le_mul_of_nonneg_right h1 hm.le
    linarith
  have hs_le1 : s ^ m ≤ 1 := hs_exp.trans (Real.exp_le_one_iff.mpr (by
    have : 0 ≤ 4 * η * m := by positivity
    linarith))
  -- Combine all 4 terms: `a^(2m) * ‖Θ_L(z)‖^2 ≤ 8 * exp(-(4 * η * m))`!
  have hsq_le : a ^ (2 * m) * ‖thetaLat L z‖ ^ 2 ≤ 8 * Real.exp (-(4 * η * m)) := by
    rw [htheta_eq]
    have h1 : s ^ m * G_dual L lam ≤ 2 * Real.exp (-(4 * η * m)) := by
      calc s ^ m * G_dual L lam ≤ s ^ m * 2 := mul_le_mul_of_nonneg_left hG_lam (by positivity)
        _ ≤ Real.exp (-(4 * η * m)) * 2 := mul_le_mul_of_nonneg_right hs_exp (by norm_num)
        _ = 2 * Real.exp (-(4 * η * m)) := mul_comm _ _
    have h2 : (1 + s ^ m) * G_dual L lam0 * Real.exp (-(m * q * (lam - lam0) * δ ^ 2)) ≤
        4 * Real.exp (-(4 * η * m)) := by
      have hG_nn : 0 ≤ G_dual L lam0 := by
        unfold G_dual; exact mul_nonneg (inv_nonneg.mpr (covol_pos hL).le) (tsum_nonneg fun _ => (Real.exp_pos _).le)
      have hprod4 : (1 + s ^ m) * G_dual L lam0 ≤ 4 := by nlinarith
      calc (1 + s ^ m) * G_dual L lam0 * Real.exp (-(m * q * (lam - lam0) * δ ^ 2))
          ≤ 4 * Real.exp (-(m * q * (lam - lam0) * δ ^ 2)) :=
            mul_le_mul_of_nonneg_right hprod4 (Real.exp_pos _).le
        _ ≤ 4 * Real.exp (-(4 * η * m)) := mul_le_mul_of_nonneg_left hG3_exp (by norm_num)
    have hcon' : a ^ (2 * m) * ‖thetaLat L ((a : ℂ) + (b : ℂ) * I)‖ ^ 2 ≤
        s ^ m * G_dual L lam + s ^ m + B0 ^ (2 * m) +
          (1 + s ^ m) * G_dual L lam0 * Real.exp (-(m * q * (lam - lam0) * δ ^ 2)) := hcon
    linarith only [hcon', h1, h2, hs_exp, hB0_exp]
  -- Take square root: `a^m * ‖Θ_L(z)‖ ≤ 3 * exp(-(2 * η * m))`!
  have hsqrt_le : a ^ m * ‖thetaLat L z‖ ≤ 3 * Real.exp (-(2 * η * m)) := by
    have hlhs_sq : (a ^ m * ‖thetaLat L z‖) ^ 2 = a ^ (2 * m) * ‖thetaLat L z‖ ^ 2 := by
      rw [mul_pow, ← Real.rpow_two, ← Real.rpow_mul ha0.le, mul_comm m 2]
    have hrhs_sq : 8 * Real.exp (-(4 * η * m)) ≤ (3 * Real.exp (-(2 * η * m))) ^ 2 := by
      rw [mul_pow, ← Real.exp_nat_mul]
      have heq : (2 : ℕ) * -(2 * η * m) = -(4 * η * m) := by push_cast; ring
      rw [heq]; linarith [Real.exp_pos (-(4 * η * m))]
    have hle_sq : (a ^ m * ‖thetaLat L z‖) ^ 2 ≤ (3 * Real.exp (-(2 * η * m))) ^ 2 :=
      hlhs_sq.symm ▸ hsq_le.trans hrhs_sq
    nlinarith [mul_nonneg (Real.rpow_pos_of_pos ha0 m).le (norm_nonneg (thetaLat L z)),
      Real.exp_pos (-(2 * η * m))]
  -- Also `a^m ≤ exp(-(2 * η * m))` since `a < 2/5 ≤ 1 - 2η ≤ exp(-2η)`:
  have ha_exp : a ^ m ≤ Real.exp (-(2 * η * m)) := by
    have h1 : a ≤ Real.exp (-(2 * η)) := by
      have h1m : 1 - 2 * η ≤ Real.exp (-(2 * η)) := by
        have := Real.add_one_le_exp (-(2 * η)); linarith
      have : a ≤ 1 - 2 * η := by dsimp only [η]; linarith
      linarith
    have hpow := Real.rpow_le_rpow ha0.le h1 hm.le
    rwa [← Real.exp_mul, show -(2 * η) * m = -(2 * η * m) by ring] at hpow
  -- Pass from `Θ_L(z) = 1 + f(z)` to `f(z)` via triangle inequality: `‖f(z)‖ ≤ ‖Θ_L(z)‖ + 1`!
  have hf_eq : laplaceComplex m (latticeCrossingPair hn hL).μ z = thetaLat L z - 1 := by
    have h := latticeCrossingPair_theta_eq hn hL ha0
    exact eq_sub_of_add_eq' h
  have hf_norm : ‖laplaceComplex m (latticeCrossingPair hn hL).μ z‖ ≤ ‖thetaLat L z‖ + 1 := by
    rw [hf_eq]
    simpa using norm_sub_le (thetaLat L z) (1 : ℂ)
  -- Finally `4 * exp(-(2 * η * m)) ≤ exp(-(η * m))` since `η * m ≥ 10` so `exp(η * m) ≥ 1 + 10 > 4`!
  have h4_le : 4 * Real.exp (-(2 * η * m)) ≤ Real.exp (-(η * m)) := by
    have hηm : 10 ≤ η * m := by
      have := mul_le_mul_of_nonneg_left hm_ge (show 0 ≤ η by positivity)
      dsimp only [η, M_arc, m] at this ⊢; linarith
    have hexp4 : (4 : ℝ) ≤ Real.exp (η * m) := by linarith [Real.add_one_le_exp (η * m)]
    have hmul := mul_le_mul_of_nonneg_right hexp4 (Real.exp_pos (-(2 * η * m))).le
    rwa [← Real.exp_add, show η * m + -(2 * η * m) = -(η * m) by ring] at hmul
  calc a ^ m * ‖laplaceComplex m (latticeCrossingPair hn hL).μ z‖
      ≤ a ^ m * (‖thetaLat L z‖ + 1) := mul_le_mul_of_nonneg_left hf_norm (by positivity)
    _ = a ^ m * ‖thetaLat L z‖ + a ^ m := by ring
    _ ≤ 3 * Real.exp (-(2 * η * m)) + Real.exp (-(2 * η * m)) := add_le_add hsqrt_le ha_exp
    _ = 4 * Real.exp (-(2 * η * m)) := by ring
    _ ≤ Real.exp (-(η * m)) := h4_le

end HermiteBeyondPiSq
