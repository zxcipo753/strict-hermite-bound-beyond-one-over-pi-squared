module

public import HermiteBeyondPiSqLean.OneSidedGap
public import HermiteBeyondPiSqLean.GaussianPoisson
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

@[expose] public section

/-!
# Sphere Packing Densities & Kabatyanskii–Levenshtein Comparison (Section 8)

Proves:
1. `crossingPair_r_sq_rho_le`: uniform consequence of Proposition 1 (`no_normalized_crossing_pair_above_pCrit`)
   for any `CrossingPair (n / 2) (π r² / (n / 2))` with `ρ ≤ ν({0})`:
   eventually `r² ρ^(2/n) / n ≤ 1 / π² + δ`.
2. `periodic_approx_packing`: cube-tiling pigeonhole approximating any packing `IsPacking r X`
   arbitrarily closely by an `r`-separated periodic point set `(scaleLattice (S + r) (stdLattice n), T_pts)`.
3. `deltaPacking_ge_inv_three_pow` & `deltaPacking_le_one`: greedy saturated packing on `[0, 2)^n`
   repeated with lattice `3 ℤ^n` giving `3^(-n) ≤ Δ_n ≤ 1` for all `n ≥ 1`.
4. **Headline Theorems (B)**:
   - `thm_B_rate : Thm_B_rate` (`limsup_{n → ∞} Δ_n^(2/n) ≤ e / (2π)`)
   - `thm_B_log2 : Thm_B_log2` (`limsup_{n → ∞} (log₂ Δ_n) / n ≤ -α`)
5. **Section 8.1 Benchmark Comparison**:
   - `thm_KL_comparison : Thm_KL_comparison` (`∀ θ ∈ [π/3, π/2], -α < F(θ)`), via the
     Weierstrass half-angle substitution `t = tan(θ/2)` and exact rational `artanh` bounds.
-/

noncomputable section

open Set Filter MeasureTheory Topology
open scoped Real RealInnerProductSpace

namespace HermiteBeyondPiSq

/-! ### 1. Uniform Crossing-Pair Density Bound (eq. (48)) -/

/-- Uniform version of eq. (48): for every `δ > 0`, there exists `N₀ ≥ 1` such that for every
`n ≥ N₀` and every `CrossingPair (n / 2) (π r² / (n / 2))` with `ρ ≤ ν({0})`,
`r² ρ^(2/n) / n ≤ 1 / π² + δ`. -/
theorem crossingPair_r_sq_rho_le {δ : ℝ} (hδ : 0 < δ) :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ (n : ℕ), N₀ ≤ n →
      ∀ {r ρ : ℝ}, 0 < r → 0 < ρ →
        ∀ (P : CrossingPair ((n : ℝ) / 2) (Real.pi * r ^ 2 / ((n : ℝ) / 2))),
          ρ ≤ P.ν.real {(0 : ℝ)} →
          r ^ 2 * ρ ^ (2 / (n : ℝ)) / (n : ℝ) ≤ 1 / Real.pi ^ 2 + δ := by
  have hδ' : 0 < 2 * Real.pi * δ := by positivity
  rcases no_normalized_crossing_pair_above_pCrit hδ' with ⟨M₀, _, hno⟩
  let N₀ : ℕ := max 1 (Nat.ceil (2 * M₀))
  refine ⟨N₀, le_max_left _ _, fun n hn {r ρ} hr hρ P hρ_le => ?_⟩
  have hn1 : 1 ≤ n := le_trans (le_max_left _ _) hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have hm_ge : M₀ ≤ (n : ℝ) / 2 := by
    have hceil : 2 * M₀ ≤ (Nat.ceil (2 * M₀) : ℝ) := Nat.le_ceil (2 * M₀)
    have hn_ge : (Nat.ceil (2 * M₀) : ℝ) ≤ (n : ℝ) :=
      Nat.cast_le.mpr (le_trans (le_max_right _ _) hn)
    linarith
  let Pnorm := P.normalize
  have hq_le : P.supM ^ (1 / ((n : ℝ) / 2)) * (Real.pi * r ^ 2 / ((n : ℝ) / 2)) ≤ pCrit + 2 * Real.pi * δ := by
    by_contra hgt
    push Not at hgt
    exact (hno hm_ge hgt.le).false Pnorm
  have hρ_le_M : ρ ≤ P.supM := hρ_le.trans P.ν_zero_le_supM
  have hrpow_le : ρ ^ (2 / (n : ℝ)) ≤ P.supM ^ (1 / ((n : ℝ) / 2)) := by
    rw [show 1 / ((n : ℝ) / 2) = 2 / (n : ℝ) by field_simp [hn_pos.ne']]
    exact Real.rpow_le_rpow hρ.le hρ_le_M (by positivity)
  have hmul : (Real.pi * r ^ 2 / ((n : ℝ) / 2)) * ρ ^ (2 / (n : ℝ)) ≤ pCrit + 2 * Real.pi * δ := by
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_right hrpow_le (by positivity)).trans hq_le
  have hlhs_eq : (Real.pi * r ^ 2 / ((n : ℝ) / 2)) * ρ ^ (2 / (n : ℝ)) =
      2 * Real.pi * (r ^ 2 * ρ ^ (2 / (n : ℝ)) / (n : ℝ)) := by
    field_simp [hn_pos.ne']
  have hrhs_eq : pCrit + 2 * Real.pi * δ = 2 * Real.pi * (1 / Real.pi ^ 2 + δ) := by
    unfold pCrit
    field_simp [Real.pi_pos.ne']
  rw [hlhs_eq, hrhs_eq] at hmul
  exact le_of_mul_le_mul_left hmul (by positivity)

/-! ### 2. Ball & Cube Volumes and Periodic Approximation of Unrestricted Packings -/

lemma volume_real_ball_eq {n : ℕ} (x : Euc n) {R : ℝ} (hR : 0 < R) :
    volume.real (Metric.ball x R) = unitBallVol n * R ^ n := by
  unfold unitBallVol Measure.real
  by_cases hn : n = 0
  · subst hn
    have hball_eq : Metric.ball x R = Set.univ := by
      ext y; simp [Metric.mem_ball, Subsingleton.elim y x, hR]
    have hball1 : Metric.ball (0 : Euc 0) 1 = Set.univ := by
      ext y; simp [Metric.mem_ball, Subsingleton.elim y 0]
    rw [hball_eq, hball1, pow_zero, mul_one]
  · have : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero hn⟩⟩
    have : Nontrivial (Euc n) := inferInstance
    rw [Measure.addHaar_ball volume x hR.le, finrank_euclideanSpace_fin, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (pow_nonneg hR.le n), mul_comm]

lemma volume_real_cube {n : ℕ} (a : Fin n → ℝ) {S : ℝ} (hS : 0 ≤ S) :
    volume.real {y : Euc n | ∀ i : Fin n, a i ≤ y i ∧ y i < a i + S} = S ^ n := by
  have hset : {y : Euc n | ∀ i : Fin n, a i ≤ y i ∧ y i < a i + S} =
      (@WithLp.ofLp 2 (Fin n → ℝ)) ⁻¹' Set.univ.pi (fun i : Fin n => Set.Ico (a i) (a i + S)) := by
    ext y; simp [Set.mem_Ico]
  rw [hset, (PiLp.volume_preserving_ofLp (Fin n)).measureReal_preimage
    (MeasurableSet.univ_pi fun _ => measurableSet_Ico).nullMeasurableSet]
  rw [Measure.real, MeasureTheory.volume_pi_pi]
  simp only [Real.volume_Ico, add_sub_cancel_left, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, ENNReal.toReal_pow, ENNReal.toReal_ofReal hS]

lemma cube_measurableSet {n : ℕ} (a : Fin n → ℝ) (S : ℝ) :
    MeasurableSet {y : Euc n | ∀ i : Fin n, a i ≤ y i ∧ y i < a i + S} := by
  have hset : {y : Euc n | ∀ i : Fin n, a i ≤ y i ∧ y i < a i + S} =
      (@WithLp.ofLp 2 (Fin n → ℝ)) ⁻¹' Set.univ.pi (fun i : Fin n => Set.Ico (a i) (a i + S)) := by
    ext y; simp [Set.mem_Ico]
  rw [hset]
  exact (MeasurableSet.univ_pi fun _ => measurableSet_Ico).preimage
    (PiLp.continuous_ofLp 2 (fun _ : Fin n => ℝ)).measurable

lemma norm_sub_le_mul_sqrt_of_coord_le {n : ℕ} {x y : Euc n} {S : ℝ} (hS : 0 ≤ S)
    (h : ∀ i : Fin n, |x i - y i| ≤ S) :
    ‖x - y‖ ≤ S * Real.sqrt (n : ℝ) := by
  rw [← Real.sqrt_sq (norm_nonneg (x - y)), ← Real.sqrt_sq (mul_nonneg hS (Real.sqrt_nonneg _))]
  refine Real.sqrt_le_sqrt ?_
  rw [EuclideanSpace.norm_sq_eq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
  calc ∑ i : Fin n, ‖(x - y) i‖ ^ 2
      = ∑ i : Fin n, |x i - y i| ^ 2 := by
        refine Finset.sum_congr rfl fun i _ => ?_
        simp [Real.norm_eq_abs]
    _ ≤ ∑ _ : Fin n, S ^ 2 := Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (abs_nonneg _) (h i) 2
    _ = S ^ 2 * (n : ℝ) := by simp [mul_comm]

lemma packingUpperDensity_nonneg {n : ℕ} (r : ℝ) (X : Set (Euc n)) :
    0 ≤ packingUpperDensity r X := by
  unfold packingUpperDensity
  refine Filter.le_limsup_of_le ?_ ?_
  · refine ⟨1, Filter.eventually_map.mpr ?_⟩
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with R hR
    have hvol_pos : 0 < volume.real (Metric.ball (0 : Euc n) R) := by
      rw [volume_real_ball_eq 0 hR]
      exact mul_pos (unitBallVol_pos n) (pow_pos hR n)
    rw [div_le_one hvol_pos]
    exact MeasureTheory.measureReal_mono Set.inter_subset_left
      (Metric.isBounded_ball.measure_lt_top.ne)
  · intro b hb
    rcases (hb.and (Filter.eventually_gt_atTop (0 : ℝ))).exists with ⟨R, hRb, _⟩
    exact le_trans (div_nonneg MeasureTheory.measureReal_nonneg MeasureTheory.measureReal_nonneg) hRb

lemma packingUpperDensity_le_one {n : ℕ} (r : ℝ) (X : Set (Euc n)) :
    packingUpperDensity r X ≤ 1 := by
  unfold packingUpperDensity
  refine Filter.limsup_le_of_le
    (Filter.isCoboundedUnder_le_of_le atTop (x := 0) fun _ =>
      div_nonneg MeasureTheory.measureReal_nonneg MeasureTheory.measureReal_nonneg) ?_
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with R hR
  have hvol_pos : 0 < volume.real (Metric.ball (0 : Euc n) R) := by
    rw [volume_real_ball_eq 0 hR]
    exact mul_pos (unitBallVol_pos n) (pow_pos hR n)
  rw [div_le_one hvol_pos]
  exact MeasureTheory.measureReal_mono Set.inter_subset_left Metric.isBounded_ball.measure_lt_top.ne

/-- Every packing `X` of minimum distance `r > 0` has finitely many centers inside any ball `B(0, M)`. -/
lemma packing_inter_ball_finite {n : ℕ} {r : ℝ} {X : Set (Euc n)} (hX : IsPacking r X)
    {M : ℝ} (_hM : 0 ≤ M) :
    (X ∩ Metric.ball (0 : Euc n) M).Finite := by
  by_contra hinf
  have hvol_ball : 0 < unitBallVol n * (r / 2) ^ n := mul_pos (unitBallVol_pos n) (pow_pos (half_pos hX.1) n)
  let N : ℕ := Nat.floor (volume.real (Metric.ball (0 : Euc n) (M + r / 2)) / (unitBallVol n * (r / 2) ^ n)) + 1
  rcases Set.Infinite.exists_subset_card_eq hinf N with ⟨F, hF_sub, hF_card⟩
  have hdisj : Set.PairwiseDisjoint (F : Set (Euc n)) (fun x => Metric.ball x (r / 2)) := by
    intro x hx y hy hxy
    rw [Function.onFun, Set.disjoint_left]
    intro z hzx hzy
    have hxX : x ∈ X := (hF_sub hx).1
    have hyX : y ∈ X := (hF_sub hy).1
    have hdist : r ≤ ‖x - y‖ := hX.2 x hxX y hyX hxy
    have h1 : ‖x - z‖ < r / 2 := by simpa [dist_eq_norm, norm_sub_rev] using hzx
    have h2 : ‖z - y‖ < r / 2 := by simpa [dist_eq_norm] using hzy
    have htri : ‖x - y‖ ≤ ‖x - z‖ + ‖z - y‖ := by
      simpa [sub_add_sub_cancel] using norm_add_le (x - z) (z - y)
    linarith
  have hsub : (⋃ x ∈ F, Metric.ball x (r / 2)) ⊆ Metric.ball (0 : Euc n) (M + r / 2) := by
    intro z hz
    simp only [Set.mem_iUnion, Metric.mem_ball, dist_eq_norm, sub_zero] at hz ⊢
    rcases hz with ⟨x, hxF, hzx⟩
    have hxM : ‖x‖ < M := by simpa [Metric.mem_ball, dist_zero_right] using (hF_sub hxF).2
    have htri : ‖z‖ ≤ ‖z - x‖ + ‖x‖ := by simpa [sub_add_cancel] using norm_add_le (z - x) x
    linarith
  have hvol_eq : volume.real (⋃ x ∈ F, Metric.ball x (r / 2)) =
      (F.card : ℝ) * (unitBallVol n * (r / 2) ^ n) := by
    rw [MeasureTheory.measureReal_biUnion_finset hdisj (fun _ _ => Metric.isOpen_ball.measurableSet)
      (fun _ _ => Metric.isBounded_ball.measure_lt_top.ne)]
    simp only [volume_real_ball_eq _ (half_pos hX.1), Finset.sum_const, nsmul_eq_mul]
  have hle : (N : ℝ) * (unitBallVol n * (r / 2) ^ n) ≤ volume.real (Metric.ball (0 : Euc n) (M + r / 2)) := by
    rw [← hF_card, ← hvol_eq]
    exact MeasureTheory.measureReal_mono hsub Metric.isBounded_ball.measure_lt_top.ne
  have hlt : volume.real (Metric.ball (0 : Euc n) (M + r / 2)) / (unitBallVol n * (r / 2) ^ n) < (N : ℝ) := by
    dsimp only [N]
    exact_mod_cast Nat.lt_floor_add_one _
  have hgt := (div_lt_iff₀ hvol_ball).mp hlt
  linarith

/-- **Section 8 (Periodic approximation of unrestricted packings)**:
For every `n ≥ 1`, every `r`-packing `X` with positive upper density, and every `ε ∈ (0, 1)`,
there exist `S > 0` and a nonempty finite `T_pts` that is `r`-separated modulo
`scaleLattice (S + r) (stdLattice n)` with periodic density at least `(1 - ε) * packingUpperDensity r X`. -/
theorem periodic_approx_packing {n : ℕ} (hn : 1 ≤ n) {r : ℝ} {X : Set (Euc n)}
    (hX : IsPacking r X) (hδ_pos : 0 < packingUpperDensity r X) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ (S : ℝ) (T_pts : Finset (Euc n)), 0 < S ∧ T_pts.Nonempty ∧
      (∀ v ∈ scaleLattice (S + r) (stdLattice n), ∀ x ∈ T_pts, ∀ y ∈ T_pts,
        (v ≠ 0 ∨ x ≠ y) → r ≤ ‖(v : Euc n) + x - y‖) ∧
      (1 - ε) * packingUpperDensity r X ≤
        (T_pts.card : ℝ) * unitBallVol n * (r / 2) ^ n / (S + r) ^ n := by
  have hr : 0 < r := hX.1
  let δ := packingUpperDensity r X
  -- Choose `η ∈ (0, 1/2)` with `(1 - ε) ≤ (1 - η)^3`:
  have hη_ex : ∃ η : ℝ, 0 < η ∧ η < 1 ∧ 1 - ε ≤ (1 - η) ^ 3 := by
    have hcont : ContinuousAt (fun η : ℝ => (1 - η) ^ 3) 0 := by fun_prop
    have hlt : 1 - ε < (1 - (0 : ℝ)) ^ 3 := by norm_num; linarith
    rcases (Metric.continuousAt_iff.mp hcont) ((1 - (1 - ε)) / 2) (by linarith) with ⟨d, hd, hball⟩
    let η := min (d / 2) (1 / 2)
    refine ⟨η, lt_min (half_pos hd) (by norm_num), lt_of_le_of_lt (min_le_right _ _) (by norm_num), ?_⟩
    have hdist : dist η 0 < d := by
      rw [Real.dist_eq, sub_zero, abs_of_pos (lt_min (half_pos hd) (by norm_num))]
      exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hd)
    have hval := hball hdist
    rw [Real.dist_eq] at hval
    have := (abs_lt.mp hval).1
    norm_num at this; linarith
  rcases hη_ex with ⟨η, hη0, hη1, hη3⟩
  -- Choose `S > 0` with `(S / (S + r))^n ≥ 1 - η`:
  have hS_lim : Tendsto (fun S : ℝ => (S / (S + r)) ^ n) atTop (𝓝 ((1 : ℝ) ^ n)) := by
    have h1 : Tendsto (fun S : ℝ => 1 / (1 + r / S)) atTop (𝓝 (1 / (1 + 0))) :=
      tendsto_const_nhds.div (tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_id)) (by norm_num)
    simp only [add_zero, div_one] at h1
    refine (h1.pow n).congr' ?_
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with S hS
    congr 1; field_simp [hS.ne', (show S + r ≠ 0 by linarith)]
  rw [one_pow] at hS_lim
  rcases ((hS_lim.eventually (Ioi_mem_nhds (show 1 - η < 1 by linarith))).and
    (Filter.eventually_gt_atTop (0 : ℝ))).exists with ⟨S, hS_ratio, hS_pos⟩
  -- Choose `R₀ > 0` so for `R ≥ R₀`, `(R / (R + r / 2 + S * √n))^n ≥ 1 - η`:
  let C_shift : ℝ := r / 2 + S * Real.sqrt (n : ℝ)
  have hC_pos : 0 < C_shift := by dsimp only [C_shift]; positivity
  have hR_lim : Tendsto (fun R : ℝ => (R / (R + C_shift)) ^ n) atTop (𝓝 ((1 : ℝ) ^ n)) := by
    have h1 : Tendsto (fun R : ℝ => 1 / (1 + C_shift / R)) atTop (𝓝 (1 / (1 + 0))) :=
      tendsto_const_nhds.div (tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_id)) (by norm_num)
    simp only [add_zero, div_one] at h1
    refine (h1.pow n).congr' ?_
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with R hR
    congr 1; field_simp [hR.ne', (show R + C_shift ≠ 0 by linarith)]
  rw [one_pow] at hR_lim
  have hR_ev : ∀ᶠ R : ℝ in atTop, 1 - η < (R / (R + C_shift)) ^ n ∧ 0 < R :=
    (hR_lim.eventually (Ioi_mem_nhds (show 1 - η < 1 by linarith))).and (Filter.eventually_gt_atTop 0)
  -- Extract `R` from `limsup` exceeding `(1 - η) * δ`:
  have hfreq : ∃ᶠ R : ℝ in atTop,
      (1 - η) * δ < volume.real (Metric.ball (0 : Euc n) R ∩ ⋃ x ∈ X, Metric.ball x (r / 2)) /
        volume.real (Metric.ball (0 : Euc n) R) := by
    refine Filter.frequently_lt_of_lt_limsup ?_ (show (1 - η) * δ < packingUpperDensity r X by nlinarith)
    exact Filter.isCoboundedUnder_le_of_le atTop (x := 0) fun _ =>
      div_nonneg MeasureTheory.measureReal_nonneg MeasureTheory.measureReal_nonneg
  rcases (hfreq.and_eventually hR_ev).exists with ⟨R, hR_dens, hR_ratio, hR_pos⟩
  -- Partition `F = X ∩ B(0, R + r/2)` into `S`-cubes `Q_k`:
  have hXR_fin : (X ∩ Metric.ball (0 : Euc n) (R + r / 2)).Finite :=
    packing_inter_ball_finite hX (by linarith)
  let F : Finset (Euc n) := hXR_fin.toFinset
  have hF_sub : ∀ x ∈ F, x ∈ X ∧ ‖x‖ < R + r / 2 := fun x hx => by
    have hmem := hXR_fin.mem_toFinset.mp hx
    exact ⟨hmem.1, by simpa [Metric.mem_ball, dist_zero_right] using hmem.2⟩
  have hcov : Metric.ball (0 : Euc n) R ∩ (⋃ x ∈ X, Metric.ball x (r / 2)) ⊆
      ⋃ x ∈ F, Metric.ball x (r / 2) := by
    intro y hy
    rcases hy with ⟨hyR, hyU⟩
    simp only [Set.mem_iUnion, Metric.mem_ball, dist_eq_norm, sub_zero] at hyR hyU ⊢
    rcases hyU with ⟨x, hxX, hyx⟩
    refine ⟨x, hXR_fin.mem_toFinset.mpr ⟨hxX, ?_⟩, hyx⟩
    rw [Metric.mem_ball, dist_zero_right]
    have htri : ‖x‖ ≤ ‖y - x‖ + ‖y‖ := by
      have := norm_add_le (x - y) y
      rwa [sub_add_cancel, norm_sub_rev] at this
    linarith
  have hF_disj : Set.PairwiseDisjoint (F : Set (Euc n)) (fun x => Metric.ball x (r / 2)) := by
    intro x hx y hy hxy
    rw [Function.onFun, Set.disjoint_left]
    intro z hzx hzy
    have hdist : r ≤ ‖x - y‖ := hX.2 x (hF_sub x hx).1 y (hF_sub y hy).1 hxy
    have h1 : ‖x - z‖ < r / 2 := by simpa [dist_eq_norm, norm_sub_rev] using hzx
    have h2 : ‖z - y‖ < r / 2 := by simpa [dist_eq_norm] using hzy
    have htri : ‖x - y‖ ≤ ‖x - z‖ + ‖z - y‖ := by
      simpa [sub_add_sub_cancel] using norm_add_le (x - z) (z - y)
    linarith
  have hvol_le_F : volume.real (Metric.ball (0 : Euc n) R ∩ ⋃ x ∈ X, Metric.ball x (r / 2)) ≤
      (F.card : ℝ) * (unitBallVol n * (r / 2) ^ n) := by
    calc volume.real (Metric.ball (0 : Euc n) R ∩ ⋃ x ∈ X, Metric.ball x (r / 2))
        ≤ volume.real (⋃ x ∈ F, Metric.ball x (r / 2)) :=
          MeasureTheory.measureReal_mono hcov
            ((lt_of_le_of_lt (measure_biUnion_finset_le F _)
              (ENNReal.sum_lt_top.mpr fun _ _ => Metric.isBounded_ball.measure_lt_top)).ne)
      _ = (F.card : ℝ) * (unitBallVol n * (r / 2) ^ n) := by
          rw [MeasureTheory.measureReal_biUnion_finset hF_disj
            (fun _ _ => Metric.isOpen_ball.measurableSet)
            (fun _ _ => Metric.isBounded_ball.measure_lt_top.ne)]
          simp only [volume_real_ball_eq _ (half_pos hr), Finset.sum_const, nsmul_eq_mul]
  have hF_nonempty : F.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    rw [h, Finset.card_empty, Nat.cast_zero, zero_mul] at hvol_le_F
    have hvolR : 0 < volume.real (Metric.ball (0 : Euc n) R) := by
      rw [volume_real_ball_eq 0 hR_pos]
      exact mul_pos (unitBallVol_pos n) (pow_pos hR_pos n)
    have hpos_num : 0 < volume.real (Metric.ball (0 : Euc n) R ∩ ⋃ x ∈ X, Metric.ball x (r / 2)) := by
      have h0 : 0 < (1 - η) * δ := mul_pos (by linarith) hδ_pos
      exact (lt_div_iff₀ hvolR).mp (lt_trans h0 hR_dens) |>.trans_le' (by positivity)
    linarith
  -- Cube index map `idxOf x i = ⌊x i / S⌋`:
  let idxOf : Euc n → (Fin n → ℤ) := fun x i => ⌊x i / S⌋
  let K : Finset (Fin n → ℤ) := F.image idxOf
  have hK_ne : K.Nonempty := hF_nonempty.image idxOf
  let Q : (Fin n → ℤ) → Set (Euc n) := fun k =>
    {y : Euc n | ∀ i : Fin n, S * (k i : ℝ) ≤ y i ∧ y i < S * (k i : ℝ) + S}
  have hx_mem_Q : ∀ x : Euc n, x ∈ Q (idxOf x) := fun x i => by
    have hfl := Int.floor_le (x i / S)
    have hlt := Int.lt_floor_add_one (x i / S)
    constructor
    · exact (le_div_iff₀ hS_pos).mp hfl |> fun h => by linarith
    · have := (div_lt_iff₀ hS_pos).mp hlt
      linarith
  have hQ_disj : Set.PairwiseDisjoint (K : Set (Fin n → ℤ)) Q := by
    intro k₁ _ k₂ _ hne
    rw [Function.onFun, Set.disjoint_left]
    intro y hy₁ hy₂
    apply hne; ext i
    have h1 := hy₁ i; have h2 := hy₂ i
    have hlt1 : S * (k₁ i : ℝ) < S * ((k₂ i : ℝ) + 1) := by linarith
    have hlt2 : S * (k₂ i : ℝ) < S * ((k₁ i : ℝ) + 1) := by linarith
    have hi1 : (k₁ i : ℝ) < (k₂ i : ℝ) + 1 := lt_of_mul_lt_mul_left hlt1 hS_pos.le
    have hi2 : (k₂ i : ℝ) < (k₁ i : ℝ) + 1 := lt_of_mul_lt_mul_left hlt2 hS_pos.le
    have hz1 : k₁ i < k₂ i + 1 := by exact_mod_cast hi1
    have hz2 : k₂ i < k₁ i + 1 := by exact_mod_cast hi2
    omega
  have hQ_sub : (⋃ k ∈ K, Q k) ⊆ Metric.ball (0 : Euc n) (R + C_shift) := by
    intro y hy
    simp only [Set.mem_iUnion, Metric.mem_ball, dist_zero_right] at hy ⊢
    rcases hy with ⟨k, hkK, hyQ⟩
    rcases Finset.mem_image.mp hkK with ⟨x, hxF, rfl⟩
    have hxQ := hx_mem_Q x
    have hcoord : ∀ i : Fin n, |y i - x i| ≤ S := fun i => by
      have h1 := hyQ i; have h2 := hxQ i
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have hdist := norm_sub_le_mul_sqrt_of_coord_le hS_pos.le hcoord
    have htri : ‖y‖ ≤ ‖y - x‖ + ‖x‖ := by simpa [sub_add_cancel] using norm_add_le (y - x) x
    have hxR : ‖x‖ < R + r / 2 := (hF_sub x hxF).2
    dsimp only [C_shift]
    linarith
  have hK_vol : (K.card : ℝ) * S ^ n ≤ unitBallVol n * (R + C_shift) ^ n := by
    have h1 : volume.real (⋃ k ∈ K, Q k) = (K.card : ℝ) * S ^ n := by
      rw [MeasureTheory.measureReal_biUnion_finset hQ_disj
        (fun k _ => cube_measurableSet (fun i => S * (k i : ℝ)) S)
        (fun k _ => by
          have hbdd : Q k ⊆ Metric.ball (0 : Euc n) (R + C_shift) :=
            (Set.subset_biUnion_of_mem (u := Q) (Finset.mem_coe.mpr ‹k ∈ K›)).trans hQ_sub
          exact (lt_of_le_of_lt (measure_mono hbdd) Metric.isBounded_ball.measure_lt_top).ne)]
      simp only [Q, volume_real_cube (S := S) _ hS_pos.le, Finset.sum_const, nsmul_eq_mul]
    rw [← h1, ← volume_real_ball_eq (0 : Euc n) (by linarith : 0 < R + C_shift)]
    exact MeasureTheory.measureReal_mono hQ_sub Metric.isBounded_ball.measure_lt_top.ne
  -- Pigeonhole over cubes `k ∈ K`: choose `k₀` maximizing `#(F.filter (idxOf · = k))`!
  rcases Finset.exists_max_image K (fun k => (F.filter (fun x => idxOf x = k)).card) hK_ne with
    ⟨k₀, hk₀K, hk₀_max⟩
  let T_pts : Finset (Euc n) := F.filter (fun x => idxOf x = k₀)
  have hT_ne : T_pts.Nonempty := by
    rcases Finset.mem_image.mp hk₀K with ⟨x, hxF, hx_idx⟩
    exact ⟨x, Finset.mem_filter.mpr ⟨hxF, hx_idx⟩⟩
  have hF_le_KT : (F.card : ℝ) ≤ (K.card : ℝ) * (T_pts.card : ℝ) := by
    have hpart : F.card = ∑ k ∈ K, (F.filter (fun x => idxOf x = k)).card := by
      rw [← Finset.card_biUnion]
      · congr 1; ext x; simp only [Finset.mem_biUnion, Finset.mem_filter, K, Finset.mem_image]
        exact ⟨fun hx => ⟨idxOf x, ⟨x, hx, rfl⟩, hx, rfl⟩, fun ⟨_, _, hx, _⟩ => hx⟩
      · intro k₁ _ k₂ _ hne
        rw [Function.onFun, Finset.disjoint_left]
        intro x hx₁ hx₂
        exact hne ((Finset.mem_filter.mp hx₁).2.symm.trans (Finset.mem_filter.mp hx₂).2)
    have hnat : F.card ≤ K.card * T_pts.card := by
      rw [hpart]
      calc ∑ k ∈ K, (F.filter (fun x => idxOf x = k)).card
          ≤ ∑ _ ∈ K, T_pts.card := Finset.sum_le_sum fun k hk => hk₀_max k hk
        _ = K.card * T_pts.card := by simp
    exact_mod_cast hnat
  -- Verify `r`-separation modulo `scaleLattice (S + r) (stdLattice n)`!
  have hsep : ∀ v ∈ scaleLattice (S + r) (stdLattice n), ∀ x ∈ T_pts, ∀ y ∈ T_pts,
      (v ≠ 0 ∨ x ≠ y) → r ≤ ‖(v : Euc n) + x - y‖ := by
    intro v hv x hx y hy hdisj
    by_cases hv0 : v = 0
    · subst hv0
      rcases hdisj with h | hxy
      · exact absurd rfl h
      · simpa using hX.2 x (hF_sub x (Finset.mem_filter.mp hx).1).1 y
          (hF_sub y (Finset.mem_filter.mp hy).1).1 hxy
    · have hvinv : (S + r)⁻¹ • v ∈ stdLattice n :=
        (mem_scaleLattice_iff (show S + r ≠ 0 by linarith) v).mp hv
      have hcoord_ne : ∃ i : Fin n, v i ≠ 0 := by
        by_contra hall; push Not at hall; exact hv0 (by ext i; exact hall i)
      rcases hcoord_ne with ⟨i, hi⟩
      rcases (mem_stdLattice_iff _).mp hvinv i with ⟨m, hm⟩
      have hm0 : m ≠ 0 := by
        intro h0; apply hi
        have h1 : (S + r)⁻¹ * v i = 0 := by simpa [h0] using hm
        exact (mul_eq_zero.mp h1).resolve_left (inv_ne_zero (by linarith))
      have hvi_eq : v i = (S + r) * (m : ℝ) := by
        have h1 : (S + r)⁻¹ * v i = (m : ℝ) := hm
        have := congrArg ((S + r) * ·) h1
        rwa [← mul_assoc, mul_inv_cancel₀ (by linarith), one_mul] at this
      have hvi_abs : S + r ≤ |v i| := by
        rw [hvi_eq, abs_mul, abs_of_pos (by linarith : 0 < S + r), ← Int.cast_abs]
        have hm1 : (1 : ℝ) ≤ ((|m| : ℤ) : ℝ) := by exact_mod_cast Int.one_le_abs hm0
        nlinarith [hS_pos, hr]
      have hxQ := hx_mem_Q x i
      have hyQ := hx_mem_Q y i
      rw [(Finset.mem_filter.mp hx).2] at hxQ
      rw [(Finset.mem_filter.mp hy).2] at hyQ
      have hxy_abs : |x i - y i| ≤ S := abs_le.mpr ⟨by linarith, by linarith⟩
      have htri : |v i| - |x i - y i| ≤ |v i + (x i - y i)| := by
        have h1 := abs_add_le (v i + (x i - y i)) (-(x i - y i))
        rw [show v i + (x i - y i) + -(x i - y i) = v i by ring, abs_neg] at h1
        linarith
      have hnorm_ge : |(v + x - y) i| ≤ ‖v + x - y‖ := by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (v + x - y) i
      have hcomp : (v + x - y) i = v i + (x i - y i) := by simp; ring
      rw [hcomp] at hnorm_ge
      linarith
  -- Combine the volume inequalities!
  refine ⟨S, T_pts, hS_pos, hT_ne, hsep, ?_⟩
  have hvolR : volume.real (Metric.ball (0 : Euc n) R) = unitBallVol n * R ^ n :=
    volume_real_ball_eq 0 hR_pos
  have hVn : 0 < unitBallVol n := unitBallVol_pos n
  have hvolR_pos : 0 < volume.real (Metric.ball (0 : Euc n) R) := by rw [hvolR]; positivity
  have h1 : (1 - η) * δ * (unitBallVol n * R ^ n) ≤ (F.card : ℝ) * (unitBallVol n * (r / 2) ^ n) := by
    have := (lt_div_iff₀ hvolR_pos).mp hR_dens
    rw [hvolR] at this
    exact this.le.trans hvol_le_F
  have h2 : (1 - η) * δ * R ^ n ≤ (K.card : ℝ) * (T_pts.card : ℝ) * (r / 2) ^ n := by
    have hmul : (1 - η) * δ * (unitBallVol n * R ^ n) ≤
        ((K.card : ℝ) * (T_pts.card : ℝ)) * (unitBallVol n * (r / 2) ^ n) :=
      h1.trans (mul_le_mul_of_nonneg_right hF_le_KT (by positivity))
    have hrew1 : (1 - η) * δ * (unitBallVol n * R ^ n) = unitBallVol n * ((1 - η) * δ * R ^ n) := by ring
    have hrew2 : (K.card : ℝ) * (T_pts.card : ℝ) * (unitBallVol n * (r / 2) ^ n) =
        unitBallVol n * ((K.card : ℝ) * (T_pts.card : ℝ) * (r / 2) ^ n) := by ring
    rw [hrew1, hrew2] at hmul
    exact le_of_mul_le_mul_left hmul hVn
  have hK_le : (K.card : ℝ) ≤ unitBallVol n * (R + C_shift) ^ n / S ^ n :=
    (le_div_iff₀ (pow_pos hS_pos n)).mpr hK_vol
  have h3 : (1 - η) * δ * R ^ n ≤
      (unitBallVol n * (R + C_shift) ^ n / S ^ n) * (T_pts.card : ℝ) * (r / 2) ^ n := by
    refine h2.trans ?_
    have := mul_le_mul_of_nonneg_right hK_le (mul_nonneg (Nat.cast_nonneg T_pts.card) (pow_nonneg (half_pos hr).le n))
    linarith
  have h4 : (1 - η) * δ * (R / (R + C_shift)) ^ n * (S / (S + r)) ^ n ≤
      (T_pts.card : ℝ) * unitBallVol n * (r / 2) ^ n / (S + r) ^ n := by
    have hpos_den : 0 < (R + C_shift) ^ n * (S + r) ^ n := by positivity
    have hmul := mul_le_mul_of_nonneg_right h3 (show 0 ≤ S ^ n / ((R + C_shift) ^ n * (S + r) ^ n) by positivity)
    have hLHS : (1 - η) * δ * R ^ n * (S ^ n / ((R + C_shift) ^ n * (S + r) ^ n)) =
        (1 - η) * δ * (R / (R + C_shift)) ^ n * (S / (S + r)) ^ n := by
      rw [div_pow, div_pow]; field_simp [hR_pos.ne', (show R + C_shift ≠ 0 by linarith), hS_pos.ne', (show S + r ≠ 0 by linarith)]
    have hRHS : unitBallVol n * (R + C_shift) ^ n / S ^ n * (T_pts.card : ℝ) * (r / 2) ^ n *
        (S ^ n / ((R + C_shift) ^ n * (S + r) ^ n)) =
        (T_pts.card : ℝ) * unitBallVol n * (r / 2) ^ n / (S + r) ^ n := by
      field_simp [(show R + C_shift ≠ 0 by linarith), hS_pos.ne', (show S + r ≠ 0 by linarith)]
    rw [hLHS, hRHS] at hmul
    exact hmul
  have h5 : (1 - η) ^ 3 * δ ≤ (1 - η) * δ * (R / (R + C_shift)) ^ n * (S / (S + r)) ^ n := by
    have hnn1 : 0 ≤ (1 - η) * δ := mul_nonneg (by linarith) hδ_pos.le
    have hprod : (1 - η) ^ 2 ≤ (R / (R + C_shift)) ^ n * (S / (S + r)) ^ n := by
      rw [sq]; exact mul_le_mul hR_ratio.le hS_ratio.le (by linarith) (by positivity)
    calc (1 - η) ^ 3 * δ = ((1 - η) * δ) * (1 - η) ^ 2 := by ring
      _ ≤ ((1 - η) * δ) * ((R / (R + C_shift)) ^ n * (S / (S + r)) ^ n) :=
          mul_le_mul_of_nonneg_left hprod hnn1
      _ = (1 - η) * δ * (R / (R + C_shift)) ^ n * (S / (S + r)) ^ n := by ring
  exact (mul_le_mul_of_nonneg_right hη3 hδ_pos.le).trans (h5.trans h4)

/-- Every `n ≥ 1` has `DeltaPacking n ≤ 1`. -/
lemma deltaPacking_le_one (n : ℕ) : DeltaPacking n ≤ 1 := by
  unfold DeltaPacking
  by_cases hne : ({δ : ℝ | ∃ (r : ℝ) (X : Set (Euc n)), IsPacking r X ∧ δ = packingUpperDensity r X}).Nonempty
  · refine csSup_le hne ?_
    rintro δ ⟨r, X, _, rfl⟩
    exact packingUpperDensity_le_one r X
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]
    norm_num

/-- **Greedy saturated periodic packing lower bound**: for every `n ≥ 1`, `(1 / 3)^n ≤ DeltaPacking n`.
Obtained by taking a maximum-cardinality `1`-separated subset `T_pts ⊆ [0, 2)^n` and repeating it
with lattice `3 ℤ^n`. -/
theorem deltaPacking_ge_inv_three_pow {n : ℕ} (hn : 1 ≤ n) :
    (1 / 3 : ℝ) ^ n ≤ DeltaPacking n := by
  let Q₀ : Set (Euc n) := {y : Euc n | ∀ i : Fin n, (0 : ℝ) ≤ y i ∧ y i < 2}
  let IsGood (T : Finset (Euc n)) : Prop :=
    (∀ x ∈ T, x ∈ Q₀) ∧ ∀ x ∈ T, ∀ y ∈ T, x ≠ y → (1 : ℝ) ≤ ‖x - y‖
  have hVn : 0 < unitBallVol n := unitBallVol_pos n
  -- Every good `T` has `(#T) * V_n * (1/2)^n ≤ volume.real (B(0, 2√n + 1))`!
  let R_box : ℝ := 2 * Real.sqrt (n : ℝ) + 1
  have hR_box : 0 < R_box := by dsimp only [R_box]; positivity
  let M_cap : ℕ := Nat.floor (volume.real (Metric.ball (0 : Euc n) R_box) / (unitBallVol n * (1 / 2 : ℝ) ^ n)) + 1
  have hcard_le : ∀ T : Finset (Euc n), IsGood T → T.card ≤ M_cap := by
    intro T hT
    have hdisj : Set.PairwiseDisjoint (T : Set (Euc n)) (fun x => Metric.ball x (1 / 2)) := by
      intro x hx y hy hxy
      rw [Function.onFun, Set.disjoint_left]
      intro z hzx hzy
      have hdist := hT.2 x hx y hy hxy
      have h1 : ‖x - z‖ < 1 / 2 := by simpa [dist_eq_norm, norm_sub_rev] using hzx
      have h2 : ‖z - y‖ < 1 / 2 := by simpa [dist_eq_norm] using hzy
      have htri : ‖x - y‖ ≤ ‖x - z‖ + ‖z - y‖ := by
        simpa [sub_add_sub_cancel] using norm_add_le (x - z) (z - y)
      linarith
    have hsub : (⋃ x ∈ T, Metric.ball x (1 / 2)) ⊆ Metric.ball (0 : Euc n) R_box := by
      intro z hz
      simp only [Set.mem_iUnion, Metric.mem_ball, dist_eq_norm, sub_zero] at hz ⊢
      rcases hz with ⟨x, hxT, hzx⟩
      have hx_norm : ‖x‖ ≤ 2 * Real.sqrt (n : ℝ) := by
        have hcoord : ∀ i : Fin n, |x i - (0 : Euc n) i| ≤ 2 := fun i => by
          have h := hT.1 x hxT i
          simp only [PiLp.zero_apply, sub_zero]
          exact abs_le.mpr ⟨by linarith, by linarith⟩
        simpa using norm_sub_le_mul_sqrt_of_coord_le (by norm_num : (0 : ℝ) ≤ 2) hcoord
      have htri : ‖z‖ ≤ ‖z - x‖ + ‖x‖ := by simpa [sub_add_cancel] using norm_add_le (z - x) x
      dsimp only [R_box]; linarith
    have hvol : (T.card : ℝ) * (unitBallVol n * (1 / 2 : ℝ) ^ n) ≤
        volume.real (Metric.ball (0 : Euc n) R_box) := by
      have h1 : volume.real (⋃ x ∈ T, Metric.ball x (1 / 2)) =
          (T.card : ℝ) * (unitBallVol n * (1 / 2 : ℝ) ^ n) := by
        rw [MeasureTheory.measureReal_biUnion_finset hdisj
          (fun _ _ => Metric.isOpen_ball.measurableSet)
          (fun _ _ => Metric.isBounded_ball.measure_lt_top.ne)]
        simp only [volume_real_ball_eq _ (by norm_num : (0 : ℝ) < 1 / 2), Finset.sum_const, nsmul_eq_mul]
      rw [← h1]
      exact MeasureTheory.measureReal_mono hsub Metric.isBounded_ball.measure_lt_top.ne
    have hlt : (T.card : ℝ) < (M_cap : ℝ) := by
      have hdiv := (le_div_iff₀ (show 0 < unitBallVol n * (1 / 2 : ℝ) ^ n by positivity)).mpr hvol
      have hfl : volume.real (Metric.ball (0 : Euc n) R_box) / (unitBallVol n * (1 / 2 : ℝ) ^ n) < (M_cap : ℝ) := by
        dsimp only [M_cap]; exact_mod_cast Nat.lt_floor_add_one _
      linarith
    exact (Nat.cast_lt.mp hlt).le
  -- Pick maximum cardinality `k_max ≤ M_cap` with `∃ T, IsGood T ∧ T.card = k_max`!
  classical
  let P_card (k : ℕ) : Prop := ∃ T : Finset (Euc n), IsGood T ∧ T.card = k
  have hP0 : P_card 0 := ⟨∅, ⟨fun _ h => absurd h (Finset.notMem_empty _), fun _ h => absurd h (Finset.notMem_empty _)⟩, rfl⟩
  let k_max : ℕ := Nat.findGreatest P_card M_cap
  have hP_max : P_card k_max := Nat.findGreatest_spec (Nat.zero_le M_cap) hP0
  rcases hP_max with ⟨T, hT_good, hT_card⟩
  -- Maximality implies `Q₀ ⊆ ⋃ x ∈ T, Metric.ball x 1`!
  have hcov_Q0 : Q₀ ⊆ ⋃ x ∈ T, Metric.ball x 1 := by
    intro y hy
    by_contra hnot
    simp only [Set.mem_iUnion, Metric.mem_ball, dist_eq_norm, not_exists, not_lt] at hnot
    have hy_notT : y ∉ T := fun hyT => by
      have := hnot y hyT; simp at this; linarith
    have hT' : IsGood (insert y T) := by
      refine ⟨fun x hx => ?_, fun x hx z hz hxz => ?_⟩
      · rcases Finset.mem_insert.mp hx with rfl | hxT
        · exact hy
        · exact hT_good.1 x hxT
      · rcases Finset.mem_insert.mp hx with rfl | hxT <;> rcases Finset.mem_insert.mp hz with rfl | hzT
        · exact absurd rfl hxz
        · exact hnot z hzT
        · rw [norm_sub_rev]; exact hnot x hxT
        · exact hT_good.2 x hxT z hzT hxz
    have hcard' : (insert y T).card = k_max + 1 := by
      rw [Finset.card_insert_of_notMem hy_notT, hT_card]
    have hle_cap : k_max + 1 ≤ M_cap := hcard' ▸ hcard_le (insert y T) hT'
    have hgt : k_max + 1 ≤ k_max := Nat.le_findGreatest hle_cap ⟨insert y T, hT', hcard'⟩
    omega
  have hT_vol : (2 : ℝ) ^ n ≤ (T.card : ℝ) * unitBallVol n := by
    have hQ0_vol : volume.real Q₀ = (2 : ℝ) ^ n := by
      simpa [Q₀] using volume_real_cube (n := n) (fun _ => (0 : ℝ)) (by norm_num : (0 : ℝ) ≤ 2)
    have hU_le : volume.real (⋃ x ∈ T, Metric.ball x 1) ≤ (T.card : ℝ) * unitBallVol n := by
      calc volume.real (⋃ x ∈ T, Metric.ball x 1)
          ≤ ∑ x ∈ T, volume.real (Metric.ball x 1) :=
            MeasureTheory.measureReal_biUnion_finset_le T (fun x => Metric.ball x 1)
        _ = (T.card : ℝ) * unitBallVol n := by
            simp only [volume_real_ball_eq _ zero_lt_one, one_pow, mul_one, Finset.sum_const, nsmul_eq_mul]
    rw [← hQ0_vol]
    exact (MeasureTheory.measureReal_mono hcov_Q0
      ((lt_of_le_of_lt (measure_biUnion_finset_le T _)
        (ENNReal.sum_lt_top.mpr fun _ _ => Metric.isBounded_ball.measure_lt_top)).ne)).trans hU_le
  -- Periodize `T` on lattice `3 ℤ^n`: `X = {3 k + c | k : Fin n → ℤ, c ∈ T}`!
  let X : Set (Euc n) := {z : Euc n | ∃ (k : Fin n → ℤ) (c : Euc n), c ∈ T ∧ z = (3 : ℝ) • intVec k + c}
  have hX_pack : IsPacking 1 X := by
    refine ⟨one_pos, fun x hx y hy hxy => ?_⟩
    rcases hx with ⟨kx, cx, hcx, rfl⟩
    rcases hy with ⟨ky, cy, hcy, rfl⟩
    by_cases hk : kx = ky
    · subst hk
      have hne : cx ≠ cy := fun h => hxy (by rw [h])
      simpa [add_sub_add_left_eq_sub] using hT_good.2 cx hcx cy hcy hne
    · have hne_i : ∃ i : Fin n, kx i ≠ ky i := by
        by_contra hall; push Not at hall; exact hk (funext hall)
      rcases hne_i with ⟨i, hi⟩
      have hdiff_ge : (3 : ℝ) ≤ |(3 : ℝ) * (kx i : ℝ) - (3 : ℝ) * (ky i : ℝ)| := by
        have h1 : (3 : ℝ) * (kx i : ℝ) - (3 : ℝ) * (ky i : ℝ) = 3 * ((kx i - ky i : ℤ) : ℝ) := by
          push_cast; ring
        rw [h1, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3), ← Int.cast_abs]
        have hge1 : (1 : ℝ) ≤ ((|kx i - ky i| : ℤ) : ℝ) := by
          exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr hi)
        linarith
      have hcxQ := hT_good.1 cx hcx i
      have hcyQ := hT_good.1 cy hcy i
      have hc_le : |cx i - cy i| ≤ 2 := abs_le.mpr ⟨by linarith, by linarith⟩
      have hnorm_ge : |(((3 : ℝ) • intVec kx + cx) - ((3 : ℝ) • intVec ky + cy)) i| ≤
          ‖((3 : ℝ) • intVec kx + cx) - ((3 : ℝ) • intVec ky + cy)‖ := by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (((3 : ℝ) • intVec kx + cx) - ((3 : ℝ) • intVec ky + cy)) i
      have hcomp : (((3 : ℝ) • intVec kx + cx) - ((3 : ℝ) • intVec ky + cy)) i =
          ((3 : ℝ) * (kx i : ℝ) - (3 : ℝ) * (ky i : ℝ)) + (cx i - cy i) := by
        simp [intVec]; ring
      rw [hcomp] at hnorm_ge
      have htri : |(3 : ℝ) * (kx i : ℝ) - (3 : ℝ) * (ky i : ℝ)| - |cx i - cy i| ≤
          |((3 : ℝ) * (kx i : ℝ) - (3 : ℝ) * (ky i : ℝ)) + (cx i - cy i)| := by
        have h1 := abs_add_le (((3 : ℝ) * (kx i : ℝ) - (3 : ℝ) * (ky i : ℝ)) + (cx i - cy i)) (-(cx i - cy i))
        rw [show ((3 : ℝ) * (kx i : ℝ) - (3 : ℝ) * (ky i : ℝ)) + (cx i - cy i) + -(cx i - cy i) =
          (3 : ℝ) * (kx i : ℝ) - (3 : ℝ) * (ky i : ℝ) by ring, abs_neg] at h1
        linarith
      linarith
  -- Lower bound `packingUpperDensity 1 X ≥ (T.card * V_n * (1/2)^n) / 3^n ≥ (1/3)^n`!
  have hX_dens : (1 / 3 : ℝ) ^ n ≤ packingUpperDensity 1 X := by
    let C_in : ℝ := 3 * Real.sqrt (n : ℝ) + 1
    have hC_in : 0 < C_in := by dsimp only [C_in]; positivity
    have hR_lb : ∀ R : ℝ, C_in < R →
        ((R - C_in) / R) ^ n * ((1 / 3 : ℝ) ^ n) ≤
          volume.real (Metric.ball (0 : Euc n) R ∩ ⋃ x ∈ X, Metric.ball x (1 / 2)) /
            volume.real (Metric.ball (0 : Euc n) R) := by
      intro R hR
      have hR_pos : 0 < R := lt_trans hC_in hR
      let K_R : Set (Fin n → ℤ) := {k : Fin n → ℤ | ∃ y ∈ Metric.ball (0 : Euc n) (R - C_in),
        ∀ i : Fin n, (3 : ℝ) * (k i : ℝ) ≤ y i ∧ y i < (3 : ℝ) * (k i : ℝ) + 3}
      have hKR_fin : K_R.Finite := by
        -- Each `k ∈ K_R` has `|3 k_i| ≤ R + 3`, finitely many integer tuples!
        let M : ℤ := ⌈R / 3⌉ + 2
        refine (Set.Finite.pi fun _ : Fin n => Set.finite_Icc (-M) M).subset fun k hk => ?_
        rcases hk with ⟨y, hyB, hyQ⟩
        intro i _
        have hy_norm : |y i| ≤ R := by
          have h1 : ‖y‖ < R - C_in := by simpa [Metric.mem_ball, dist_zero_right] using hyB
          have h2 : |y i| ≤ ‖y‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le y i
          linarith
        have hki := hyQ i
        have hM_ge : R / 3 + 2 ≤ (M : ℝ) := by
          dsimp only [M]; push_cast; linarith [Int.le_ceil (R / 3)]
        have hlo : (-M : ℝ) ≤ (k i : ℝ) := by linarith [(abs_le.mp hy_norm).1]
        have hhi : (k i : ℝ) ≤ (M : ℝ) := by linarith [(abs_le.mp hy_norm).2]
        exact ⟨by exact_mod_cast hlo, by exact_mod_cast hhi⟩
      let Kfin : Finset (Fin n → ℤ) := hKR_fin.toFinset
      let Q3 : (Fin n → ℤ) → Set (Euc n) := fun k =>
        {y : Euc n | ∀ i : Fin n, (3 : ℝ) * (k i : ℝ) ≤ y i ∧ y i < (3 : ℝ) * (k i : ℝ) + 3}
      have hball_cov : Metric.ball (0 : Euc n) (R - C_in) ⊆ ⋃ k ∈ Kfin, Q3 k := by
        intro y hy
        simp only [Set.mem_iUnion]
        let k : Fin n → ℤ := fun i => ⌊y i / 3⌋
        have hyQ : y ∈ Q3 k := fun i => by
          have h1 := Int.floor_le (y i / 3)
          have h2 := Int.lt_floor_add_one (y i / 3)
          exact ⟨by linarith [(le_div_iff₀ (by norm_num : (0 : ℝ) < 3)).mp h1],
                 by linarith [(div_lt_iff₀ (by norm_num : (0 : ℝ) < 3)).mp h2]⟩
        exact ⟨k, hKR_fin.mem_toFinset.mpr ⟨y, hy, hyQ⟩, hyQ⟩
      have hKR_card : unitBallVol n * (R - C_in) ^ n ≤ (Kfin.card : ℝ) * (3 : ℝ) ^ n := by
        rw [← volume_real_ball_eq (0 : Euc n) (by linarith : 0 < R - C_in)]
        calc volume.real (Metric.ball (0 : Euc n) (R - C_in))
            ≤ volume.real (⋃ k ∈ Kfin, Q3 k) :=
              MeasureTheory.measureReal_mono hball_cov
                ((lt_of_le_of_lt (measure_biUnion_finset_le Kfin Q3)
                  (ENNReal.sum_lt_top.mpr fun k hk => by
                    have hbdd : Q3 k ⊆ Metric.ball (0 : Euc n) (R + 3 * Real.sqrt (n : ℝ)) := by
                      intro z hz
                      rcases hKR_fin.mem_toFinset.mp hk with ⟨y, hyB, hyQ⟩
                      have hcoord : ∀ i, |z i - y i| ≤ 3 := fun i =>
                        abs_le.mpr ⟨by linarith [hz i, hyQ i], by linarith [hz i, hyQ i]⟩
                      have hdist := norm_sub_le_mul_sqrt_of_coord_le (by norm_num : (0 : ℝ) ≤ 3) hcoord
                      have htri : ‖z‖ ≤ ‖z - y‖ + ‖y‖ := by simpa [sub_add_cancel] using norm_add_le (z - y) y
                      have hyR : ‖y‖ < R - C_in := by simpa [Metric.mem_ball, dist_zero_right] using hyB
                      rw [Metric.mem_ball, dist_zero_right]; linarith
                    exact lt_of_le_of_lt (measure_mono hbdd) Metric.isBounded_ball.measure_lt_top)).ne)
          _ ≤ ∑ k ∈ Kfin, volume.real (Q3 k) := MeasureTheory.measureReal_biUnion_finset_le Kfin Q3
          _ = (Kfin.card : ℝ) * (3 : ℝ) ^ n := by
              simp only [Q3, volume_real_cube (S := 3) _ (by norm_num : (0 : ℝ) ≤ 3), Finset.sum_const, nsmul_eq_mul]
      -- Every ball `B(3 k + c, 1/2)` for `k ∈ Kfin, c ∈ T` lies inside `B(0, R) ∩ ⋃_{x ∈ X} B(x, 1/2)`!
      let Pts : Finset (Euc n) := (Kfin ×ˢ T).image (fun p => (3 : ℝ) • intVec p.1 + p.2)
      have hinj : Set.InjOn (fun p : (Fin n → ℤ) × Euc n => (3 : ℝ) • intVec p.1 + p.2)
          ((Kfin ×ˢ T : Finset _) : Set _) := by
        intro p₁ hp₁ p₂ hp₂ heq
        have hc₁ := hT_good.1 p₁.2 (Finset.mem_product.mp (Finset.mem_coe.mp hp₁)).2
        have hc₂ := hT_good.1 p₂.2 (Finset.mem_product.mp (Finset.mem_coe.mp hp₂)).2
        have hk : p₁.1 = p₂.1 := by
          ext i
          have hi : (3 : ℝ) * (p₁.1 i : ℝ) + p₁.2 i = (3 : ℝ) * (p₂.1 i : ℝ) + p₂.2 i := by
            have := congrArg (fun v : Euc n => v i) heq
            simpa [intVec] using this
          have h1 := hc₁ i; have h2 := hc₂ i
          have hlt1 : (p₁.1 i : ℝ) < (p₂.1 i : ℝ) + 1 := by linarith
          have hlt2 : (p₂.1 i : ℝ) < (p₁.1 i : ℝ) + 1 := by linarith
          have hz1 : p₁.1 i < p₂.1 i + 1 := by exact_mod_cast hlt1
          have hz2 : p₂.1 i < p₁.1 i + 1 := by exact_mod_cast hlt2
          omega
        have hc : p₁.2 = p₂.2 := by
          dsimp only at heq; rw [hk] at heq; exact add_left_cancel heq
        exact Prod.ext hk hc
      have hPts_card : Pts.card = Kfin.card * T.card := by
        rw [Finset.card_image_of_injOn hinj, Finset.card_product]
      have hPts_sub_X : ∀ x ∈ Pts, x ∈ X := fun x hx => by
        rcases Finset.mem_image.mp hx with ⟨⟨k, c⟩, hkc, rfl⟩
        exact ⟨k, c, (Finset.mem_product.mp hkc).2, rfl⟩
      have hPts_balls_sub : (⋃ x ∈ Pts, Metric.ball x (1 / 2)) ⊆
          Metric.ball (0 : Euc n) R ∩ ⋃ x ∈ X, Metric.ball x (1 / 2) := by
        intro z hz
        simp only [Set.mem_iUnion] at hz
        rcases hz with ⟨x, hxPts, hzx⟩
        refine ⟨?_, Set.mem_iUnion.mpr ⟨x, Set.mem_iUnion.mpr ⟨hPts_sub_X x hxPts, hzx⟩⟩⟩
        rcases Finset.mem_image.mp hxPts with ⟨⟨k, c⟩, hkc, rfl⟩
        rcases hKR_fin.mem_toFinset.mp (Finset.mem_product.mp hkc).1 with ⟨y, hyB, hyQ⟩
        have hcQ := hT_good.1 c (Finset.mem_product.mp hkc).2
        have hcoord : ∀ i : Fin n, |((3 : ℝ) • intVec k + c) i - y i| ≤ 3 := fun i => by
          have h1 := hyQ i; have h2 := hcQ i
          simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, intVec]
          exact abs_le.mpr ⟨by linarith, by linarith⟩
        have hdist := norm_sub_le_mul_sqrt_of_coord_le (by norm_num : (0 : ℝ) ≤ 3) hcoord
        have hzx_n : ‖z - ((3 : ℝ) • intVec k + c)‖ < 1 / 2 := by simpa [Metric.mem_ball, dist_eq_norm] using hzx
        have hy_n : ‖y‖ < R - C_in := by simpa [Metric.mem_ball, dist_zero_right] using hyB
        have htri1 : ‖z‖ ≤ ‖z - ((3 : ℝ) • intVec k + c)‖ + ‖(3 : ℝ) • intVec k + c‖ := by
          simpa [sub_add_cancel] using norm_add_le (z - ((3 : ℝ) • intVec k + c)) ((3 : ℝ) • intVec k + c)
        have htri2 : ‖(3 : ℝ) • intVec k + c‖ ≤ ‖((3 : ℝ) • intVec k + c) - y‖ + ‖y‖ := by
          simpa [sub_add_cancel] using norm_add_le (((3 : ℝ) • intVec k + c) - y) y
        rw [Metric.mem_ball, dist_zero_right]
        dsimp only [C_in] at hy_n; linarith
      have hPts_disj : Set.PairwiseDisjoint (Pts : Set (Euc n)) (fun x => Metric.ball x (1 / 2)) := by
        intro x hx y hy hxy
        rw [Function.onFun, Set.disjoint_left]
        intro z hzx hzy
        have hdist := hX_pack.2 x (hPts_sub_X x hx) y (hPts_sub_X y hy) hxy
        have h1 : ‖x - z‖ < 1 / 2 := by simpa [dist_eq_norm, norm_sub_rev] using hzx
        have h2 : ‖z - y‖ < 1 / 2 := by simpa [dist_eq_norm] using hzy
        have htri : ‖x - y‖ ≤ ‖x - z‖ + ‖z - y‖ := by
          simpa [sub_add_sub_cancel] using norm_add_le (x - z) (z - y)
        linarith
      have hvol_Pts : (Kfin.card : ℝ) * (T.card : ℝ) * (unitBallVol n * (1 / 2 : ℝ) ^ n) ≤
          volume.real (Metric.ball (0 : Euc n) R ∩ ⋃ x ∈ X, Metric.ball x (1 / 2)) := by
        have h1 : volume.real (⋃ x ∈ Pts, Metric.ball x (1 / 2)) =
            (Kfin.card : ℝ) * (T.card : ℝ) * (unitBallVol n * (1 / 2 : ℝ) ^ n) := by
          rw [MeasureTheory.measureReal_biUnion_finset hPts_disj
            (fun _ _ => Metric.isOpen_ball.measurableSet)
            (fun _ _ => Metric.isBounded_ball.measure_lt_top.ne)]
          simp only [volume_real_ball_eq _ (by norm_num : (0 : ℝ) < 1 / 2), Finset.sum_const, nsmul_eq_mul,
            hPts_card, Nat.cast_mul]
        rw [← h1]
        exact MeasureTheory.measureReal_mono hPts_balls_sub
          ((lt_of_le_of_lt (measure_mono Set.inter_subset_left) Metric.isBounded_ball.measure_lt_top).ne)
      rw [volume_real_ball_eq (0 : Euc n) hR_pos, le_div_iff₀ (mul_pos hVn (pow_pos hR_pos n))]
      have hprod : ((R - C_in) / R) ^ n * (1 / 3 : ℝ) ^ n * (unitBallVol n * R ^ n) =
          (unitBallVol n * (R - C_in) ^ n / 3 ^ n) * ((2 : ℝ) ^ n * (1 / 2 : ℝ) ^ n) := by
        rw [div_pow, div_pow, one_pow, show (2 : ℝ) ^ n * (1 / 2 : ℝ) ^ n = 1 by
          rw [← mul_pow]; norm_num]
        field_simp [hR_pos.ne']
      rw [hprod]
      have hK_ge : unitBallVol n * (R - C_in) ^ n / (3 : ℝ) ^ n ≤ (Kfin.card : ℝ) :=
        (div_le_iff₀ (by positivity)).mpr hKR_card
      calc (unitBallVol n * (R - C_in) ^ n / 3 ^ n) * ((2 : ℝ) ^ n * (1 / 2 : ℝ) ^ n)
          ≤ (Kfin.card : ℝ) * (((T.card : ℝ) * unitBallVol n) * (1 / 2 : ℝ) ^ n) :=
            mul_le_mul hK_ge (mul_le_mul_of_nonneg_right hT_vol (by positivity)) (by positivity) (Nat.cast_nonneg _)
        _ = (Kfin.card : ℝ) * (T.card : ℝ) * (unitBallVol n * (1 / 2 : ℝ) ^ n) := by ring
        _ ≤ volume.real (Metric.ball (0 : Euc n) R ∩ ⋃ x ∈ X, Metric.ball x (1 / 2)) := hvol_Pts
    -- Let `R → ∞`: `((R - C_in) / R)^n * (1/3)^n → (1/3)^n`!
    have hlim : Tendsto (fun R : ℝ => ((R - C_in) / R) ^ n * (1 / 3 : ℝ) ^ n) atTop (𝓝 ((1 / 3 : ℝ) ^ n)) := by
      have h1 : Tendsto (fun R : ℝ => 1 - C_in / R) atTop (𝓝 (1 - 0)) :=
        tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop tendsto_id)
      rw [sub_zero] at h1
      have h2 : Tendsto (fun R : ℝ => ((R - C_in) / R) ^ n) atTop (𝓝 1) := by
        rw [← one_pow n]
        refine (h1.pow n).congr' ?_
        filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with R hR
        congr 1; field_simp [hR.ne']
      simpa using h2.mul tendsto_const_nhds
    unfold packingUpperDensity
    have hbdd : Filter.IsBoundedUnder (· ≤ ·) atTop (fun R : ℝ =>
        volume.real (Metric.ball (0 : Euc n) R ∩ ⋃ x ∈ X, Metric.ball x (1 / 2)) /
          volume.real (Metric.ball (0 : Euc n) R)) := by
      refine ⟨1, Filter.eventually_map.mpr ?_⟩
      filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with R hR
      have hvol_pos : 0 < volume.real (Metric.ball (0 : Euc n) R) := by
        rw [volume_real_ball_eq 0 hR]; exact mul_pos hVn (pow_pos hR n)
      rw [div_le_one hvol_pos]
      exact MeasureTheory.measureReal_mono Set.inter_subset_left Metric.isBounded_ball.measure_lt_top.ne
    have hlim_le : limsup (fun R : ℝ => ((R - C_in) / R) ^ n * (1 / 3 : ℝ) ^ n) atTop ≤
        limsup (fun R : ℝ =>
          volume.real (Metric.ball (0 : Euc n) R ∩ ⋃ x ∈ X, Metric.ball x (1 / 2)) /
            volume.real (Metric.ball (0 : Euc n) R)) atTop :=
      Filter.limsup_le_limsup (by filter_upwards [Filter.eventually_gt_atTop C_in] with R hR; exact hR_lb R hR)
        hlim.isCoboundedUnder_le
        hbdd
    rw [hlim.limsup_eq] at hlim_le
    exact hlim_le
  refine hX_dens.trans (le_csSup ⟨1, ?_⟩ ⟨1, X, hX_pack, rfl⟩)
  rintro _ ⟨r, Y, _, rfl⟩
  exact packingUpperDensity_le_one r Y

/-! ### 3. Headline Theorems (B): Sphere Packing Asymptotic Density & Log-Density Exponent -/

/-- Auxiliary: `(2 : ℝ) ^ (2 / (n : ℝ)) → 1` as `n → ∞`. -/
lemma tendsto_two_rpow_two_div_nat :
    Tendsto (fun n : ℕ => (2 : ℝ) ^ (2 / (n : ℝ))) atTop (𝓝 1) := by
  have h0 : Tendsto (fun n : ℕ => 2 / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have h1 : Tendsto (fun n : ℕ => Real.exp (Real.log 2 * (2 / (n : ℝ)))) atTop (𝓝 (Real.exp (Real.log 2 * 0))) :=
    (Real.continuous_exp.tendsto _).comp (tendsto_const_nhds.mul h0)
  simp only [mul_zero, Real.exp_zero] at h1
  refine h1.congr fun n => ?_
  rw [Real.rpow_def_of_pos two_pos]

/-- **Theorem (B), root form**: `limsup_{n → ∞} Δ_n^(2/n) ≤ e / (2π)`. -/
theorem thm_B_rate : Thm_B_rate := by
  unfold Thm_B_rate
  have hcob : Filter.IsCoboundedUnder (· ≤ ·) atTop (fun n : ℕ => (DeltaPacking n) ^ (2 / (n : ℝ))) :=
    Filter.isCoboundedUnder_le_of_le atTop (x := 0) fun n =>
      Real.rpow_nonneg (by
        by_cases hn : 1 ≤ n
        · exact le_trans (by positivity) (deltaPacking_ge_inv_three_pow hn)
        · have hn0 : n = 0 := by omega
          subst hn0
          unfold DeltaPacking
          have hne : ({δ : ℝ | ∃ (r : ℝ) (X : Set (Euc 0)), IsPacking r X ∧ δ = packingUpperDensity r X}).Nonempty :=
            ⟨packingUpperDensity 1 ∅, 1, ∅, ⟨one_pos, fun _ h => absurd h (Set.notMem_empty _)⟩, rfl⟩
          exact le_trans (packingUpperDensity_nonneg 1 ∅)
            (le_csSup ⟨1, by rintro _ ⟨r, X, _, rfl⟩; exact packingUpperDensity_le_one r X⟩
              ⟨1, ∅, ⟨one_pos, fun _ h => absurd h (Set.notMem_empty _)⟩, rfl⟩)) _
  -- Show for every `ε > 0`, eventually `(DeltaPacking n)^(2/n) ≤ e/(2π) + ε`!
  have hev : ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      (DeltaPacking n) ^ (2 / (n : ℝ)) ≤ Real.exp 1 / (2 * Real.pi) + ε := by
    intro ε hε
    have hlim_prod : Tendsto
        (fun n : ℕ => (2 : ℝ) ^ (2 / (n : ℝ)) * ((n : ℝ) * (unitBallVol n) ^ (2 / (n : ℝ)) / 4))
        atTop (𝓝 (1 * (2 * Real.pi * Real.exp 1 / 4))) :=
      tendsto_two_rpow_two_div_nat.mul (tendsto_mul_unitBallVol_rpow.div_const 4)
    have htarget : 1 * (2 * Real.pi * Real.exp 1 / 4) * (1 / Real.pi ^ 2) = Real.exp 1 / (2 * Real.pi) := by
      field_simp [Real.pi_pos.ne']; ring
    -- Pick `δ > 0` small enough that `(π e / 2 + δ) * (1/π² + δ) ≤ e/(2π) + ε`:
    let A0 : ℝ := 2 * Real.pi * Real.exp 1 / 4
    have hA0_pos : 0 < A0 := by dsimp only [A0]; positivity
    have hcont : ContinuousAt (fun x : ℝ × ℝ => x.1 * x.2) (A0, 1 / Real.pi ^ 2) :=
      continuous_fst.mul continuous_snd |>.continuousAt
    have hball_mem : Set.Iio (Real.exp 1 / (2 * Real.pi) + ε) ∈ 𝓝 (A0 * (1 / Real.pi ^ 2)) := by
      have heq : A0 * (1 / Real.pi ^ 2) = Real.exp 1 / (2 * Real.pi) := by
        dsimp only [A0]; field_simp [Real.pi_pos.ne']; ring
      rw [heq]; exact Iio_mem_nhds (by linarith)
    rcases Metric.mem_nhds_iff.mp (hcont.preimage_mem_nhds hball_mem) with ⟨δ, hδ_pos, hδ_ball⟩
    rcases crossingPair_r_sq_rho_le (half_pos hδ_pos) with ⟨N₁, hN₁_ge1, hcross_ub⟩
    have hlim_ev : ∀ᶠ n : ℕ in atTop,
        |(2 : ℝ) ^ (2 / (n : ℝ)) * ((n : ℝ) * (unitBallVol n) ^ (2 / (n : ℝ)) / 4) - A0| < δ / 2 := by
      have h1 : Tendsto
          (fun n : ℕ => (2 : ℝ) ^ (2 / (n : ℝ)) * ((n : ℝ) * (unitBallVol n) ^ (2 / (n : ℝ)) / 4))
          atTop (𝓝 A0) := by simpa [A0] using hlim_prod
      rcases Metric.tendsto_atTop.mp h1 (δ / 2) (half_pos hδ_pos) with ⟨N, hN⟩
      exact Filter.eventually_atTop.mpr ⟨N, fun n hn => by simpa [Real.dist_eq] using hN n hn⟩
    filter_upwards [hlim_ev, Filter.eventually_ge_atTop N₁] with n hn_lim hn_ge
    have hn1 : 1 ≤ n := le_trans hN₁_ge1 hn_ge
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
    have hDP_pos : 0 < DeltaPacking n := lt_of_lt_of_le (by positivity) (deltaPacking_ge_inv_three_pow hn1)
    -- Choose a packing `X` with `packingUpperDensity r X ≥ (3/4) * DeltaPacking n` and approximate with `1 - 1/3 = 2/3` so `2/3 * 3/4 = 1/2`!
    have hlt_sup : (3 / 4 : ℝ) * DeltaPacking n < DeltaPacking n := by linarith
    have hpack_ne : {δ : ℝ | ∃ (r : ℝ) (X : Set (Euc n)), IsPacking r X ∧ δ = packingUpperDensity r X}.Nonempty :=
      ⟨packingUpperDensity 1 ∅, 1, ∅, ⟨one_pos, fun _ h => absurd h (Set.notMem_empty _)⟩, rfl⟩
    rcases exists_lt_of_lt_csSup hpack_ne hlt_sup with ⟨δX, ⟨r, X, hX, rfl⟩, hδX_gt⟩
    have hδX_pos : 0 < packingUpperDensity r X := lt_trans (by positivity) hδX_gt
    rcases periodic_approx_packing hn1 hX hδX_pos (show (0 : ℝ) < 1 / 3 by norm_num) (by norm_num) with
      ⟨S, T_pts, hS_pos, hT_ne, hsep, hper_ge⟩
    let L := scaleLattice (S + r) (stdLattice n)
    have hL : IsFullRankLattice L := scaleLattice_isFullRank (stdLattice_isFullRank n) (by linarith [hX.1])
    have hcov_L : covol L = (S + r) ^ n := by
      dsimp only [L]
      rw [covol_scaleLattice (stdLattice_isFullRank n) (by linarith [hX.1]), covol_stdLattice, mul_one]
    let P := periodicCrossingPair hn1 hL hT_ne hX.1 hsep
    let ρ : ℝ := (T_pts.card : ℝ) / (S + r) ^ n
    have hρ_pos : 0 < ρ := div_pos (Nat.cast_pos.mpr hT_ne.card_pos) (pow_pos (by linarith [hX.1]) n)
    have hρ_eq : ρ = P.ν.real {(0 : ℝ)} := by
      rw [periodicCrossingPair_nu_zero, hcov_L]
    have hcross_n := hcross_ub n hn_ge hX.1 hρ_pos P hρ_eq.le
    have hhalf_le : DeltaPacking n / 2 ≤ ρ * unitBallVol n * (r / 2) ^ n := by
      calc DeltaPacking n / 2 = (1 - 1 / 3) * ((3 / 4) * DeltaPacking n) := by ring
        _ ≤ (1 - 1 / 3) * packingUpperDensity r X := mul_le_mul_of_nonneg_left hδX_gt.le (by norm_num)
        _ ≤ (T_pts.card : ℝ) * unitBallVol n * (r / 2) ^ n / (S + r) ^ n := hper_ge
        _ = ρ * unitBallVol n * (r / 2) ^ n := by dsimp only [ρ]; ring
    have hDP_le : DeltaPacking n ≤ 2 * (ρ * unitBallVol n * (r / 2) ^ n) := by linarith
    have hrpow_le : (DeltaPacking n) ^ (2 / (n : ℝ)) ≤
        (2 * (ρ * unitBallVol n * (r / 2) ^ n)) ^ (2 / (n : ℝ)) :=
      Real.rpow_le_rpow hDP_pos.le hDP_le (by positivity)
    have hVn : 0 < unitBallVol n := unitBallVol_pos n
    have hr_pos : 0 < r := hX.1
    have hrpow_eq : (2 * (ρ * unitBallVol n * (r / 2) ^ n)) ^ (2 / (n : ℝ)) =
        ((2 : ℝ) ^ (2 / (n : ℝ)) * ((n : ℝ) * (unitBallVol n) ^ (2 / (n : ℝ)) / 4)) *
          (r ^ 2 * ρ ^ (2 / (n : ℝ)) / (n : ℝ)) := by
      have hr2 : ((r / 2) ^ n) ^ (2 / (n : ℝ)) = r ^ 2 / 4 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (half_pos hr_pos).le,
          mul_div_cancel₀ _ hn_pos.ne', Real.rpow_two, div_pow]
        norm_num
      rw [Real.mul_rpow two_pos.le (by positivity), Real.mul_rpow (by positivity) (by positivity),
        Real.mul_rpow hρ_pos.le hVn.le, hr2]
      field_simp [hn_pos.ne']
    rw [hrpow_eq] at hrpow_le
    have hprod_le : ((2 : ℝ) ^ (2 / (n : ℝ)) * ((n : ℝ) * (unitBallVol n) ^ (2 / (n : ℝ)) / 4)) *
        (r ^ 2 * ρ ^ (2 / (n : ℝ)) / (n : ℝ)) ≤
        ((2 : ℝ) ^ (2 / (n : ℝ)) * ((n : ℝ) * (unitBallVol n) ^ (2 / (n : ℝ)) / 4)) *
          (1 / Real.pi ^ 2 + δ / 2) :=
      mul_le_mul_of_nonneg_left hcross_n (by positivity)
    have hmem_ball : ((2 : ℝ) ^ (2 / (n : ℝ)) * ((n : ℝ) * (unitBallVol n) ^ (2 / (n : ℝ)) / 4),
        1 / Real.pi ^ 2 + δ / 2) ∈ Metric.ball (A0, 1 / Real.pi ^ 2) δ := by
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
      refine ⟨?_, ?_⟩
      · simpa [Real.dist_eq] using lt_trans hn_lim (half_lt_self hδ_pos)
      · rw [Real.dist_eq, show 1 / Real.pi ^ 2 + δ / 2 - 1 / Real.pi ^ 2 = δ / 2 by ring,
          abs_of_pos (half_pos hδ_pos)]
        exact half_lt_self hδ_pos
    exact (hrpow_le.trans hprod_le).trans (hδ_ball hmem_ball).le
  by_contra hgt
  push Not at hgt
  let ε := (limsup (fun n : ℕ => (DeltaPacking n) ^ (2 / (n : ℝ))) atTop - Real.exp 1 / (2 * Real.pi)) / 2
  have hε : 0 < ε := by dsimp only [ε]; linarith
  have hle := Filter.limsup_le_of_le hcob (hev ε hε)
  dsimp only [ε] at hle; linarith

/-- **Theorem (B), log-density form**: `limsup_{n → ∞} (log₂ Δ_n) / n ≤ -α`. -/
theorem thm_B_log2 : Thm_B_log2 := by
  unfold Thm_B_log2
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hcob : Filter.IsCoboundedUnder (· ≤ ·) atTop
      (fun n : ℕ => Real.logb 2 (DeltaPacking n) / (n : ℝ)) := by
    refine Filter.isCoboundedUnder_le_of_eventually_le atTop (x := -Real.logb 2 3) ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hge := deltaPacking_ge_inv_three_pow hn
    have hlog_ge : Real.logb 2 ((1 / 3 : ℝ) ^ n) ≤ Real.logb 2 (DeltaPacking n) :=
      Real.logb_le_logb_of_le one_lt_two (by positivity) hge
    have hlog_pow : Real.logb 2 ((1 / 3 : ℝ) ^ n) = -(n : ℝ) * Real.logb 2 3 := by
      rw [Real.logb_pow, one_div, Real.logb_inv]; ring
    rw [hlog_pow] at hlog_ge
    rw [le_div_iff₀ hn_pos]
    linarith
  have hev : ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      Real.logb 2 (DeltaPacking n) / (n : ℝ) ≤ -alphaRate + ε := by
    intro ε hε
    -- Use `thm_B_rate`: `limsup Δ_n^(2/n) ≤ e / (2π)`, so eventually `Δ_n^(2/n) < (e/(2π)) * 2^(2ε)`!
    have hgt : Real.exp 1 / (2 * Real.pi) < Real.exp 1 / (2 * Real.pi) * (2 : ℝ) ^ (2 * ε) := by
      have h2gt : (1 : ℝ) < (2 : ℝ) ^ (2 * ε) := Real.one_lt_rpow one_lt_two (by linarith)
      have hbase : 0 < Real.exp 1 / (2 * Real.pi) := by positivity
      nlinarith
    have hbdd : Filter.IsBoundedUnder (· ≤ ·) atTop (fun n : ℕ => (DeltaPacking n) ^ (2 / (n : ℝ))) := by
      refine ⟨1, Filter.eventually_map.mpr ?_⟩
      filter_upwards [Filter.eventually_ge_atTop 1] with n hn
      have hDP_pos : 0 < DeltaPacking n := lt_of_lt_of_le (by positivity) (deltaPacking_ge_inv_three_pow hn)
      exact Real.rpow_le_one hDP_pos.le (deltaPacking_le_one n) (by positivity)
    have hlt_lim : limsup (fun n : ℕ => (DeltaPacking n) ^ (2 / (n : ℝ))) atTop <
        Real.exp 1 / (2 * Real.pi) * (2 : ℝ) ^ (2 * ε) :=
      lt_of_le_of_lt thm_B_rate hgt
    have hev_rate := Filter.eventually_lt_of_limsup_lt hlt_lim hbdd
    filter_upwards [hev_rate, Filter.eventually_ge_atTop 1] with n hn_lt hn1
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
    have hDP_pos : 0 < DeltaPacking n := lt_of_lt_of_le (by positivity) (deltaPacking_ge_inv_three_pow hn1)
    have hlog := Real.logb_le_logb_of_le one_lt_two (Real.rpow_pos_of_pos hDP_pos _) hn_lt.le
    rw [Real.logb_rpow_eq_mul_logb_of_pos hDP_pos,
      Real.logb_mul (by positivity) (by positivity),
      Real.logb_rpow two_pos one_lt_two.ne'] at hlog
    have hneg_alpha : Real.logb 2 (Real.exp 1 / (2 * Real.pi)) = -(2 * alphaRate) := by
      unfold alphaRate
      rw [show Real.exp 1 / (2 * Real.pi) = (2 * Real.pi / Real.exp 1)⁻¹ by field_simp, Real.logb_inv]
      ring
    rw [hneg_alpha] at hlog
    have hrew : 2 / (n : ℝ) * Real.logb 2 (DeltaPacking n) = 2 * (Real.logb 2 (DeltaPacking n) / (n : ℝ)) := by ring
    rw [hrew] at hlog
    linarith
  by_contra hgt
  push Not at hgt
  let ε := (limsup (fun n : ℕ => Real.logb 2 (DeltaPacking n) / (n : ℝ)) atTop - (-alphaRate)) / 2
  have hε : 0 < ε := by dsimp only [ε]; linarith
  have hle := Filter.limsup_le_of_le hcob (hev ε hε)
  dsimp only [ε] at hle; linarith

/-! ### 4. Section 8.1: Strict Comparison Against Kabatyanskii–Levenshtein Benchmark -/

/-- Exact `N`-term `artanh` Taylor bracket for `log((1 + u)/(1 - u))` on `u ∈ [0, 1)`. -/
lemma log_artanh_bounds (N : ℕ) {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) :
    2 * (∑ k ∈ Finset.range N, u ^ (2 * k + 1) / ((2 * k + 1 : ℕ) : ℝ)) ≤
      Real.log ((1 + u) / (1 - u)) ∧
    Real.log ((1 + u) / (1 - u)) ≤
      2 * (∑ k ∈ Finset.range N, u ^ (2 * k + 1) / ((2 * k + 1 : ℕ) : ℝ)) +
        2 * u ^ (2 * N + 1) / (((2 * N + 1 : ℕ) : ℝ) * (1 - u ^ 2)) := by
  let S (x : ℝ) : ℝ := ∑ k ∈ Finset.range N, x ^ (2 * k + 1) / ((2 * k + 1 : ℕ) : ℝ)
  have hderiv_S : ∀ x : ℝ, HasDerivAt S (∑ k ∈ Finset.range N, x ^ (2 * k)) x := fun x => by
    dsimp only [S]
    have h := HasDerivAt.fun_sum (u := Finset.range N)
      (A := fun k x => x ^ (2 * k + 1) / ((2 * k + 1 : ℕ) : ℝ))
      (A' := fun k => x ^ (2 * k)) fun k _ => by
        have hp := (hasDerivAt_pow (2 * k + 1) x).div_const ((2 * k + 1 : ℕ) : ℝ)
        refine hp.congr_deriv ?_
        have hne : ((2 * k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        rw [Nat.add_sub_cancel]
        field_simp [hne]
    exact h
  have hgeom : ∀ x : ℝ, x ^ 2 ≠ 1 →
      ∑ k ∈ Finset.range N, x ^ (2 * k) = (1 - x ^ (2 * N)) / (1 - x ^ 2) := fun x hx => by
    have h1 : (∑ k ∈ Finset.range N, x ^ (2 * k)) = ∑ k ∈ Finset.range N, (x ^ 2) ^ k :=
      Finset.sum_congr rfl fun k _ => by rw [pow_mul]
    rw [h1, geom_sum_eq hx, ← pow_mul]
    have hne : 1 - x ^ 2 ≠ 0 := sub_ne_zero.mpr hx.symm
    have hne' : x ^ 2 - 1 ≠ 0 := sub_ne_zero.mpr hx
    field_simp [hne, hne']; ring
  have hderiv_log : ∀ x ∈ Set.Ico (0 : ℝ) 1,
      HasDerivAt (fun x : ℝ => Real.log ((1 + x) / (1 - x))) (2 / (1 - x ^ 2)) x := by
    intro x hx
    have h1p : 0 < 1 + x := by linarith [hx.1]
    have h1m : 0 < 1 - x := by linarith [hx.2]
    have hd1 : HasDerivAt (fun x : ℝ => 1 + x) 1 x := (hasDerivAt_id x).const_add 1
    have hd2 : HasDerivAt (fun x : ℝ => 1 - x) (-1) x :=
      ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)).congr_deriv (by norm_num)
    have hdq := (hd1.div hd2 h1m.ne').log (div_pos h1p h1m).ne'
    refine hdq.congr_deriv ?_
    dsimp only [Pi.div_apply]
    have hsq : 1 - x ^ 2 = (1 + x) * (1 - x) := by ring
    rw [hsq]; field_simp [h1p.ne', h1m.ne']; ring
  -- Part 1: `g₁(x) = log((1+x)/(1-x)) - 2 S(x)` is monotone on `[0, u]` with `g₁(0) = 0`.
  have hlo : 2 * S u ≤ Real.log ((1 + u) / (1 - u)) := by
    let g₁ : ℝ → ℝ := fun x => Real.log ((1 + x) / (1 - x)) - 2 * S x
    have hg₁_deriv : ∀ x ∈ Set.Icc (0 : ℝ) u,
        HasDerivAt g₁ (2 * x ^ (2 * N) / (1 - x ^ 2)) x := by
      intro x hx
      have hx1 : x < 1 := lt_of_le_of_lt hx.2 hu1
      have hsq_ne : x ^ 2 ≠ 1 := by nlinarith [hx.1]
      have hd := (hderiv_log x ⟨hx.1, hx1⟩).sub ((hderiv_S x).const_mul 2)
      refine hd.congr_deriv ?_
      rw [hgeom x hsq_ne]
      have hne : 1 - x ^ 2 ≠ 0 := by nlinarith [hx.1]
      field_simp [hne]; ring
    have hg₁_mono : MonotoneOn g₁ (Set.Icc 0 u) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 u)
        (fun x hx => (hg₁_deriv x hx).continuousAt.continuousWithinAt)
        (fun x hx => (hg₁_deriv x (interior_subset hx)).differentiableAt.differentiableWithinAt)
        (fun x hx => ?_)
      have hx' := interior_subset hx
      have hx0 : 0 ≤ x := hx'.1
      rw [(hg₁_deriv x hx').deriv]
      have hden : 0 < 1 - x ^ 2 := by nlinarith [hx'.1, lt_of_le_of_lt hx'.2 hu1]
      positivity
    have h0 := hg₁_mono ⟨le_rfl, hu0⟩ ⟨hu0, le_rfl⟩ hu0
    have hg0 : g₁ 0 = 0 := by simp [g₁, S]
    rw [hg0] at h0; dsimp only [g₁] at h0; linarith
  -- Part 2: `g₂(x) = 2 S(x) + 2 x^(2N+1) / ((2N+1)(1 - x^2)) - log((1+x)/(1-x))` is monotone on `[0, u]`.
  have hhi : Real.log ((1 + u) / (1 - u)) ≤
      2 * S u + 2 * u ^ (2 * N + 1) / (((2 * N + 1 : ℕ) : ℝ) * (1 - u ^ 2)) := by
    let M : ℝ := ((2 * N + 1 : ℕ) : ℝ)
    have hM_pos : 0 < M := by dsimp only [M]; positivity
    let g₂ : ℝ → ℝ := fun x =>
      2 * S x + 2 * x ^ (2 * N + 1) / (M * (1 - x ^ 2)) - Real.log ((1 + x) / (1 - x))
    have hg₂_deriv : ∀ x ∈ Set.Icc (0 : ℝ) u,
        HasDerivAt g₂ (4 * x ^ (2 * N + 2) / (M * (1 - x ^ 2) ^ 2)) x := by
      intro x hx
      have hx1 : x < 1 := lt_of_le_of_lt hx.2 hu1
      have hden : 0 < 1 - x ^ 2 := by nlinarith [hx.1]
      have hsq_ne : x ^ 2 ≠ 1 := by linarith
      have hd_num : HasDerivAt (fun x : ℝ => 2 * x ^ (2 * N + 1)) (2 * M * x ^ (2 * N)) x := by
        have := (hasDerivAt_pow (2 * N + 1) x).const_mul 2
        refine this.congr_deriv ?_; dsimp only [M]; rw [Nat.add_sub_cancel]; ring
      have hd_den : HasDerivAt (fun x : ℝ => M * (1 - x ^ 2)) (M * (-2 * x)) x := by
        have := ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_pow 2 x)).const_mul M
        refine this.congr_deriv ?_; ring
      have hd_rem := hd_num.div hd_den (mul_pos hM_pos hden).ne'
      have hd := (((hderiv_S x).const_mul 2).add hd_rem).sub (hderiv_log x ⟨hx.1, hx1⟩)
      refine hd.congr_deriv ?_
      rw [hgeom x hsq_ne]
      have hpow1 : x ^ (2 * N + 1) = x ^ (2 * N) * x := pow_succ x (2 * N)
      have hpow2 : x ^ (2 * N + 2) = x ^ (2 * N) * x ^ 2 := by rw [pow_add]
      rw [hpow1, hpow2]
      field_simp [hM_pos.ne', hden.ne']; ring
    have hg₂_mono : MonotoneOn g₂ (Set.Icc 0 u) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 u)
        (fun x hx => (hg₂_deriv x hx).continuousAt.continuousWithinAt)
        (fun x hx => (hg₂_deriv x (interior_subset hx)).differentiableAt.differentiableWithinAt)
        (fun x hx => ?_)
      have hx' := interior_subset hx
      have hx0 : 0 ≤ x := hx'.1
      rw [(hg₂_deriv x hx').deriv]
      have hden : 0 < 1 - x ^ 2 := by nlinarith [hx'.1, lt_of_le_of_lt hx'.2 hu1]
      positivity
    have h0 := hg₂_mono ⟨le_rfl, hu0⟩ ⟨hu0, le_rfl⟩ hu0
    have hg0 : g₂ 0 = 0 := by simp [g₂, S]
    rw [hg0] at h0; dsimp only [g₂, M] at h0; linarith
  exact ⟨hlo, hhi⟩

lemma log_bounds_of_ge_one (N : ℕ) {z : ℝ} (hz : 1 ≤ z) :
    let u := (z - 1) / (z + 1)
    2 * (∑ k ∈ Finset.range N, u ^ (2 * k + 1) / ((2 * k + 1 : ℕ) : ℝ)) ≤ Real.log z ∧
    Real.log z ≤
      2 * (∑ k ∈ Finset.range N, u ^ (2 * k + 1) / ((2 * k + 1 : ℕ) : ℝ)) +
        2 * u ^ (2 * N + 1) / (((2 * N + 1 : ℕ) : ℝ) * (1 - u ^ 2)) := by
  intro u
  have hu0 : 0 ≤ u := div_nonneg (by linarith) (by linarith)
  have hu1 : u < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  have hratio : (1 + u) / (1 - u) = z := by
    dsimp only [u]; field_simp [(by linarith : z + 1 ≠ 0)]; ring
  simpa only [hratio] using log_artanh_bounds N hu0 hu1

private lemma alphaRate_gt_6043 : (6043 / 10000 : ℝ) < alphaRate := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog2_hi : Real.log 2 < (6931471808 / 10000000000 : ℝ) := by
    linarith [Real.log_two_lt_d9]
  unfold alphaRate Real.logb
  have h2pi_e : (62830 / 27183 : ℝ) < 2 * Real.pi / Real.exp 1 := by
    have hpi : (31415 / 10000 : ℝ) < Real.pi := by linarith [Real.pi_gt_d4]
    have he : Real.exp 1 < (27183 / 10000 : ℝ) := by linarith [Real.exp_one_lt_d9]
    rw [div_lt_div_iff₀ (by norm_num) (Real.exp_pos 1)]
    nlinarith
  have hlog_ge : Real.log (62830 / 27183 : ℝ) < Real.log (2 * Real.pi / Real.exp 1) :=
    Real.log_lt_log (by norm_num) h2pi_e
  have hlb := (log_bounds_of_ge_one 5 (z := 62830 / 27183) (by norm_num)).1
  have hnum : (8378 / 10000 : ℝ) < Real.log (62830 / 27183 : ℝ) := by
    refine lt_of_lt_of_le ?_ hlb
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
    norm_num
  have h1 : (8378 / 10000 : ℝ) < Real.log (2 * Real.pi / Real.exp 1) := lt_trans hnum hlog_ge
  rw [div_div, lt_div_iff₀ (by positivity)]
  nlinarith [hlog2_hi]

private lemma kl_JW_t1_neg :
    4 * (612 / 1000 : ℝ) / (1 - (612 / 1000 : ℝ) ^ 4) -
      2 * Real.log ((1 + (612 / 1000 : ℝ)) / (1 - (612 / 1000 : ℝ))) < 0 := by
  have hlb := (log_artanh_bounds 7 (u := (612 / 1000 : ℝ)) (by norm_num) (by norm_num)).1
  have hcheck : 4 * (612 / 1000 : ℝ) / (1 - (612 / 1000 : ℝ) ^ 4) <
      2 * (2 * ∑ k ∈ Finset.range 7, (612 / 1000 : ℝ) ^ (2 * k + 1) / ((2 * k + 1 : ℕ) : ℝ)) := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
    norm_num
  linarith

private lemma kl_JW_t2_pos :
    0 < 4 * (614 / 1000 : ℝ) / (1 - (614 / 1000 : ℝ) ^ 4) -
      2 * Real.log ((1 + (614 / 1000 : ℝ)) / (1 - (614 / 1000 : ℝ))) := by
  have hhb := (log_artanh_bounds 7 (u := (614 / 1000 : ℝ)) (by norm_num) (by norm_num)).2
  have hcheck : 2 * (2 * (∑ k ∈ Finset.range 7, (614 / 1000 : ℝ) ^ (2 * k + 1) / ((2 * k + 1 : ℕ) : ℝ)) +
      2 * (614 / 1000 : ℝ) ^ (2 * 7 + 1) / (((2 * 7 + 1 : ℕ) : ℝ) * (1 - (614 / 1000 : ℝ) ^ 2))) <
      4 * (614 / 1000 : ℝ) / (1 - (614 / 1000 : ℝ) ^ 4) := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
    norm_num
  linarith

private lemma kl_p1_t1_gt :
    (-938 / 1000 : ℝ) <
      (Real.log (612 / 1000 : ℝ) - Real.log (1 + (612 / 1000 : ℝ) ^ 2) / 2) / Real.log 2 := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog2_lo : (6931471803 / 10000000000 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlt1_hi := (log_bounds_of_ge_one 4 (z := 1 / (612 / 1000 : ℝ)) (by norm_num)).2
  rw [one_div, Real.log_inv] at hlt1_hi
  have hlt1_lo : (-4911 / 10000 : ℝ) < Real.log (612 / 1000 : ℝ) := by
    have hnum : (2 * (∑ k ∈ Finset.range 4,
        ((1 / (612 / 1000 : ℝ) - 1) / (1 / (612 / 1000 : ℝ) + 1)) ^ (2 * k + 1) / ((2 * k + 1 : ℕ) : ℝ)) +
        2 * ((1 / (612 / 1000 : ℝ) - 1) / (1 / (612 / 1000 : ℝ) + 1)) ^ (2 * 4 + 1) /
          (((2 * 4 + 1 : ℕ) : ℝ) * (1 - ((1 / (612 / 1000 : ℝ) - 1) / (1 / (612 / 1000 : ℝ) + 1)) ^ 2))) <
        4911 / 10000 := by
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]; norm_num
    linarith
  have hl1t1_hi := (log_bounds_of_ge_one 4 (z := 1 + (612 / 1000 : ℝ) ^ 2) (by norm_num)).2
  have hl1t1_ub : Real.log (1 + (612 / 1000 : ℝ) ^ 2) < (3182 / 10000 : ℝ) := by
    refine lt_of_le_of_lt hl1t1_hi ?_
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]; norm_num
  rw [lt_div_iff₀ hlog2_pos]
  nlinarith [hlog2_lo]

private lemma kl_p2_t2_gt :
    let h2 : ℝ := (1 - (614 / 1000 : ℝ)) ^ 2 / (4 * (614 / 1000 : ℝ))
    (3353 / 10000 : ℝ) < ((1 + h2) * Real.log (1 + h2) - h2 * Real.log h2) / Real.log 2 := by
  intro h2
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog2_lo : (6931471803 / 10000000000 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlog2_hi : Real.log 2 < (6931471808 / 10000000000 : ℝ) := by linarith [Real.log_two_lt_d9]
  have hh2_val : h2 = 37249 / 614000 := by dsimp only [h2]; norm_num
  have h1h2_val : 1 + h2 = 651249 / 614000 := by rw [hh2_val]; norm_num
  have hl1h_lo := (log_bounds_of_ge_one 4 (z := 1 + h2) (by rw [h1h2_val]; norm_num)).1
  have hl1h_lb : (5889 / 100000 : ℝ) < Real.log (1 + h2) := by
    refine lt_of_lt_of_le ?_ hl1h_lo
    rw [h1h2_val]; simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]; norm_num
  have h16h_eq : 16 * h2 = 595984 / 614000 := by rw [hh2_val]; norm_num
  have hinv16_lo := (log_bounds_of_ge_one 4 (z := 614000 / 595984) (by norm_num)).1
  have hl16h_ub : Real.log (16 * h2) < (-297 / 10000 : ℝ) := by
    have hlog_inv : Real.log (16 * h2) = -Real.log (614000 / 595984 : ℝ) := by
      rw [h16h_eq, show (595984 / 614000 : ℝ) = (614000 / 595984 : ℝ)⁻¹ by norm_num, Real.log_inv]
    rw [hlog_inv]
    have hnum : (297 / 10000 : ℝ) < 2 * (∑ k ∈ Finset.range 4,
        (((614000 / 595984 : ℝ) - 1) / ((614000 / 595984 : ℝ) + 1)) ^ (2 * k + 1) /
          ((2 * k + 1 : ℕ) : ℝ)) := by
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]; norm_num
    linarith
  have hlh2_ub : Real.log h2 < (-2802 / 1000 : ℝ) := by
    have hsplit : Real.log (16 * h2) = 4 * Real.log 2 + Real.log h2 := by
      rw [Real.log_mul (by norm_num) (by rw [hh2_val]; norm_num),
        show (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num, Real.log_pow]
      norm_num
    calc Real.log h2 = Real.log (16 * h2) - 4 * Real.log 2 := by linarith only [hsplit]
      _ < (-297 / 10000 : ℝ) - 4 * (6931471803 / 10000000000 : ℝ) := by
          linarith only [hl16h_ub, hlog2_lo]
      _ < (-2802 / 1000 : ℝ) := by norm_num
  rw [lt_div_iff₀ hlog2_pos, hh2_val, h1h2_val] at *
  nlinarith [hlog2_hi]

/-- **Section 8.1**: Strict comparison against the Kabatyanskii–Levenshtein benchmark,
`-α < F(θ)` for every `θ ∈ [π/3, π/2]`. -/
theorem thm_KL_comparison : Thm_KL_comparison := by
  intro θ hθ
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have halpha_gt : (6043 / 10000 : ℝ) < alphaRate := alphaRate_gt_6043
  -- Step 2: Handle the endpoint `θ = π / 2` immediately!
  by_cases hθ_eq : θ = Real.pi / 2
  · subst hθ_eq
    have hkl_pi2 : klF (Real.pi / 2) = -(1 / 2 : ℝ) := by
      unfold klF
      simp only [Real.sin_pi_div_two, sub_self, zero_div, add_zero, Real.logb_one, mul_zero,
        Real.logb_zero, sub_zero]
      have hsin4 : Real.sin (Real.pi / 2 / 2) = (2 : ℝ) ^ (-(1 / 2 : ℝ)) := by
        rw [show Real.pi / 2 / 2 = Real.pi / 4 by ring, Real.sin_pi_div_four,
          Real.rpow_neg two_pos.le, ← Real.sqrt_eq_rpow, Real.sqrt_div_self', one_div]
      rw [hsin4, Real.logb_rpow two_pos one_lt_two.ne']
    rw [hkl_pi2]; linarith
  -- Step 3: For `θ ∈ [π/3, π/2)`, rewrite `klF θ` via Weierstrass substitution `t = tan(θ/2)`!
  have hθ_lt : θ < Real.pi / 2 := lt_of_le_of_ne hθ.2 hθ_eq
  have hθ2_lo : Real.pi / 6 ≤ θ / 2 := by linarith [hθ.1]
  have hθ2_hi : θ / 2 < Real.pi / 4 := by linarith [hθ_lt]
  have hcos_pos : 0 < Real.cos (θ / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hsin_pos : 0 < Real.sin (θ / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  let t : ℝ := Real.tan (θ / 2)
  have ht_pos : 0 < t := by
    dsimp only [t]; rw [Real.tan_eq_sin_div_cos]; exact div_pos hsin_pos hcos_pos
  have ht_lt1 : t < 1 := by
    have : Real.tan (θ / 2) < Real.tan (Real.pi / 4) :=
      Real.strictMonoOn_tan ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ hθ2_hi
    simpa [t, Real.tan_pi_div_four] using this
  have ht_ge_sqrt3 : 1 / Real.sqrt 3 ≤ t := by
    have : Real.tan (Real.pi / 6) ≤ Real.tan (θ / 2) :=
      Real.strictMonoOn_tan.monotoneOn ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ hθ2_lo
    have htan6 : Real.tan (Real.pi / 6) = 1 / Real.sqrt 3 := Real.tan_pi_div_six
    rwa [htan6] at this
  have ht_sq_ge : (1 / 3 : ℝ) ≤ t ^ 2 := by
    have h1 := pow_le_pow_left₀ (by positivity) ht_ge_sqrt3 2
    rwa [div_pow, one_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)] at h1
  -- Express `sin(θ/2)` and `sin θ` in terms of `t = tan(θ/2)`:
  have h1_t2 : 1 + t ^ 2 = (Real.cos (θ / 2))⁻¹ ^ 2 := by
    dsimp only [t]; rw [Real.tan_eq_sin_div_cos, div_pow, inv_pow]
    have hsc := Real.sin_sq_add_cos_sq (θ / 2)
    field_simp [hcos_pos.ne']; linarith
  have hsin2_eq : Real.sin (θ / 2) = t / Real.sqrt (1 + t ^ 2) := by
    rw [h1_t2, Real.sqrt_sq (inv_pos.mpr hcos_pos).le, div_inv_eq_mul]
    dsimp only [t]; rw [Real.tan_eq_sin_div_cos, div_mul_cancel₀ _ hcos_pos.ne']
  have hsin_eq : Real.sin θ = 2 * t / (1 + t ^ 2) := by
    have h2 : θ = 2 * (θ / 2) := by ring
    conv_lhs => rw [h2, Real.sin_two_mul]
    rw [h1_t2, inv_pow, div_inv_eq_mul]
    dsimp only [t]; rw [Real.tan_eq_sin_div_cos]; field_simp [hcos_pos.ne']
  -- Define `p1(x) = (log x - (1/2) log(1 + x^2)) / log 2`, `p2(x) = ((1+h) log(1+h) - h log h) / log 2`!
  let hfun (x : ℝ) : ℝ := (1 - x) ^ 2 / (4 * x)
  let p1 (x : ℝ) : ℝ := (Real.log x - Real.log (1 + x ^ 2) / 2) / Real.log 2
  let p2 (x : ℝ) : ℝ := ((1 + hfun x) * Real.log (1 + hfun x) - hfun x * Real.log (hfun x)) / Real.log 2
  have hkl_eq : klF θ = p1 t + p2 t := by
    have hh_eq : (1 - Real.sin θ) / (2 * Real.sin θ) = hfun t := by
      rw [hsin_eq]; dsimp only [hfun]
      field_simp [ht_pos.ne', (show 1 + t ^ 2 ≠ 0 by positivity)]; ring
    have hlog_sin2 : Real.log (Real.sin (θ / 2)) = Real.log t - Real.log (1 + t ^ 2) / 2 := by
      rw [hsin2_eq, Real.log_div ht_pos.ne' (Real.sqrt_pos.mpr (by positivity)).ne', Real.log_sqrt (by positivity)]
    unfold klF
    simp only [hh_eq, Real.logb]
    rw [hlog_sin2]
    dsimp only [p1, p2]; ring
  -- Step 4: Analyze monotonicity of `p1 + p2` via `J_W x = 4 x / (1 - x^4) - 2 log((1+x)/(1-x))`!
  let J_W (x : ℝ) : ℝ := 4 * x / (1 - x ^ 4) - 2 * Real.log ((1 + x) / (1 - x))
  have hp1_deriv : ∀ x : ℝ, 0 < x → HasDerivAt p1 (1 / (Real.log 2 * x * (1 + x ^ 2))) x := by
    intro x hx
    have hd1 : HasDerivAt (fun x : ℝ => Real.log x) x⁻¹ x := Real.hasDerivAt_log hx.ne'
    have hd2 : HasDerivAt (fun x : ℝ => Real.log (1 + x ^ 2) / 2) ((2 * x / (1 + x ^ 2)) / 2) x := by
      have hsq : HasDerivAt (fun x : ℝ => 1 + x ^ 2) (2 * x) x := by
        simpa using (hasDerivAt_pow 2 x).const_add (1 : ℝ)
      have := (hsq.log (by positivity)).div_const 2
      refine this.congr_deriv ?_; ring
    refine ((hd1.sub hd2).div_const (Real.log 2)).congr_deriv ?_
    field_simp [hlog2_pos.ne', hx.ne', (show 1 + x ^ 2 ≠ 0 by positivity)]; ring
  have hp2_deriv : ∀ x : ℝ, 0 < x → x < 1 →
      HasDerivAt p2 (-((1 - x ^ 2) / (4 * x ^ 2)) * (2 * Real.log ((1 + x) / (1 - x))) / Real.log 2) x := by
    intro x hx0 hx1
    have hh_pos : 0 < hfun x := div_pos (sq_pos_of_pos (by linarith)) (by positivity)
    have h1h_eq : 1 + hfun x = (1 + x) ^ 2 / (4 * x) := by
      dsimp only [hfun]; field_simp [hx0.ne']; ring
    have h1h_pos : 0 < 1 + hfun x := by linarith
    have hd_h : HasDerivAt hfun (-((1 - x ^ 2) / (4 * x ^ 2))) x := by
      have hd_num : HasDerivAt (fun x : ℝ => (1 - x) ^ 2) (-2 * (1 - x)) x := by
        have hsub : HasDerivAt (fun x : ℝ => 1 - x) (-1) x :=
          ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)).congr_deriv (by norm_num)
        have := hsub.pow 2
        refine this.congr_deriv ?_; ring
      have hd_den : HasDerivAt (fun x : ℝ => 4 * x) 4 x := by simpa using (hasDerivAt_id x).const_mul 4
      refine (hd_num.div hd_den (by positivity)).congr_deriv ?_
      field_simp [hx0.ne']; ring
    have hd_a : HasDerivAt (fun x : ℝ => (1 + hfun x) * Real.log (1 + hfun x))
        ((-((1 - x ^ 2) / (4 * x ^ 2))) * (Real.log (1 + hfun x) + 1)) x := by
      have hd1 : HasDerivAt (fun x : ℝ => 1 + hfun x) (-((1 - x ^ 2) / (4 * x ^ 2))) x := hd_h.const_add 1
      have hd2 : HasDerivAt (fun x : ℝ => Real.log (1 + hfun x))
          ((-((1 - x ^ 2) / (4 * x ^ 2))) / (1 + hfun x)) x := hd1.log h1h_pos.ne'
      refine (hd1.mul hd2).congr_deriv ?_
      field_simp [h1h_pos.ne']; ring
    have hd_b : HasDerivAt (fun x : ℝ => hfun x * Real.log (hfun x))
        ((-((1 - x ^ 2) / (4 * x ^ 2))) * (Real.log (hfun x) + 1)) x := by
      have hd2 : HasDerivAt (fun x : ℝ => Real.log (hfun x))
          ((-((1 - x ^ 2) / (4 * x ^ 2))) / hfun x) x := hd_h.log hh_pos.ne'
      refine (hd_h.mul hd2).congr_deriv ?_
      field_simp [hh_pos.ne']; ring
    refine ((hd_a.sub hd_b).div_const (Real.log 2)).congr_deriv ?_
    have hlog_rat : Real.log (1 + hfun x) - Real.log (hfun x) = 2 * Real.log ((1 + x) / (1 - x)) := by
      rw [← Real.log_div h1h_pos.ne' hh_pos.ne', h1h_eq]
      dsimp only [hfun]
      have hsimp : ((1 + x) ^ 2 / (4 * x)) / ((1 - x) ^ 2 / (4 * x)) = ((1 + x) / (1 - x)) ^ 2 := by
        rw [div_pow]; field_simp [hx0.ne', (show 1 - x ≠ 0 by linarith)]
      rw [hsimp, Real.log_pow]; norm_num
    have hdiff : (-((1 - x ^ 2) / (4 * x ^ 2))) * (Real.log (1 + hfun x) + 1) -
        (-((1 - x ^ 2) / (4 * x ^ 2))) * (Real.log (hfun x) + 1) =
        -((1 - x ^ 2) / (4 * x ^ 2)) * (Real.log (1 + hfun x) - Real.log (hfun x)) := by ring
    rw [hdiff, hlog_rat]
  have htot_deriv : ∀ x : ℝ, 0 < x → x < 1 →
      HasDerivAt (fun x => p1 x + p2 x) (((1 - x ^ 2) / (4 * x ^ 2 * Real.log 2)) * J_W x) x := by
    intro x hx0 hx1
    refine ((hp1_deriv x hx0).add (hp2_deriv x hx0 hx1)).congr_deriv ?_
    dsimp only [J_W]
    have h1x4 : 1 - x ^ 4 = (1 - x ^ 2) * (1 + x ^ 2) := by ring
    have h1x2_pos : 0 < 1 - x ^ 2 := by nlinarith
    rw [h1x4]; field_simp [hlog2_pos.ne', hx0.ne', h1x2_pos.ne', (show 1 + x ^ 2 ≠ 0 by positivity)]; ring
  -- Monotonicity of `J_W` on `[1/√3, 1)`:
  have hJ_deriv : ∀ x : ℝ, 0 < x → x < 1 →
      HasDerivAt J_W (4 * x ^ 2 * (x ^ 4 + 4 * x ^ 2 - 1) / (1 - x ^ 4) ^ 2) x := by
    intro x hx0 hx1
    have hx2_lt : x ^ 2 < 1 := by nlinarith
    have h1x4 : 0 < 1 - x ^ 4 := by nlinarith [sq_nonneg x]
    have h1m : 0 < 1 - x := by linarith
    have h1p : 0 < 1 + x := by linarith
    have hd1 : HasDerivAt (fun x : ℝ => 4 * x) 4 x := by simpa using (hasDerivAt_id x).const_mul 4
    have hd2 : HasDerivAt (fun x : ℝ => 1 - x ^ 4) (-4 * x ^ 3) x := by
      have := (hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_pow 4 x)
      refine this.congr_deriv ?_; ring
    have hd_log : HasDerivAt (fun x : ℝ => 2 * Real.log ((1 + x) / (1 - x))) (4 / (1 - x ^ 2)) x := by
      have hda : HasDerivAt (fun x : ℝ => 1 + x) 1 x := (hasDerivAt_id x).const_add 1
      have hdb : HasDerivAt (fun x : ℝ => 1 - x) (-1) x :=
        ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)).congr_deriv (by norm_num)
      refine ((hda.div hdb h1m.ne').log (div_pos h1p h1m).ne' |>.const_mul 2).congr_deriv ?_
      dsimp only [Pi.div_apply]
      have hsq : 1 - x ^ 2 = (1 + x) * (1 - x) := by ring
      rw [hsq]; field_simp [h1p.ne', h1m.ne']; ring
    refine ((hd1.div hd2 h1x4.ne').sub hd_log).congr_deriv ?_
    have h1x2 : 0 < 1 - x ^ 2 := by linarith
    have hfac : 1 - x ^ 4 = (1 - x ^ 2) * (1 + x ^ 2) := by ring
    rw [hfac]; field_simp [h1x2.ne', (show 1 + x ^ 2 ≠ 0 by positivity)]; ring
  have hJ_mono : MonotoneOn J_W (Set.Ico (1 / Real.sqrt 3) 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ico _ _)
      (fun x hx => (hJ_deriv x (lt_of_lt_of_le (by positivity) hx.1) hx.2).continuousAt.continuousWithinAt)
      (fun x hx => (hJ_deriv x (lt_of_lt_of_le (by positivity) (interior_subset hx).1)
        (interior_subset hx).2).differentiableAt.differentiableWithinAt)
      (fun x hx => ?_)
    have hx' := interior_subset hx
    have hx0 : 0 < x := lt_of_lt_of_le (by positivity) hx'.1
    rw [(hJ_deriv x hx0 hx'.2).deriv]
    have hx_sq : (1 / 3 : ℝ) ≤ x ^ 2 := by
      have h1 := pow_le_pow_left₀ (by positivity) hx'.1 2
      rwa [div_pow, one_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)] at h1
    have hnum : 0 ≤ x ^ 4 + 4 * x ^ 2 - 1 := by nlinarith [sq_nonneg (x ^ 2)]
    positivity
  -- Evaluate `J_W` at `t₁ = 612/1000` (`< 0`) and `t₂ = 614/1000` (`> 0`):
  let t₁ : ℝ := 612 / 1000
  let t₂ : ℝ := 614 / 1000
  have ht1_ge : 1 / Real.sqrt 3 ≤ t₁ := by
    rw [div_le_iff₀ (Real.sqrt_pos.mpr (by norm_num))]
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1), ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ t₁)]
    rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ t₁ ^ 2)]
    refine Real.sqrt_le_sqrt ?_; dsimp only [t₁]; norm_num
  have hJ_t1 : J_W t₁ < 0 := kl_JW_t1_neg
  have hJ_t2 : 0 < J_W t₂ := kl_JW_t2_pos
  -- Step 5: `p1 t + p2 t ≥ p1 t₁ + p2 t₂` for ALL `t ∈ [1/√3, 1)`!
  have hp1_mono : MonotoneOn p1 (Set.Ioo 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ioo 0 1)
      (fun x hx => (hp1_deriv x hx.1).continuousAt.continuousWithinAt)
      (fun x hx => (hp1_deriv x (interior_subset hx).1).differentiableAt.differentiableWithinAt)
      (fun x hx => ?_)
    have hx' := interior_subset hx
    have hx0 : 0 < x := hx'.1
    rw [(hp1_deriv x hx0).deriv]; positivity
  have hp2_anti : AntitoneOn p2 (Set.Ioo 0 1) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ioo 0 1)
      (fun x hx => (hp2_deriv x hx.1 hx.2).continuousAt.continuousWithinAt)
      (fun x hx => (hp2_deriv x (interior_subset hx).1 (interior_subset hx).2).differentiableAt.differentiableWithinAt)
      (fun x hx => ?_)
    have hx' := interior_subset hx
    rw [(hp2_deriv x hx'.1 hx'.2).deriv]
    have hlog_nn : 0 ≤ Real.log ((1 + x) / (1 - x)) :=
      Real.log_nonneg ((one_le_div (by linarith [hx'.2])).mpr (by linarith [hx'.1]))
    have h1x2 : 0 ≤ 1 - x ^ 2 := by nlinarith [hx'.1, hx'.2]
    have hnum_le : -((1 - x ^ 2) / (4 * x ^ 2)) * (2 * Real.log ((1 + x) / (1 - x))) ≤ 0 := by
      have : 0 ≤ ((1 - x ^ 2) / (4 * x ^ 2)) * (2 * Real.log ((1 + x) / (1 - x))) := by positivity
      linarith
    exact div_nonpos_of_nonpos_of_nonneg hnum_le hlog2_pos.le
  have hlower_box : p1 t₁ + p2 t₂ ≤ p1 t + p2 t := by
    have ht12 : t₁ ≤ t₂ := by dsimp only [t₁, t₂]; norm_num
    have ht1_mem : t₁ ∈ Set.Ioo (0 : ℝ) 1 := ⟨by dsimp only [t₁]; norm_num, by dsimp only [t₁]; norm_num⟩
    have ht2_mem : t₂ ∈ Set.Ioo (0 : ℝ) 1 := ⟨by dsimp only [t₂]; norm_num, by dsimp only [t₂]; norm_num⟩
    by_cases h1 : t ≤ t₁
    · have hanti : AntitoneOn (fun x => p1 x + p2 x) (Set.Icc (1 / Real.sqrt 3) t₁) := by
        refine antitoneOn_of_deriv_nonpos (convex_Icc _ _)
          (fun x hx => (htot_deriv x (lt_of_lt_of_le (by positivity) hx.1)
            (lt_of_le_of_lt hx.2 ht1_mem.2)).continuousAt.continuousWithinAt)
          (fun x hx => (htot_deriv x (lt_of_lt_of_le (by positivity) (interior_subset hx).1)
            (lt_of_le_of_lt (interior_subset hx).2 ht1_mem.2)).differentiableAt.differentiableWithinAt)
          (fun x hx => ?_)
        have hx' := interior_subset hx
        have hx0 : 0 < x := lt_of_lt_of_le (by positivity) hx'.1
        have hx1 : x < 1 := lt_of_le_of_lt hx'.2 ht1_mem.2
        rw [(htot_deriv x hx0 hx1).deriv]
        have hJx : J_W x ≤ 0 := (hJ_mono ⟨hx'.1, hx1⟩ ⟨ht1_ge, ht1_mem.2⟩ hx'.2).trans hJ_t1.le
        exact mul_nonpos_of_nonneg_of_nonpos (div_nonneg (by nlinarith) (by positivity)) hJx
      have hle1 : p1 t₁ + p2 t₁ ≤ p1 t + p2 t := hanti ⟨ht_ge_sqrt3, h1⟩ ⟨ht1_ge, le_rfl⟩ h1
      have hle2 : p2 t₂ ≤ p2 t₁ := hp2_anti ht1_mem ht2_mem ht12
      linarith
    · push Not at h1
      by_cases h2 : t ≤ t₂
      · have hA : p1 t₁ ≤ p1 t := hp1_mono ht1_mem ⟨ht_pos, ht_lt1⟩ h1.le
        have hB : p2 t₂ ≤ p2 t := hp2_anti ⟨ht_pos, ht_lt1⟩ ht2_mem h2
        linarith
      · push Not at h2
        have hmono : MonotoneOn (fun x => p1 x + p2 x) (Set.Ico t₂ 1) := by
          refine monotoneOn_of_deriv_nonneg (convex_Ico _ _)
            (fun x hx => (htot_deriv x (lt_of_lt_of_le ht2_mem.1 hx.1) hx.2).continuousAt.continuousWithinAt)
            (fun x hx => (htot_deriv x (lt_of_lt_of_le ht2_mem.1 (interior_subset hx).1)
              (interior_subset hx).2).differentiableAt.differentiableWithinAt)
            (fun x hx => ?_)
          have hx' := interior_subset hx
          have hx0 : 0 < x := lt_of_lt_of_le ht2_mem.1 hx'.1
          rw [(htot_deriv x hx0 hx'.2).deriv]
          have hJx : 0 ≤ J_W x :=
            hJ_t2.le.trans (hJ_mono ⟨ht1_ge.trans ht12, ht2_mem.2⟩
              ⟨ht1_ge.trans (ht12.trans hx'.1), hx'.2⟩ hx'.1)
          exact mul_nonneg (div_nonneg (by nlinarith [hx'.2]) (by positivity)) hJx
        have hle1 : p1 t₂ + p2 t₂ ≤ p1 t + p2 t := hmono ⟨le_rfl, ht2_mem.2⟩ ⟨h2.le, ht_lt1⟩ h2.le
        have hle2 : p1 t₁ ≤ p1 t₂ := hp1_mono ht1_mem ht2_mem ht12
        linarith
  -- Step 6: Rigorous rational lower bound `-(603/1000) < p1 t₁ + p2 t₂`!
  have hp1_t1_gt : (-938 / 1000 : ℝ) < p1 t₁ := kl_p1_t1_gt
  have hp2_t2_gt : (3353 / 10000 : ℝ) < p2 t₂ := kl_p2_t2_gt
  rw [hkl_eq]
  calc -alphaRate < -(6043 / 10000 : ℝ) := neg_lt_neg halpha_gt
    _ < (-938 / 1000 : ℝ) + 3353 / 10000 := by norm_num
    _ < p1 t₁ + p2 t₂ := add_lt_add hp1_t1_gt hp2_t2_gt
    _ ≤ p1 t + p2 t := hlower_box

end HermiteBeyondPiSq
