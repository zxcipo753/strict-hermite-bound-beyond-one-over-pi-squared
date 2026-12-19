module

public import HermiteBeyondPiSqLean.Spec
public import Mathlib.Analysis.SpecialFunctions.Stirling
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section

/-!
# Rate Function `I_+`, Stirling Unit-Ball Volume Limit, and Uniform Saddle-Point Asymptotic

Contains:
1. Elementary properties of `I(v) = v - 1 - log v` and `I_+(v)` (Sections 2 & 13.2):
   nonnegativity, monotonicity, `1`-Lipschitzness on `(0, ∞)`, and cubic-remainder
   quadratic approximation at `v = 1`.
2. Stirling's asymptotic `n * V_n^(2/n) → 2πe` for the unit Euclidean ball volume (Section 8).
3. A reusable uniform 1D saddle-point / Laplace asymptotic theorem covering both the unperturbed
   kernel `K_m(x)` (Section 4.2) and the tilted kernel `K_{m,ε}(x)` (Section 15.1).
-/

noncomputable section

open Set Filter MeasureTheory Topology
open scoped Real

namespace HermiteBeyondPiSq

/-! ### 1. The rate functions `I` and `I_+` -/

/-- Rate function `I(v) = v - 1 - log v` for `v > 0`. -/
def rateI (v : ℝ) : ℝ := v - 1 - Real.log v

/-- One-sided rate function `I_+(v) = 0` for `v ≤ 1` and `I(v)` for `v > 1`. -/
def rateIPlus (v : ℝ) : ℝ := if v ≤ 1 then 0 else rateI v

lemma rateI_one : rateI 1 = 0 := by simp [rateI]

lemma rateI_nonneg {v : ℝ} (hv : 0 < v) : 0 ≤ rateI v := by
  unfold rateI
  have h := Real.log_le_sub_one_of_pos hv
  linarith

lemma rateI_pos {v : ℝ} (hv : 0 < v) (hne : v ≠ 1) : 0 < rateI v := by
  unfold rateI
  have h := Real.log_lt_sub_one_of_pos hv hne
  linarith

lemma rateIPlus_of_le_one {v : ℝ} (hv : v ≤ 1) : rateIPlus v = 0 := by
  simp [rateIPlus, hv]

lemma rateIPlus_of_ge_one {v : ℝ} (hv : 1 ≤ v) : rateIPlus v = rateI v := by
  unfold rateIPlus
  split_ifs with h
  · have : v = 1 := le_antisymm h hv
    subst this; simp [rateI]
  · rfl

lemma rateIPlus_nonneg {v : ℝ} (hv : 0 < v) : 0 ≤ rateIPlus v := by
  unfold rateIPlus
  split_ifs
  · exact le_rfl
  · exact rateI_nonneg hv

lemma rateIPlus_pos {v : ℝ} (hv : 1 < v) : 0 < rateIPlus v := by
  rw [rateIPlus_of_ge_one hv.le]
  exact rateI_pos (by linarith) hv.ne'

lemma rateI_mono_ge_one {u v : ℝ} (hu : 1 ≤ u) (huv : u ≤ v) : rateI u ≤ rateI v := by
  have hpos : 0 < u := by linarith
  have hdiv : 1 ≤ v / u := (one_le_div hpos).mpr huv
  have hlog := Real.log_le_sub_one_of_pos (by linarith : 0 < v / u)
  rw [Real.log_div (by linarith) hpos.ne'] at hlog
  have hsub : v / u - 1 ≤ v - u := by
    have : (v - u) / u ≤ v - u := by
      have hnn : 0 ≤ v - u := sub_nonneg.mpr huv
      exact div_le_self hnn hu
    rwa [sub_div, div_self hpos.ne'] at this
  unfold rateI
  linarith

lemma rateIPlus_mono : MonotoneOn rateIPlus (Set.Ioi 0) := by
  intro u _ v _ huv
  by_cases hv : v ≤ 1
  · rw [rateIPlus_of_le_one (huv.trans hv), rateIPlus_of_le_one hv]
  · push Not at hv
    by_cases hu : u ≤ 1
    · rw [rateIPlus_of_le_one hu]
      exact rateIPlus_nonneg (by linarith)
    · push Not at hu
      rw [rateIPlus_of_ge_one hu.le, rateIPlus_of_ge_one hv.le]
      exact rateI_mono_ge_one hu.le huv

/-- On `[1, ∞)`, `0 ≤ rateI v - rateI u ≤ v - u` for `1 ≤ u ≤ v`. -/
lemma rateI_sub_le {u v : ℝ} (hu : 1 ≤ u) (huv : u ≤ v) :
    rateI v - rateI u ≤ v - u := by
  have hlog : Real.log u ≤ Real.log v := Real.log_le_log (by linarith) huv
  unfold rateI
  linarith

/-- `I_+` is `1`-Lipschitz on `(0, ∞)` (Section 13.2). -/
theorem rateIPlus_lipschitz {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    |rateIPlus u - rateIPlus v| ≤ |u - v| := by
  wlog huv : u ≤ v generalizing u v
  · rw [abs_sub_comm, abs_sub_comm u v]
    exact this hv hu (le_of_not_ge huv)
  have hmono : rateIPlus u ≤ rateIPlus v := rateIPlus_mono hu hv huv
  rw [abs_of_nonpos (sub_nonpos.mpr hmono), abs_of_nonpos (sub_nonpos.mpr huv),
      neg_sub, neg_sub]
  by_cases hv1 : v ≤ 1
  · rw [rateIPlus_of_le_one (huv.trans hv1), rateIPlus_of_le_one hv1, sub_self]
    linarith
  · push Not at hv1
    by_cases hu1 : u ≤ 1
    · rw [rateIPlus_of_le_one hu1, rateIPlus_of_ge_one hv1.le, sub_zero]
      have h1 := rateI_sub_le le_rfl hv1.le
      rw [rateI_one, sub_zero] at h1
      linarith
    · push Not at hu1
      rw [rateIPlus_of_ge_one hu1.le, rateIPlus_of_ge_one hv1.le]
      exact rateI_sub_le hu1.le huv

/-- Quadratic expansion with explicit cubic remainder: for all `v > -1`,
`|I_+(1 + v) - (max v 0)^2 / 2| ≤ |v|^3 / 3`. -/
theorem rateIPlus_quad_bound {v : ℝ} (_hv : -1 < v) :
    |rateIPlus (1 + v) - (max v 0) ^ 2 / 2| ≤ |v| ^ 3 / 3 := by
  by_cases hle : v ≤ 0
  · rw [rateIPlus_of_le_one (by linarith), max_eq_right hle]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, sub_self, abs_zero]
    positivity
  · push Not at hle
    rw [rateIPlus_of_ge_one (by linarith), max_eq_left hle.le, abs_of_pos hle]
    unfold rateI
    -- Prove `-v^3 / 3 ≤ v - log(1 + v) - v^2 / 2 ≤ 0` via monotonicity / FTC.
    have hupper : (1 + v) - 1 - Real.log (1 + v) - v ^ 2 / 2 ≤ 0 := by
      -- `f(t) = t - log(1 + t) - t^2 / 2` has `f(0) = 0` and `f'(t) = -t^2 / (1 + t) ≤ 0`.
      let f : ℝ → ℝ := fun t => t - Real.log (1 + t) - t ^ 2 / 2
      have hf0 : f 0 = 0 := by simp [f]
      have hderiv : ∀ t ∈ Set.Icc (0 : ℝ) v,
          HasDerivAt f (-(t ^ 2) / (1 + t)) t := by
        intro t ht
        have ht1 : (1 + t) ≠ 0 := by linarith [ht.1]
        have hd1 : HasDerivAt (fun s : ℝ => 1 + s) 1 t := by
          simpa using (hasDerivAt_id' t).const_add (1 : ℝ)
        have hdlog := hd1.log ht1
        have hd2 : HasDerivAt (fun s : ℝ => s ^ 2 / 2) t t := by
          have := ((hasDerivAt_id' t).pow 2).div_const (2 : ℝ)
          convert this using 1; ring
        have hcomb : HasDerivAt f (1 - 1 / (1 + t) - t) t :=
          ((hasDerivAt_id' t).sub hdlog).sub hd2
        convert hcomb using 1
        field_simp [ht1]
        ring
      have hanti : AntitoneOn f (Set.Icc 0 v) := by
        refine antitoneOn_of_deriv_nonpos (convex_Icc 0 v) ?_ ?_ ?_
        · exact fun t ht => (hderiv t ht).continuousAt.continuousWithinAt
        · exact fun t ht => (hderiv t (interior_subset ht)).differentiableAt.differentiableWithinAt
        · intro t ht
          have ht' := interior_subset ht
          rw [(hderiv t ht').deriv]
          exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg t)) (by linarith [ht'.1])
      have := hanti ⟨le_rfl, hle.le⟩ ⟨hle.le, le_rfl⟩ hle.le
      simp only [f, hf0] at this
      linarith
    have hlower : -(v ^ 3 / 3) ≤ (1 + v) - 1 - Real.log (1 + v) - v ^ 2 / 2 := by
      -- `g(t) = t - log(1 + t) - t^2 / 2 + t^3 / 3` has `g(0) = 0` and `g'(t) = t^3 / (1 + t) ≥ 0`.
      let g : ℝ → ℝ := fun t => t - Real.log (1 + t) - t ^ 2 / 2 + t ^ 3 / 3
      have hg0 : g 0 = 0 := by simp [g]
      have hderiv : ∀ t ∈ Set.Icc (0 : ℝ) v,
          HasDerivAt g (t ^ 3 / (1 + t)) t := by
        intro t ht
        have ht1 : (1 + t) ≠ 0 := by linarith [ht.1]
        have hd1 : HasDerivAt (fun s : ℝ => 1 + s) 1 t := by
          simpa using (hasDerivAt_id' t).const_add (1 : ℝ)
        have hdlog := hd1.log ht1
        have hd2 : HasDerivAt (fun s : ℝ => s ^ 2 / 2) t t := by
          have := ((hasDerivAt_id' t).pow 2).div_const (2 : ℝ)
          convert this using 1; ring
        have hd3 : HasDerivAt (fun s : ℝ => s ^ 3 / 3) (t ^ 2) t := by
          have := ((hasDerivAt_id' t).pow 3).div_const (3 : ℝ)
          convert this using 1; ring
        have hcomb : HasDerivAt g (1 - 1 / (1 + t) - t + t ^ 2) t :=
          (((hasDerivAt_id' t).sub hdlog).sub hd2).add hd3
        convert hcomb using 1
        field_simp [ht1]
        ring
      have hmono : MonotoneOn g (Set.Icc 0 v) := by
        refine monotoneOn_of_deriv_nonneg (convex_Icc 0 v) ?_ ?_ ?_
        · exact fun t ht => (hderiv t ht).continuousAt.continuousWithinAt
        · exact fun t ht => (hderiv t (interior_subset ht)).differentiableAt.differentiableWithinAt
        · intro t ht
          have ht' := interior_subset ht
          rw [(hderiv t ht').deriv]
          exact div_nonneg (pow_nonneg ht'.1 3) (by linarith [ht'.1])
      have := hmono ⟨le_rfl, hle.le⟩ ⟨hle.le, le_rfl⟩ hle.le
      simp only [g, hg0] at this
      linarith
    exact abs_le.mpr ⟨hlower, by linarith [pow_nonneg hle.le 3]⟩

/-! ### 2. Unit ball volume and Stirling asymptotic `n * V_n^(2/n) → 2πe` -/

lemma unitBallVol_eq (n : ℕ) :
    unitBallVol n = Real.pi ^ ((n : ℝ) / 2) / Real.Gamma ((n : ℝ) / 2 + 1) := by
  unfold unitBallVol
  rcases eq_or_ne n 0 with rfl | hn
  · have hball : Metric.ball (0 : Euc 0) 1 = Set.univ := by
      ext x; simp [Subsingleton.elim x 0]
    have hvol : (volume : Measure (Euc 0)) Set.univ = 1 := by
      have hp := PiLp.volume_preserving_toLp (Fin 0)
      have h1 := hp.measure_preimage (s := (Set.univ : Set (Euc 0))) MeasurableSet.univ.nullMeasurableSet
      simp only [Set.preimage_univ] at h1
      rw [← h1]
      rw [show (Set.univ : Set (Fin 0 → ℝ)) = Set.univ.pi (fun _ => Set.univ) by ext; simp]
      change (Measure.pi fun _ : Fin 0 => (volume : Measure ℝ)) (Set.univ.pi fun _ => Set.univ) = 1
      rw [Measure.pi_pi]
      simp
    rw [hball, Measure.real, hvol]
    simp [Real.Gamma_one]
  · have : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero hn⟩⟩
    rw [Measure.real, EuclideanSpace.volume_ball, Fintype.card_fin]
    simp only [ENNReal.ofReal_one, one_pow, one_mul]
    have hpi : 0 ≤ Real.sqrt Real.pi ^ n / Real.Gamma ((n : ℝ) / 2 + 1) := by
      apply div_nonneg (pow_nonneg (Real.sqrt_nonneg _) _)
      exact (Real.Gamma_pos_of_pos (by positivity)).le
    rw [ENNReal.toReal_ofReal hpi]
    congr 1
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul Real.pi_pos.le]
    congr 1
    ring

lemma unitBallVol_pos (n : ℕ) : 0 < unitBallVol n := by
  rw [unitBallVol_eq]
  exact div_pos (Real.rpow_pos_of_pos Real.pi_pos _)
    (Real.Gamma_pos_of_pos (by positivity))

private lemma tendsto_log_div_self :
    Tendsto (fun k : ℕ => Real.log (k : ℝ) / (k : ℝ)) atTop (𝓝 0) := by
  have h := Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  simp only [pow_one, one_mul, add_zero] at h
  exact h.comp tendsto_natCast_atTop_atTop

/-- `((k! : ℝ) ^ (1 / k : ℝ)) / k → 1 / e`, equivalently `k / (k! : ℝ) ^ (1 / k) → e`. -/
private lemma tendsto_div_factorial_rpow :
    Tendsto (fun k : ℕ => (k : ℝ) / ((k.factorial : ℝ) ^ (1 / (k : ℝ)))) atTop (𝓝 (Real.exp 1)) := by
  -- From `Stirling.tendsto_stirlingSeq_sqrt_pi`:
  -- `k! = stirlingSeq k * √(2k) * (k / e)^k`, so `(k!)^{1/k} / k = (stirlingSeq k * √(2k))^{1/k} / e`.
  have hlog : Tendsto (fun k : ℕ =>
      Real.log ((k : ℝ) / ((k.factorial : ℝ) ^ (1 / (k : ℝ))))) atTop (𝓝 1) := by
    have hst : Tendsto (fun k : ℕ => Real.log (Stirling.stirlingSeq k) / (k : ℝ)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun k : ℕ => Real.log (Stirling.stirlingSeq k)) atTop
          (𝓝 (Real.log (Real.sqrt Real.pi))) :=
        (Real.continuousAt_log (Real.sqrt_pos.mpr Real.pi_pos).ne').tendsto.comp
          Stirling.tendsto_stirlingSeq_sqrt_pi
      simpa using h1.div_atTop tendsto_natCast_atTop_atTop
    have h2 : Tendsto (fun k : ℕ => Real.log (2 * (k : ℝ)) / (2 * (k : ℝ))) atTop (𝓝 0) := by
      have h := Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
      simp only [pow_one, one_mul, add_zero] at h
      have h2k : Tendsto (fun k : ℕ => 2 * (k : ℝ)) atTop atTop :=
        tendsto_natCast_atTop_atTop.const_mul_atTop two_pos
      exact h.comp h2k
    have hcomb : Tendsto (fun k : ℕ =>
        1 - Real.log (Stirling.stirlingSeq k) / (k : ℝ) -
          Real.log (2 * (k : ℝ)) / (2 * (k : ℝ))) atTop (𝓝 1) := by
      simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub hst).sub h2
    refine hcomb.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with k hk
    have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
    have hfac : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
    have hst_eq := Stirling.log_stirlingSeq_formula k
    rw [Real.log_div hkpos.ne' (Real.rpow_pos_of_pos hfac _).ne',
        Real.log_rpow hfac]
    have hlog_div : Real.log ((k : ℝ) / Real.exp 1) = Real.log (k : ℝ) - 1 := by
      rw [Real.log_div hkpos.ne' (Real.exp_pos 1).ne', Real.log_exp]
    rw [hlog_div] at hst_eq
    have hkne : (k : ℝ) ≠ 0 := hkpos.ne'
    field_simp [hkne] at hst_eq ⊢
    linarith
  have hexp := (Real.continuous_exp.tendsto 1).comp hlog
  refine hexp.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with k hk
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hfac : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
  exact Real.exp_log (div_pos hkpos (Real.rpow_pos_of_pos hfac _))

/-- Elementary integral sandwich for half-integer Gamma values:
for `k ≥ 2`, `k! / 2 ≤ Γ(k + 3/2) ≤ (k + 2) * k!`. -/
private lemma gamma_half_int_bounds {k : ℕ} (hk : 2 ≤ k) :
    (k.factorial : ℝ) / 2 ≤ Real.Gamma ((k : ℝ) + 3 / 2) ∧
    Real.Gamma ((k : ℝ) + 3 / 2) ≤ ((k : ℝ) + 2) * (k.factorial : ℝ) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have h1 : (0 : ℝ) < (k : ℝ) + 1 := by linarith
  have h2 : (0 : ℝ) < (k : ℝ) + 3 / 2 := by linarith
  have h3 : (0 : ℝ) < (k : ℝ) + 2 := by linarith
  have hG1 : Real.Gamma ((k : ℝ) + 1) = (k.factorial : ℝ) := Real.Gamma_nat_eq_factorial k
  have hG3 : Real.Gamma ((k : ℝ) + 2) = ((k : ℝ) + 1) * (k.factorial : ℝ) := by
    have : (k : ℝ) + 2 = ((k : ℝ) + 1) + 1 := by ring
    rw [this, Real.Gamma_add_one h1.ne', hG1]
  have hint_a : IntegrableOn (fun t : ℝ => Real.exp (-t) * t ^ ((k : ℝ) + 1 - 1)) (Set.Ioi 0) :=
    Real.GammaIntegral_convergent h1
  have hint_b : IntegrableOn (fun t : ℝ => Real.exp (-t) * t ^ ((k : ℝ) + 3 / 2 - 1)) (Set.Ioi 0) :=
    Real.GammaIntegral_convergent h2
  have hint_c : IntegrableOn (fun t : ℝ => Real.exp (-t) * t ^ ((k : ℝ) + 2 - 1)) (Set.Ioi 0) :=
    Real.GammaIntegral_convergent h3
  constructor
  · -- Lower bound: `∫_{0}^∞ e^{-t} t^{k+1/2} dt ≥ ∫_{1}^∞ e^{-t} t^k dt = Γ(k+1) - ∫_0^1 e^{-t} t^k dt ≥ k! - 1 ≥ k!/2`.
    rw [Real.Gamma_eq_integral h2]
    have hsplit : ∫ t in Set.Ioi (0 : ℝ), Real.exp (-t) * t ^ ((k : ℝ) + 1 - 1) =
        (∫ t in Set.Ioc (0 : ℝ) 1, Real.exp (-t) * t ^ ((k : ℝ) + 1 - 1)) +
        (∫ t in Set.Ioi (1 : ℝ), Real.exp (-t) * t ^ ((k : ℝ) + 1 - 1)) := by
      have hunion : Set.Ioi (0 : ℝ) = Set.Ioc 0 1 ∪ Set.Ioi 1 := by
        ext t; simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioc]
        constructor
        · intro ht
          by_cases h : t ≤ 1
          · exact Or.inl ⟨ht, h⟩
          · exact Or.inr (lt_of_not_ge h)
        · rintro (⟨ht, _⟩ | ht)
          · exact ht
          · linarith
      have hdisj : Disjoint (Set.Ioc (0 : ℝ) 1) (Set.Ioi 1) :=
        Set.disjoint_left.mpr fun t ht1 ht2 => not_lt.mpr ht1.2 ht2
      rw [hunion, setIntegral_union hdisj measurableSet_Ioi
        (hint_a.mono_set (Set.Ioc_subset_Ioi_self))
        (hint_a.mono_set (Set.Ioi_subset_Ioi zero_le_one))]
    have hI01 : (∫ t in Set.Ioc (0 : ℝ) 1, Real.exp (-t) * t ^ ((k : ℝ) + 1 - 1)) ≤ 1 := by
      calc
        (∫ t in Set.Ioc (0 : ℝ) 1, Real.exp (-t) * t ^ ((k : ℝ) + 1 - 1))
            ≤ ∫ _ in Set.Ioc (0 : ℝ) 1, (1 : ℝ) := by
              refine setIntegral_mono_on (hint_a.mono_set Set.Ioc_subset_Ioi_self)
                (integrableOn_const (by simp)) measurableSet_Ioc ?_
              intro t ht
              have h1' : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [ht.1])
              have h2' : t ^ ((k : ℝ) + 1 - 1) ≤ 1 := by
                have hexp : (k : ℝ) + 1 - 1 = (k : ℝ) := by ring
                rw [hexp]
                exact Real.rpow_le_one ht.1.le ht.2 hk_pos.le
              have h2nn : 0 ≤ t ^ ((k : ℝ) + 1 - 1) := Real.rpow_nonneg ht.1.le _
              nlinarith
        _ = 1 := by simp
    have hI1inf : (∫ t in Set.Ioi (1 : ℝ), Real.exp (-t) * t ^ ((k : ℝ) + 1 - 1)) ≤
        ∫ t in Set.Ioi (0 : ℝ), Real.exp (-t) * t ^ ((k : ℝ) + 3 / 2 - 1) := by
      have hstep1 : (∫ t in Set.Ioi (1 : ℝ), Real.exp (-t) * t ^ ((k : ℝ) + 1 - 1)) ≤
          ∫ t in Set.Ioi (1 : ℝ), Real.exp (-t) * t ^ ((k : ℝ) + 3 / 2 - 1) := by
        refine setIntegral_mono_on (hint_a.mono_set (Set.Ioi_subset_Ioi zero_le_one))
          (hint_b.mono_set (Set.Ioi_subset_Ioi zero_le_one)) measurableSet_Ioi ?_
        intro t ht
        have ht1 : (1 : ℝ) ≤ t := le_of_lt ht
        exact mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le ht1 (by linarith)) (Real.exp_pos _).le
      have hstep2 : (∫ t in Set.Ioi (1 : ℝ), Real.exp (-t) * t ^ ((k : ℝ) + 3 / 2 - 1)) ≤
          ∫ t in Set.Ioi (0 : ℝ), Real.exp (-t) * t ^ ((k : ℝ) + 3 / 2 - 1) := by
        refine setIntegral_mono_set hint_b ?_ (Eventually.of_forall (Set.Ioi_subset_Ioi zero_le_one))
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        exact mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg (le_of_lt ht) _)
      exact hstep1.trans hstep2
    have hfac2 : (2 : ℝ) ≤ (k.factorial : ℝ) := by
      exact_mod_cast Nat.factorial_le hk
    have hG1_int : Real.Gamma ((k : ℝ) + 1) =
        ∫ t in Set.Ioi (0 : ℝ), Real.exp (-t) * t ^ ((k : ℝ) + 1 - 1) := Real.Gamma_eq_integral h1
    linarith
  · -- Upper bound: for `t > 0`, `t^{k+1/2} ≤ t^k + t^{k+1}`, so `Γ(k+3/2) ≤ Γ(k+1) + Γ(k+2) = (k+2) k!`.
    rw [Real.Gamma_eq_integral h2]
    have hsum : (∫ t in Set.Ioi (0 : ℝ),
          (Real.exp (-t) * t ^ ((k : ℝ) + 1 - 1) + Real.exp (-t) * t ^ ((k : ℝ) + 2 - 1))) =
        Real.Gamma ((k : ℝ) + 1) + Real.Gamma ((k : ℝ) + 2) := by
      rw [integral_add hint_a hint_c, ← Real.Gamma_eq_integral h1, ← Real.Gamma_eq_integral h3]
    have hle : (∫ t in Set.Ioi (0 : ℝ), Real.exp (-t) * t ^ ((k : ℝ) + 3 / 2 - 1)) ≤
        ∫ t in Set.Ioi (0 : ℝ),
          (Real.exp (-t) * t ^ ((k : ℝ) + 1 - 1) + Real.exp (-t) * t ^ ((k : ℝ) + 2 - 1)) := by
      refine setIntegral_mono_on hint_b (hint_a.add hint_c) measurableSet_Ioi ?_
      intro t ht
      rw [← mul_add]
      refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
      by_cases ht1 : t ≤ 1
      · have h1' : t ^ ((k : ℝ) + 3 / 2 - 1) ≤ t ^ ((k : ℝ) + 1 - 1) :=
          Real.rpow_le_rpow_of_exponent_ge ht ht1 (by linarith)
        have h2' : 0 ≤ t ^ ((k : ℝ) + 2 - 1) := Real.rpow_nonneg (le_of_lt ht) _
        linarith
      · push Not at ht1
        have h1' : t ^ ((k : ℝ) + 3 / 2 - 1) ≤ t ^ ((k : ℝ) + 2 - 1) :=
          Real.rpow_le_rpow_of_exponent_le ht1.le (by linarith)
        have h2' : 0 ≤ t ^ ((k : ℝ) + 1 - 1) := Real.rpow_nonneg (le_of_lt ht) _
        linarith
    rw [hsum, hG1, hG3] at hle
    linarith

/-- Stirling's asymptotic for the unit ball volume: `n * V_n^(2/n) → 2πe` as `n → ∞` (Section 8). -/
theorem tendsto_mul_unitBallVol_rpow :
    Tendsto (fun n : ℕ => (n : ℝ) * (unitBallVol n) ^ (2 / (n : ℝ))) atTop
      (𝓝 (2 * Real.pi * Real.exp 1)) := by
  -- Prove for even `n = 2k` and odd `n = 2k + 1` separately, then combine.
  have heven : Tendsto (fun k : ℕ =>
      ((2 * k : ℕ) : ℝ) * (unitBallVol (2 * k)) ^ (2 / ((2 * k : ℕ) : ℝ))) atTop
      (𝓝 (2 * Real.pi * Real.exp 1)) := by
    have hlim : Tendsto (fun k : ℕ =>
        2 * Real.pi * ((k : ℝ) / ((k.factorial : ℝ) ^ (1 / (k : ℝ))))) atTop
        (𝓝 (2 * Real.pi * Real.exp 1)) :=
      tendsto_div_factorial_rpow.const_mul (2 * Real.pi)
    refine hlim.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with k hk
    have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
    have hfac : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
    rw [unitBallVol_eq]
    have h2k : ((2 * k : ℕ) : ℝ) = 2 * (k : ℝ) := by push_cast; ring
    rw [h2k]
    have hdiv2 : 2 * (k : ℝ) / 2 = (k : ℝ) := by ring
    have hexp : 2 / (2 * (k : ℝ)) = 1 / (k : ℝ) := by field_simp [hkpos.ne']
    rw [hdiv2, hexp, Real.Gamma_nat_eq_factorial,
        Real.div_rpow (Real.rpow_pos_of_pos Real.pi_pos _).le hfac.le,
        ← Real.rpow_mul Real.pi_pos.le, mul_one_div_cancel hkpos.ne', Real.rpow_one]
    ring
  have hodd : Tendsto (fun k : ℕ =>
      ((2 * k + 1 : ℕ) : ℝ) * (unitBallVol (2 * k + 1)) ^ (2 / ((2 * k + 1 : ℕ) : ℝ))) atTop
      (𝓝 (2 * Real.pi * Real.exp 1)) := by
    -- Rewrite via `((2k+1) * π / Γ(k + 3/2)^(2/(2k+1)))`, and squeeze with `gamma_half_int_bounds`.
    have hbase : Tendsto (fun k : ℕ =>
        Real.pi * (((2 * (k : ℝ) + 1) / (k : ℝ)) *
          ((k : ℝ) / ((k.factorial : ℝ) ^ (1 / (k : ℝ)))) *
          ((k.factorial : ℝ) ^ (1 / (k : ℝ)) / (k : ℝ)) ^ (1 / (2 * (k : ℝ) + 1)) *
          ((k : ℝ) ^ (1 / (2 * (k : ℝ) + 1))))) atTop
        (𝓝 (2 * Real.pi * Real.exp 1)) := by
      have hrat : Tendsto (fun k : ℕ => (2 * (k : ℝ) + 1) / (k : ℝ)) atTop (𝓝 2) := by
        have hinv : Tendsto (fun k : ℕ => 1 / (k : ℝ)) atTop (𝓝 0) :=
          tendsto_one_div_atTop_nhds_zero_nat
        have := (tendsto_const_nhds (x := (2 : ℝ))).add hinv
        rw [add_zero] at this
        refine this.congr' ?_
        filter_upwards [eventually_ge_atTop 1] with k hk
        have hkne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        field_simp [hkne]
      have hfac_inv : Tendsto (fun k : ℕ => ((k.factorial : ℝ) ^ (1 / (k : ℝ))) / (k : ℝ))
          atTop (𝓝 (Real.exp (-1))) := by
        have h := tendsto_div_factorial_rpow.inv₀ (Real.exp_pos 1).ne'
        rw [← Real.exp_neg] at h
        refine h.congr' ?_
        filter_upwards [eventually_ge_atTop 1] with k _
        rw [inv_div]
      have hexp0 : Tendsto (fun k : ℕ => (1 : ℝ) / (2 * (k : ℝ) + 1)) atTop (𝓝 0) := by
        refine tendsto_const_nhds.div_atTop ?_
        exact (tendsto_natCast_atTop_atTop.const_mul_atTop two_pos).atTop_add tendsto_const_nhds
      have hpow1 : Tendsto (fun k : ℕ =>
          (((k.factorial : ℝ) ^ (1 / (k : ℝ))) / (k : ℝ)) ^ (1 / (2 * (k : ℝ) + 1)))
          atTop (𝓝 1) := by
        have h := hfac_inv.rpow hexp0 (Or.inl (Real.exp_pos (-1)).ne')
        simpa using h
      have hpowk : Tendsto (fun k : ℕ => (k : ℝ) ^ (1 / (2 * (k : ℝ) + 1))) atTop (𝓝 1) := by
        have hlogk : Tendsto (fun k : ℕ => Real.log (k : ℝ) / (2 * (k : ℝ) + 1)) atTop (𝓝 0) := by
          refine squeeze_zero' ?_ ?_ tendsto_log_div_self
          · filter_upwards [eventually_ge_atTop 1] with k hk
            exact div_nonneg (Real.log_nonneg (Nat.one_le_cast.mpr hk)) (by positivity)
          · filter_upwards [eventually_ge_atTop 1] with k hk
            have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
            exact div_le_div_of_nonneg_left (Real.log_nonneg (Nat.one_le_cast.mpr hk)) hkpos
              (by linarith)
        have h := (Real.continuous_exp.tendsto 0).comp hlogk
        rw [Real.exp_zero] at h
        refine h.congr' ?_
        filter_upwards [eventually_ge_atTop 1] with k hk
        have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
        simp only [Function.comp_def]
        rw [Real.rpow_def_of_pos hkpos]
        congr 1; ring
      have hprod := (((hrat.mul tendsto_div_factorial_rpow).mul hpow1).mul hpowk).const_mul Real.pi
      have hval : Real.pi * (2 * Real.exp 1 * 1 * 1) = 2 * Real.pi * Real.exp 1 := by ring
      rwa [hval] at hprod
    -- Also `(k + 2)^(-2/(2k+1)) → 1` and `(1/2)^(-2/(2k+1)) → 1`.
    have hlow_fac : Tendsto (fun k : ℕ =>
        ((k : ℝ) + 2) ^ (-(2 / (2 * (k : ℝ) + 1)))) atTop (𝓝 1) := by
      have hlog : Tendsto (fun k : ℕ => -(2 * Real.log ((k : ℝ) + 2) / (2 * (k : ℝ) + 1))) atTop (𝓝 0) := by
        have hpos : Tendsto (fun k : ℕ => Real.log ((k : ℝ) + 2) / ((k : ℝ) + 2)) atTop (𝓝 0) := by
          have := tendsto_log_div_self.comp (tendsto_add_atTop_nat 2)
          simpa [Function.comp_def, Nat.cast_add] using this
        have h0 : Tendsto (fun k : ℕ => 2 * Real.log ((k : ℝ) + 2) / (2 * (k : ℝ) + 1)) atTop (𝓝 0) := by
          refine squeeze_zero' ?_ ?_ (by simpa using hpos.const_mul 4)
          · filter_upwards [eventually_ge_atTop 1] with k _
            exact div_nonneg (mul_nonneg zero_le_two (Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) k]))) (by positivity)
          · filter_upwards [eventually_ge_atTop 2] with k hk
            have hk2 : (2 : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk
            have hlog_nn : 0 ≤ Real.log ((k : ℝ) + 2) := Real.log_nonneg (by linarith)
            have hden : (k : ℝ) + 2 ≤ 2 * (2 * (k : ℝ) + 1) := by linarith
            calc
              2 * Real.log ((k : ℝ) + 2) / (2 * (k : ℝ) + 1)
                  = 4 * Real.log ((k : ℝ) + 2) / (2 * (2 * (k : ℝ) + 1)) := by
                    have hne : (2 * (k : ℝ) + 1) ≠ 0 := by positivity
                    field_simp [hne]; ring
              _ ≤ 4 * Real.log ((k : ℝ) + 2) / ((k : ℝ) + 2) :=
                  div_le_div_of_nonneg_left (by linarith) (by linarith) hden
              _ = 4 * (Real.log ((k : ℝ) + 2) / ((k : ℝ) + 2)) := by ring
        simpa using h0.neg
      have h := (Real.continuous_exp.tendsto 0).comp hlog
      rw [Real.exp_zero] at h
      refine h.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with k _
      simp only [Function.comp_def]
      rw [Real.rpow_def_of_pos (by positivity : (0 : ℝ) < (k : ℝ) + 2)]
      congr 1; ring
    have hhi_fac : Tendsto (fun k : ℕ =>
        ((1 / 2 : ℝ)) ^ (-(2 / (2 * (k : ℝ) + 1)))) atTop (𝓝 1) := by
      have hexp0 : Tendsto (fun k : ℕ => -(2 / (2 * (k : ℝ) + 1))) atTop (𝓝 0) := by
        have : Tendsto (fun k : ℕ => 2 / (2 * (k : ℝ) + 1)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop
            ((tendsto_natCast_atTop_atTop.const_mul_atTop two_pos).atTop_add tendsto_const_nhds)
        simpa using this.neg
      simpa using (tendsto_const_nhds (x := (1 / 2 : ℝ))).rpow hexp0 (Or.inl (by norm_num))
    -- Squeeze!
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using hbase.mul hlow_fac)
      (by simpa using hbase.mul hhi_fac) ?_ ?_
    · filter_upwards [eventually_ge_atTop 2] with k hk
      have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
      have hfac : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
      have hG := (gamma_half_int_bounds hk).2
      have hGpos : 0 < Real.Gamma ((k : ℝ) + 3 / 2) := Real.Gamma_pos_of_pos (by positivity)
      rw [unitBallVol_eq]
      have hcast : ((2 * k + 1 : ℕ) : ℝ) = 2 * (k : ℝ) + 1 := by push_cast; ring
      rw [hcast]
      have harg : (2 * (k : ℝ) + 1) / 2 + 1 = (k : ℝ) + 3 / 2 := by ring
      rw [harg, Real.div_rpow (Real.rpow_pos_of_pos Real.pi_pos _).le hGpos.le,
          ← Real.rpow_mul Real.pi_pos.le]
      have hpi1 : (2 * (k : ℝ) + 1) / 2 * (2 / (2 * (k : ℝ) + 1)) = 1 := by
        have : 2 * (k : ℝ) + 1 ≠ 0 := by positivity
        field_simp [this]
      rw [hpi1, Real.rpow_one]
      have hexp_pos : (0 : ℝ) < 2 / (2 * (k : ℝ) + 1) := by positivity
      have hGpow : Real.Gamma ((k : ℝ) + 3 / 2) ^ (2 / (2 * (k : ℝ) + 1)) ≤
          (((k : ℝ) + 2) * (k.factorial : ℝ)) ^ (2 / (2 * (k : ℝ) + 1)) :=
        Real.rpow_le_rpow hGpos.le hG hexp_pos.le
      have hident :
          Real.pi * (((2 * (k : ℝ) + 1) / (k : ℝ)) *
            ((k : ℝ) / ((k.factorial : ℝ) ^ (1 / (k : ℝ)))) *
            ((k.factorial : ℝ) ^ (1 / (k : ℝ)) / (k : ℝ)) ^ (1 / (2 * (k : ℝ) + 1)) *
            ((k : ℝ) ^ (1 / (2 * (k : ℝ) + 1)))) *
          ((k : ℝ) + 2) ^ (-(2 / (2 * (k : ℝ) + 1))) =
          (2 * (k : ℝ) + 1) * (Real.pi / ((((k : ℝ) + 2) * (k.factorial : ℝ)) ^ (2 / (2 * (k : ℝ) + 1)))) := by
        rw [Real.mul_rpow (by positivity) hfac.le, Real.rpow_neg (by positivity),
            Real.div_rpow (Real.rpow_pos_of_pos hfac _).le hkpos.le,
            ← Real.rpow_mul hfac.le]
        have hcomb : (k.factorial : ℝ) ^ (1 / (k : ℝ) * (1 / (2 * (k : ℝ) + 1))) /
            (k.factorial : ℝ) ^ (1 / (k : ℝ)) =
            ((k.factorial : ℝ) ^ (2 / (2 * (k : ℝ) + 1)))⁻¹ := by
          rw [← Real.rpow_sub hfac, ← Real.rpow_neg hfac.le]
          congr 1
          have h1 : (k : ℝ) ≠ 0 := hkpos.ne'
          have h2 : 2 * (k : ℝ) + 1 ≠ 0 := by positivity
          field_simp [h1, h2]
          ring
        have hkne : (k : ℝ) ≠ 0 := hkpos.ne'
        have hkpow : (k : ℝ) ^ (1 / (2 * (k : ℝ) + 1)) ≠ 0 := (Real.rpow_pos_of_pos hkpos _).ne'
        have hfpow : (k.factorial : ℝ) ^ (1 / (k : ℝ)) ≠ 0 := (Real.rpow_pos_of_pos hfac _).ne'
        have hfpow2 : (k.factorial : ℝ) ^ (2 / (2 * (k : ℝ) + 1)) ≠ 0 := (Real.rpow_pos_of_pos hfac _).ne'
        have hk2pow : ((k : ℝ) + 2) ^ (2 / (2 * (k : ℝ) + 1)) ≠ 0 := (Real.rpow_pos_of_pos (by positivity) _).ne'
        calc
          Real.pi * (((2 * (k : ℝ) + 1) / (k : ℝ)) * ((k : ℝ) / (k.factorial : ℝ) ^ (1 / (k : ℝ))) *
              ((k.factorial : ℝ) ^ (1 / (k : ℝ) * (1 / (2 * (k : ℝ) + 1))) /
                (k : ℝ) ^ (1 / (2 * (k : ℝ) + 1))) *
              (k : ℝ) ^ (1 / (2 * (k : ℝ) + 1))) *
            (((k : ℝ) + 2) ^ (2 / (2 * (k : ℝ) + 1)))⁻¹
              = Real.pi * (2 * (k : ℝ) + 1) *
                ((k.factorial : ℝ) ^ (1 / (k : ℝ) * (1 / (2 * (k : ℝ) + 1))) /
                  (k.factorial : ℝ) ^ (1 / (k : ℝ))) *
                (((k : ℝ) + 2) ^ (2 / (2 * (k : ℝ) + 1)))⁻¹ := by
                field_simp [hkne, hkpow, hfpow]
          _ = Real.pi * (2 * (k : ℝ) + 1) *
                ((k.factorial : ℝ) ^ (2 / (2 * (k : ℝ) + 1)))⁻¹ *
                (((k : ℝ) + 2) ^ (2 / (2 * (k : ℝ) + 1)))⁻¹ := by rw [hcomb]
          _ = (2 * (k : ℝ) + 1) * (Real.pi / (((k : ℝ) + 2) ^ (2 / (2 * (k : ℝ) + 1)) *
                (k.factorial : ℝ) ^ (2 / (2 * (k : ℝ) + 1)))) := by
                field_simp [hfpow2, hk2pow]
      simp only [one_div] at hident ⊢
      rw [hident]
      exact mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_left Real.pi_pos.le (Real.rpow_pos_of_pos hGpos _) hGpow)
        (by positivity)
    · filter_upwards [eventually_ge_atTop 2] with k hk
      have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
      have hfac : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
      have hG := (gamma_half_int_bounds hk).1
      have hGpos : 0 < Real.Gamma ((k : ℝ) + 3 / 2) := Real.Gamma_pos_of_pos (by positivity)
      rw [unitBallVol_eq]
      have hcast : ((2 * k + 1 : ℕ) : ℝ) = 2 * (k : ℝ) + 1 := by push_cast; ring
      rw [hcast]
      have harg : (2 * (k : ℝ) + 1) / 2 + 1 = (k : ℝ) + 3 / 2 := by ring
      rw [harg, Real.div_rpow (Real.rpow_pos_of_pos Real.pi_pos _).le hGpos.le,
          ← Real.rpow_mul Real.pi_pos.le]
      have hpi1 : (2 * (k : ℝ) + 1) / 2 * (2 / (2 * (k : ℝ) + 1)) = 1 := by
        have : 2 * (k : ℝ) + 1 ≠ 0 := by positivity
        field_simp [this]
      rw [hpi1, Real.rpow_one]
      have hexp_pos : (0 : ℝ) < 2 / (2 * (k : ℝ) + 1) := by positivity
      have hGpow : ((1 / 2 : ℝ) * (k.factorial : ℝ)) ^ (2 / (2 * (k : ℝ) + 1)) ≤
          Real.Gamma ((k : ℝ) + 3 / 2) ^ (2 / (2 * (k : ℝ) + 1)) := by
        refine Real.rpow_le_rpow (by positivity) ?_ hexp_pos.le
        linarith
      have hident :
          Real.pi * (((2 * (k : ℝ) + 1) / (k : ℝ)) *
            ((k : ℝ) / ((k.factorial : ℝ) ^ (1 / (k : ℝ)))) *
            ((k.factorial : ℝ) ^ (1 / (k : ℝ)) / (k : ℝ)) ^ (1 / (2 * (k : ℝ) + 1)) *
            ((k : ℝ) ^ (1 / (2 * (k : ℝ) + 1)))) *
          ((1 / 2 : ℝ)) ^ (-(2 / (2 * (k : ℝ) + 1))) =
          (2 * (k : ℝ) + 1) * (Real.pi / ((((1 / 2 : ℝ) * (k.factorial : ℝ)) ^ (2 / (2 * (k : ℝ) + 1))))) := by
        rw [Real.mul_rpow (by positivity) hfac.le, Real.rpow_neg (by positivity),
            Real.div_rpow (Real.rpow_pos_of_pos hfac _).le hkpos.le,
            ← Real.rpow_mul hfac.le]
        have hcomb : (k.factorial : ℝ) ^ (1 / (k : ℝ) * (1 / (2 * (k : ℝ) + 1))) /
            (k.factorial : ℝ) ^ (1 / (k : ℝ)) =
            ((k.factorial : ℝ) ^ (2 / (2 * (k : ℝ) + 1)))⁻¹ := by
          rw [← Real.rpow_sub hfac, ← Real.rpow_neg hfac.le]
          congr 1
          have h1 : (k : ℝ) ≠ 0 := hkpos.ne'
          have h2 : 2 * (k : ℝ) + 1 ≠ 0 := by positivity
          field_simp [h1, h2]
          ring
        have hkne : (k : ℝ) ≠ 0 := hkpos.ne'
        have hkpow : (k : ℝ) ^ (1 / (2 * (k : ℝ) + 1)) ≠ 0 := (Real.rpow_pos_of_pos hkpos _).ne'
        have hfpow : (k.factorial : ℝ) ^ (1 / (k : ℝ)) ≠ 0 := (Real.rpow_pos_of_pos hfac _).ne'
        have hfpow2 : (k.factorial : ℝ) ^ (2 / (2 * (k : ℝ) + 1)) ≠ 0 := (Real.rpow_pos_of_pos hfac _).ne'
        have hhpow : (1 / 2 : ℝ) ^ (2 / (2 * (k : ℝ) + 1)) ≠ 0 := (Real.rpow_pos_of_pos (by positivity) _).ne'
        calc
          Real.pi * (((2 * (k : ℝ) + 1) / (k : ℝ)) * ((k : ℝ) / (k.factorial : ℝ) ^ (1 / (k : ℝ))) *
              ((k.factorial : ℝ) ^ (1 / (k : ℝ) * (1 / (2 * (k : ℝ) + 1))) /
                (k : ℝ) ^ (1 / (2 * (k : ℝ) + 1))) *
              (k : ℝ) ^ (1 / (2 * (k : ℝ) + 1))) *
            ((1 / 2 : ℝ) ^ (2 / (2 * (k : ℝ) + 1)))⁻¹
              = Real.pi * (2 * (k : ℝ) + 1) *
                ((k.factorial : ℝ) ^ (1 / (k : ℝ) * (1 / (2 * (k : ℝ) + 1))) /
                  (k.factorial : ℝ) ^ (1 / (k : ℝ))) *
                ((1 / 2 : ℝ) ^ (2 / (2 * (k : ℝ) + 1)))⁻¹ := by
                field_simp [hkne, hkpow, hfpow]
          _ = Real.pi * (2 * (k : ℝ) + 1) *
                ((k.factorial : ℝ) ^ (2 / (2 * (k : ℝ) + 1)))⁻¹ *
                ((1 / 2 : ℝ) ^ (2 / (2 * (k : ℝ) + 1)))⁻¹ := by rw [hcomb]
          _ = (2 * (k : ℝ) + 1) * (Real.pi / ((1 / 2 : ℝ) ^ (2 / (2 * (k : ℝ) + 1)) *
                (k.factorial : ℝ) ^ (2 / (2 * (k : ℝ) + 1)))) := by
                field_simp [hfpow2, hhpow]
      simp only [one_div] at hident hGpow ⊢
      rw [hident]
      exact mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_left Real.pi_pos.le (Real.rpow_pos_of_pos (by positivity) _) hGpow)
        (by positivity)
  -- Combine even and odd subsequences!
  rw [Metric.tendsto_atTop] at heven hodd ⊢
  intro ε hε
  rcases heven ε hε with ⟨N₁, hN₁⟩
  rcases hodd ε hε with ⟨N₂, hN₂⟩
  refine ⟨2 * max N₁ N₂ + 1, fun n hn => ?_⟩
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · exact hN₁ k (by omega)
  · exact hN₂ k (by omega)

/-! ### 3. General Uniform 1D Saddle-Point / Laplace Asymptotic Theorem -/

/-- Auxiliary tail bound for a Gaussian integral: `∫_{|t| > T} exp(-c t^2) dt → 0` as `T → ∞`. -/
lemma tendsto_gaussian_tail_zero {c : ℝ} (hc : 0 < c) :
    Tendsto (fun T : ℝ => ∫ t in {t : ℝ | T < |t|}, Real.exp (-c * t ^ 2)) atTop (𝓝 0) := by
  have hint : Integrable (fun t : ℝ => Real.exp (-c * t ^ 2)) volume := integrable_exp_neg_mul_sq hc
  -- Bound on `{T < |t|}` by `e^{-c T^2 / 2} * ∫ e^{-c t^2 / 2}` for `T ≥ 0`!
  have hint2 : Integrable (fun t : ℝ => Real.exp (-(c / 2) * t ^ 2)) volume :=
    integrable_exp_neg_mul_sq (half_pos hc)
  have hlim : Tendsto (fun T : ℝ =>
      Real.exp (-(c / 2) * T ^ 2) * (∫ t : ℝ, Real.exp (-(c / 2) * t ^ 2))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun T : ℝ => -(c / 2) * T ^ 2) atTop atBot := by
      have hsq : Tendsto (fun T : ℝ => T ^ 2) atTop atTop :=
        tendsto_pow_atTop (by norm_num : 2 ≠ 0)
      exact Tendsto.const_mul_atTop_of_neg (by linarith) hsq
    simpa using (Real.tendsto_exp_atBot.comp h1).mul_const _
  refine squeeze_zero' ?_ ?_ hlim
  · filter_upwards with T
    exact setIntegral_nonneg (measurableSet_lt measurable_const continuous_abs.measurable)
      fun t _ => (Real.exp_pos _).le
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT
    have hmeas : MeasurableSet {t : ℝ | T < |t|} :=
      measurableSet_lt measurable_const continuous_abs.measurable
    calc
      (∫ t in {t : ℝ | T < |t|}, Real.exp (-c * t ^ 2))
          ≤ ∫ t in {t : ℝ | T < |t|}, Real.exp (-(c / 2) * T ^ 2) * Real.exp (-(c / 2) * t ^ 2) := by
            refine setIntegral_mono_on (hint.integrableOn)
              (hint2.const_mul _).integrableOn hmeas ?_
            intro t ht
            rw [← Real.exp_add]
            refine Real.exp_le_exp.mpr ?_
            have hsq : T ^ 2 ≤ t ^ 2 := by
              have h1 : T ≤ |t| := le_of_lt ht
              nlinarith [sq_abs t]
            nlinarith
      _ ≤ ∫ t : ℝ, Real.exp (-(c / 2) * T ^ 2) * Real.exp (-(c / 2) * t ^ 2) := by
            refine setIntegral_le_integral (hint2.const_mul _) ?_
            exact Eventually.of_forall fun t => mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le
      _ = Real.exp (-(c / 2) * T ^ 2) * (∫ t : ℝ, Real.exp (-(c / 2) * t ^ 2)) :=
            integral_const_mul _ _

/-- **General Uniform 1D Saddle-Point / Laplace Asymptotic Theorem**:
For any parameter family `(Φ_λ, W_λ)` (`λ ∈ S`) satisfying uniform quadratic Taylor approximation
at `y = 0`, uniform negative real drop away from `0`, and uniform window bounds,
`(1 / (2π)) ∫ W_λ(y) exp(m (Φ_λ(y) - Φ_λ(0))) dy = W_λ(0) / √(2π m A_λ) * (1 + o(1))`
uniformly over `λ ∈ S` as `m → ∞`. -/
theorem uniform_saddle_point {ι : Type*} {S : Set ι}
    (Φ W : ι → ℝ → ℂ) (A : ι → ℝ)
    {α₀ α₁ r₀ M₃ η₀ wmin wmax Lw Mw : ℝ}
    (hα₀ : 0 < α₀) (hα₁ : α₀ ≤ α₁) (hr₀ : 0 < r₀) (hM₃ : 0 ≤ M₃) (hη₀ : 0 < η₀)
    (hwmin : 0 < wmin) (hwmax : wmin ≤ wmax) (hLw : 0 ≤ Lw) (hMw : 0 ≤ Mw)
    (hA : ∀ lam ∈ S, α₀ ≤ A lam ∧ A lam ≤ α₁)
    (hPhi_quad : ∀ lam ∈ S, ∀ y : ℝ, |y| ≤ r₀ →
      ‖Φ lam y - Φ lam 0 + (((A lam * y ^ 2 / 2 : ℝ) : ℂ))‖ ≤ M₃ * |y| ^ 3)
    (hPhi_drop_in : ∀ lam ∈ S, ∀ y : ℝ, |y| ≤ r₀ →
      (Φ lam y - Φ lam 0).re ≤ -(α₀ / 4) * y ^ 2)
    (hPhi_drop_out : ∀ lam ∈ S, ∀ y : ℝ, r₀ ≤ |y| →
      (Φ lam y - Φ lam 0).re ≤ -η₀)
    (hW_zero : ∀ lam ∈ S, (W lam 0).im = 0 ∧ wmin ≤ (W lam 0).re ∧ (W lam 0).re ≤ wmax)
    (hW_lip : ∀ lam ∈ S, ∀ y : ℝ, |y| ≤ r₀ → ‖W lam y - W lam 0‖ ≤ Lw * |y|)
    (hW_int : ∀ lam ∈ S, Integrable (fun y : ℝ => ‖W lam y‖) volume ∧ (∫ y : ℝ, ‖W lam y‖) ≤ Mw)
    (h_int : ∀ lam ∈ S, ∀ m : ℝ, 0 < m →
      Integrable (fun y : ℝ => W lam y * Complex.exp ((m : ℂ) * (Φ lam y - Φ lam 0))) volume) :
    ∀ ε : ℝ, 0 < ε → ∃ M₀ : ℝ, 0 < M₀ ∧ ∀ m : ℝ, M₀ ≤ m → ∀ lam ∈ S,
      ‖((1 / (2 * Real.pi) : ℝ) : ℂ) *
          (∫ y : ℝ, W lam y * Complex.exp ((m : ℂ) * (Φ lam y - Φ lam 0))) -
        W lam 0 / ((Real.sqrt (2 * Real.pi * m * A lam) : ℝ) : ℂ)‖ ≤
      ε * (W lam 0).re / Real.sqrt (2 * Real.pi * m * A lam) := by
  intro ε hε
  have hα₁_pos : 0 < α₁ := lt_of_lt_of_le hα₀ hα₁
  have hwmax_pos : 0 < wmax := lt_of_lt_of_le hwmin hwmax
  -- Target scale coefficient `c_ref = wmin / √(2π α₁) > 0`.
  set c_ref := wmin / Real.sqrt (2 * Real.pi * α₁)
  have hc_ref : 0 < c_ref := div_pos hwmin (Real.sqrt_pos.mpr (by positivity))
  -- Step 1: Choose truncation `T_cut ≥ 1` so both middle and Gaussian tails are `< (ε / 4) * c_ref`.
  set W_cap := wmax + Lw * r₀
  have hW_cap : 0 < W_cap := by positivity
  have htail_mid := tendsto_gaussian_tail_zero (c := α₀ / 4) (by positivity)
  have htail_gau := tendsto_gaussian_tail_zero (c := α₀ / 2) (by positivity)
  have hT1 : ∃ T₁ : ℝ, 1 ≤ T₁ ∧
      (W_cap / (2 * Real.pi)) * (∫ t in {t : ℝ | T₁ < |t|}, Real.exp (-(α₀ / 4) * t ^ 2)) ≤
        (ε / 4) * c_ref := by
    have hmul := htail_mid.const_mul (W_cap / (2 * Real.pi))
    rw [mul_zero] at hmul
    rw [Metric.tendsto_atTop] at hmul
    rcases hmul ((ε / 4) * c_ref) (by positivity) with ⟨T₀, hT₀⟩
    refine ⟨max T₀ 1, le_max_right _ _, ?_⟩
    have h := hT₀ (max T₀ 1) (le_max_left _ _)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg] at h
    · exact h.le
    · exact mul_nonneg (by positivity) (setIntegral_nonneg
        (measurableSet_lt measurable_const continuous_abs.measurable) fun _ _ => (Real.exp_pos _).le)
  have hT2 : ∃ T₂ : ℝ, 1 ≤ T₂ ∧
      (wmax / (2 * Real.pi)) * (∫ t in {t : ℝ | T₂ < |t|}, Real.exp (-(α₀ / 2) * t ^ 2)) ≤
        (ε / 4) * c_ref := by
    have hmul := htail_gau.const_mul (wmax / (2 * Real.pi))
    rw [mul_zero] at hmul
    rw [Metric.tendsto_atTop] at hmul
    rcases hmul ((ε / 4) * c_ref) (by positivity) with ⟨T₀, hT₀⟩
    refine ⟨max T₀ 1, le_max_right _ _, ?_⟩
    have h := hT₀ (max T₀ 1) (le_max_left _ _)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg] at h
    · exact h.le
    · exact mul_nonneg (by positivity) (setIntegral_nonneg
        (measurableSet_lt measurable_const continuous_abs.measurable) fun _ _ => (Real.exp_pos _).le)
  rcases hT1 with ⟨T₁, hT₁_ge, hT₁_bd⟩
  rcases hT2 with ⟨T₂, hT₂_ge, hT₂_bd⟩
  set T_cut := max T₁ T₂
  have hT_pos : 0 < T_cut := lt_of_lt_of_le zero_lt_one (le_trans hT₁_ge (le_max_left _ _))
  -- Notice tail integral is antitone in `T`, so `T_cut` works for both.
  have htail_mid_T : (W_cap / (2 * Real.pi)) *
      (∫ t in {t : ℝ | T_cut < |t|}, Real.exp (-(α₀ / 4) * t ^ 2)) ≤ (ε / 4) * c_ref := by
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity)) hT₁_bd
    refine setIntegral_mono_set (integrable_exp_neg_mul_sq (by positivity)).integrableOn
      (Eventually.of_forall fun _ => (Real.exp_pos _).le) ?_
    exact Eventually.of_forall fun t ht => show T₁ < |t| from lt_of_le_of_lt (le_max_left _ _) ht
  have htail_gau_T : (wmax / (2 * Real.pi)) *
      (∫ t in {t : ℝ | T_cut < |t|}, Real.exp (-(α₀ / 2) * t ^ 2)) ≤ (ε / 4) * c_ref := by
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity)) hT₂_bd
    refine setIntegral_mono_set (integrable_exp_neg_mul_sq (by positivity)).integrableOn
      (Eventually.of_forall fun _ => (Real.exp_pos _).le) ?_
    exact Eventually.of_forall fun t ht => show T₂ < |t| from lt_of_le_of_lt (le_max_right _ _) ht
  -- Step 2: Choose `M₀` large enough for all 4 bounds.
  set C_in := (T_cut / Real.pi) * (Lw * T_cut + 2 * wmax * M₃ * T_cut ^ 3)
  have hC_in_nn : 0 ≤ C_in := by positivity
  -- Outer tail: `√m * exp(-m η₀) → 0` as `m → ∞`.
  have houter_lim : Tendsto (fun m : ℝ => (Mw / (2 * Real.pi)) * (Real.sqrt m * Real.exp (-m * η₀)))
      atTop (𝓝 0) := by
    have h1 : Tendsto (fun m : ℝ => m * Real.exp (-m * η₀)) atTop (𝓝 0) := by
      have h := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
      simp only [pow_one] at h
      have h2 := (h.comp (tendsto_id.atTop_mul_const hη₀)).div_const η₀
      rw [zero_div] at h2
      refine h2.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with m _
      simp only [Function.comp_def, id_eq]
      rw [show -(m * η₀) = -m * η₀ by ring]
      field_simp [hη₀.ne']
    have hsq : Tendsto (fun m : ℝ => Real.sqrt m * Real.exp (-m * η₀)) atTop (𝓝 0) := by
      refine squeeze_zero' ?_ ?_ h1
      · filter_upwards with m; exact mul_nonneg (Real.sqrt_nonneg _) (Real.exp_pos _).le
      · filter_upwards [eventually_ge_atTop (1 : ℝ)] with m hm
        have : Real.sqrt m ≤ m := by
          rw [Real.sqrt_le_left (by linarith)]; nlinarith
        exact mul_le_mul_of_nonneg_right this (Real.exp_pos _).le
    simpa using hsq.const_mul (Mw / (2 * Real.pi))
  rw [Metric.tendsto_atTop] at houter_lim
  rcases houter_lim ((ε / 4) * c_ref) (by positivity) with ⟨M_out, hM_out⟩
  set M₀ := max (max 1 M_out)
    (max (max ((T_cut / r₀) ^ 2) ((M₃ * T_cut ^ 3) ^ 2))
      ((C_in / ((ε / 4) * c_ref)) ^ 2 + 1))
  have hM₀_pos : 0 < M₀ := lt_of_lt_of_le zero_lt_one (le_trans (le_max_left _ _) (le_max_left _ _))
  refine ⟨M₀, hM₀_pos, fun m hm lam hlam => ?_⟩
  have hm_pos : 0 < m := lt_of_lt_of_le hM₀_pos hm
  have hsqrtm : 0 < Real.sqrt m := Real.sqrt_pos.mpr hm_pos
  have hA_lo : α₀ ≤ A lam := (hA lam hlam).1
  have hA_hi : A lam ≤ α₁ := (hA lam hlam).2
  have hA_pos : 0 < A lam := lt_of_lt_of_le hα₀ hA_lo
  have hW0_im : (W lam 0).im = 0 := (hW_zero lam hlam).1
  have hW0_lo : wmin ≤ (W lam 0).re := (hW_zero lam hlam).2.1
  have hW0_hi : (W lam 0).re ≤ wmax := (hW_zero lam hlam).2.2
  have hW0_norm : ‖W lam 0‖ = (W lam 0).re := by
    have hW0_eq : W lam 0 = ((W lam 0).re : ℂ) := by
      apply Complex.ext
      · simp
      · simp [hW0_im]
    conv_lhs => rw [hW0_eq]
    rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  -- Verify `T_cut / √m ≤ r₀` and `M₃ * T_cut^3 / √m ≤ 1` and `C_in / √m ≤ (ε / 4) * c_ref`.
  set δ := T_cut / Real.sqrt m
  have hδ_pos : 0 < δ := div_pos hT_pos hsqrtm
  have hδ_le_r₀ : δ ≤ r₀ := by
    have h1 : (T_cut / r₀) ^ 2 ≤ m :=
      le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_trans (le_max_right _ _) hm)
    have h2 : T_cut / r₀ ≤ Real.sqrt m := by
      rw [Real.le_sqrt (by positivity) hm_pos.le]; exact h1
    rw [div_le_iff₀ hsqrtm]
    rwa [div_le_iff₀ hr₀, mul_comm] at h2
  have hM₃_le_1 : M₃ * T_cut ^ 3 / Real.sqrt m ≤ 1 := by
    have h1 : (M₃ * T_cut ^ 3) ^ 2 ≤ m :=
      le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_trans (le_max_right _ _) hm)
    have h2 : M₃ * T_cut ^ 3 ≤ Real.sqrt m := by
      rw [Real.le_sqrt (by positivity) hm_pos.le]; exact h1
    exact (div_le_one hsqrtm).mpr h2
  have hCin_le : C_in / Real.sqrt m ≤ (ε / 4) * c_ref := by
    have h1 : (C_in / ((ε / 4) * c_ref)) ^ 2 ≤ m := by
      have := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hm)
      linarith
    have h2 : C_in / ((ε / 4) * c_ref) ≤ Real.sqrt m := by
      rw [Real.le_sqrt (by positivity) hm_pos.le]; exact h1
    rw [div_le_iff₀ hsqrtm]
    rwa [div_le_iff₀ (by positivity), mul_comm] at h2
  have hMout_le : (Mw / (2 * Real.pi)) * (Real.sqrt m * Real.exp (-m * η₀)) ≤ (ε / 4) * c_ref := by
    have hm_out : M_out ≤ m := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hm
    have h := hM_out m hm_out
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h
    exact h.le
  -- Reference Gaussian function `G_fn y = W(0) * exp(-m * A * y^2 / 2)`.
  let F_fn : ℝ → ℂ := fun y => W lam y * Complex.exp ((m : ℂ) * (Φ lam y - Φ lam 0))
  let G_fn : ℝ → ℂ := fun y => W lam 0 * ((Real.exp (-(m * A lam / 2) * y ^ 2) : ℝ) : ℂ)
  have hF_int : Integrable F_fn volume := h_int lam hlam m hm_pos
  have hG_real_int : Integrable (fun y : ℝ => Real.exp (-(m * A lam / 2) * y ^ 2)) volume :=
    integrable_exp_neg_mul_sq (by positivity)
  have hG_int : Integrable G_fn volume :=
    (Complex.ofRealCLM.integrable_comp hG_real_int).const_mul (W lam 0)
  have hG_eval : ((1 / (2 * Real.pi) : ℝ) : ℂ) * (∫ y : ℝ, G_fn y) =
      W lam 0 / ((Real.sqrt (2 * Real.pi * m * A lam) : ℝ) : ℂ) := by
    change ((1 / (2 * Real.pi) : ℝ) : ℂ) *
      (∫ y : ℝ, W lam 0 * ((Real.exp (-(m * A lam / 2) * y ^ 2) : ℝ) : ℂ)) = _
    rw [integral_const_mul]
    have hofR : (∫ a : ℝ, ((Real.exp (-(m * A lam / 2) * a ^ 2) : ℝ) : ℂ)) =
        ((∫ a : ℝ, Real.exp (-(m * A lam / 2) * a ^ 2) : ℝ) : ℂ) :=
      Complex.ofRealCLM.integral_comp_comm hG_real_int
    rw [hofR, integral_gaussian (m * A lam / 2)]
    have hsqrt_eq : Real.sqrt (Real.pi / (m * A lam / 2)) / (2 * Real.pi) =
        1 / Real.sqrt (2 * Real.pi * m * A lam) := by
      have h1 : Real.pi / (m * A lam / 2) = 2 * Real.pi / (m * A lam) := by ring
      rw [h1, Real.sqrt_div (by positivity), div_div]
      have hden : Real.sqrt (m * A lam) * (2 * Real.pi) =
          Real.sqrt (2 * Real.pi) * Real.sqrt (2 * Real.pi * m * A lam) := by
        rw [← Real.sqrt_mul (by positivity)]
        have h2 : 2 * Real.pi * (2 * Real.pi * m * A lam) = (2 * Real.pi) ^ 2 * (m * A lam) := by ring
        rw [h2, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
        ring
      rw [hden]
      have hne : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
      field_simp [hne]
    rw [← mul_assoc, mul_comm (((1 / (2 * Real.pi) : ℝ) : ℂ)) (W lam 0),
        mul_assoc, ← Complex.ofReal_mul]
    conv_rhs => rw [div_eq_mul_inv, ← Complex.ofReal_inv]
    congr 1
    congr 1
    have : 1 / (2 * Real.pi) * Real.sqrt (Real.pi / (m * A lam / 2)) =
        Real.sqrt (Real.pi / (m * A lam / 2)) / (2 * Real.pi) := by ring
    rw [this, hsqrt_eq, one_div]
  -- Split `∫ (F_fn - G_fn)` into 3 disjoint measurable regions:
  -- `S_in = {|y| ≤ δ}`, `S_mid = {δ < |y| ≤ r₀}`, `S_out = {r₀ < |y|}`.
  let S_in : Set ℝ := {y : ℝ | |y| ≤ δ}
  let S_mid : Set ℝ := {y : ℝ | δ < |y| ∧ |y| ≤ r₀}
  let S_out : Set ℝ := {y : ℝ | r₀ < |y|}
  have hS_in_m : MeasurableSet S_in := measurableSet_le continuous_abs.measurable measurable_const
  have hS_mid_m : MeasurableSet S_mid :=
    (measurableSet_lt measurable_const continuous_abs.measurable).inter
      (measurableSet_le continuous_abs.measurable measurable_const)
  have hS_out_m : MeasurableSet S_out := measurableSet_lt measurable_const continuous_abs.measurable
  have hdecomp : (∫ y : ℝ, (F_fn y - G_fn y)) =
      (∫ y in S_in, (F_fn y - G_fn y)) +
      (∫ y in S_mid, F_fn y) +
      (∫ y in S_out, F_fn y) -
      (∫ y in S_inᶜ, G_fn y) := by
    have hcompl : S_inᶜ = S_mid ∪ S_out := by
      ext y; simp only [S_in, S_mid, S_out, mem_compl_iff, mem_ofPred_eq, not_le, mem_union]
      constructor
      · intro hy
        by_cases h : |y| ≤ r₀
        · exact Or.inl ⟨hy, h⟩
        · exact Or.inr (lt_of_not_ge h)
      · rintro (⟨hy, _⟩ | hy)
        · exact hy
        · exact lt_of_le_of_lt hδ_le_r₀ hy
    have hdisj : Disjoint S_mid S_out :=
      Set.disjoint_left.mpr fun y h1 h2 => not_lt.mpr h1.2 h2
    have hF_split : (∫ y : ℝ, F_fn y) =
        (∫ y in S_in, F_fn y) + (∫ y in S_mid, F_fn y) + (∫ y in S_out, F_fn y) := by
      rw [← integral_add_compl hS_in_m hF_int, hcompl,
          setIntegral_union hdisj hS_out_m hF_int.integrableOn hF_int.integrableOn, add_assoc]
    have hG_split : (∫ y : ℝ, G_fn y) = (∫ y in S_in, G_fn y) + (∫ y in S_inᶜ, G_fn y) :=
      (integral_add_compl hS_in_m hG_int).symm
    rw [integral_sub hF_int hG_int, hF_split, hG_split,
        integral_sub hF_int.integrableOn hG_int.integrableOn]
    ring
  -- Bound each of the 4 terms!
  -- Term 1: Inner region `S_in`
  have hB1 : ‖∫ y in S_in, (F_fn y - G_fn y)‖ ≤ 2 * Real.pi * ((ε / 4) * c_ref / Real.sqrt m) := by
    have hpt : ∀ y ∈ S_in, ‖F_fn y - G_fn y‖ ≤
        (Lw * T_cut + 2 * wmax * M₃ * T_cut ^ 3) / Real.sqrt m := by
      intro y hy
      have hy_r₀ : |y| ≤ r₀ := le_trans hy hδ_le_r₀
      have hreal_exp_le_1 : Real.exp (-(m * A lam / 2) * y ^ 2) ≤ 1 :=
        Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (sq_nonneg y))
      have hreal_exp_pos : 0 < Real.exp (-(m * A lam / 2) * y ^ 2) := Real.exp_pos _
      -- Write `F_fn y - G_fn y = (W y - W 0) * exp(m(Φ y - Φ 0)) + W 0 * exp(-m A y^2/2) * (exp(m * err) - 1)`
      set err : ℂ := Φ lam y - Φ lam 0 + (((A lam * y ^ 2 / 2 : ℝ) : ℂ))
      have herr_bd : ‖(m : ℂ) * err‖ ≤ M₃ * T_cut ^ 3 / Real.sqrt m := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hm_pos.le]
        have h1 := hPhi_quad lam hlam y hy_r₀
        have hy3 : |y| ^ 3 ≤ δ ^ 3 := pow_le_pow_left₀ (abs_nonneg y) hy 3
        have hcalc : m * (M₃ * δ ^ 3) = M₃ * T_cut ^ 3 / Real.sqrt m := by
          have : δ ^ 3 = T_cut ^ 3 / (m * Real.sqrt m) := by
            rw [div_pow, show Real.sqrt m ^ 3 = Real.sqrt m ^ 2 * Real.sqrt m by ring,
                Real.sq_sqrt hm_pos.le]
          rw [this]
          field_simp [hm_pos.ne', hsqrtm.ne']
        calc
          m * ‖err‖ ≤ m * (M₃ * |y| ^ 3) := mul_le_mul_of_nonneg_left h1 hm_pos.le
          _ ≤ m * (M₃ * δ ^ 3) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hy3 hM₃) hm_pos.le
          _ = M₃ * T_cut ^ 3 / Real.sqrt m := hcalc
      have hΦ_exp_le_1 : ‖Complex.exp ((m : ℂ) * (Φ lam y - Φ lam 0))‖ ≤ 1 := by
        rw [Complex.norm_exp]
        have hre : ((m : ℂ) * (Φ lam y - Φ lam 0)).re = m * (Φ lam y - Φ lam 0).re := by simp
        rw [hre]
        exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hm_pos.le
          (le_trans (hPhi_drop_in lam hlam y hy_r₀)
            (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (sq_nonneg y))))
      have hfactor : Complex.exp ((m : ℂ) * (Φ lam y - Φ lam 0)) =
          ((Real.exp (-(m * A lam / 2) * y ^ 2) : ℝ) : ℂ) * Complex.exp ((m : ℂ) * err) := by
        rw [Complex.ofReal_exp, ← Complex.exp_add]
        congr 1; simp only [err]; push_cast; ring
      have hsplit : F_fn y - G_fn y =
          (W lam y - W lam 0) * Complex.exp ((m : ℂ) * (Φ lam y - Φ lam 0)) +
          W lam 0 * ((Real.exp (-(m * A lam / 2) * y ^ 2) : ℝ) : ℂ) *
            (Complex.exp ((m : ℂ) * err) - 1) := by
        simp only [F_fn, G_fn]
        rw [hfactor]
        ring
      rw [hsplit]
      have ht1 : ‖(W lam y - W lam 0) * Complex.exp ((m : ℂ) * (Φ lam y - Φ lam 0))‖ ≤
          Lw * T_cut / Real.sqrt m := by
        rw [norm_mul]
        calc
          ‖W lam y - W lam 0‖ * ‖Complex.exp ((m : ℂ) * (Φ lam y - Φ lam 0))‖
              ≤ (Lw * |y|) * 1 := mul_le_mul (hW_lip lam hlam y hy_r₀) hΦ_exp_le_1
                  (norm_nonneg _) (mul_nonneg hLw (abs_nonneg y))
          _ = Lw * |y| := mul_one _
          _ ≤ Lw * δ := mul_le_mul_of_nonneg_left hy hLw
          _ = Lw * T_cut / Real.sqrt m := by ring
      have ht2 : ‖W lam 0 * ((Real.exp (-(m * A lam / 2) * y ^ 2) : ℝ) : ℂ) *
            (Complex.exp ((m : ℂ) * err) - 1)‖ ≤
          2 * wmax * M₃ * T_cut ^ 3 / Real.sqrt m := by
        rw [norm_mul, norm_mul, hW0_norm, Complex.norm_real, Real.norm_of_nonneg hreal_exp_pos.le]
        have hexp_diff : ‖Complex.exp ((m : ℂ) * err) - 1‖ ≤ 2 * ‖(m : ℂ) * err‖ :=
          Complex.norm_exp_sub_one_le (le_trans herr_bd hM₃_le_1)
        calc
          (W lam 0).re * Real.exp (-(m * A lam / 2) * y ^ 2) *
              ‖Complex.exp ((m : ℂ) * err) - 1‖
              ≤ (wmax * 1) * (2 * (M₃ * T_cut ^ 3 / Real.sqrt m)) := by
                refine mul_le_mul (mul_le_mul hW0_hi hreal_exp_le_1 hreal_exp_pos.le hwmax_pos.le)
                  (le_trans hexp_diff (mul_le_mul_of_nonneg_left herr_bd zero_le_two))
                  (norm_nonneg _) (by positivity)
          _ = 2 * wmax * M₃ * T_cut ^ 3 / Real.sqrt m := by ring
      calc
        ‖(W lam y - W lam 0) * Complex.exp ((m : ℂ) * (Φ lam y - Φ lam 0)) +
            W lam 0 * ((Real.exp (-(m * A lam / 2) * y ^ 2) : ℝ) : ℂ) *
              (Complex.exp ((m : ℂ) * err) - 1)‖
            ≤ ‖(W lam y - W lam 0) * Complex.exp ((m : ℂ) * (Φ lam y - Φ lam 0))‖ +
              ‖W lam 0 * ((Real.exp (-(m * A lam / 2) * y ^ 2) : ℝ) : ℂ) *
                (Complex.exp ((m : ℂ) * err) - 1)‖ := norm_add_le _ _
        _ ≤ Lw * T_cut / Real.sqrt m + 2 * wmax * M₃ * T_cut ^ 3 / Real.sqrt m :=
            add_le_add ht1 ht2
        _ = (Lw * T_cut + 2 * wmax * M₃ * T_cut ^ 3) / Real.sqrt m := by ring
    have hvol : volume.real S_in = 2 * δ := by
      have hset : S_in = Set.Icc (-δ) δ := by ext y; simp [S_in, abs_le]
      rw [hset, Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)]
      ring
    have hnorm_bd := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := S_in)
      (by
        have hset : S_in = Set.Icc (-δ) δ := by ext y; simp [S_in, abs_le]
        rw [hset]; exact measure_Icc_lt_top)
      hpt
    rw [hvol] at hnorm_bd
    refine le_trans hnorm_bd ?_
    have hcalc : (Lw * T_cut + 2 * wmax * M₃ * T_cut ^ 3) / Real.sqrt m * (2 * δ) =
        2 * Real.pi * (C_in / Real.sqrt m) / Real.sqrt m := by
      simp only [C_in, δ]
      field_simp [hsqrtm.ne', Real.pi_ne_zero]
    rw [hcalc]
    have : 2 * Real.pi * (C_in / Real.sqrt m) / Real.sqrt m =
        2 * Real.pi * ((C_in / Real.sqrt m) / Real.sqrt m) := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hCin_le hsqrtm.le) (by positivity)
  -- Term 2: Middle region `S_mid`
  have hB2 : ‖∫ y in S_mid, F_fn y‖ ≤ 2 * Real.pi * ((ε / 4) * c_ref / Real.sqrt m) := by
    have hpt : ∀ y ∈ S_mid, ‖F_fn y‖ ≤ W_cap * Real.exp (-(α₀ / 4) * (Real.sqrt m * y) ^ 2) := by
      intro y hy
      have hW_bd : ‖W lam y‖ ≤ W_cap := by
        calc
          ‖W lam y‖ = ‖(W lam y - W lam 0) + W lam 0‖ := by ring_nf
          _ ≤ ‖W lam y - W lam 0‖ + ‖W lam 0‖ := norm_add_le _ _
          _ ≤ Lw * |y| + (W lam 0).re := by rw [hW0_norm]; exact add_le_add (hW_lip lam hlam y hy.2) le_rfl
          _ ≤ Lw * r₀ + wmax := add_le_add (mul_le_mul_of_nonneg_left hy.2 hLw) hW0_hi
          _ = W_cap := by ring
      have hexp_bd : ‖Complex.exp ((m : ℂ) * (Φ lam y - Φ lam 0))‖ ≤
          Real.exp (-(α₀ / 4) * (Real.sqrt m * y) ^ 2) := by
        rw [Complex.norm_exp]
        have hre : ((m : ℂ) * (Φ lam y - Φ lam 0)).re = m * (Φ lam y - Φ lam 0).re := by simp
        rw [hre]
        refine Real.exp_le_exp.mpr ?_
        have hsq : (Real.sqrt m * y) ^ 2 = m * y ^ 2 := by rw [mul_pow, Real.sq_sqrt hm_pos.le]
        rw [hsq, show -(α₀ / 4) * (m * y ^ 2) = m * (-(α₀ / 4) * y ^ 2) by ring]
        exact mul_le_mul_of_nonneg_left (hPhi_drop_in lam hlam y hy.2) hm_pos.le
      rw [show F_fn y = W lam y * Complex.exp ((m : ℂ) * (Φ lam y - Φ lam 0)) from rfl, norm_mul]
      exact mul_le_mul hW_bd hexp_bd (norm_nonneg _) hW_cap.le
    have hint_rhs : Integrable (fun y : ℝ => W_cap * Real.exp (-(α₀ / 4) * (Real.sqrt m * y) ^ 2)) volume := by
      have : (fun y : ℝ => W_cap * Real.exp (-(α₀ / 4) * (Real.sqrt m * y) ^ 2)) =
          (fun y : ℝ => W_cap * Real.exp (-((α₀ / 4) * m) * y ^ 2)) := by
        ext y; congr 2; rw [mul_pow, Real.sq_sqrt hm_pos.le]; ring
      rw [this]
      exact (integrable_exp_neg_mul_sq (by positivity)).const_mul W_cap
    have h1 : ‖∫ y in S_mid, F_fn y‖ ≤
        ∫ y in {y : ℝ | δ < |y|}, W_cap * Real.exp (-(α₀ / 4) * (Real.sqrt m * y) ^ 2) := by
      calc
        ‖∫ y in S_mid, F_fn y‖ ≤ ∫ y in S_mid, ‖F_fn y‖ := norm_integral_le_integral_norm _
        _ ≤ ∫ y in S_mid, W_cap * Real.exp (-(α₀ / 4) * (Real.sqrt m * y) ^ 2) :=
            setIntegral_mono_on hF_int.norm.integrableOn hint_rhs.integrableOn hS_mid_m hpt
        _ ≤ ∫ y in {y : ℝ | δ < |y|}, W_cap * Real.exp (-(α₀ / 4) * (Real.sqrt m * y) ^ 2) := by
            refine setIntegral_mono_set hint_rhs.integrableOn
              (Eventually.of_forall fun _ => mul_nonneg hW_cap.le (Real.exp_pos _).le)
              (Eventually.of_forall fun y hy => hy.1)
    -- Change of variables `t = √m * y`:
    have hcov : (∫ y in {y : ℝ | δ < |y|}, W_cap * Real.exp (-(α₀ / 4) * (Real.sqrt m * y) ^ 2)) =
        (W_cap / Real.sqrt m) * (∫ t in {t : ℝ | T_cut < |t|}, Real.exp (-(α₀ / 4) * t ^ 2)) := by
      rw [integral_const_mul]
      have hset : (fun y : ℝ => Real.sqrt m * y) ⁻¹' {t : ℝ | T_cut < |t|} = {y : ℝ | δ < |y|} := by
        ext y; simp only [mem_preimage, mem_ofPred_eq, abs_mul, abs_of_pos hsqrtm, δ, div_lt_iff₀ hsqrtm]
        rw [mul_comm]
      have hmeasT : MeasurableSet {t : ℝ | T_cut < |t|} :=
        measurableSet_lt measurable_const continuous_abs.measurable
      have hmeas_pre : MeasurableSet ((fun y : ℝ => Real.sqrt m * y) ⁻¹' {t : ℝ | T_cut < |t|}) :=
        hmeasT.preimage (continuous_const.mul continuous_id).measurable
      rw [← hset, ← MeasureTheory.integral_indicator hmeasT, ← MeasureTheory.integral_indicator hmeas_pre]
      have hind : (fun y : ℝ => Set.indicator ((fun y => Real.sqrt m * y) ⁻¹' {t : ℝ | T_cut < |t|})
            (fun y => Real.exp (-(α₀ / 4) * (Real.sqrt m * y) ^ 2)) y) =
          (fun y : ℝ => Set.indicator {t : ℝ | T_cut < |t|}
            (fun t => Real.exp (-(α₀ / 4) * t ^ 2)) (Real.sqrt m * y)) := by
        ext y; simp [Set.indicator_apply]
      rw [hind, Measure.integral_comp_mul_left (g := fun t => Set.indicator {t : ℝ | T_cut < |t|}
        (fun t => Real.exp (-(α₀ / 4) * t ^ 2)) t) (Real.sqrt m)]
      simp only [smul_eq_mul, abs_of_pos (inv_pos.mpr hsqrtm)]
      ring
    rw [hcov] at h1
    refine le_trans h1 ?_
    have : (W_cap / Real.sqrt m) * (∫ t in {t : ℝ | T_cut < |t|}, Real.exp (-(α₀ / 4) * t ^ 2)) =
        2 * Real.pi * ((W_cap / (2 * Real.pi)) *
          (∫ t in {t : ℝ | T_cut < |t|}, Real.exp (-(α₀ / 4) * t ^ 2)) / Real.sqrt m) := by
      field_simp [Real.pi_ne_zero, hsqrtm.ne']
    rw [this]
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right htail_mid_T hsqrtm.le) (by positivity)
  -- Term 3: Outer region `S_out`
  have hB3 : ‖∫ y in S_out, F_fn y‖ ≤ 2 * Real.pi * ((ε / 4) * c_ref / Real.sqrt m) := by
    have hpt : ∀ y ∈ S_out, ‖F_fn y‖ ≤ ‖W lam y‖ * Real.exp (-m * η₀) := by
      intro y hy
      rw [show F_fn y = W lam y * Complex.exp ((m : ℂ) * (Φ lam y - Φ lam 0)) from rfl, norm_mul,
          Complex.norm_exp]
      have hre : ((m : ℂ) * (Φ lam y - Φ lam 0)).re = m * (Φ lam y - Φ lam 0).re := by simp
      rw [hre]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (norm_nonneg _)
      have := hPhi_drop_out lam hlam y (le_of_lt hy)
      rw [show -m * η₀ = m * (-η₀) by ring]
      exact mul_le_mul_of_nonneg_left this hm_pos.le
    have h1 : ‖∫ y in S_out, F_fn y‖ ≤ Mw * Real.exp (-m * η₀) := by
      calc
        ‖∫ y in S_out, F_fn y‖ ≤ ∫ y in S_out, ‖F_fn y‖ := norm_integral_le_integral_norm _
        _ ≤ ∫ y in S_out, ‖W lam y‖ * Real.exp (-m * η₀) :=
            setIntegral_mono_on hF_int.norm.integrableOn ((hW_int lam hlam).1.mul_const _).integrableOn
              hS_out_m hpt
        _ ≤ ∫ y : ℝ, ‖W lam y‖ * Real.exp (-m * η₀) :=
            setIntegral_le_integral ((hW_int lam hlam).1.mul_const _)
              (Eventually.of_forall fun _ => mul_nonneg (norm_nonneg _) (Real.exp_pos _).le)
        _ = (∫ y : ℝ, ‖W lam y‖) * Real.exp (-m * η₀) := integral_mul_const _ _
        _ ≤ Mw * Real.exp (-m * η₀) := mul_le_mul_of_nonneg_right (hW_int lam hlam).2 (Real.exp_pos _).le
    refine le_trans h1 ?_
    have : Mw * Real.exp (-m * η₀) =
        2 * Real.pi * (((Mw / (2 * Real.pi)) * (Real.sqrt m * Real.exp (-m * η₀))) / Real.sqrt m) := by
      field_simp [Real.pi_ne_zero, hsqrtm.ne']
    rw [this]
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hMout_le hsqrtm.le) (by positivity)
  -- Term 4: Missing Gaussian tail `S_inᶜ`
  have hB4 : ‖∫ y in S_inᶜ, G_fn y‖ ≤ 2 * Real.pi * ((ε / 4) * c_ref / Real.sqrt m) := by
    have hS_in_c : S_inᶜ = {y : ℝ | δ < |y|} := by ext y; simp [S_in]
    rw [hS_in_c]
    have hpt : ∀ y ∈ {y : ℝ | δ < |y|}, ‖G_fn y‖ ≤ wmax * Real.exp (-(α₀ / 2) * (Real.sqrt m * y) ^ 2) := by
      intro y _
      simp only [G_fn, norm_mul, hW0_norm, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
      refine mul_le_mul hW0_hi (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le hwmax_pos.le
      rw [mul_pow, Real.sq_sqrt hm_pos.le,
          show -(m * A lam / 2) * y ^ 2 = -((m * y ^ 2 / 2) * A lam) by ring,
          show -(α₀ / 2) * (m * y ^ 2) = -((m * y ^ 2 / 2) * α₀) by ring]
      exact neg_le_neg (mul_le_mul_of_nonneg_left hA_lo (by positivity))
    have hint_rhs : Integrable (fun y : ℝ => wmax * Real.exp (-(α₀ / 2) * (Real.sqrt m * y) ^ 2)) volume := by
      have : (fun y : ℝ => wmax * Real.exp (-(α₀ / 2) * (Real.sqrt m * y) ^ 2)) =
          (fun y : ℝ => wmax * Real.exp (-((α₀ / 2) * m) * y ^ 2)) := by
        ext y; congr 2; rw [mul_pow, Real.sq_sqrt hm_pos.le]; ring
      rw [this]
      exact (integrable_exp_neg_mul_sq (by positivity)).const_mul wmax
    have h1 : ‖∫ y in {y : ℝ | δ < |y|}, G_fn y‖ ≤
        ∫ y in {y : ℝ | δ < |y|}, wmax * Real.exp (-(α₀ / 2) * (Real.sqrt m * y) ^ 2) := by
      calc
        ‖∫ y in {y : ℝ | δ < |y|}, G_fn y‖ ≤ ∫ y in {y : ℝ | δ < |y|}, ‖G_fn y‖ :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ y in {y : ℝ | δ < |y|}, wmax * Real.exp (-(α₀ / 2) * (Real.sqrt m * y) ^ 2) :=
            setIntegral_mono_on hG_int.norm.integrableOn hint_rhs.integrableOn
              (measurableSet_lt measurable_const continuous_abs.measurable) hpt
    have hcov : (∫ y in {y : ℝ | δ < |y|}, wmax * Real.exp (-(α₀ / 2) * (Real.sqrt m * y) ^ 2)) =
        (wmax / Real.sqrt m) * (∫ t in {t : ℝ | T_cut < |t|}, Real.exp (-(α₀ / 2) * t ^ 2)) := by
      rw [integral_const_mul]
      have hset : (fun y : ℝ => Real.sqrt m * y) ⁻¹' {t : ℝ | T_cut < |t|} = {y : ℝ | δ < |y|} := by
        ext y; simp only [mem_preimage, mem_ofPred_eq, abs_mul, abs_of_pos hsqrtm, δ, div_lt_iff₀ hsqrtm]
        rw [mul_comm]
      have hmeasT : MeasurableSet {t : ℝ | T_cut < |t|} :=
        measurableSet_lt measurable_const continuous_abs.measurable
      have hmeas_pre : MeasurableSet ((fun y : ℝ => Real.sqrt m * y) ⁻¹' {t : ℝ | T_cut < |t|}) :=
        hmeasT.preimage (continuous_const.mul continuous_id).measurable
      rw [← hset, ← MeasureTheory.integral_indicator hmeasT, ← MeasureTheory.integral_indicator hmeas_pre]
      have hind : (fun y : ℝ => Set.indicator ((fun y => Real.sqrt m * y) ⁻¹' {t : ℝ | T_cut < |t|})
            (fun y => Real.exp (-(α₀ / 2) * (Real.sqrt m * y) ^ 2)) y) =
          (fun y : ℝ => Set.indicator {t : ℝ | T_cut < |t|}
            (fun t => Real.exp (-(α₀ / 2) * t ^ 2)) (Real.sqrt m * y)) := by
        ext y; simp [Set.indicator_apply]
      rw [hind, Measure.integral_comp_mul_left (g := fun t => Set.indicator {t : ℝ | T_cut < |t|}
        (fun t => Real.exp (-(α₀ / 2) * t ^ 2)) t) (Real.sqrt m)]
      simp only [smul_eq_mul, abs_of_pos (inv_pos.mpr hsqrtm)]
      ring
    rw [hcov] at h1
    refine le_trans h1 ?_
    have : (wmax / Real.sqrt m) * (∫ t in {t : ℝ | T_cut < |t|}, Real.exp (-(α₀ / 2) * t ^ 2)) =
        2 * Real.pi * ((wmax / (2 * Real.pi)) *
          (∫ t in {t : ℝ | T_cut < |t|}, Real.exp (-(α₀ / 2) * t ^ 2)) / Real.sqrt m) := by
      field_simp [Real.pi_ne_zero, hsqrtm.ne']
    rw [this]
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right htail_gau_T hsqrtm.le) (by positivity)
  -- Combine all 4 bounds!
  rw [← hG_eval, ← mul_sub, ← integral_sub hF_int hG_int, hdecomp, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
  have htri : ‖(∫ y in S_in, (F_fn y - G_fn y)) + (∫ y in S_mid, F_fn y) +
        (∫ y in S_out, F_fn y) - (∫ y in S_inᶜ, G_fn y)‖ ≤
      2 * Real.pi * (ε * c_ref / Real.sqrt m) := by
    have h1 := norm_sub_le ((∫ y in S_in, (F_fn y - G_fn y)) + (∫ y in S_mid, F_fn y) +
        (∫ y in S_out, F_fn y)) (∫ y in S_inᶜ, G_fn y)
    have h2 := norm_add_le ((∫ y in S_in, (F_fn y - G_fn y)) + (∫ y in S_mid, F_fn y))
        (∫ y in S_out, F_fn y)
    have h3 := norm_add_le (∫ y in S_in, (F_fn y - G_fn y)) (∫ y in S_mid, F_fn y)
    have hsum : 4 * (2 * Real.pi * (ε / 4 * c_ref / Real.sqrt m)) =
        2 * Real.pi * (ε * c_ref / Real.sqrt m) := by ring
    linarith
  have hmain : 1 / (2 * Real.pi) * (2 * Real.pi * (ε * c_ref / Real.sqrt m)) ≤
      ε * (W lam 0).re / Real.sqrt (2 * Real.pi * m * A lam) := by
    have hpi : 2 * Real.pi ≠ 0 := by positivity
    rw [show 1 / (2 * Real.pi) * (2 * Real.pi * (ε * c_ref / Real.sqrt m)) =
        ε * c_ref / Real.sqrt m by field_simp [hpi]]
    have hsqrt_split : Real.sqrt (2 * Real.pi * m * A lam) =
        Real.sqrt (2 * Real.pi * A lam) * Real.sqrt m := by
      rw [← Real.sqrt_mul (by positivity)]
      congr 1; ring
    rw [hsqrt_split, ← div_div]
    refine div_le_div_of_nonneg_right ?_ hsqrtm.le
    rw [mul_div_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hε.le
    simp only [c_ref]
    exact div_le_div₀ (le_trans hwmin.le hW0_lo) hW0_lo (Real.sqrt_pos.mpr (by positivity))
      (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hA_hi (by positivity)))
  exact le_trans (mul_le_mul_of_nonneg_left htri (by positivity)) hmain

end HermiteBeyondPiSq
