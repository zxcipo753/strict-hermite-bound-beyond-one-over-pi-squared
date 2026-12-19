module

public import HermiteBeyondPiSqLean.KernelLow
public import HermiteBeyondPiSqLean.CrossingPair
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

@[expose] public section

/-!
# Section 5: Controlling the Dual Measure by Descending Intervals (Proposition 2)

Proves:
- Branch-cut-free logarithm identity `D w - D (1 - w) = Complex.log (Z w)` on any connected strip
  `[-δ, 1 + δ] × ℝ` where `Re Z(w) > 0`, giving `exp(m D(w)) * (Z(w)/C)^(-m) = C^m exp(m D(1 - w))`.
- `SigmaFinite P.ν` for every `CrossingPair m q`.
- Scaled crossing identity (eq. (33)) and integral bound `|∫ K_m(x/C) dν(x)| ≤ C_win (1 + C^m)` (eq. (34)).
- High-energy price bound (eqs. (35)–(36)): `∫_{(u, ∞)} |K_m(x/C)| dν(x) ≤ C_win C^m (2 + H_m(u))`.
- Bootstrap (eq. (37)) and descending grid (eqs. (38)–(40)) yielding **Proposition 2 (Dual envelope)**:
  uniformly over ALL `NormalizedCrossingPair m q` with `m ≥ M₀(ε)`,
  `∫_{[0, p]} exp(-m B(x)) dν(x) + ∫_{[p, 1]} (e x)^(-m) dν(x) ≤ exp(ε m)`.
-/

noncomputable section

open Set Filter MeasureTheory Topology Complex
open scoped Real

namespace HermiteBeyondPiSq

/-! ### 1. Exact logarithm identity `D w - D (1 - w) = Complex.log (Z w)` on strips with `Re Z > 0` -/

theorem D_sub_D_one_sub_eq_log_Z {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ : δ < 1)
    (hZpos : ∀ w : ℂ, -δ ≤ w.re → w.re ≤ 1 + δ → 0 < (Z w).re)
    {w : ℂ} (hw1 : -δ ≤ w.re) (hw2 : w.re ≤ 1 + δ) :
    D w - D (1 - w) = Complex.log (Z w) := by
  let S : Set ℂ := Set.Icc (-δ) (1 + δ) ×ℂ Set.univ
  have hS_sub : S ⊆ U_strip := fun ζ hζ => ⟨by linarith [hζ.1.1], by linarith [hζ.1.2]⟩
  have hS_conn : IsPreconnected S :=
    (show Convex ℝ S from fun x hx y hy a b ha hb hab =>
      ⟨by simpa using convex_Icc (-δ) (1 + δ) hx.1 hy.1 ha hb hab, trivial⟩).isPreconnected
  let φ : ℂ → ℂ := fun ζ => (D ζ - D (1 - ζ) - Complex.log (Z ζ)) / (2 * (Real.pi : ℂ) * I)
  have hφ_int : ∀ ζ ∈ S, ∃ k : ℤ, φ ζ = (k : ℂ) := by
    intro ζ hζ
    have hζU : ζ ∈ U_strip := hS_sub hζ
    have hexp : Complex.exp (D ζ - D (1 - ζ) - Complex.log (Z ζ)) = 1 := by
      rw [Complex.exp_sub, exp_D_sub_D_one_sub hζU, Complex.exp_log (Z_ne_zero hζU),
          div_self (Z_ne_zero hζU)]
    rcases Complex.exp_eq_one_iff.mp hexp with ⟨k, hk⟩
    refine ⟨k, ?_⟩
    simp only [φ, hk]
    have h2piI : (2 : ℂ) * (Real.pi : ℂ) * I ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero
    field_simp [h2piI]
  have hφ_cont : ContinuousOn φ S := by
    refine (((D_differentiableOn.continuousOn.mono hS_sub).sub ?_).sub ?_).div_const _
    · refine D_differentiableOn.continuousOn.comp (continuous_const.sub continuous_id).continuousOn ?_
      intro ζ hζ; exact U_strip_one_sub (hS_sub hζ)
    · intro ζ hζ
      have hZcont : ContinuousWithinAt Z S ζ :=
        (Z_differentiableAt (hS_sub hζ)).continuousAt.continuousWithinAt
      have hslit : Z ζ ∈ Complex.slitPlane := Or.inl (hZpos ζ hζ.1.1 hζ.1.2)
      exact (continuousAt_clog hslit).comp_continuousWithinAt hZcont
  have hS_cov : S ⊆ {ζ : ℂ | ‖φ ζ‖ < 1 / 2} ∪ {ζ : ℂ | 1 / 2 < ‖φ ζ‖} := by
    intro ζ hζ
    rcases hφ_int ζ hζ with ⟨k, hk⟩
    have hn : ‖φ ζ‖ = |(k : ℝ)| := by rw [hk, Complex.norm_intCast]
    by_cases hk0 : k = 0
    · left; show ‖φ ζ‖ < 1 / 2; rw [hn, hk0]; norm_num
    · right; show 1 / 2 < ‖φ ζ‖
      have h1 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk0
      linarith
  have himg_conn : IsPreconnected (φ '' S) := hS_conn.image φ hφ_cont
  have hhalf_mem : ((1 / 2 : ℝ) : ℂ) ∈ S := ⟨⟨by simp; linarith, by simp; linarith⟩, trivial⟩
  have hφ_half : φ ((1 / 2 : ℝ) : ℂ) = 0 := by
    have h12 : (1 : ℂ) - ((1 / 2 : ℝ) : ℂ) = ((1 / 2 : ℝ) : ℂ) := by push_cast; ring
    change (D ((1 / 2 : ℝ) : ℂ) - D (1 - ((1 / 2 : ℝ) : ℂ)) - Complex.log (Z ((1 / 2 : ℝ) : ℂ))) /
        (2 * (Real.pi : ℂ) * I) = 0
    rw [h12, Z_half, sub_self, Complex.log_one, sub_zero, zero_div]
  have hw_mem : w ∈ S := ⟨⟨hw1, hw2⟩, trivial⟩
  have hw_lt : ‖φ w‖ < 1 / 2 := by
    by_contra hge
    push Not at hge
    have hw_gt : 1 / 2 < ‖φ w‖ := by
      rcases hφ_int w hw_mem with ⟨k, hk⟩
      have hn : ‖φ w‖ = |(k : ℝ)| := by rw [hk, Complex.norm_intCast]
      have hk0 : k ≠ 0 := by intro h; rw [hn, h] at hge; norm_num at hge
      have h1 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk0
      linarith
    have hV0 : IsOpen {z : ℂ | ‖z‖ < 1 / 2} := isOpen_lt continuous_norm continuous_const
    have hV1 : IsOpen {z : ℂ | 1 / 2 < ‖z‖} := isOpen_lt continuous_const continuous_norm
    have hsubV : φ '' S ⊆ {z : ℂ | ‖z‖ < 1 / 2} ∪ {z : ℂ | 1 / 2 < ‖z‖} := by
      rintro _ ⟨ζ, hζ, rfl⟩; exact hS_cov hζ
    have hne0 : (φ '' S ∩ {z : ℂ | ‖z‖ < 1 / 2}).Nonempty :=
      ⟨0, ⟨((1 / 2 : ℝ) : ℂ), hhalf_mem, hφ_half⟩, by norm_num⟩
    have hne1 : (φ '' S ∩ {z : ℂ | 1 / 2 < ‖z‖}).Nonempty :=
      ⟨φ w, ⟨w, hw_mem, rfl⟩, hw_gt⟩
    rcases himg_conn _ _ hV0 hV1 hsubV hne0 hne1 with ⟨z, _, hz0, hz1⟩
    have hlt0 : ‖z‖ < 1 / 2 := hz0
    have hgt1 : 1 / 2 < ‖z‖ := hz1
    linarith
  rcases hφ_int w hw_mem with ⟨k, hk⟩
  have hk0 : k = 0 := by
    by_contra hne
    have h1 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hne
    rw [hk, Complex.norm_intCast] at hw_lt
    linarith
  rw [hk0, Int.cast_zero] at hk
  have h2piI : (2 : ℂ) * (Real.pi : ℂ) * I ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero
  have hzero : D w - D (1 - w) - Complex.log (Z w) = 0 := (div_eq_zero_iff.mp hk).resolve_right h2piI
  exact sub_eq_zero.mp hzero

lemma D_sub_D_one_sub_eq_log_Z_on_strip {w : ℂ} (h0 : 0 ≤ w.re) (h1 : w.re ≤ 1) :
    D w - D (1 - w) = Complex.log (Z w) :=
  D_sub_D_one_sub_eq_log_Z (δ := 0) le_rfl zero_lt_one
    (fun ζ hζ0 hζ1 => re_Z_pos_on_strip (by linarith) (by linarith))
    (by linarith) (by linarith)

lemma exp_m_D_mul_Z_div_cpow {m C : ℝ} {w : ℂ} (hC : 0 < C) (hZpos : 0 < (Z w).re)
    (hlog : D w - D (1 - w) = Complex.log (Z w)) :
    Complex.exp ((m : ℂ) * D w) * (Z w / (C : ℂ)) ^ (-(m : ℂ)) =
      ((C ^ m : ℝ) : ℂ) * Complex.exp ((m : ℂ) * D (1 - w)) := by
  have hZne : Z w ≠ 0 := fun h => by rw [h, zero_re] at hZpos; exact lt_irrefl 0 hZpos
  have hCne : (C : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hC.ne'
  have hdiv_ne : Z w / (C : ℂ) ≠ 0 := div_ne_zero hZne hCne
  rw [Complex.cpow_def_of_ne_zero hdiv_ne]
  have harg : (Z w).arg + ((C : ℂ)⁻¹).arg ∈ Set.Ioc (-Real.pi) Real.pi := by
    have hCinv : ((C : ℂ)⁻¹) = ((C⁻¹ : ℝ) : ℂ) := by push_cast; rfl
    rw [hCinv, Complex.arg_ofReal_of_nonneg (inv_nonneg.mpr hC.le), add_zero]
    exact ⟨Complex.neg_pi_lt_arg (Z w), Complex.arg_le_pi (Z w)⟩
  have hlog_div : Complex.log (Z w / (C : ℂ)) = Complex.log (Z w) - Complex.log (C : ℂ) := by
    rw [div_eq_mul_inv, Complex.log_mul hZne (inv_ne_zero hCne) harg]
    have hCinv : ((C : ℂ)⁻¹) = ((C⁻¹ : ℝ) : ℂ) := by push_cast; rfl
    rw [hCinv, ← Complex.ofReal_log (inv_nonneg.mpr hC.le), Real.log_inv,
        ← Complex.ofReal_log hC.le]
    push_cast; ring
  rw [hlog_div, ← hlog, Real.rpow_def_of_pos hC, Complex.ofReal_exp, ← Complex.exp_add,
      ← Complex.exp_add, ← Complex.ofReal_log hC.le]
  congr 1; push_cast; ring

/-! ### 2. `SigmaFinite` for crossing measures and scaled crossing identity (eq. (33)) -/

lemma CrossingPair.measure_Iic_lt_top {m q : ℝ} (P : CrossingPair m q) (n : ℕ) :
    P.ν (Set.Iic (n : ℝ)) < ⊤ := by
  have hint := P.hν_int 1 one_pos
  have hpos : (0 : ℝ) < Real.exp (-(m * 1 * (n : ℝ))) := Real.exp_pos _
  have hle : ENNReal.ofReal (Real.exp (-(m * 1 * (n : ℝ)))) * P.ν (Set.Iic (n : ℝ)) ≤
      ∫⁻ x : ℝ, ENNReal.ofReal (Real.exp (-(m * 1 * x))) ∂P.ν := by
    calc ENNReal.ofReal (Real.exp (-(m * 1 * (n : ℝ)))) * P.ν (Set.Iic (n : ℝ))
        = ∫⁻ _ in Set.Iic (n : ℝ), ENNReal.ofReal (Real.exp (-(m * 1 * (n : ℝ)))) ∂P.ν := by
            rw [setLIntegral_const]
      _ ≤ ∫⁻ x in Set.Iic (n : ℝ), ENNReal.ofReal (Real.exp (-(m * 1 * x))) ∂P.ν := by
            refine setLIntegral_mono' measurableSet_Iic fun x hx => ENNReal.ofReal_le_ofReal ?_
            have hxn : x ≤ (n : ℝ) := hx
            exact Real.exp_le_exp.mpr (by nlinarith [P.hm])
      _ ≤ ∫⁻ x : ℝ, ENNReal.ofReal (Real.exp (-(m * 1 * x))) ∂P.ν :=
            setLIntegral_le_lintegral _ _
  have hlt : (∫⁻ x : ℝ, ENNReal.ofReal (Real.exp (-(m * 1 * x))) ∂P.ν) < ⊤ := by
    have h1 := hint.2
    refine lt_of_eq_of_lt ?_ h1
    refine lintegral_congr fun x => ?_
    rw [Real.enorm_eq_ofReal (Real.exp_pos _).le]
  have hc_ne : ENNReal.ofReal (Real.exp (-(m * 1 * (n : ℝ)))) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr hpos).ne'
  by_contra htop
  rw [not_lt, top_le_iff] at htop
  rw [htop, ENNReal.mul_top hc_ne] at hle
  exact (not_lt_of_ge hle) hlt

lemma CrossingPair.measure_Icc_lt_top {m q : ℝ} (P : CrossingPair m q) (a b : ℝ) :
    P.ν (Set.Icc a b) < ⊤ := by
  rcases exists_nat_ge b with ⟨n, hn⟩
  exact lt_of_le_of_lt (measure_mono fun x hx => le_trans hx.2 hn) (P.measure_Iic_lt_top n)

lemma CrossingPair.sigmaFinite_ν {m q : ℝ} (P : CrossingPair m q) : SigmaFinite P.ν := by
  refine ⟨⟨{
    set := fun n : ℕ => Set.Iic (n : ℝ)
    set_mem := fun _ => trivial
    finite := fun n => P.measure_Iic_lt_top n
    spanning := by
      ext x
      simp only [Set.mem_iUnion, Set.mem_Iic, Set.mem_univ, iff_true]
      exact exists_nat_ge x
  }⟩⟩

/-- Eq. (33) (Scaled crossing identity): for `C > 0` and any `w ∈ U_strip` where `Re Z(w) > 0`
and `D(w) - D(1 - w) = log Z(w)`,
`exp(m D(w)) G(Z(w) / C) = C^m exp(m D(1 - w)) (1 + f(C Z(1 - w)))`. -/
theorem CrossingPair.scaled_crossing_identity {m q C : ℝ} (P : CrossingPair m q)
    (hC : 0 < C) {w : ℂ} (hZpos : 0 < (Z w).re) (hlog : D w - D (1 - w) = Complex.log (Z w)) :
    Complex.exp ((m : ℂ) * D w) * laplaceComplex m P.ν (Z w / (C : ℂ)) =
      ((C ^ m : ℝ) : ℂ) * Complex.exp ((m : ℂ) * D (1 - w)) *
        (1 + laplaceComplex m P.μ ((C : ℂ) * Z (1 - w))) := by
  have hre : 0 < (Z w / (C : ℂ)).re := by
    rw [div_eq_mul_inv, show ((C : ℂ)⁻¹) = ((C⁻¹ : ℝ) : ℂ) by push_cast; rfl,
        Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    exact mul_pos hZpos (inv_pos.mpr hC)
  rw [P.laplaceComplex_cross hre]
  have hinv : (1 : ℂ) / (Z w / (C : ℂ)) = (C : ℂ) * Z (1 - w) := by
    rw [Z_recip w, one_div_div, div_eq_mul_inv]
  rw [hinv, ← mul_assoc, exp_m_D_mul_Z_div_cpow hC hZpos hlog]

/-! ### 3. Window constant `C_win`, Gaussian decay helpers, and scaled crossing integral (eq. (34)) -/

/-- Constant `C₀ = e / (2 √π)` from eq. (34). -/
def C_win : ℝ := Real.exp 1 / (2 * Real.sqrt Real.pi)

lemma C_win_pos : 0 < C_win := by unfold C_win; positivity

lemma integral_exp_one_sub_sq :
    (1 / (2 * Real.pi)) * (∫ y : ℝ, Real.exp (1 - y ^ 2)) = C_win := by
  have h1 : (fun y : ℝ => Real.exp (1 - y ^ 2)) = fun y : ℝ => Real.exp 1 * Real.exp (-1 * y ^ 2) := by
    ext y; rw [← Real.exp_add]; congr 1; ring
  rw [h1, integral_const_mul]
  have hg : (∫ y : ℝ, Real.exp (-1 * y ^ 2)) = Real.sqrt Real.pi := by
    simpa using integral_gaussian (1 : ℝ)
  rw [hg]
  unfold C_win
  have hne : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  field_simp [Real.pi_ne_zero, hne]
  rw [Real.sq_sqrt Real.pi_pos.le]

lemma integral_exp_neg_sq_div_two_pi_le :
    (1 / (2 * Real.pi)) * (∫ y : ℝ, Real.exp (-(y ^ 2))) ≤ C_win := by
  have h1 : (fun y : ℝ => Real.exp (-(y ^ 2))) = fun y : ℝ => Real.exp (-1 * y ^ 2) := by
    ext y; ring_nf
  rw [h1]
  have hg : (∫ y : ℝ, Real.exp (-1 * y ^ 2)) = Real.sqrt Real.pi := by
    simpa using integral_gaussian (1 : ℝ)
  rw [hg]
  unfold C_win
  have hne : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hlhs : 1 / (2 * Real.pi) * Real.sqrt Real.pi = 1 / (2 * Real.sqrt Real.pi) := by
    field_simp [Real.pi_ne_zero, hne]
    exact Real.sq_sqrt Real.pi_pos.le
  rw [hlhs]
  exact div_le_div_of_nonneg_right (Real.one_le_exp zero_le_one) (by positivity)

lemma tendsto_rpow_mul_exp_neg_sq_atTop (m : ℝ) :
    Tendsto (fun Y : ℝ => Y ^ m * Real.exp (-(Y ^ 2))) atTop (𝓝 0) := by
  set k : ℕ := Nat.ceil (max m 0)
  have hk_ge : m ≤ (k : ℝ) := (le_max_left m 0).trans (Nat.le_ceil _)
  have h1 : Tendsto (fun Y : ℝ => Y ^ k * Real.exp (-Y)) atTop (𝓝 0) :=
    Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k
  refine squeeze_zero' ?_ ?_ h1
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with Y hY
    exact mul_nonneg (Real.rpow_nonneg (by linarith) m) (Real.exp_pos _).le
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with Y hY
    have hpow : Y ^ m ≤ Y ^ k := by
      rw [← Real.rpow_natCast Y k]
      exact Real.rpow_le_rpow_of_exponent_le hY hk_ge
    have hexp : Real.exp (-(Y ^ 2)) ≤ Real.exp (-Y) := Real.exp_le_exp.mpr (by nlinarith)
    exact mul_le_mul hpow hexp (Real.exp_pos _).le (pow_nonneg (by linarith) k)

/-- Integrability of `y ↦ exp(-y^2) * (1 + y^2)^m` for any `m ≥ 0`. -/
lemma integrable_exp_neg_sq_mul_one_add_sq_rpow {m : ℝ} (_hm : 0 ≤ m) :
    Integrable (fun y : ℝ => Real.exp (-(y ^ 2)) * (1 + y ^ 2) ^ m) volume := by
  set k : ℕ := Nat.ceil m
  have hkm : m ≤ (k : ℝ) := Nat.le_ceil m
  set Ck : ℝ := (2 : ℝ) ^ k * (2 : ℝ) ^ k * ((k.factorial : ℝ) + 1)
  have hcont : Continuous (fun y : ℝ => Real.exp (-(y ^ 2)) * (1 + y ^ 2) ^ m) :=
    (Real.continuous_exp.comp (continuous_id.pow 2).neg).mul
      ((continuous_const.add (continuous_id.pow 2)).rpow_const fun y =>
        Or.inl (show (0 : ℝ) < 1 + y ^ 2 by positivity).ne')
  refine ((integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).const_mul Ck).mono'
    hcont.aestronglyMeasurable ?_
  filter_upwards with y
  rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg (by positivity) m))]
  have h1 : (1 + y ^ 2) ^ m ≤ (1 + y ^ 2) ^ k := by
    rw [← Real.rpow_natCast (1 + y ^ 2) k]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith [sq_nonneg y]) hkm
  set u : ℝ := y ^ 2 / 2
  have hu : 0 ≤ u := by positivity
  have h2 : (1 + y ^ 2) ^ k ≤ 2 ^ k * (1 + u) ^ k := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (by simp only [u]; linarith) k
  have h3 : (1 + u) ^ k ≤ (2 : ℝ) ^ k * (1 + u ^ k) := by
    by_cases hu1 : u ≤ 1
    · have h1u : (1 + u) ^ k ≤ 2 ^ k := pow_le_pow_left₀ (by linarith) (by linarith) k
      have hpos : 1 ≤ 1 + u ^ k := by linarith [pow_nonneg hu k]
      calc (1 + u) ^ k ≤ 2 ^ k * 1 := by linarith
        _ ≤ 2 ^ k * (1 + u ^ k) := mul_le_mul_of_nonneg_left hpos (by positivity)
    · push Not at hu1
      have h1u : (1 + u) ^ k ≤ (2 * u) ^ k := pow_le_pow_left₀ (by linarith) (by linarith) k
      rw [mul_pow] at h1u
      calc (1 + u) ^ k ≤ 2 ^ k * u ^ k := h1u
        _ ≤ 2 ^ k * (1 + u ^ k) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have h4 : 1 + u ^ k ≤ ((k.factorial : ℝ) + 1) * Real.exp u := by
    have hexp1 : 1 ≤ Real.exp u := Real.one_le_exp hu
    have hexpk : u ^ k / (k.factorial : ℝ) ≤ Real.exp u := Real.pow_div_factorial_le_exp u hu k
    have hfac_pos : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
    have huk : u ^ k ≤ (k.factorial : ℝ) * Real.exp u := by
      rwa [div_le_iff₀ hfac_pos, mul_comm] at hexpk
    linarith
  have hpoly : (1 + y ^ 2) ^ m ≤ Ck * Real.exp u := by
    calc (1 + y ^ 2) ^ m ≤ (1 + y ^ 2) ^ k := h1
      _ ≤ 2 ^ k * (1 + u) ^ k := h2
      _ ≤ 2 ^ k * ((2 : ℝ) ^ k * (1 + u ^ k)) := mul_le_mul_of_nonneg_left h3 (by positivity)
      _ ≤ 2 ^ k * ((2 : ℝ) ^ k * (((k.factorial : ℝ) + 1) * Real.exp u)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h4 (by positivity)) (by positivity)
      _ = Ck * Real.exp u := by simp only [Ck]; ring
  calc Real.exp (-(y ^ 2)) * (1 + y ^ 2) ^ m
      ≤ Real.exp (-(y ^ 2)) * (Ck * Real.exp u) := mul_le_mul_of_nonneg_left hpoly (Real.exp_pos _).le
    _ = Ck * (Real.exp (-(y ^ 2)) * Real.exp u) := by ring
    _ = Ck * Real.exp (-(1 / 2 : ℝ) * y ^ 2) := by
        rw [← Real.exp_add]; congr 2; simp only [u]; ring

/-- Eq. (34) (Scaled crossing integral bound): for any normalized crossing pair and `C ≥ 1`,
`x ↦ K_m m (x / C)` is `P.ν`-integrable and `|∫ K_m(x/C) dν(x)| ≤ C_win * (1 + C^m)`. -/
theorem NormalizedCrossingPair.scaled_crossing_integral {m q C : ℝ}
    (P : NormalizedCrossingPair m q) (hC : 1 ≤ C) :
    Integrable (fun x : ℝ => K_m m (x / C)) P.ν ∧
    |∫ x : ℝ, K_m m (x / C) ∂P.ν| ≤ C_win * (1 + C ^ m) := by
  have : SigmaFinite P.ν := P.toCrossingPair.sigmaFinite_ν
  have hCpos : 0 < C := lt_of_lt_of_le zero_lt_one hC
  -- Step 1: Joint integrability of `F (y, x) = W(1 + iy) exp(m (D(1 + iy) - (x/C) Z(1 + iy)))` on `volume × P.ν`.
  let F : ℝ × ℝ → ℂ := fun p =>
    W_win (1 + (p.1 : ℂ) * I) *
      Complex.exp ((m : ℂ) * (D (1 + (p.1 : ℂ) * I) - ((p.2 / C : ℝ) : ℂ) * Z (1 + (p.1 : ℂ) * I)))
  have hF_norm : ∀ y x : ℝ, ‖F (y, x)‖ =
      Real.exp (1 - y ^ 2) * (A_edge y) ^ m * Real.exp (-(m * (A_edge y / C) * x)) := by
    intro y x
    simp only [F, norm_mul, show (1 : ℂ) + (y : ℂ) * I = ((1 : ℝ) : ℂ) + (y : ℂ) * I by simp,
      norm_W_win 1 y, one_pow, Complex.norm_exp]
    have hre : ((m : ℂ) * (D (((1 : ℝ) : ℂ) + (y : ℂ) * I) -
        ((x / C : ℝ) : ℂ) * Z (((1 : ℝ) : ℂ) + (y : ℂ) * I))).re =
        m * Real.log (A_edge y) + -(m * (A_edge y / C) * x) := by
      have h1 : ((1 : ℝ) : ℂ) + (y : ℂ) * I = 1 + (y : ℂ) * I := by simp
      rw [h1]
      simp only [mul_re, sub_re, ofReal_re, ofReal_im, zero_mul, sub_zero, re_D_right y]
      have hZre : (Z (1 + (y : ℂ) * I)).re = A_edge y := by
        rw [Z_right y]; simp [mul_re, add_re, ofReal_re, ofReal_im, I_re, I_im]
      rw [hZre]; ring
    rw [hre, Real.exp_add, Real.rpow_def_of_pos (A_edge_pos y), mul_comm (Real.log (A_edge y)) m]
    ring
  have hF_cont : Continuous F := by
    have hline : Continuous (fun p : ℝ × ℝ => (1 : ℂ) + (p.1 : ℂ) * I) :=
      continuous_const.add ((Complex.continuous_ofReal.comp continuous_fst).mul continuous_const)
    have hmem : ∀ p : ℝ × ℝ, (1 : ℂ) + (p.1 : ℂ) * I ∈ U_strip := fun _ => by simp [U_strip]
    refine (W_win_differentiable.continuous.comp hline).mul (Complex.continuous_exp.comp ?_)
    refine continuous_const.mul ((D_differentiableOn.continuousOn.comp_continuous hline hmem).sub ?_)
    exact (Complex.continuous_ofReal.comp (continuous_snd.div_const C)).mul
      (Z_differentiableOn.continuousOn.comp_continuous hline hmem)
  have hF_int : Integrable F (volume.prod P.ν) := by
    rw [integrable_prod_iff hF_cont.aestronglyMeasurable]
    constructor
    · refine Eventually.of_forall fun y => ?_
      have hint_x := P.hν_int (A_edge y / C) (div_pos (A_edge_pos y) hCpos)
      refine (hint_x.const_mul (Real.exp (1 - y ^ 2) * (A_edge y) ^ m)).mono'
        (hF_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable ?_
      filter_upwards with x
      rw [hF_norm y x, mul_assoc]
    · -- Outer bound: `∫ x, ‖F(y, x)‖ dν ≤ exp(1 - y^2) * (T^m + C^m)`!
      have houter_dom : Integrable (fun y : ℝ => Real.exp (1 - y ^ 2) * (T ^ m + C ^ m)) volume := by
        have h1 : (fun y : ℝ => Real.exp (1 - y ^ 2) * (T ^ m + C ^ m)) =
            fun y : ℝ => (Real.exp 1 * (T ^ m + C ^ m)) * Real.exp (-1 * y ^ 2) := by
          ext y
          rw [show Real.exp (1 - y ^ 2) = Real.exp 1 * Real.exp (-1 * y ^ 2) by
            rw [← Real.exp_add]; congr 1; ring]
          ring
        rw [h1]
        exact (integrable_exp_neg_mul_sq one_pos).const_mul _
      have hmeas_out : AEStronglyMeasurable (fun y : ℝ => ∫ x : ℝ, ‖F (y, x)‖ ∂P.ν) volume :=
        hF_cont.aestronglyMeasurable.norm.integral_prod_right'
      refine houter_dom.mono' hmeas_out ?_
      filter_upwards with y
      rw [Real.norm_of_nonneg (integral_nonneg fun x => norm_nonneg _)]
      have hrew : (∫ x : ℝ, ‖F (y, x)‖ ∂P.ν) =
          Real.exp (1 - y ^ 2) * (A_edge y) ^ m * laplaceReal m P.ν (A_edge y / C) := by
        simp_rw [hF_norm y]
        rw [integral_const_mul]; rfl
      rw [hrew]
      have hG := P.G_le_one_add_rpow (div_pos (A_edge_pos y) hCpos)
      have hAC : (A_edge y) ^ m * (A_edge y / C) ^ (-m) = C ^ m := by
        rw [Real.div_rpow (A_edge_pos y).le hCpos.le, Real.rpow_neg (A_edge_pos y).le,
            Real.rpow_neg hCpos.le, div_inv_eq_mul, ← mul_assoc,
            mul_inv_cancel₀ (Real.rpow_pos_of_pos (A_edge_pos y) m).ne', one_mul]
      have hAT : (A_edge y) ^ m ≤ T ^ m := Real.rpow_le_rpow (A_edge_pos y).le (A_edge_le_T y) P.hm.le
      calc Real.exp (1 - y ^ 2) * (A_edge y) ^ m * laplaceReal m P.ν (A_edge y / C)
          ≤ Real.exp (1 - y ^ 2) * (A_edge y) ^ m * (1 + (A_edge y / C) ^ (-m)) :=
            mul_le_mul_of_nonneg_left hG (by positivity [A_edge_pos y])
        _ = Real.exp (1 - y ^ 2) * ((A_edge y) ^ m + (A_edge y) ^ m * (A_edge y / C) ^ (-m)) := by ring
        _ = Real.exp (1 - y ^ 2) * ((A_edge y) ^ m + C ^ m) := by rw [hAC]
        _ ≤ Real.exp (1 - y ^ 2) * (T ^ m + C ^ m) :=
            mul_le_mul_of_nonneg_left (add_le_add hAT le_rfl) (Real.exp_pos _).le
  -- Step 2: Deduce `Integrable (fun x => K_m m (x / C)) P.ν` and apply Fubini!
  have hK_int_c : Integrable (fun x : ℝ => ((1 / (2 * Real.pi) : ℝ) : ℂ) * ∫ y : ℝ, F (y, x)) P.ν :=
    (hF_int.integral_prod_right).const_mul _
  have hK_eq_ae : (fun x : ℝ => K_m m (x / C)) =ᵐ[P.ν]
      fun x : ℝ => (((1 / (2 * Real.pi) : ℝ) : ℂ) * ∫ y : ℝ, F (y, x)).re := by
    filter_upwards [P.toCrossingPair.ae_nonneg_ν] with x hx
    rfl
  have hK_int : Integrable (fun x : ℝ => K_m m (x / C)) P.ν :=
    (Complex.reCLM.integrable_comp hK_int_c).congr hK_eq_ae.symm
  refine ⟨hK_int, ?_⟩
  have hswap := MeasureTheory.integral_integral_swap (f := fun y x => F (y, x)) hF_int
  have hLHS_eq : (∫ x : ℝ, K_m m (x / C) ∂P.ν) =
      (((1 / (2 * Real.pi) : ℝ) : ℂ) * ∫ y : ℝ, ∫ x : ℝ, F (y, x) ∂P.ν).re := by
    rw [integral_congr_ae hK_eq_ae]
    change (∫ x : ℝ, Complex.reCLM (((1 / (2 * Real.pi) : ℝ) : ℂ) * ∫ y : ℝ, F (y, x)) ∂P.ν) = _
    rw [Complex.reCLM.integral_comp_comm hK_int_c, integral_const_mul, ← hswap]
    rfl
  rw [hLHS_eq]
  refine (Complex.abs_re_le_norm _).trans ?_
  -- Step 3: Rewrite inner `x`-integral as `laplaceComplex` and apply `scaled_crossing_identity`!
  have hinner : ∀ y : ℝ, (∫ x : ℝ, F (y, x) ∂P.ν) =
      ((C ^ m : ℝ) : ℂ) * (W_win (1 + (y : ℂ) * I) * Complex.exp ((m : ℂ) * D (1 - (1 + (y : ℂ) * I)))) +
      ((C ^ m : ℝ) : ℂ) * (W_win (1 + (y : ℂ) * I) * Complex.exp ((m : ℂ) * D (1 - (1 + (y : ℂ) * I))) *
        laplaceComplex m P.μ ((C : ℂ) * Z (1 - (1 + (y : ℂ) * I)))) := by
    intro y
    have hfactor : (fun x : ℝ => F (y, x)) = fun x : ℝ =>
        (W_win (1 + (y : ℂ) * I) * Complex.exp ((m : ℂ) * D (1 + (y : ℂ) * I))) *
          Complex.exp (-(m : ℂ) * (Z (1 + (y : ℂ) * I) / (C : ℂ)) * (x : ℂ)) := by
      ext x; simp only [F]
      rw [mul_assoc, ← Complex.exp_add]
      congr 2; push_cast; ring
    rw [hfactor, integral_const_mul]
    have hlap : (∫ x : ℝ, Complex.exp (-(m : ℂ) * (Z (1 + (y : ℂ) * I) / (C : ℂ)) * (x : ℂ)) ∂P.ν) =
        laplaceComplex m P.ν (Z (1 + (y : ℂ) * I) / (C : ℂ)) := by
      unfold laplaceComplex
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      congr 1
    rw [hlap, mul_assoc, P.toCrossingPair.scaled_crossing_identity hCpos
      (re_Z_pos_on_strip (by simp) (by simp))
      (D_sub_D_one_sub_eq_log_Z_on_strip (by simp) (by simp))]
    ring
  simp_rw [hinner]
  let g1 : ℂ → ℂ := fun w => W_win w * Complex.exp ((m : ℂ) * D (1 - w))
  let g2 : ℂ → ℂ := fun w => W_win w * Complex.exp ((m : ℂ) * D (1 - w)) *
    laplaceComplex m P.μ ((C : ℂ) * Z (1 - w))
  -- Bounds & integrability of `g1(1 + iy)` and `g2(1 + iy)` and `g2(iy)`:
  have hg1_norm : ∀ y : ℝ, ‖g1 (1 + (y : ℂ) * I)‖ ≤ Real.exp (1 - y ^ 2) := by
    intro y
    have h1m : (1 : ℂ) - (1 + (y : ℂ) * I) = ((-y : ℝ) : ℂ) * I := by push_cast; ring
    simp only [g1, norm_mul, show (1 : ℂ) + (y : ℂ) * I = ((1 : ℝ) : ℂ) + (y : ℂ) * I by simp,
      norm_W_win 1 y, one_pow, Complex.norm_exp]
    have h1 : ((1 : ℝ) : ℂ) + (y : ℂ) * I = 1 + (y : ℂ) * I := by simp
    rw [h1, h1m]
    have hre : ((m : ℂ) * D (((-y : ℝ) : ℂ) * I)).re = -(m / 2) * Real.log (1 + y ^ 2) := by
      simp only [mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero, re_D_left (-y), neg_sq]; ring
    rw [hre]
    have hexp_le : Real.exp (-(m / 2) * Real.log (1 + y ^ 2)) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      have hlog : 0 ≤ Real.log (1 + y ^ 2) := Real.log_nonneg (by nlinarith)
      nlinarith [P.hm]
    calc Real.exp (1 - y ^ 2) * Real.exp (-(m / 2) * Real.log (1 + y ^ 2))
        ≤ Real.exp (1 - y ^ 2) * 1 := mul_le_mul_of_nonneg_left hexp_le (Real.exp_pos _).le
      _ = Real.exp (1 - y ^ 2) := mul_one _
  have hg1_int : Integrable (fun y : ℝ => g1 (1 + (y : ℂ) * I)) volume := by
    have hcont : Continuous (fun y : ℝ => g1 (1 + (y : ℂ) * I)) := by
      have hl : Continuous (fun y : ℝ => (1 : ℂ) + (y : ℂ) * I) :=
        continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
      refine (W_win_differentiable.continuous.comp hl).mul (Complex.continuous_exp.comp ?_)
      refine continuous_const.mul (D_differentiableOn.continuousOn.comp_continuous
        (continuous_const.sub hl) fun y => by simp [U_strip])
    have hdom : Integrable (fun y : ℝ => Real.exp (1 - y ^ 2)) volume := by
      rw [show (fun y : ℝ => Real.exp (1 - y ^ 2)) = fun y : ℝ => Real.exp 1 * Real.exp (-1 * y ^ 2) by
        ext y; rw [← Real.exp_add]; congr 1; ring]
      exact (integrable_exp_neg_mul_sq one_pos).const_mul _
    exact hdom.mono' hcont.aestronglyMeasurable (Eventually.of_forall hg1_norm)
  have hg2_diff : DifferentiableOn ℂ g2 (Set.Icc (0 : ℝ) 1 ×ℂ Set.univ) := by
    have hsub : Set.Icc (0 : ℝ) 1 ×ℂ Set.univ ⊆ U_strip := fun w hw => ⟨by linarith [hw.1.1], by linarith [hw.1.2]⟩
    have hsub1 : MapsTo (fun w : ℂ => 1 - w) (Set.Icc (0 : ℝ) 1 ×ℂ Set.univ) U_strip :=
      fun w hw => U_strip_one_sub (hsub hw)
    have hD1 : DifferentiableOn ℂ (fun w : ℂ => D (1 - w)) (Set.Icc (0 : ℝ) 1 ×ℂ Set.univ) :=
      D_differentiableOn.comp (differentiableOn_const (1 : ℂ) |>.sub differentiableOn_id) hsub1
    have hZ1 : DifferentiableOn ℂ (fun w : ℂ => (C : ℂ) * Z (1 - w)) (Set.Icc (0 : ℝ) 1 ×ℂ Set.univ) :=
      (differentiableOn_const (C : ℂ)).mul
        (Z_differentiableOn.comp (differentiableOn_const (1 : ℂ) |>.sub differentiableOn_id) hsub1)
    have hmaps_re : MapsTo (fun w : ℂ => (C : ℂ) * Z (1 - w)) (Set.Icc (0 : ℝ) 1 ×ℂ Set.univ)
        {z : ℂ | 0 < z.re} := by
      intro w hw
      show 0 < ((C : ℂ) * Z (1 - w)).re
      rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      exact mul_pos hCpos (re_Z_pos_on_strip (by simp; linarith [hw.1.2]) (by simp; linarith [hw.1.1]))
    have hf1 : DifferentiableOn ℂ (fun w : ℂ => laplaceComplex m P.μ ((C : ℂ) * Z (1 - w)))
        (Set.Icc (0 : ℝ) 1 ×ℂ Set.univ) :=
      P.toCrossingPair.differentiableOn_laplaceComplex_μ.comp hZ1 hmaps_re
    exact (W_win_differentiable.differentiableOn.mul
      (Complex.differentiable_exp.comp_differentiableOn ((differentiableOn_const _).mul hD1))).mul hf1
  have hg2_norm_left : ∀ y : ℝ, ‖g2 ((0 : ℝ) + (y : ℂ) * I)‖ ≤ C ^ (-m) * Real.exp (-(y ^ 2)) := by
    intro y
    have h1m : (1 : ℂ) - ((0 : ℝ) + (y : ℂ) * I) = 1 + ((-y : ℝ) : ℂ) * I := by push_cast; ring
    simp only [g2, norm_mul, norm_W_win 0 y, zero_pow two_ne_zero, zero_sub, Complex.norm_exp]
    rw [h1m]
    have hreD : ((m : ℂ) * D (1 + ((-y : ℝ) : ℂ) * I)).re = m * Real.log (A_edge y) := by
      simp only [mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero, re_D_right (-y), A_edge_neg]
    have hreZ : ((C : ℂ) * Z (1 + ((-y : ℝ) : ℂ) * I)).re = C * A_edge y := by
      rw [Z_right (-y), A_edge_neg]
      simp [mul_re, add_re, ofReal_re, ofReal_im, I_re, I_im]
    rw [hreD, mul_comm m (Real.log (A_edge y)), ← Real.rpow_def_of_pos (A_edge_pos y)]
    have hf_le : ‖laplaceComplex m P.μ ((C : ℂ) * Z (1 + ((-y : ℝ) : ℂ) * I))‖ ≤ (C * A_edge y) ^ (-m) := by
      have h1 := P.toCrossingPair.norm_laplaceComplex_μ_le
        (z := (C : ℂ) * Z (1 + ((-y : ℝ) : ℂ) * I)) (by rw [hreZ]; positivity [A_edge_pos y])
      rw [hreZ] at h1
      exact h1.trans (P.f_le_rpow (mul_pos hCpos (A_edge_pos y)))
    have hcancel : (A_edge y) ^ m * (C * A_edge y) ^ (-m) = C ^ (-m) := by
      rw [Real.mul_rpow hCpos.le (A_edge_pos y).le, Real.rpow_neg (A_edge_pos y).le,
          mul_comm (C ^ (-m)), ← mul_assoc,
          mul_inv_cancel₀ (Real.rpow_pos_of_pos (A_edge_pos y) m).ne', one_mul]
    calc Real.exp (-(y ^ 2)) * (A_edge y) ^ m * ‖laplaceComplex m P.μ ((C : ℂ) * Z (1 + ((-y : ℝ) : ℂ) * I))‖
        ≤ Real.exp (-(y ^ 2)) * (A_edge y) ^ m * (C * A_edge y) ^ (-m) :=
          mul_le_mul_of_nonneg_left hf_le (by positivity [A_edge_pos y])
      _ = Real.exp (-(y ^ 2)) * ((A_edge y) ^ m * (C * A_edge y) ^ (-m)) := by ring
      _ = C ^ (-m) * Real.exp (-(y ^ 2)) := by rw [hcancel]; ring
  have hg2_int_left : Integrable (fun y : ℝ => g2 ((0 : ℝ) + (y : ℂ) * I)) volume := by
    have hcont : Continuous (fun y : ℝ => g2 ((0 : ℝ) + (y : ℂ) * I)) :=
      hg2_diff.continuousOn.comp_continuous
        (continuous_const.add (Complex.continuous_ofReal.mul continuous_const))
        fun y => ⟨by simp, trivial⟩
    have hdom : Integrable (fun y : ℝ => C ^ (-m) * Real.exp (-(y ^ 2))) volume := by
      rw [show (fun y : ℝ => C ^ (-m) * Real.exp (-(y ^ 2))) = fun y : ℝ => C ^ (-m) * Real.exp (-1 * y ^ 2) by
        ext y; ring_nf]
      exact (integrable_exp_neg_mul_sq one_pos).const_mul _
    exact hdom.mono' hcont.aestronglyMeasurable (Eventually.of_forall hg2_norm_left)
  have hg2_int_right : Integrable (fun y : ℝ => g2 ((1 : ℝ) + (y : ℂ) * I)) volume := by
    have hcont : Continuous (fun y : ℝ => g2 ((1 : ℝ) + (y : ℂ) * I)) :=
      hg2_diff.continuousOn.comp_continuous
        (continuous_const.add (Complex.continuous_ofReal.mul continuous_const))
        fun y => ⟨by simp, trivial⟩
    have hdom : Integrable (fun y : ℝ => (Real.exp 1 * (T / C) ^ m) * (Real.exp (-(y ^ 2)) * (1 + y ^ 2) ^ m)) volume :=
      (integrable_exp_neg_sq_mul_one_add_sq_rpow P.hm.le).const_mul _
    refine hdom.mono' hcont.aestronglyMeasurable (Eventually.of_forall fun y => ?_)
    have h1m : (1 : ℂ) - (1 + (y : ℂ) * I) = ((-y : ℝ) : ℂ) * I := by push_cast; ring
    have h1 : g2 (((1 : ℝ) : ℂ) + (y : ℂ) * I) = g1 (1 + (y : ℂ) * I) *
        laplaceComplex m P.μ ((C : ℂ) * Z (((-y : ℝ) : ℂ) * I)) := by
      rw [ofReal_one]; simp only [g1, g2, h1m]
    rw [h1, norm_mul]
    have hreZ : ((C : ℂ) * Z (((-y : ℝ) : ℂ) * I)).re = C / (A_edge y * (1 + y ^ 2)) := by
      rw [Z_left (-y), A_edge_neg, neg_sq]
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.add_re,
        Complex.one_re, Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero, mul_one]
      ring
    have hreZ_pos : 0 < C / (A_edge y * (1 + y ^ 2)) := by positivity [A_edge_pos y]
    have hf_le : ‖laplaceComplex m P.μ ((C : ℂ) * Z (((-y : ℝ) : ℂ) * I))‖ ≤
        (T / C) ^ m * (1 + y ^ 2) ^ m := by
      have hf1 := P.toCrossingPair.norm_laplaceComplex_μ_le (by rw [hreZ]; exact hreZ_pos)
      rw [hreZ] at hf1
      have hf2 := hf1.trans (P.f_le_rpow hreZ_pos)
      have hpow : (C / (A_edge y * (1 + y ^ 2))) ^ (-m) = (A_edge y / C) ^ m * (1 + y ^ 2) ^ m := by
        rw [Real.rpow_neg hreZ_pos.le, ← Real.inv_rpow hreZ_pos.le, inv_div,
            show A_edge y * (1 + y ^ 2) / C = (A_edge y / C) * (1 + y ^ 2) by ring,
            Real.mul_rpow (div_nonneg (A_edge_pos y).le hCpos.le) (by positivity)]
      rw [hpow] at hf2
      have hAT : (A_edge y / C) ^ m ≤ (T / C) ^ m :=
        Real.rpow_le_rpow (div_nonneg (A_edge_pos y).le hCpos.le)
          (div_le_div_of_nonneg_right (A_edge_le_T y) hCpos.le) P.hm.le
      exact hf2.trans (mul_le_mul_of_nonneg_right hAT (Real.rpow_nonneg (by positivity) m))
    calc ‖g1 (1 + (y : ℂ) * I)‖ * ‖laplaceComplex m P.μ ((C : ℂ) * Z (((-y : ℝ) : ℂ) * I))‖
        ≤ Real.exp (1 - y ^ 2) * ((T / C) ^ m * (1 + y ^ 2) ^ m) :=
          mul_le_mul (hg1_norm y) hf_le (norm_nonneg _) (Real.exp_pos _).le
      _ = (Real.exp 1 * (T / C) ^ m) * (Real.exp (-(y ^ 2)) * (1 + y ^ 2) ^ m) := by
          rw [show Real.exp (1 - y ^ 2) = Real.exp 1 * Real.exp (-(y ^ 2)) by
            rw [← Real.exp_add, sub_eq_add_neg]]
          ring
  -- Shift `g2` from `Re w = 1` to `Re w = 0` via `vertical_shift_strip`:
  have hshift_g2 : (∫ y : ℝ, g2 ((1 : ℝ) + (y : ℂ) * I)) = ∫ y : ℝ, g2 ((0 : ℝ) + (y : ℂ) * I) := by
    rcases re_D_diff_right_bdd with ⟨C_D, _, hCD⟩
    have hcap : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ y : ℝ, 2 ≤ |y| →
        ‖g2 ((u : ℂ) + (y : ℂ) * I)‖ ≤
          (Real.exp (1 + m * (Real.log T + C_D)) * (4 / C) ^ m) * (|y| ^ m * Real.exp (-(y ^ 2))) := by
      intro u hu y hy
      have h1m : (1 : ℂ) - ((u : ℂ) + (y : ℂ) * I) = ((1 - u : ℝ) : ℂ) + ((-y : ℝ) : ℂ) * I := by
        push_cast; ring
      simp only [g2, norm_mul, norm_W_win u y, Complex.norm_exp]
      rw [h1m]
      have hu2 : u ^ 2 ≤ 1 := by nlinarith [hu.1, hu.2]
      have hDle : ((m : ℂ) * D (((1 - u : ℝ) : ℂ) + ((-y : ℝ) : ℂ) * I)).re ≤ m * (Real.log T + C_D) := by
        simp only [mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero]
        have h1 := (abs_le.mp (hCD (1 - u) (-y) (by linarith [hu.2]) (by linarith [hu.1]))).2
        have h2 : Real.log (A_edge (-y)) ≤ Real.log T := Real.log_le_log (A_edge_pos _) (A_edge_le_T _)
        exact mul_le_mul_of_nonneg_left (by linarith) P.hm.le
      have hZ_ge : 1 / (4 * |y|) ≤ (Z (((1 - u : ℝ) : ℂ) + ((-y : ℝ) : ℂ) * I)).re := by
        have h := re_Z_vert_ge (s := 1 - u) (y := -y) (by linarith [hu.2]) (by linarith [hu.1])
          (by rwa [abs_neg])
        rwa [abs_neg] at h
      have hCZ_re : ((C : ℂ) * Z (((1 - u : ℝ) : ℂ) + ((-y : ℝ) : ℂ) * I)).re =
          C * (Z (((1 - u : ℝ) : ℂ) + ((-y : ℝ) : ℂ) * I)).re := by
        simp [mul_re, ofReal_re, ofReal_im]
      have hCZ_ge : C / (4 * |y|) ≤ ((C : ℂ) * Z (((1 - u : ℝ) : ℂ) + ((-y : ℝ) : ℂ) * I)).re := by
        rw [hCZ_re, div_eq_mul_one_div]
        exact mul_le_mul_of_nonneg_left hZ_ge hCpos.le
      have hCZ_pos : 0 < C / (4 * |y|) := by positivity
      have hf_le : ‖laplaceComplex m P.μ ((C : ℂ) * Z (((1 - u : ℝ) : ℂ) + ((-y : ℝ) : ℂ) * I))‖ ≤
          (4 / C) ^ m * |y| ^ m := by
        have hf1 := P.toCrossingPair.norm_laplaceComplex_μ_le (lt_of_lt_of_le hCZ_pos hCZ_ge)
        have hf2 := hf1.trans (P.f_le_rpow (lt_of_lt_of_le hCZ_pos hCZ_ge))
        have hpow_le : (((C : ℂ) * Z (((1 - u : ℝ) : ℂ) + ((-y : ℝ) : ℂ) * I)).re) ^ (-m) ≤
            (C / (4 * |y|)) ^ (-m) := by
          rw [Real.rpow_neg (lt_of_lt_of_le hCZ_pos hCZ_ge).le, Real.rpow_neg hCZ_pos.le]
          exact inv_anti₀ (Real.rpow_pos_of_pos hCZ_pos m)
            (Real.rpow_le_rpow hCZ_pos.le hCZ_ge P.hm.le)
        have hpow_eq : (C / (4 * |y|)) ^ (-m) = (4 / C) ^ m * |y| ^ m := by
          rw [Real.rpow_neg hCZ_pos.le, ← Real.inv_rpow hCZ_pos.le, inv_div,
              show 4 * |y| / C = (4 / C) * |y| by ring,
              Real.mul_rpow (by positivity) (abs_nonneg y)]
        exact (hf2.trans hpow_le).trans_eq hpow_eq
      calc Real.exp (u ^ 2 - y ^ 2) * Real.exp (((m : ℂ) * D (((1 - u : ℝ) : ℂ) + ((-y : ℝ) : ℂ) * I)).re) *
            ‖laplaceComplex m P.μ ((C : ℂ) * Z (((1 - u : ℝ) : ℂ) + ((-y : ℝ) : ℂ) * I))‖
          ≤ (Real.exp (1 - y ^ 2) * Real.exp (m * (Real.log T + C_D))) * ((4 / C) ^ m * |y| ^ m) := by
            refine mul_le_mul
              (mul_le_mul (Real.exp_le_exp.mpr (by linarith)) (Real.exp_le_exp.mpr hDle)
                (Real.exp_pos _).le (Real.exp_pos _).le)
              hf_le (norm_nonneg _) (by positivity)
        _ = (Real.exp (1 + m * (Real.log T + C_D)) * (4 / C) ^ m) * (|y| ^ m * Real.exp (-(y ^ 2))) := by
            rw [show Real.exp (1 - y ^ 2) = Real.exp 1 * Real.exp (-(y ^ 2)) by
              rw [← Real.exp_add, sub_eq_add_neg],
                show Real.exp (1 + m * (Real.log T + C_D)) = Real.exp 1 * Real.exp (m * (Real.log T + C_D)) by
              rw [Real.exp_add]]
            ring
    have hlim : Tendsto (fun Y : ℝ =>
        (Real.exp (1 + m * (Real.log T + C_D)) * (4 / C) ^ m) * (Y ^ m * Real.exp (-(Y ^ 2))) * |(1 : ℝ) - 0|)
        atTop (𝓝 0) := by
      have h := ((tendsto_rpow_mul_exp_neg_sq_atTop m).const_mul
        (Real.exp (1 + m * (Real.log T + C_D)) * (4 / C) ^ m)).mul_const |(1 : ℝ) - 0|
      simpa using h
    refine vertical_shift_strip zero_le_one hg2_diff hg2_int_left hg2_int_right ?_ ?_
    · refine squeeze_zero_norm' ?_ hlim
      filter_upwards [eventually_ge_atTop (2 : ℝ)] with Y hY
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun u hu => ?_
      rw [Set.uIoc_of_le zero_le_one] at hu
      have h1 := hcap u ⟨hu.1.le, hu.2⟩ Y (by rw [abs_of_pos (by linarith)]; exact hY)
      rwa [abs_of_pos (by linarith)] at h1
    · refine squeeze_zero_norm' ?_ hlim
      filter_upwards [eventually_ge_atTop (2 : ℝ)] with Y hY
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun u hu => ?_
      rw [Set.uIoc_of_le zero_le_one] at hu
      have h1 := hcap u ⟨hu.1.le, hu.2⟩ (-Y) (by rw [abs_neg, abs_of_pos (by linarith)]; exact hY)
      rwa [abs_neg, abs_of_pos (by linarith), neg_sq] at h1
  -- Step 4: Combine Term 1 (on `Re w = 1`) and shifted Term 2 (on `Re w = 0`)!
  have hg2_int_1 : Integrable (fun y : ℝ => g2 (1 + (y : ℂ) * I)) volume := by
    simpa only [ofReal_one] using hg2_int_right
  have hsplit_int : (∫ y : ℝ, (((C ^ m : ℝ) : ℂ) * g1 (1 + (y : ℂ) * I) +
      ((C ^ m : ℝ) : ℂ) * g2 (1 + (y : ℂ) * I))) =
      ((C ^ m : ℝ) : ℂ) * (∫ y : ℝ, g1 (1 + (y : ℂ) * I)) +
      ((C ^ m : ℝ) : ℂ) * (∫ y : ℝ, g2 ((0 : ℝ) + (y : ℂ) * I)) := by
    rw [integral_add (hg1_int.const_mul _) (hg2_int_1.const_mul _),
        integral_const_mul, integral_const_mul]
    rw [show (∫ y : ℝ, g2 (1 + (y : ℂ) * I)) = ∫ y : ℝ, g2 ((0 : ℝ) + (y : ℂ) * I) by
      simpa only [ofReal_one] using hshift_g2]
  change ‖((1 / (2 * Real.pi) : ℝ) : ℂ) *
      (∫ y : ℝ, (((C ^ m : ℝ) : ℂ) * g1 (1 + (y : ℂ) * I) + ((C ^ m : ℝ) : ℂ) * g2 (1 + (y : ℂ) * I)))‖ ≤ _
  rw [hsplit_int, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hB1 : ‖((C ^ m : ℝ) : ℂ) * ∫ y : ℝ, g1 (1 + (y : ℂ) * I)‖ ≤
      C ^ m * ∫ y : ℝ, Real.exp (1 - y ^ 2) := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_pos_of_pos hCpos m).le]
    refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_pos_of_pos hCpos m).le
    have hdom : Integrable (fun y : ℝ => Real.exp (1 - y ^ 2)) volume := by
      rw [show (fun y : ℝ => Real.exp (1 - y ^ 2)) = fun y : ℝ => Real.exp 1 * Real.exp (-1 * y ^ 2) by
        ext y; rw [← Real.exp_add]; congr 1; ring]
      exact (integrable_exp_neg_mul_sq one_pos).const_mul _
    exact (norm_integral_le_integral_norm _).trans (integral_mono hg1_int.norm hdom hg1_norm)
  have hB2 : ‖((C ^ m : ℝ) : ℂ) * ∫ y : ℝ, g2 ((0 : ℝ) + (y : ℂ) * I)‖ ≤
      ∫ y : ℝ, Real.exp (-(y ^ 2)) := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_pos_of_pos hCpos m).le]
    have hdom : Integrable (fun y : ℝ => C ^ (-m) * Real.exp (-(y ^ 2))) volume := by
      rw [show (fun y : ℝ => C ^ (-m) * Real.exp (-(y ^ 2))) = fun y : ℝ => C ^ (-m) * Real.exp (-1 * y ^ 2) by
        ext y; ring_nf]
      exact (integrable_exp_neg_mul_sq one_pos).const_mul _
    have h1 := (norm_integral_le_integral_norm _).trans (integral_mono hg2_int_left.norm hdom hg2_norm_left)
    rw [integral_const_mul] at h1
    calc C ^ m * ‖∫ y : ℝ, g2 ((0 : ℝ) + (y : ℂ) * I)‖
        ≤ C ^ m * (C ^ (-m) * ∫ y : ℝ, Real.exp (-(y ^ 2))) :=
          mul_le_mul_of_nonneg_left h1 (Real.rpow_pos_of_pos hCpos m).le
      _ = (C ^ m * C ^ (-m)) * ∫ y : ℝ, Real.exp (-(y ^ 2)) := by ring
      _ = 1 * ∫ y : ℝ, Real.exp (-(y ^ 2)) := by rw [← Real.rpow_add hCpos, add_neg_cancel, Real.rpow_zero]
      _ = ∫ y : ℝ, Real.exp (-(y ^ 2)) := one_mul _
  calc 1 / (2 * Real.pi) * ‖((C ^ m : ℝ) : ℂ) * (∫ y : ℝ, g1 (1 + (y : ℂ) * I)) +
          ((C ^ m : ℝ) : ℂ) * (∫ y : ℝ, g2 ((0 : ℝ) + (y : ℂ) * I))‖
      ≤ 1 / (2 * Real.pi) * (‖((C ^ m : ℝ) : ℂ) * (∫ y : ℝ, g1 (1 + (y : ℂ) * I))‖ +
          ‖((C ^ m : ℝ) : ℂ) * (∫ y : ℝ, g2 ((0 : ℝ) + (y : ℂ) * I))‖) :=
        mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity)
    _ ≤ 1 / (2 * Real.pi) * (C ^ m * (∫ y : ℝ, Real.exp (1 - y ^ 2)) +
          ∫ y : ℝ, Real.exp (-(y ^ 2))) :=
        mul_le_mul_of_nonneg_left (add_le_add hB1 hB2) (by positivity)
    _ = C ^ m * ((1 / (2 * Real.pi)) * ∫ y : ℝ, Real.exp (1 - y ^ 2)) +
          (1 / (2 * Real.pi)) * ∫ y : ℝ, Real.exp (-(y ^ 2)) := by ring
    _ ≤ C ^ m * C_win + C_win := by
        rw [integral_exp_one_sub_sq]; exact add_le_add le_rfl integral_exp_neg_sq_div_two_pi_le
    _ = C_win * (1 + C ^ m) := by ring

/-! ### 4. High-energy price bound (eqs. (35)–(36)) and bootstrap (eq. (37)) -/

/-- Dual high-energy integral `H_m(u) = ∫_{[u, 1]} (e x)^(-m) dν(x)` (Section 5). -/
def H_m {m q : ℝ} (P : NormalizedCrossingPair m q) (u : ℝ) : ℝ :=
  ∫ x in Set.Icc u 1, (Real.exp 1 * x) ^ (-m) ∂P.ν

lemma H_m_nonneg {m q : ℝ} (P : NormalizedCrossingPair m q) {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ H_m P u :=
  setIntegral_nonneg measurableSet_Icc fun _ hx =>
    Real.rpow_nonneg (mul_nonneg (Real.exp_pos 1).le (le_trans hu hx.1)) (-m)

lemma integrableOn_exp_mul_rpow {m q : ℝ} (P : NormalizedCrossingPair m q) {a b : ℝ} (ha : 0 < a) :
    IntegrableOn (fun x : ℝ => (Real.exp 1 * x) ^ (-m)) (Set.Icc a b) P.ν := by
  have hcont : ContinuousOn (fun x : ℝ => (Real.exp 1 * x) ^ (-m)) (Set.Icc a b) :=
    (continuousOn_const.mul continuousOn_id).rpow_const fun x hx =>
      Or.inl (mul_pos (Real.exp_pos 1) (lt_of_lt_of_le ha hx.1)).ne'
  refine (integrableOn_const (C := (Real.exp 1 * a) ^ (-m)) (hs := (P.toCrossingPair.measure_Icc_lt_top a b).ne)).mono'
    (hcont.aestronglyMeasurable measurableSet_Icc) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
  have hxpos : 0 < Real.exp 1 * x := mul_pos (Real.exp_pos 1) (lt_of_lt_of_le ha hx.1)
  have hapos : 0 < Real.exp 1 * a := mul_pos (Real.exp_pos 1) ha
  rw [Real.norm_of_nonneg (Real.rpow_pos_of_pos hxpos _).le,
      Real.rpow_neg hxpos.le, Real.rpow_neg hapos.le]
  exact inv_anti₀ (Real.rpow_pos_of_pos hapos m)
    (Real.rpow_le_rpow hapos.le (mul_le_mul_of_nonneg_left hx.1 (Real.exp_pos 1).le) P.hm.le)

/-- Eq. (35) (Elementary high-energy price bound): for `b > 0, x > 0, C > 0, m ≥ 0`,
`b^m exp(-m x b / C) ≤ C^m (e x)^(-m)`. -/
lemma price_bound {b x C m : ℝ} (hb : 0 < b) (hx : 0 < x) (hC : 0 < C) (hm : 0 ≤ m) :
    b ^ m * Real.exp (-m * x * b / C) ≤ C ^ m * (Real.exp 1 * x) ^ (-m) := by
  have hlog := Real.log_le_sub_one_of_pos (show 0 < b * x / C by positivity)
  rw [Real.log_div (mul_pos hb hx).ne' hC.ne', Real.log_mul hb.ne' hx.ne'] at hlog
  rw [Real.rpow_def_of_pos hb, Real.rpow_def_of_pos hC,
      Real.rpow_def_of_pos (mul_pos (Real.exp_pos 1) hx),
      Real.log_mul (Real.exp_pos 1).ne' hx.ne', Real.log_exp,
      ← Real.exp_add, ← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  have h1 : Real.log b - x * b / C ≤ Real.log C - (1 + Real.log x) := by
    have : b * x / C = x * b / C := by ring
    linarith
  have h2 := mul_le_mul_of_nonneg_left h1 hm
  linarith [show Real.log b * m + -m * x * b / C = m * (Real.log b - x * b / C) by ring,
            show Real.log C * m + (1 + Real.log x) * -m = m * (Real.log C - (1 + Real.log x)) by ring]

/-- Eq. (36) (High-energy integral bound): for `C ≥ 1` and `0 < u ≤ 1`,
`∫_{(u, ∞)} |K_m(x/C)| dν(x) ≤ C_win C^m (2 + H_m(u))`. -/
theorem NormalizedCrossingPair.high_energy_bound {m q C u : ℝ}
    (P : NormalizedCrossingPair m q) (hC : 1 ≤ C) (hu0 : 0 < u) (hu1 : u ≤ 1) :
    (∫ x in Set.Ioi u, |K_m m (x / C)| ∂P.ν) ≤ C_win * C ^ m * (2 + H_m P u) := by
  have : SigmaFinite P.ν := P.toCrossingPair.sigmaFinite_ν
  have hCpos : 0 < C := lt_of_lt_of_le zero_lt_one hC
  have hK_int : Integrable (fun x : ℝ => |K_m m (x / C)|) P.ν :=
    (P.scaled_crossing_integral hC).1.abs
  -- Split `(u, ∞) = (u, 1] ∪ (1, ∞)`:
  have hsplit : Set.Ioi u = Set.Ioc u 1 ∪ Set.Ioi 1 := by
    ext x; simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioc]
    constructor
    · intro hx
      by_cases h1 : x ≤ 1
      · exact Or.inl ⟨hx, h1⟩
      · exact Or.inr (lt_of_not_ge h1)
    · rintro (⟨hx, _⟩ | hx)
      · exact hx
      · exact lt_of_le_of_lt hu1 hx
  have hdisj : Disjoint (Set.Ioc u 1) (Set.Ioi (1 : ℝ)) :=
    Set.disjoint_left.mpr fun x h1 h2 => not_lt.mpr h1.2 h2
  rw [hsplit, setIntegral_union hdisj measurableSet_Ioi hK_int.integrableOn hK_int.integrableOn]
  -- Part 1: `(u, 1]`, pointwise `|K_m(x/C)| ≤ C_win * C^m * (e x)^(-m)` by `price_bound`!
  have hpart1 : (∫ x in Set.Ioc u 1, |K_m m (x / C)| ∂P.ν) ≤ C_win * C ^ m * H_m P u := by
    have hpt : ∀ x ∈ Set.Ioc u 1, |K_m m (x / C)| ≤ C_win * C ^ m * (Real.exp 1 * x) ^ (-m) := by
      intro x hx
      have hx_pos : 0 < x := lt_trans hu0 hx.1
      have h1 := abs_K_m_le P.hm.le (div_nonneg hx_pos.le hCpos.le)
      have hdom : Integrable (fun y : ℝ => Real.exp (1 - y ^ 2) * (C ^ m * (Real.exp 1 * x) ^ (-m))) volume := by
        rw [show (fun y : ℝ => Real.exp (1 - y ^ 2) * (C ^ m * (Real.exp 1 * x) ^ (-m))) =
          fun y : ℝ => (Real.exp 1 * (C ^ m * (Real.exp 1 * x) ^ (-m))) * Real.exp (-1 * y ^ 2) by
            ext y; rw [show Real.exp (1 - y ^ 2) = Real.exp 1 * Real.exp (-1 * y ^ 2) by
              rw [← Real.exp_add]; congr 1; ring]; ring]
        exact (integrable_exp_neg_mul_sq one_pos).const_mul _
      have hint_lhs : Integrable (fun y : ℝ => Real.exp (1 - y ^ 2) * (A_edge y) ^ m *
          Real.exp (-m * (x / C) * A_edge y)) volume := by
        have hcont : Continuous (fun y : ℝ => Real.exp (1 - y ^ 2) * (A_edge y) ^ m *
            Real.exp (-m * (x / C) * A_edge y)) := by
          have hA_cont : Continuous A_edge := by
            have : A_edge = fun y : ℝ => (Z (1 + (y : ℂ) * I)).re := by
              ext y; rw [Z_right y]; simp [mul_re, add_re, ofReal_re, ofReal_im, I_re, I_im]
            rw [this]
            exact Complex.continuous_re.comp (Z_differentiableOn.continuousOn.comp_continuous
              (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)) fun _ => by simp [U_strip])
          exact ((Real.continuous_exp.comp (continuous_const.sub (continuous_id.pow 2))).mul
            (hA_cont.rpow_const fun y => Or.inl (A_edge_pos y).ne')).mul
            (Real.continuous_exp.comp (continuous_const.mul hA_cont))
        refine hdom.mono' hcont.aestronglyMeasurable (Eventually.of_forall fun y => ?_)
        rw [Real.norm_of_nonneg (by positivity [A_edge_pos y]), mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
        have hp := price_bound (A_edge_pos y) hx_pos hCpos P.hm.le
        rwa [show -m * x * A_edge y / C = -m * (x / C) * A_edge y by ring] at hp
      have hmono : (∫ y : ℝ, Real.exp (1 - y ^ 2) * (A_edge y) ^ m * Real.exp (-m * (x / C) * A_edge y)) ≤
          ∫ y : ℝ, Real.exp (1 - y ^ 2) * (C ^ m * (Real.exp 1 * x) ^ (-m)) := by
        refine integral_mono hint_lhs hdom fun y => ?_
        rw [mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
        have hp := price_bound (A_edge_pos y) hx_pos hCpos P.hm.le
        rwa [show -m * x * A_edge y / C = -m * (x / C) * A_edge y by ring] at hp
      calc |K_m m (x / C)|
          ≤ (1 / (2 * Real.pi)) * ∫ y : ℝ, Real.exp (1 - y ^ 2) * (C ^ m * (Real.exp 1 * x) ^ (-m)) :=
            h1.trans (mul_le_mul_of_nonneg_left hmono (by positivity))
        _ = ((1 / (2 * Real.pi)) * ∫ y : ℝ, Real.exp (1 - y ^ 2)) * (C ^ m * (Real.exp 1 * x) ^ (-m)) := by
            rw [integral_mul_const]; ring
        _ = C_win * C ^ m * (Real.exp 1 * x) ^ (-m) := by rw [integral_exp_one_sub_sq]; ring
    have hint_rhs := (integrableOn_exp_mul_rpow P (b := 1) hu0).const_mul (C_win * C ^ m)
    calc (∫ x in Set.Ioc u 1, |K_m m (x / C)| ∂P.ν)
        ≤ ∫ x in Set.Ioc u 1, C_win * C ^ m * (Real.exp 1 * x) ^ (-m) ∂P.ν :=
          setIntegral_mono_on hK_int.integrableOn (IntegrableOn.mono_set hint_rhs Set.Ioc_subset_Icc_self) measurableSet_Ioc hpt
      _ ≤ ∫ x in Set.Icc u 1, C_win * C ^ m * (Real.exp 1 * x) ^ (-m) ∂P.ν := by
          refine setIntegral_mono_set hint_rhs ?_ (Eventually.of_forall Set.Ioc_subset_Icc_self)
          filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
          exact mul_nonneg (mul_nonneg C_win_pos.le (Real.rpow_pos_of_pos hCpos m).le)
            (Real.rpow_nonneg (mul_nonneg (Real.exp_pos 1).le (le_trans hu0.le hx.1)) _)
      _ = C_win * C ^ m * H_m P u := by rw [integral_const_mul]; rfl
  -- Part 2: `(1, ∞)`, Fubini + `dual_tail_bound` with `b = A_edge(y) / C`!
  have hpart2 : (∫ x in Set.Ioi (1 : ℝ), |K_m m (x / C)| ∂P.ν) ≤ 2 * C_win * C ^ m := by
    let G : ℝ × ℝ → ℝ := fun p =>
      Real.exp (1 - p.1 ^ 2) * (A_edge p.1) ^ m * Real.exp (-(m * (A_edge p.1 / C) * p.2))
    have hA_cont : Continuous A_edge := by
      have : A_edge = fun y : ℝ => (Z (1 + (y : ℂ) * I)).re := by
        ext y; rw [Z_right y]; simp [mul_re, add_re, ofReal_re, ofReal_im, I_re, I_im]
      rw [this]
      exact Complex.continuous_re.comp (Z_differentiableOn.continuousOn.comp_continuous
        (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)) fun _ => by simp [U_strip])
    have hG_cont : Continuous G :=
      ((Real.continuous_exp.comp (continuous_const.sub (continuous_fst.pow 2))).mul
        ((hA_cont.comp continuous_fst).rpow_const fun p => Or.inl (A_edge_pos p.1).ne')).mul
        (Real.continuous_exp.comp ((continuous_const.mul ((hA_cont.comp continuous_fst).div_const C)).mul continuous_snd).neg)
    have hG_nn : ∀ p : ℝ × ℝ, 0 ≤ G p := fun p => by positivity [A_edge_pos p.1]
    have : SigmaFinite (P.ν.restrict (Set.Ici (1 : ℝ))) := inferInstance
    have hG_int : Integrable G (volume.prod (P.ν.restrict (Set.Ici (1 : ℝ)))) := by
      rw [integrable_prod_iff hG_cont.aestronglyMeasurable]
      constructor
      · refine Eventually.of_forall fun y => ?_
        exact ((P.hν_int (A_edge y / C) (div_pos (A_edge_pos y) hCpos)).const_mul
          (Real.exp (1 - y ^ 2) * (A_edge y) ^ m)).integrableOn
      · have hdom : Integrable (fun y : ℝ => (2 * C ^ m) * Real.exp (1 - y ^ 2)) volume := by
          rw [show (fun y : ℝ => (2 * C ^ m) * Real.exp (1 - y ^ 2)) =
            fun y : ℝ => (2 * C ^ m * Real.exp 1) * Real.exp (-1 * y ^ 2) by
              ext y; rw [show Real.exp (1 - y ^ 2) = Real.exp 1 * Real.exp (-1 * y ^ 2) by
                rw [← Real.exp_add]; congr 1; ring]; ring]
          exact (integrable_exp_neg_mul_sq one_pos).const_mul _
        refine hdom.mono' hG_cont.aestronglyMeasurable.norm.integral_prod_right' (Eventually.of_forall fun y => ?_)
        rw [Real.norm_of_nonneg (integral_nonneg fun x => norm_nonneg _)]
        have h1 : (∫ x in Set.Ici (1 : ℝ), ‖G (y, x)‖ ∂P.ν) =
            Real.exp (1 - y ^ 2) * C ^ m *
              ((A_edge y / C) ^ m * ∫ x in Set.Ici (1 : ℝ), Real.exp (-(m * (A_edge y / C) * x)) ∂P.ν) := by
          have hnorm_eq : (fun x : ℝ => ‖G (y, x)‖) = fun x : ℝ =>
              (Real.exp (1 - y ^ 2) * (A_edge y) ^ m) * Real.exp (-(m * (A_edge y / C) * x)) := by
            ext x; rw [Real.norm_of_nonneg (hG_nn (y, x))]
          rw [hnorm_eq, integral_const_mul, Real.div_rpow (A_edge_pos y).le hCpos.le]
          have hCne : C ^ m ≠ 0 := (Real.rpow_pos_of_pos hCpos m).ne'
          field_simp [hCne]
        rw [h1]
        have htail := P.dual_tail_bound (b := A_edge y / C) (div_pos (A_edge_pos y) hCpos)
        calc Real.exp (1 - y ^ 2) * C ^ m *
              ((A_edge y / C) ^ m * ∫ x in Set.Ici (1 : ℝ), Real.exp (-(m * (A_edge y / C) * x)) ∂P.ν)
            ≤ Real.exp (1 - y ^ 2) * C ^ m * 2 :=
              mul_le_mul_of_nonneg_left htail (by positivity)
          _ = 2 * C ^ m * Real.exp (1 - y ^ 2) := by ring
    have hpt_gt1 : ∀ x ∈ Set.Ioi (1 : ℝ), |K_m m (x / C)| ≤ (1 / (2 * Real.pi)) * ∫ y : ℝ, G (y, x) := by
      intro x hx
      have h1 := abs_K_m_le P.hm.le (div_nonneg (le_trans zero_le_one (le_of_lt hx)) hCpos.le)
      refine h1.trans_eq ?_
      congr 1; refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      simp only [G]; congr 2; ring
    have hswap := MeasureTheory.integral_integral_swap (f := fun y x => G (y, x)) hG_int
    have hRHS_int : Integrable (fun x : ℝ => (1 / (2 * Real.pi)) * ∫ y : ℝ, G (y, x))
        (P.ν.restrict (Set.Ici (1 : ℝ))) := (hG_int.integral_prod_right).const_mul _
    calc (∫ x in Set.Ioi (1 : ℝ), |K_m m (x / C)| ∂P.ν)
        ≤ ∫ x in Set.Ioi (1 : ℝ), ((1 / (2 * Real.pi)) * ∫ y : ℝ, G (y, x)) ∂P.ν :=
          setIntegral_mono_on hK_int.integrableOn (IntegrableOn.mono_set hRHS_int Set.Ioi_subset_Ici_self)
            measurableSet_Ioi hpt_gt1
      _ ≤ ∫ x in Set.Ici (1 : ℝ), ((1 / (2 * Real.pi)) * ∫ y : ℝ, G (y, x)) ∂P.ν :=
          setIntegral_mono_set hRHS_int
            (Eventually.of_forall fun x => mul_nonneg (by positivity) (integral_nonneg fun y => hG_nn (y, x)))
            (Eventually.of_forall Set.Ioi_subset_Ici_self)
      _ = (1 / (2 * Real.pi)) * ∫ y : ℝ, ∫ x in Set.Ici (1 : ℝ), G (y, x) ∂P.ν := by
          rw [integral_const_mul, ← hswap]
      _ ≤ (1 / (2 * Real.pi)) * ∫ y : ℝ, (2 * C ^ m) * Real.exp (1 - y ^ 2) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have hdom : Integrable (fun y : ℝ => (2 * C ^ m) * Real.exp (1 - y ^ 2)) volume := by
            rw [show (fun y : ℝ => (2 * C ^ m) * Real.exp (1 - y ^ 2)) =
              fun y : ℝ => (2 * C ^ m * Real.exp 1) * Real.exp (-1 * y ^ 2) by
                ext y; rw [show Real.exp (1 - y ^ 2) = Real.exp 1 * Real.exp (-1 * y ^ 2) by
                  rw [← Real.exp_add]; congr 1; ring]; ring]
            exact (integrable_exp_neg_mul_sq one_pos).const_mul _
          refine integral_mono hG_int.integral_prod_left hdom fun y => ?_
          have h1 : (∫ x in Set.Ici (1 : ℝ), G (y, x) ∂P.ν) =
              Real.exp (1 - y ^ 2) * C ^ m *
                ((A_edge y / C) ^ m * ∫ x in Set.Ici (1 : ℝ), Real.exp (-(m * (A_edge y / C) * x)) ∂P.ν) := by
            change (∫ x in Set.Ici (1 : ℝ), (Real.exp (1 - y ^ 2) * (A_edge y) ^ m) *
              Real.exp (-(m * (A_edge y / C) * x)) ∂P.ν) = _
            rw [integral_const_mul, Real.div_rpow (A_edge_pos y).le hCpos.le]
            have hCne : C ^ m ≠ 0 := (Real.rpow_pos_of_pos hCpos m).ne'
            field_simp [hCne]
          rw [h1]
          have htail := P.dual_tail_bound (b := A_edge y / C) (div_pos (A_edge_pos y) hCpos)
          calc Real.exp (1 - y ^ 2) * C ^ m *
                ((A_edge y / C) ^ m * ∫ x in Set.Ici (1 : ℝ), Real.exp (-(m * (A_edge y / C) * x)) ∂P.ν)
              ≤ Real.exp (1 - y ^ 2) * C ^ m * 2 :=
                mul_le_mul_of_nonneg_left htail (by positivity)
            _ = 2 * C ^ m * Real.exp (1 - y ^ 2) := by ring
      _ = 2 * C_win * C ^ m := by
          rw [integral_const_mul, ← mul_assoc, mul_comm (1 / (2 * Real.pi)) (2 * C ^ m), mul_assoc,
              integral_exp_one_sub_sq]
          ring
  linarith

/-- Eq. (37) (Bootstrap): for any `0 < u ≤ 1` and `C ≥ 1` with `u / C < pCrit`,
there exist `C_uC > 0` and `M₀ > 0` (independent of `P, q`!) such that for all normalized crossing
pairs with `m ≥ M₀`, `∫_{[0, u]} exp(-m (log C + B(x/C))) dν(x) ≤ C_uC √m (1 + H_m(u))`. -/
theorem bootstrap_bound {u C : ℝ} (hu0 : 0 < u) (hu1 : u ≤ 1) (hC : 1 ≤ C) (huC : u / C < pCrit) :
    ∃ C_uC : ℝ, 0 < C_uC ∧ ∃ M₀ : ℝ, 0 < M₀ ∧
      ∀ {m q : ℝ} (P : NormalizedCrossingPair m q), M₀ ≤ m →
        (∫ x in Set.Icc (0 : ℝ) u, Real.exp (-(m * (Real.log C + B_rate (x / C)))) ∂P.ν) ≤
          C_uC * Real.sqrt m * (1 + H_m P u) := by
  have hCpos : 0 < C := lt_of_lt_of_le zero_lt_one hC
  rcases K_m_uniform_pos (div_pos hu0 hCpos) huC with ⟨c, hc, M₀, hM₀, hKpos⟩
  refine ⟨4 * C_win / c, by positivity [C_win_pos], M₀, hM₀, fun {m q} P hm => ?_⟩
  have hm_pos : 0 < m := lt_of_lt_of_le hM₀ hm
  have ⟨hK_int, hK_tot⟩ := P.scaled_crossing_integral hC
  have hK_hi := P.high_energy_bound hC hu0 hu1
  -- Split `∫ K_m(x/C) dν = ∫_{[0, u]} K_m(x/C) dν + ∫_{(u, ∞)} K_m(x/C) dν` (since `ν((-∞, 0)) = 0`):
  have hsplit : (∫ x : ℝ, K_m m (x / C) ∂P.ν) =
      (∫ x in Set.Icc (0 : ℝ) u, K_m m (x / C) ∂P.ν) +
      (∫ x in Set.Ioi u, K_m m (x / C) ∂P.ν) := by
    have h1 : (∫ x : ℝ, K_m m (x / C) ∂P.ν) = ∫ x in Set.Ici (0 : ℝ), K_m m (x / C) ∂P.ν := by
      have huniv : (Set.univ : Set ℝ) = Set.Iio (0 : ℝ) ∪ Set.Ici (0 : ℝ) := Set.Iio_union_Ici.symm
      rw [← setIntegral_univ, huniv,
          setIntegral_union (s := Set.Iio (0 : ℝ)) (t := Set.Ici (0 : ℝ))
            (Set.disjoint_left.mpr fun _ h1 h2 => not_le.mpr h1 h2)
            measurableSet_Ici hK_int.integrableOn hK_int.integrableOn,
          Measure.restrict_eq_zero.mpr P.hν_supp, integral_zero_measure, zero_add]
    have h2 : Set.Ici (0 : ℝ) = Set.Icc (0 : ℝ) u ∪ Set.Ioi u := by
      ext x; simp only [Set.mem_Ici, Set.mem_union, Set.mem_Icc, Set.mem_Ioi]
      constructor
      · intro hx
        by_cases h : x ≤ u
        · exact Or.inl ⟨hx, h⟩
        · exact Or.inr (lt_of_not_ge h)
      · rintro (⟨hx, _⟩ | hx)
        · exact hx
        · exact le_trans hu0.le hx.le
    have hdisj : Disjoint (Set.Icc (0 : ℝ) u) (Set.Ioi u) :=
      Set.disjoint_left.mpr fun _ h1 h2 => not_lt.mpr h1.2 h2
    rw [h1, h2, setIntegral_union hdisj measurableSet_Ioi hK_int.integrableOn hK_int.integrableOn]
  have hlow_ub : (∫ x in Set.Icc (0 : ℝ) u, K_m m (x / C) ∂P.ν) ≤ 4 * C_win * C ^ m * (1 + H_m P u) := by
    have h1 : (∫ x in Set.Icc (0 : ℝ) u, K_m m (x / C) ∂P.ν) ≤
        |∫ x : ℝ, K_m m (x / C) ∂P.ν| + ∫ x in Set.Ioi u, |K_m m (x / C)| ∂P.ν := by
      have h2 : -(∫ x in Set.Ioi u, K_m m (x / C) ∂P.ν) ≤ ∫ x in Set.Ioi u, |K_m m (x / C)| ∂P.ν := by
        have hle := abs_integral_le_integral_abs (f := fun x => K_m m (x / C)) (μ := P.ν.restrict (Set.Ioi u))
        linarith [(abs_le.mp hle).1]
      linarith [le_abs_self (∫ x : ℝ, K_m m (x / C) ∂P.ν)]
    have hCm1 : 1 ≤ C ^ m := Real.one_le_rpow hC hm_pos.le
    have hHnn : 0 ≤ H_m P u := H_m_nonneg P hu0.le
    have hsum : C_win * (1 + C ^ m) + C_win * C ^ m * (2 + H_m P u) ≤
        4 * C_win * C ^ m * (1 + H_m P u) := by
      have hdiff : 4 * C_win * C ^ m * (1 + H_m P u) -
          (C_win * (1 + C ^ m) + C_win * C ^ m * (2 + H_m P u)) =
          C_win * ((C ^ m - 1) + 3 * C ^ m * H_m P u) := by ring
      have hnn : 0 ≤ C_win * ((C ^ m - 1) + 3 * C ^ m * H_m P u) := by
        have : 0 ≤ C ^ m - 1 := sub_nonneg.mpr hCm1
        have : 0 ≤ 3 * C ^ m * H_m P u := by positivity
        positivity [C_win_pos]
      linarith
    linarith
  -- Lower bound `∫_{[0, u]} K_m(x/C) dν` via `hKpos`!
  have hB_int : IntegrableOn (fun x : ℝ => Real.exp (-(m * B_rate (x / C)))) (Set.Icc 0 u) P.ν := by
    have hcont : ContinuousOn (fun x : ℝ => Real.exp (-(m * B_rate (x / C)))) (Set.Icc 0 u) := by
      refine Real.continuous_exp.continuousOn.comp (continuousOn_const.mul ?_).neg (mapsTo_univ _ _)
      refine B_rate_continuousOn.comp (continuousOn_id.div_const C) fun x hx =>
        ⟨div_nonneg hx.1 hCpos.le, (div_le_div_of_nonneg_right hx.2 hCpos.le).trans huC.le⟩
    rcases isCompact_Icc.exists_bound_of_continuousOn hcont with ⟨M_B, hM_B⟩
    exact (integrableOn_const (C := M_B) (hs := (P.toCrossingPair.measure_Icc_lt_top 0 u).ne)).mono'
      (hcont.aestronglyMeasurable measurableSet_Icc)
      (by filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx; exact hM_B x hx)
  have hlow_lb : c * m ^ (-(1 / 2 : ℝ)) * (∫ x in Set.Icc (0 : ℝ) u, Real.exp (-(m * B_rate (x / C))) ∂P.ν) ≤
      ∫ x in Set.Icc (0 : ℝ) u, K_m m (x / C) ∂P.ν := by
    rw [← integral_const_mul]
    refine setIntegral_mono_on (hB_int.const_mul _) hK_int.integrableOn measurableSet_Icc fun x hx => ?_
    have hxC : x / C ∈ Set.Icc (0 : ℝ) (u / C) :=
      ⟨div_nonneg hx.1 hCpos.le, div_le_div_of_nonneg_right hx.2 hCpos.le⟩
    have h := hKpos m hm (x / C) hxC
    rwa [show -m * B_rate (x / C) = -(m * B_rate (x / C)) by ring] at h
  -- Rewrite `exp(-m (log C + B(x/C))) = C^(-m) * exp(-m B(x/C))` and rearrange!
  have hfactor : (∫ x in Set.Icc (0 : ℝ) u, Real.exp (-(m * (Real.log C + B_rate (x / C)))) ∂P.ν) =
      C ^ (-m) * ∫ x in Set.Icc (0 : ℝ) u, Real.exp (-(m * B_rate (x / C))) ∂P.ν := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Icc fun x _ => ?_
    rw [Real.rpow_def_of_pos hCpos, ← Real.exp_add]
    congr 1; ring
  rw [hfactor]
  have hcomb : c * m ^ (-(1 / 2 : ℝ)) * (∫ x in Set.Icc (0 : ℝ) u, Real.exp (-(m * B_rate (x / C))) ∂P.ν) ≤
      4 * C_win * C ^ m * (1 + H_m P u) := hlow_lb.trans hlow_ub
  have hmul : C ^ (-m) * (c * m ^ (-(1 / 2 : ℝ))) *
      (∫ x in Set.Icc (0 : ℝ) u, Real.exp (-(m * B_rate (x / C))) ∂P.ν) ≤
      4 * C_win * (1 + H_m P u) := by
    have h1 := mul_le_mul_of_nonneg_left hcomb (Real.rpow_pos_of_pos hCpos (-m)).le
    have hcancel : C ^ (-m) * (4 * C_win * C ^ m * (1 + H_m P u)) = 4 * C_win * (1 + H_m P u) := by
      have : C ^ (-m) * C ^ m = 1 := by rw [← Real.rpow_add hCpos, neg_add_cancel, Real.rpow_zero]
      calc C ^ (-m) * (4 * C_win * C ^ m * (1 + H_m P u))
          = 4 * C_win * (C ^ (-m) * C ^ m) * (1 + H_m P u) := by ring
        _ = 4 * C_win * (1 + H_m P u) := by rw [this, mul_one]
    linarith
  have hcoeff_pos : 0 < c * m ^ (-(1 / 2 : ℝ)) := mul_pos hc (Real.rpow_pos_of_pos hm_pos _)
  have hdiv : C ^ (-m) * (∫ x in Set.Icc (0 : ℝ) u, Real.exp (-(m * B_rate (x / C))) ∂P.ν) ≤
      (4 * C_win * (1 + H_m P u)) / (c * m ^ (-(1 / 2 : ℝ))) := by
    rw [le_div_iff₀ hcoeff_pos]
    linarith
  refine hdiv.trans_eq ?_
  rw [Real.rpow_neg hm_pos.le, ← Real.sqrt_eq_rpow]
  field_simp [hc.ne', (Real.sqrt_pos.mpr hm_pos).ne']

/-! ### 5. Descending the grid (eqs. (38)–(40)) and **Proposition 2 (Dual envelope)** -/

/-- **Proposition 2 (Dual envelope, eq. (31))**: Uniformly over ALL normalized crossing pairs
`P : NormalizedCrossingPair m q` with `m ≥ M₀(ε)`,
`∫_{[0, p]} exp(-m B(x)) dν(x) + ∫_{[p, 1]} (e x)^(-m) dν(x) ≤ exp(ε m)`. -/
theorem dual_envelope_bound :
    ∀ ε : ℝ, 0 < ε → ∃ M₀ : ℝ, 0 < M₀ ∧
      ∀ {m q : ℝ} (P : NormalizedCrossingPair m q), M₀ ≤ m →
        (∫ x in Set.Icc (0 : ℝ) pCrit, Real.exp (-(m * B_rate x)) ∂P.ν) +
        (∫ x in Set.Icc pCrit 1, (Real.exp 1 * x) ^ (-m) ∂P.ν) ≤ Real.exp (ε * m) := by
  intro ε hε
  -- Constants independent of `N`:
  have hp_lt_one : pCrit < 1 := by
    unfold pCrit
    rw [div_lt_one Real.pi_pos]
    linarith [Real.pi_gt_three]
  have hp_gt_half : 1 / 2 < pCrit := by
    unfold pCrit
    rw [div_lt_div_iff₀ two_pos Real.pi_pos]
    linarith [Real.pi_lt_d2]
  set D₀ : ℝ := (4 / pCrit) * (2 : ℝ) ^ (3 / 2 : ℝ)
  have hD₀_pos : 0 < D₀ := by positivity [pCrit_pos]
  -- Choose integer `N ≥ 4` large enough that `D₀ * (1 - pCrit) * √((1 - pCrit) / N) < ε / 4`.
  have hN_exists : ∃ N : ℕ, 4 ≤ N ∧
      D₀ * (1 - pCrit) * Real.sqrt ((1 - pCrit) / (N : ℝ)) < ε / 4 := by
    set R : ℝ := (4 * D₀ * (1 - pCrit) / ε) ^ 2 * (1 - pCrit)
    refine ⟨max 4 (Nat.ceil R + 1), le_max_left _ _, ?_⟩
    set N : ℕ := max 4 (Nat.ceil R + 1)
    have hN_gt : R < (N : ℝ) := by
      have h1 : (Nat.ceil R : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast le_max_right 4 (Nat.ceil R + 1)
      linarith [Nat.le_ceil R]
    have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
    have h1p : 0 < 1 - pCrit := sub_pos.mpr hp_lt_one
    have hsq : (1 - pCrit) / (N : ℝ) < (ε / (4 * D₀ * (1 - pCrit))) ^ 2 := by
      rw [div_lt_iff₀ hN_pos]
      have hmul : (1 - pCrit) = (ε / (4 * D₀ * (1 - pCrit))) ^ 2 * R := by
        simp only [R]; field_simp [hε.ne', hD₀_pos.ne', h1p.ne']
      conv_lhs => rw [hmul]
      exact mul_lt_mul_of_pos_left hN_gt (by positivity)
    have hsqrt : Real.sqrt ((1 - pCrit) / (N : ℝ)) < ε / (4 * D₀ * (1 - pCrit)) := by
      rw [Real.sqrt_lt' (by positivity)]
      exact hsq
    calc D₀ * (1 - pCrit) * Real.sqrt ((1 - pCrit) / (N : ℝ))
        < D₀ * (1 - pCrit) * (ε / (4 * D₀ * (1 - pCrit))) :=
          mul_lt_mul_of_pos_left hsqrt (by positivity)
      _ = ε / 4 := by field_simp [hD₀_pos.ne', h1p.ne']
  rcases hN_exists with ⟨N, hN4, hN_small⟩
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  set h : ℝ := (1 - pCrit) / (N : ℝ)
  have hh_pos : 0 < h := div_pos (sub_pos.mpr hp_lt_one) hN_pos
  have h2h_lt_p : 2 * h < pCrit := by
    have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 2 ≤ N)
    have hle : h ≤ (1 - pCrit) / 2 := div_le_div_of_nonneg_left (sub_nonneg.mpr hp_lt_one.le) two_pos hN2
    linarith
  -- Step 1: Collect uniform bootstrap constants over the `N` finite grid steps `j = 0, ..., N - 1`!
  let u_grid : ℕ → ℝ := fun j => 1 - (j : ℝ) * h
  let C_grid : ℕ → ℝ := fun j => (u_grid j + h) / pCrit
  have hstep_exists : ∀ j : Fin N,
      ∃ C_j : ℝ, 0 < C_j ∧ ∃ M_j : ℝ, 0 < M_j ∧
        ∀ {m q : ℝ} (P : NormalizedCrossingPair m q), M_j ≤ m →
          1 + H_m P (u_grid (j.1 + 1)) ≤
            (1 + C_j * Real.sqrt m * Real.exp (m * D₀ * h ^ (3 / 2 : ℝ))) * (1 + H_m P (u_grid j.1)) := by
    intro j
    have hj_lt : (j.1 : ℝ) < (N : ℝ) := Nat.cast_lt.mpr j.2
    have hj1_le : ((j.1 + 1 : ℕ) : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr j.2
    have hu_hi : u_grid j.1 ≤ 1 := by simp only [u_grid]; nlinarith [Nat.cast_nonneg (α := ℝ) j.1]
    have hu_next_ge : pCrit ≤ u_grid (j.1 + 1) := by
      simp only [u_grid, h]
      have : ((j.1 + 1 : ℕ) : ℝ) * ((1 - pCrit) / (N : ℝ)) ≤ (N : ℝ) * ((1 - pCrit) / (N : ℝ)) :=
        mul_le_mul_of_nonneg_right hj1_le hh_pos.le
      rw [mul_div_cancel₀ _ hN_pos.ne'] at this
      linarith
    have hu_eq_sub : u_grid (j.1 + 1) = u_grid j.1 - h := by
      simp only [u_grid]; push_cast; ring
    have hu_ge : pCrit + h ≤ u_grid j.1 := by linarith
    have hu_pos : 0 < u_grid j.1 := by linarith [pCrit_pos]
    have hC_ge : 1 ≤ C_grid j.1 := by
      simp only [C_grid]; rw [one_le_div pCrit_pos]; linarith
    have hC_pos : 0 < C_grid j.1 := lt_of_lt_of_le zero_lt_one hC_ge
    have huC_lt : u_grid j.1 / C_grid j.1 < pCrit := by
      simp only [C_grid]
      rw [div_div_eq_mul_div, div_lt_iff₀ (by linarith : 0 < u_grid j.1 + h)]
      nlinarith [pCrit_pos]
    rcases bootstrap_bound hu_pos hu_hi hC_ge huC_lt with ⟨C_j, hCj, M_j, hMj, hboot⟩
    refine ⟨C_j, hCj, M_j, hMj, fun {m q} P hm => ?_⟩
    have hm_pos : 0 < m := lt_of_lt_of_le hMj hm
    -- Split `H_m P (u - h) ≤ H_m P u + ∫_{[u - h, u]} (e x)^(-m) dν`!
    have hH_split : H_m P (u_grid (j.1 + 1)) ≤
        H_m P (u_grid j.1) + ∫ x in Set.Icc (u_grid (j.1 + 1)) (u_grid j.1), (Real.exp 1 * x) ^ (-m) ∂P.ν := by
      unfold H_m
      have hunion : Set.Icc (u_grid (j.1 + 1)) 1 =
          Set.Icc (u_grid (j.1 + 1)) (u_grid j.1) ∪ Set.Ioc (u_grid j.1) 1 := by
        ext x; simp only [Set.mem_Icc, Set.mem_union, Set.mem_Ioc]
        constructor
        · intro hx
          by_cases h1 : x ≤ u_grid j.1
          · exact Or.inl ⟨hx.1, h1⟩
          · exact Or.inr ⟨lt_of_not_ge h1, hx.2⟩
        · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
          · exact ⟨h1, h2.trans hu_hi⟩
          · exact ⟨by linarith, h2⟩
      have hdisj : Disjoint (Set.Icc (u_grid (j.1 + 1)) (u_grid j.1)) (Set.Ioc (u_grid j.1) 1) :=
        Set.disjoint_left.mpr fun _ h1 h2 => not_lt.mpr h1.2 h2.1
      have hint_all := integrableOn_exp_mul_rpow P (b := 1) (lt_of_lt_of_le pCrit_pos hu_next_ge)
      have hint_hi := integrableOn_exp_mul_rpow P (b := 1) hu_pos
      rw [hunion, setIntegral_union hdisj measurableSet_Ioc
        (hint_all.mono_set fun x hx => ⟨hx.1, hx.2.trans hu_hi⟩)
        (hint_hi.mono_set Set.Ioc_subset_Icc_self)]
      have hmono_hi : (∫ x in Set.Ioc (u_grid j.1) 1, (Real.exp 1 * x) ^ (-m) ∂P.ν) ≤
          ∫ x in Set.Icc (u_grid j.1) 1, (Real.exp 1 * x) ^ (-m) ∂P.ν := by
        refine setIntegral_mono_set hint_hi ?_ (Eventually.of_forall Set.Ioc_subset_Icc_self)
        filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
        exact Real.rpow_nonneg (mul_nonneg (Real.exp_pos 1).le (le_trans hu_pos.le hx.1)) _
      linarith
    -- On `[u - h, u]`, `log C + B(x/C) ≤ 1 + log x + D₀ h^(3/2)`!
    have hpt_band : ∀ x ∈ Set.Icc (u_grid (j.1 + 1)) (u_grid j.1),
        (Real.exp 1 * x) ^ (-m) ≤
          Real.exp (m * D₀ * h ^ (3 / 2 : ℝ)) *
            Real.exp (-(m * (Real.log (C_grid j.1) + B_rate (x / C_grid j.1)))) := by
      intro x hx
      have hx_pos : 0 < x := lt_of_lt_of_le (lt_of_lt_of_le pCrit_pos hu_next_ge) hx.1
      have hxC_pos : 0 < x / C_grid j.1 := div_pos hx_pos hC_pos
      have hxC_lo : pCrit / 2 ≤ x / C_grid j.1 := by
        simp only [C_grid]
        rw [div_div_eq_mul_div, div_le_div_iff₀ two_pos (by linarith : 0 < u_grid j.1 + h)]
        nlinarith [hx.1, hu_eq_sub, h2h_lt_p, pCrit_pos]
      have hxC_hi : x / C_grid j.1 ≤ pCrit :=
        (div_le_div_of_nonneg_right hx.2 hC_pos.le).trans huC_lt.le
      have hdiff_le : pCrit - x / C_grid j.1 ≤ 2 * h := by
        have heq : pCrit - x / C_grid j.1 = pCrit * (u_grid j.1 + h - x) / (u_grid j.1 + h) := by
          simp only [C_grid]; field_simp [pCrit_ne_zero, (by linarith : u_grid j.1 + h ≠ 0)]
        rw [heq, div_le_iff₀ (by linarith : 0 < u_grid j.1 + h)]
        have hnum : u_grid j.1 + h - x ≤ 2 * h := by linarith [hx.1, hu_eq_sub]
        have hden : pCrit ≤ u_grid j.1 + h := by linarith
        nlinarith [pCrit_pos, hh_pos]
      have hE := E_excess_le_rpow hxC_lo hxC_hi
      have hE_le : E_excess (x / C_grid j.1) ≤ D₀ * h ^ (3 / 2 : ℝ) := by
        calc E_excess (x / C_grid j.1)
            ≤ (4 / pCrit) * (pCrit - x / C_grid j.1) ^ (3 / 2 : ℝ) := hE
          _ ≤ (4 / pCrit) * (2 * h) ^ (3 / 2 : ℝ) :=
              mul_le_mul_of_nonneg_left
                (Real.rpow_le_rpow (sub_nonneg.mpr hxC_hi) hdiff_le (by norm_num)) (by positivity [pCrit_pos])
          _ = D₀ * h ^ (3 / 2 : ℝ) := by
              rw [Real.mul_rpow zero_le_two hh_pos.le]; simp only [D₀]; ring
      have hB_id : Real.log (C_grid j.1) + B_rate (x / C_grid j.1) =
          1 + Real.log x + E_excess (x / C_grid j.1) := by
        unfold E_excess
        rw [Real.log_div hx_pos.ne' hC_pos.ne']; ring
      rw [Real.rpow_def_of_pos (mul_pos (Real.exp_pos 1) hx_pos),
          Real.log_mul (Real.exp_pos 1).ne' hx_pos.ne', Real.log_exp,
          ← Real.exp_add, hB_id]
      refine Real.exp_le_exp.mpr ?_
      have := mul_le_mul_of_nonneg_left hE_le hm_pos.le
      linarith
    have hint_exp : IntegrableOn (fun x : ℝ => Real.exp (-(m * (Real.log (C_grid j.1) + B_rate (x / C_grid j.1)))))
        (Set.Icc 0 (u_grid j.1)) P.ν := by
      have hcont : ContinuousOn (fun x : ℝ => Real.exp (-(m * (Real.log (C_grid j.1) + B_rate (x / C_grid j.1)))))
          (Set.Icc 0 (u_grid j.1)) := by
        refine Real.continuous_exp.continuousOn.comp
          (continuousOn_const.mul (continuousOn_const.add ?_)).neg (mapsTo_univ _ _)
        refine B_rate_continuousOn.comp (continuousOn_id.div_const _) fun x hx =>
          ⟨div_nonneg hx.1 hC_pos.le, (div_le_div_of_nonneg_right hx.2 hC_pos.le).trans huC_lt.le⟩
      rcases isCompact_Icc.exists_bound_of_continuousOn hcont with ⟨M_e, hMe⟩
      exact (integrableOn_const (C := M_e) (hs := (P.toCrossingPair.measure_Icc_lt_top 0 (u_grid j.1)).ne)).mono'
        (hcont.aestronglyMeasurable measurableSet_Icc)
        (by filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx; exact hMe x hx)
    have hband_sub : Set.Icc (u_grid (j.1 + 1)) (u_grid j.1) ⊆ Set.Icc 0 (u_grid j.1) :=
      fun x hx => ⟨le_trans (le_trans pCrit_pos.le hu_next_ge) hx.1, hx.2⟩
    have hband_ub : (∫ x in Set.Icc (u_grid (j.1 + 1)) (u_grid j.1), (Real.exp 1 * x) ^ (-m) ∂P.ν) ≤
        C_j * Real.sqrt m * Real.exp (m * D₀ * h ^ (3 / 2 : ℝ)) * (1 + H_m P (u_grid j.1)) := by
      calc (∫ x in Set.Icc (u_grid (j.1 + 1)) (u_grid j.1), (Real.exp 1 * x) ^ (-m) ∂P.ν)
          ≤ ∫ x in Set.Icc (u_grid (j.1 + 1)) (u_grid j.1),
              Real.exp (m * D₀ * h ^ (3 / 2 : ℝ)) *
                Real.exp (-(m * (Real.log (C_grid j.1) + B_rate (x / C_grid j.1)))) ∂P.ν :=
            setIntegral_mono_on (integrableOn_exp_mul_rpow P (lt_of_lt_of_le pCrit_pos hu_next_ge))
              ((hint_exp.mono_set hband_sub).const_mul _) measurableSet_Icc hpt_band
        _ = Real.exp (m * D₀ * h ^ (3 / 2 : ℝ)) *
              ∫ x in Set.Icc (u_grid (j.1 + 1)) (u_grid j.1),
                Real.exp (-(m * (Real.log (C_grid j.1) + B_rate (x / C_grid j.1)))) ∂P.ν :=
            integral_const_mul _ _
        _ ≤ Real.exp (m * D₀ * h ^ (3 / 2 : ℝ)) *
              ∫ x in Set.Icc 0 (u_grid j.1),
                Real.exp (-(m * (Real.log (C_grid j.1) + B_rate (x / C_grid j.1)))) ∂P.ν :=
            mul_le_mul_of_nonneg_left
              (setIntegral_mono_set hint_exp (Eventually.of_forall fun _ => (Real.exp_pos _).le)
                (Eventually.of_forall hband_sub))
              (Real.exp_pos _).le
        _ ≤ Real.exp (m * D₀ * h ^ (3 / 2 : ℝ)) * (C_j * Real.sqrt m * (1 + H_m P (u_grid j.1))) :=
            mul_le_mul_of_nonneg_left (hboot P hm) (Real.exp_pos _).le
        _ = C_j * Real.sqrt m * Real.exp (m * D₀ * h ^ (3 / 2 : ℝ)) * (1 + H_m P (u_grid j.1)) := by ring
    linarith
  -- Take finite maximum over `j : Fin N`:
  choose C_arr hC_arr M_arr hM_arr hgrid_step using hstep_exists
  have : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
  set C_h : ℝ := (Finset.univ.sup' Finset.univ_nonempty fun j : Fin N => C_arr j) + 1
  set M_grid : ℝ := (Finset.univ.sup' Finset.univ_nonempty fun j : Fin N => M_arr j) + 1
  have hCh_ge1 : 1 ≤ C_h := by
    have j0 : Fin N := ⟨0, by omega⟩
    have h1 : C_arr j0 ≤ Finset.univ.sup' Finset.univ_nonempty fun j : Fin N => C_arr j :=
      Finset.le_sup' (fun j : Fin N => C_arr j) (Finset.mem_univ j0)
    linarith [hC_arr j0]
  have hMgrid_ge1 : 1 ≤ M_grid := by
    have j0 : Fin N := ⟨0, by omega⟩
    have h1 : M_arr j0 ≤ Finset.univ.sup' Finset.univ_nonempty fun j : Fin N => M_arr j :=
      Finset.le_sup' (fun j : Fin N => M_arr j) (Finset.mem_univ j0)
    linarith [hM_arr j0]
  -- Step 2: Induct from `j = 0` (`u_0 = 1`) down to `j = N` (`u_N = pCrit`)!
  have hind : ∀ {m q : ℝ} (P : NormalizedCrossingPair m q), M_grid ≤ m →
      ∀ k : ℕ, k ≤ N →
        1 + H_m P (u_grid k) ≤
          (1 + C_h * Real.sqrt m * Real.exp (m * D₀ * h ^ (3 / 2 : ℝ))) ^ k * (1 + H_m P 1) := by
    intro m q P hm k
    induction k with
    | zero =>
      intro _
      simp [u_grid]
    | succ k ih =>
      intro hk
      have hk_lt : k < N := hk
      have hMj_le : M_arr ⟨k, hk_lt⟩ ≤ m := by
        have h1 : M_arr ⟨k, hk_lt⟩ ≤ Finset.univ.sup' Finset.univ_nonempty fun j : Fin N => M_arr j :=
          Finset.le_sup' (fun j : Fin N => M_arr j) (Finset.mem_univ ⟨k, hk_lt⟩)
        linarith
      have hCj_le : C_arr ⟨k, hk_lt⟩ ≤ C_h := by
        have h1 : C_arr ⟨k, hk_lt⟩ ≤ Finset.univ.sup' Finset.univ_nonempty fun j : Fin N => C_arr j :=
          Finset.le_sup' (fun j : Fin N => C_arr j) (Finset.mem_univ ⟨k, hk_lt⟩)
        linarith
      have hst := hgrid_step ⟨k, hk_lt⟩ P hMj_le
      have hfac_le : 1 + C_arr ⟨k, hk_lt⟩ * Real.sqrt m * Real.exp (m * D₀ * h ^ (3 / 2 : ℝ)) ≤
          1 + C_h * Real.sqrt m * Real.exp (m * D₀ * h ^ (3 / 2 : ℝ)) := by
        have : 0 ≤ Real.sqrt m * Real.exp (m * D₀ * h ^ (3 / 2 : ℝ)) := by positivity
        nlinarith
      have hHnn : 0 ≤ 1 + H_m P (u_grid k) := by
        have hu_k_ge : pCrit ≤ u_grid k := by
          simp only [u_grid, h]
          have : (k : ℝ) * ((1 - pCrit) / (N : ℝ)) ≤ (N : ℝ) * ((1 - pCrit) / (N : ℝ)) :=
            mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.le_of_lt hk_lt)) hh_pos.le
          rw [mul_div_cancel₀ _ hN_pos.ne'] at this; linarith
        linarith [H_m_nonneg P (le_trans pCrit_pos.le hu_k_ge)]
      have hfac_nn : 0 ≤ 1 + C_h * Real.sqrt m * Real.exp (m * D₀ * h ^ (3 / 2 : ℝ)) := by positivity
      calc 1 + H_m P (u_grid (k + 1))
          ≤ (1 + C_arr ⟨k, hk_lt⟩ * Real.sqrt m * Real.exp (m * D₀ * h ^ (3 / 2 : ℝ))) *
              (1 + H_m P (u_grid k)) := hst
        _ ≤ (1 + C_h * Real.sqrt m * Real.exp (m * D₀ * h ^ (3 / 2 : ℝ))) *
              (1 + H_m P (u_grid k)) := mul_le_mul_of_nonneg_right hfac_le hHnn
        _ ≤ (1 + C_h * Real.sqrt m * Real.exp (m * D₀ * h ^ (3 / 2 : ℝ))) *
              ((1 + C_h * Real.sqrt m * Real.exp (m * D₀ * h ^ (3 / 2 : ℝ))) ^ k * (1 + H_m P 1)) :=
            mul_le_mul_of_nonneg_left (ih (Nat.le_of_lt hk_lt)) hfac_nn
        _ = (1 + C_h * Real.sqrt m * Real.exp (m * D₀ * h ^ (3 / 2 : ℝ))) ^ (k + 1) * (1 + H_m P 1) := by
            rw [pow_succ']; ring
  -- Note `u_grid N = pCrit` and `1 + H_m P 1 ≤ 3`!
  have huN : u_grid N = pCrit := by
    simp only [u_grid, h, mul_div_cancel₀ _ hN_pos.ne']; ring
  have hH1_le : ∀ {m q : ℝ} (P : NormalizedCrossingPair m q), H_m P 1 ≤ 2 := by
    intro m q P
    unfold H_m
    have hpt : ∀ x ∈ Set.Icc (1 : ℝ) 1, (Real.exp 1 * x) ^ (-m) = Real.exp (-(m * 1 * x)) := by
      intro x hx
      have hx1 : x = 1 := le_antisymm hx.2 hx.1
      subst hx1
      rw [mul_one, Real.rpow_def_of_pos (Real.exp_pos 1), Real.log_exp]
      congr 1; ring
    calc (∫ x in Set.Icc (1 : ℝ) 1, (Real.exp 1 * x) ^ (-m) ∂P.ν)
        = ∫ x in Set.Icc (1 : ℝ) 1, Real.exp (-(m * 1 * x)) ∂P.ν := setIntegral_congr_fun measurableSet_Icc hpt
      _ ≤ ∫ x : ℝ, Real.exp (-(m * 1 * x)) ∂P.ν :=
          setIntegral_le_integral (P.hν_int 1 one_pos) (Eventually.of_forall fun _ => (Real.exp_pos _).le)
      _ = laplaceReal m P.ν 1 := rfl
      _ ≤ 2 := by have h1 := P.G_le_one_add_rpow one_pos; rw [Real.one_rpow] at h1; linarith
  -- Step 3: Final bootstrap with `u = pCrit` and `C_fin = exp(ε / 3) > 1`!
  set C_fin : ℝ := Real.exp (ε / 3)
  have hCfin_gt1 : 1 < C_fin := Real.one_lt_exp_iff.mpr (by positivity)
  have hpCfin_lt : pCrit / C_fin < pCrit := (div_lt_iff₀ (by linarith)).mpr (by nlinarith [pCrit_pos])
  rcases bootstrap_bound pCrit_pos hp_lt_one.le hCfin_gt1.le hpCfin_lt with ⟨C_f, hCf, M_fin, hMfin, hboot_fin⟩
  -- Step 4: Exponential dominance for large `m`:
  -- `(1 + C_h √m exp(m D₀ h^(3/2)))^N * 3 ≤ (1/2) * exp((ε/3) m)` and `C_f √m ≤ 1` vs `exp((ε/3) m)`!
  set η : ℝ := ε / 3 - (N : ℝ) * D₀ * h ^ (3 / 2 : ℝ)
  have hN_rate : (N : ℝ) * D₀ * h ^ (3 / 2 : ℝ) = D₀ * (1 - pCrit) * Real.sqrt ((1 - pCrit) / (N : ℝ)) := by
    have h32 : h ^ (3 / 2 : ℝ) = h * Real.sqrt h := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' hh_pos.le (by norm_num)]
      congr 1; norm_num
    rw [h32]
    have hNh : (N : ℝ) * h = 1 - pCrit := mul_div_cancel₀ _ hN_pos.ne'
    calc (N : ℝ) * D₀ * (h * Real.sqrt h) = D₀ * ((N : ℝ) * h) * Real.sqrt h := by ring
      _ = D₀ * (1 - pCrit) * Real.sqrt ((1 - pCrit) / (N : ℝ)) := by rw [hNh]
  have hη_pos : 0 < η := by
    simp only [η]; rw [hN_rate]; linarith
  -- `3 * (2 * C_h * √m)^N * exp(-η m) → 0` and `C_f * √m * exp(-(ε/3) m) → 0` as `m → ∞`!
  have hlim1 : Tendsto (fun m : ℝ => (3 * (2 * C_h) ^ N) * (m ^ N * Real.exp (-(η * m)))) atTop (𝓝 0) := by
    have h1 := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero N
    have h2 := (h1.comp (tendsto_id.atTop_mul_const hη_pos)).div_const (η ^ N)
    rw [zero_div] at h2
    have h3 := h2.const_mul (3 * (2 * C_h) ^ N)
    rw [mul_zero] at h3
    refine h3.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with m _
    simp only [Function.comp_def, id_eq, mul_pow, show -(m * η) = -(η * m) by ring]
    field_simp [(pow_pos hη_pos N).ne']
  have hlim2 : Tendsto (fun m : ℝ => C_f * (m * Real.exp (-((ε / 3) * m)))) atTop (𝓝 0) := by
    have h1 := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
    simp only [pow_one] at h1
    have h2 := (h1.comp (tendsto_id.atTop_mul_const (show 0 < ε / 3 by positivity))).div_const (ε / 3)
    rw [zero_div] at h2
    have h3 := h2.const_mul C_f
    rw [mul_zero] at h3
    refine h3.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with m _
    simp only [Function.comp_def, id_eq, show -(m * (ε / 3)) = -((ε / 3) * m) by ring]
    field_simp [(show ε / 3 ≠ 0 by positivity)]
  rw [Metric.tendsto_atTop] at hlim1 hlim2
  rcases hlim1 (1 / 2) (by norm_num) with ⟨M₁, hM₁⟩
  rcases hlim2 (1 / 2) (by norm_num) with ⟨M₂, hM₂⟩
  set M₀ : ℝ := max (max M_grid M_fin) (max (max M₁ M₂) 1)
  have hM₀_pos : 0 < M₀ := lt_of_lt_of_le zero_lt_one (le_trans (le_max_right _ _) (le_max_right _ _))
  refine ⟨M₀, hM₀_pos, fun {m q} P hm => ?_⟩
  have hm_ge1 : 1 ≤ m := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hm
  have hm_pos : 0 < m := lt_of_lt_of_le zero_lt_one hm_ge1
  have hm_grid : M_grid ≤ m := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hm
  have hm_fin : M_fin ≤ m := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hm
  have hm_1 : M₁ ≤ m := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _))) hm
  have hm_2 : M₂ ≤ m := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _))) hm
  -- Bound 1: `1 + H_m P pCrit ≤ (1 / 2) * exp((ε / 3) * m)`!
  have hH_p_ub : 1 + H_m P pCrit ≤ (1 / 2) * Real.exp ((ε / 3) * m) := by
    have hstep := hind P hm_grid N le_rfl
    rw [huN] at hstep
    have hsqrt_le : Real.sqrt m ≤ m := by rw [Real.sqrt_le_left hm_pos.le]; nlinarith
    have hexp_ge1 : 1 ≤ Real.exp (m * D₀ * h ^ (3 / 2 : ℝ)) := Real.one_le_exp (by positivity)
    have hbase_le : 1 + C_h * Real.sqrt m * Real.exp (m * D₀ * h ^ (3 / 2 : ℝ)) ≤
        2 * C_h * m * Real.exp (m * D₀ * h ^ (3 / 2 : ℝ)) := by
      have h1 : 1 ≤ C_h * m * Real.exp (m * D₀ * h ^ (3 / 2 : ℝ)) :=
        one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hCh_ge1 hm_ge1) hexp_ge1
      have h2 : C_h * Real.sqrt m * Real.exp (m * D₀ * h ^ (3 / 2 : ℝ)) ≤
          C_h * m * Real.exp (m * D₀ * h ^ (3 / 2 : ℝ)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsqrt_le (by positivity)) (Real.exp_pos _).le
      linarith
    have hpow_le : (1 + C_h * Real.sqrt m * Real.exp (m * D₀ * h ^ (3 / 2 : ℝ))) ^ N ≤
        (2 * C_h) ^ N * m ^ N * Real.exp ((N : ℝ) * D₀ * h ^ (3 / 2 : ℝ) * m) := by
      calc (1 + C_h * Real.sqrt m * Real.exp (m * D₀ * h ^ (3 / 2 : ℝ))) ^ N
          ≤ (2 * C_h * m * Real.exp (m * D₀ * h ^ (3 / 2 : ℝ))) ^ N :=
            pow_le_pow_left₀ (by positivity) hbase_le N
        _ = (2 * C_h) ^ N * m ^ N * Real.exp (m * D₀ * h ^ (3 / 2 : ℝ)) ^ N := by
            rw [mul_pow, mul_pow]
        _ = (2 * C_h) ^ N * m ^ N * Real.exp ((N : ℝ) * D₀ * h ^ (3 / 2 : ℝ) * m) := by
            rw [← Real.exp_nat_mul]; congr 2; ring
    have hsmall1 : (3 * (2 * C_h) ^ N) * (m ^ N * Real.exp (-(η * m))) ≤ 1 / 2 := by
      have h := hM₁ m hm_1
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h
      exact h.le
    calc 1 + H_m P pCrit
        ≤ (1 + C_h * Real.sqrt m * Real.exp (m * D₀ * h ^ (3 / 2 : ℝ))) ^ N * (1 + H_m P 1) := hstep
      _ ≤ ((2 * C_h) ^ N * m ^ N * Real.exp ((N : ℝ) * D₀ * h ^ (3 / 2 : ℝ) * m)) * 3 :=
          mul_le_mul hpow_le (by linarith [hH1_le P]) (by linarith [H_m_nonneg P zero_le_one]) (by positivity)
      _ = ((3 * (2 * C_h) ^ N) * (m ^ N * Real.exp (-(η * m)))) * Real.exp ((ε / 3) * m) := by
          have hexp_eq : Real.exp ((N : ℝ) * D₀ * h ^ (3 / 2 : ℝ) * m) =
              Real.exp (-(η * m)) * Real.exp ((ε / 3) * m) := by
            rw [← Real.exp_add]; congr 1; simp only [η]; ring
          rw [hexp_eq]; ring
      _ ≤ (1 / 2) * Real.exp ((ε / 3) * m) :=
          mul_le_mul_of_nonneg_right hsmall1 (Real.exp_pos _).le
  -- Bound 2: `∫_{[0, p]} exp(-m B(x)) dν ≤ (1 / 2) * exp(ε m)`!
  have hB_ub : (∫ x in Set.Icc (0 : ℝ) pCrit, Real.exp (-(m * B_rate x)) ∂P.ν) ≤ (1 / 2) * Real.exp (ε * m) := by
    have hboot := hboot_fin P hm_fin
    have hB_int_C : IntegrableOn (fun x : ℝ => Real.exp (-(m * (Real.log C_fin + B_rate (x / C_fin)))))
        (Set.Icc 0 pCrit) P.ν := by
      have hcont : ContinuousOn (fun x : ℝ => Real.exp (-(m * (Real.log C_fin + B_rate (x / C_fin)))))
          (Set.Icc 0 pCrit) := by
        refine Real.continuous_exp.continuousOn.comp
          (continuousOn_const.mul (continuousOn_const.add ?_)).neg (mapsTo_univ _ _)
        refine B_rate_continuousOn.comp (continuousOn_id.div_const _) fun x hx =>
          ⟨div_nonneg hx.1 (by linarith), (div_le_div_of_nonneg_right hx.2 (by linarith)).trans hpCfin_lt.le⟩
      rcases isCompact_Icc.exists_bound_of_continuousOn hcont with ⟨M_b, hMb⟩
      exact (integrableOn_const (C := M_b) (hs := (P.toCrossingPair.measure_Icc_lt_top 0 pCrit).ne)).mono'
        (hcont.aestronglyMeasurable measurableSet_Icc)
        (by filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx; exact hMb x hx)
    have hB_int : IntegrableOn (fun x : ℝ => Real.exp (-(m * B_rate x))) (Set.Icc 0 pCrit) P.ν := by
      have hcont : ContinuousOn (fun x : ℝ => Real.exp (-(m * B_rate x))) (Set.Icc 0 pCrit) :=
        Real.continuous_exp.continuousOn.comp (continuousOn_const.mul B_rate_continuousOn).neg (mapsTo_univ _ _)
      rcases isCompact_Icc.exists_bound_of_continuousOn hcont with ⟨M_b, hMb⟩
      exact (integrableOn_const (C := M_b) (hs := (P.toCrossingPair.measure_Icc_lt_top 0 pCrit).ne)).mono'
        (hcont.aestronglyMeasurable measurableSet_Icc)
        (by filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx; exact hMb x hx)
    have hmono : (∫ x in Set.Icc (0 : ℝ) pCrit, Real.exp (-(m * B_rate x)) ∂P.ν) ≤
        Real.exp ((ε / 3) * m) *
          ∫ x in Set.Icc (0 : ℝ) pCrit, Real.exp (-(m * (Real.log C_fin + B_rate (x / C_fin)))) ∂P.ν := by
      rw [← integral_const_mul]
      refine setIntegral_mono_on hB_int (hB_int_C.const_mul _) measurableSet_Icc fun x hx => ?_
      rw [← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have hxC_le : x / C_fin ≤ x := div_le_self hx.1 hCfin_gt1.le
      have hBle : B_rate (x / C_fin) ≤ B_rate x :=
        B_rate_strictMono.monotoneOn ⟨div_nonneg hx.1 (by linarith), hxC_le.trans hx.2⟩ hx hxC_le
      have hlogC : Real.log C_fin = ε / 3 := Real.log_exp (ε / 3)
      rw [hlogC]
      have := mul_le_mul_of_nonneg_left hBle hm_pos.le
      linarith
    have hsmall2 : C_f * Real.sqrt m ≤ (1 / 2) * Real.exp ((ε / 3) * m) := by
      have h := hM₂ m hm_2
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h
      have hsqrt_le : Real.sqrt m ≤ m := by rw [Real.sqrt_le_left hm_pos.le]; nlinarith
      have h1 : C_f * Real.sqrt m * Real.exp (-((ε / 3) * m)) ≤ 1 / 2 := by
        calc C_f * Real.sqrt m * Real.exp (-((ε / 3) * m))
            ≤ C_f * (m * Real.exp (-((ε / 3) * m))) := by
              rw [mul_assoc]
              exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsqrt_le (Real.exp_pos _).le) hCf.le
          _ ≤ 1 / 2 := h.le
      have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos ((ε / 3) * m)).le
      rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one] at h2
      exact h2
    calc (∫ x in Set.Icc (0 : ℝ) pCrit, Real.exp (-(m * B_rate x)) ∂P.ν)
        ≤ Real.exp ((ε / 3) * m) * (C_f * Real.sqrt m * (1 + H_m P pCrit)) :=
          hmono.trans (mul_le_mul_of_nonneg_left hboot (Real.exp_pos _).le)
      _ ≤ Real.exp ((ε / 3) * m) * (((1 / 2) * Real.exp ((ε / 3) * m)) * ((1 / 2) * Real.exp ((ε / 3) * m))) := by
          refine mul_le_mul_of_nonneg_left
            (mul_le_mul hsmall2 hH_p_ub (by linarith [H_m_nonneg P pCrit_pos.le]) (by positivity))
            (Real.exp_pos _).le
      _ = (1 / 4) * (Real.exp ((ε / 3) * m) * Real.exp ((ε / 3) * m) * Real.exp ((ε / 3) * m)) := by ring
      _ = (1 / 4) * Real.exp (ε * m) := by rw [← Real.exp_add, ← Real.exp_add]; congr 2; ring
      _ ≤ (1 / 2) * Real.exp (ε * m) := by linarith [Real.exp_pos (ε * m)]
  -- Combine Bound 1 (`H_m P pCrit ≤ (1/2) exp(ε m)`) and Bound 2!
  have hH_le_half : (∫ x in Set.Icc pCrit 1, (Real.exp 1 * x) ^ (-m) ∂P.ν) ≤ (1 / 2) * Real.exp (ε * m) := by
    have hexp_le : Real.exp ((ε / 3) * m) ≤ Real.exp (ε * m) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) hm_pos.le)
    change H_m P pCrit ≤ _
    linarith only [hH_p_ub, hexp_le]
  exact (add_le_add hB_ub hH_le_half).trans_eq (by ring)

end HermiteBeyondPiSq


