module

public import HermiteBeyondPiSqLean.CrossingPair
public import Mathlib.Algebra.Module.ZLattice.Summable
public import Mathlib.LinearAlgebra.BilinearForm.DualLattice
public import Mathlib.Analysis.Fourier.AddCircleMulti
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
public import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

@[expose] public section

/-!
# Multidimensional Lattice Geometry & Poisson Summation

Establishes:
1. Full-rank lattice geometry in `Euc n = EuclideanSpace ℝ (Fin n)`:
   `ℤ`-basis extraction, dual lattice `dualLattice L`, `dualLattice_isFullRank`,
   `dualLattice_dualLattice`, `covol_pos`, `covol_dualLattice`, scaling `scaleLattice`,
   and shortest-vector attainment `exists_shortest_vector` / `lambda1_pos`.
2. Multidimensional Poisson summation on `ℤ^n` (`std_poisson_summation`) via
   `UnitAddTorus.hasSum_mFourier_series_apply_of_summable`, and its pullback to arbitrary
   full-rank lattices (`lattice_poisson_summation`).
3. Complex shifted/modulated Gaussian Fourier transform & lattice Poisson summation
   (`lattice_gaussian_poisson`), yielding all five Poisson identities used in the paper:
   - `lattice_crossingPair` (Section 1: lattice theta crossing pair)
   - `periodic_crossingPair` (Section 1, eqs. (3)–(4): periodic point-set crossing pair)
   - `ce_periodic_density_bound` (Section 9: Cohn–Elkies summation inequality)
   - `lattice_two_point_identity` (Section 11.1, eq. (53): signed two-point identity)
   - `lattice_shifted_dual_theta_le` (Section 11.2, eq. (56): shifted dual theta bound)
-/

noncomputable section

open Set Filter MeasureTheory Topology Complex Function
open scoped Real RealInnerProductSpace FourierTransform Matrix

namespace HermiteBeyondPiSq

/-! ### 1. Full-Rank Lattice Basis, Dual Lattice, Covolume, and Shortest Vector -/

/-- Canonical embedding `(Fin n → ℝ) → Euc n`. -/
abbrev toEuc {n : ℕ} (x : Fin n → ℝ) : Euc n := WithLp.toLp 2 x

/-- Canonical integer-grid vector in `Euc n`. -/
def intVec {n : ℕ} (k : Fin n → ℤ) : Euc n := WithLp.toLp 2 (fun i => (k i : ℝ))

/-- The standard real inner product as a symmetric nondegenerate bilinear form on `Euc n`. -/
def innerBilin (n : ℕ) : LinearMap.BilinForm ℝ (Euc n) := innerₗ (Euc n)

lemma innerBilin_apply {n : ℕ} (x y : Euc n) : innerBilin n x y = ⟪x, y⟫ := rfl

lemma innerBilin_isSymm (n : ℕ) : (innerBilin n).IsSymm :=
  ⟨fun x y => real_inner_comm y x⟩

lemma innerBilin_nondegenerate (n : ℕ) : (innerBilin n).Nondegenerate :=
  ⟨fun x hx => inner_self_eq_zero.mp (hx x), fun y hy => inner_self_eq_zero.mp (hy y)⟩

lemma dualLattice_eq_dualSubmodule {n : ℕ} (L : Submodule ℤ (Euc n)) :
    dualLattice L = (innerBilin n).dualSubmodule L := by
  ext w
  simp only [dualLattice, Submodule.mem_mk, AddSubmonoid.mem_mk, AddSubsemigroup.mem_mk,
    Set.mem_ofPred_eq, LinearMap.BilinForm.mem_dualSubmodule, Submodule.mem_one, innerBilin_apply]
  constructor
  · intro hw v hv
    rcases hw v hv with ⟨k, hk⟩
    exact ⟨k, hk.symm⟩
  · intro hw v hv
    rcases hw v hv with ⟨k, hk⟩
    exact ⟨k, hk.symm⟩

/-- Extract a `Fin n`-indexed `ℤ`-basis of any full-rank lattice `L ⊂ Euc n`. -/
def latticeBasis {n : ℕ} {L : Submodule ℤ (Euc n)} (hL : IsFullRankLattice L) :
    Module.Basis (Fin n) ℤ L := by
  haveI : DiscreteTopology L := hL.1
  haveI : IsZLattice ℝ L := hL.2
  haveI : Module.Free ℤ L := ZLattice.module_free ℝ L
  haveI : Module.Finite ℤ L := ZLattice.module_finite ℝ L
  let b0 := Module.Free.chooseBasis ℤ L
  have hcard : Fintype.card (Module.Free.ChooseBasisIndex ℤ L) = n := by
    rw [← Module.finrank_eq_card_chooseBasisIndex, ZLattice.rank ℝ L, finrank_euclideanSpace_fin]
  exact b0.reindex (Fintype.equivFinOfCardEq hcard)

/-- The corresponding `ℝ`-basis of `Euc n` formed by a `ℤ`-basis of `L`. -/
def latticeRealBasis {n : ℕ} {L : Submodule ℤ (Euc n)} (hL : IsFullRankLattice L) :
    Module.Basis (Fin n) ℝ (Euc n) :=
  letI : DiscreteTopology L := hL.1
  letI : IsZLattice ℝ L := hL.2
  Module.Basis.ofZLatticeBasis ℝ L (latticeBasis hL)

lemma latticeRealBasis_apply {n : ℕ} {L : Submodule ℤ (Euc n)} (hL : IsFullRankLattice L)
    (i : Fin n) : latticeRealBasis hL i = ((latticeBasis hL i : L) : Euc n) := by
  let : DiscreteTopology L := hL.1
  let : IsZLattice ℝ L := hL.2
  exact Module.Basis.ofZLatticeBasis_apply ℝ L (latticeBasis hL) i

lemma span_latticeRealBasis_eq {n : ℕ} {L : Submodule ℤ (Euc n)} (hL : IsFullRankLattice L) :
    Submodule.span ℤ (Set.range (latticeRealBasis hL)) = L := by
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    rw [latticeRealBasis_apply]
    exact (latticeBasis hL i).2
  · intro x hx
    let b := latticeBasis hL
    have hx_eq : (⟨x, hx⟩ : L) = ∑ i : Fin n, (b.repr ⟨x, hx⟩ i) • b i :=
      (b.sum_repr ⟨x, hx⟩).symm
    have hx_val : x = ∑ i : Fin n, (b.repr ⟨x, hx⟩ i) • latticeRealBasis hL i := by
      have hsub := congrArg Subtype.val hx_eq
      simp only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul] at hsub
      simpa only [latticeRealBasis_apply] using hsub
    rw [hx_val]
    exact Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

/-- The dual `ℝ`-basis of `Euc n` with respect to the Euclidean inner product. -/
def dualRealBasis {n : ℕ} {L : Submodule ℤ (Euc n)} (hL : IsFullRankLattice L) :
    Module.Basis (Fin n) ℝ (Euc n) :=
  (innerBilin n).dualBasis (innerBilin_nondegenerate n) (latticeRealBasis hL)

lemma inner_dualRealBasis_latticeRealBasis {n : ℕ} {L : Submodule ℤ (Euc n)}
    (hL : IsFullRankLattice L) (i j : Fin n) :
    ⟪dualRealBasis hL i, latticeRealBasis hL j⟫ = if j = i then 1 else 0 :=
  (innerBilin n).apply_dualBasis_left (innerBilin_nondegenerate n) (latticeRealBasis hL) i j

lemma inner_latticeRealBasis_dualRealBasis {n : ℕ} {L : Submodule ℤ (Euc n)}
    (hL : IsFullRankLattice L) (i j : Fin n) :
    ⟪latticeRealBasis hL i, dualRealBasis hL j⟫ = if i = j then 1 else 0 := by
  rw [real_inner_comm, inner_dualRealBasis_latticeRealBasis]

lemma dualLattice_eq_span_dualRealBasis {n : ℕ} {L : Submodule ℤ (Euc n)}
    (hL : IsFullRankLattice L) :
    dualLattice L = Submodule.span ℤ (Set.range (dualRealBasis hL)) := by
  conv_lhs => rw [dualLattice_eq_dualSubmodule, ← span_latticeRealBasis_eq hL]
  exact LinearMap.BilinForm.dualSubmodule_span_of_basis (innerBilin n) (innerBilin_nondegenerate n)
    (latticeRealBasis hL)

/-- The dual lattice `L*` of a full-rank lattice `L` is full-rank. -/
lemma dualLattice_isFullRank {n : ℕ} {L : Submodule ℤ (Euc n)} (hL : IsFullRankLattice L) :
    IsFullRankLattice (dualLattice L) := by
  rw [dualLattice_eq_span_dualRealBasis hL]
  exact ⟨inferInstance, inferInstance⟩

/-- Double duality `(L*)* = L` for every full-rank lattice. -/
lemma dualLattice_dualLattice {n : ℕ} {L : Submodule ℤ (Euc n)} (hL : IsFullRankLattice L) :
    dualLattice (dualLattice L) = L := by
  rw [dualLattice_eq_dualSubmodule, dualLattice_eq_span_dualRealBasis hL,
    LinearMap.BilinForm.dualSubmodule_span_of_basis (innerBilin n) (innerBilin_nondegenerate n)
      (dualRealBasis hL)]
  have hdd : (innerBilin n).dualBasis (innerBilin_nondegenerate n) (dualRealBasis hL) =
      latticeRealBasis hL :=
    (innerBilin n).dualBasis_dualBasis (innerBilin_nondegenerate n) (innerBilin_isSymm n)
      (latticeRealBasis hL)
  rw [hdd, span_latticeRealBasis_eq hL]

/-- Standard orthonormal basis of `Euc n` as an `ℝ`-basis. -/
abbrev stdBasis (n : ℕ) : Module.Basis (Fin n) ℝ (Euc n) :=
  (EuclideanSpace.basisFun (Fin n) ℝ).toBasis

lemma stdBasis_repr_apply {n : ℕ} (x : Euc n) (i : Fin n) :
    (stdBasis n).repr x i = x i := by
  simp [stdBasis, EuclideanSpace.basisFun_repr]

lemma volume_real_fundamentalDomain_stdBasis (n : ℕ) :
    volume.real (ZSpan.fundamentalDomain (stdBasis n)) = 1 := by
  have hset : ZSpan.fundamentalDomain (stdBasis n) =
      (@WithLp.ofLp 2 (Fin n → ℝ)) ⁻¹' Set.univ.pi (fun _ : Fin n => Set.Ico (0 : ℝ) 1) := by
    ext x
    simp [ZSpan.mem_fundamentalDomain]
  rw [hset, (PiLp.volume_preserving_ofLp (Fin n)).measureReal_preimage
    (MeasurableSet.univ_pi fun _ => measurableSet_Ico).nullMeasurableSet]
  rw [Measure.real, MeasureTheory.volume_pi_pi]
  simp [Real.volume_Ico]

lemma covol_pos {n : ℕ} {L : Submodule ℤ (Euc n)} (hL : IsFullRankLattice L) :
    0 < covol L := by
  have : DiscreteTopology L := hL.1
  have : IsZLattice ℝ L := hL.2
  exact ZLattice.covolume_pos L volume

/-- Linear equivalence sending the standard basis `stdBasis n` to `latticeRealBasis hL`. -/
def latticeLinEquiv {n : ℕ} {L : Submodule ℤ (Euc n)} (hL : IsFullRankLattice L) :
    Euc n ≃ₗ[ℝ] Euc n :=
  (stdBasis n).equiv (latticeRealBasis hL) (Equiv.refl (Fin n))

/-- Continuous linear equivalence sending `stdBasis n` to `latticeRealBasis hL`. -/
def latticeCLE {n : ℕ} {L : Submodule ℤ (Euc n)} (hL : IsFullRankLattice L) :
    Euc n ≃L[ℝ] Euc n :=
  (latticeLinEquiv hL).toContinuousLinearEquiv

/-- Linear equivalence sending `stdBasis n` to `dualRealBasis hL`. -/
def dualLinEquiv {n : ℕ} {L : Submodule ℤ (Euc n)} (hL : IsFullRankLattice L) :
    Euc n ≃ₗ[ℝ] Euc n :=
  (stdBasis n).equiv (dualRealBasis hL) (Equiv.refl (Fin n))

/-- Continuous linear equivalence sending `stdBasis n` to `dualRealBasis hL`. -/
def dualCLE {n : ℕ} {L : Submodule ℤ (Euc n)} (hL : IsFullRankLattice L) :
    Euc n ≃L[ℝ] Euc n :=
  (dualLinEquiv hL).toContinuousLinearEquiv

lemma latticeCLE_apply_stdBasis {n : ℕ} {L : Submodule ℤ (Euc n)} (hL : IsFullRankLattice L)
    (i : Fin n) : latticeCLE hL (stdBasis n i) = latticeRealBasis hL i := by
  change ((stdBasis n).equiv (latticeRealBasis hL) (Equiv.refl (Fin n))) (stdBasis n i) = _
  rw [Module.Basis.equiv_apply, Equiv.refl_apply]

lemma dualCLE_apply_stdBasis {n : ℕ} {L : Submodule ℤ (Euc n)} (hL : IsFullRankLattice L)
    (i : Fin n) : dualCLE hL (stdBasis n i) = dualRealBasis hL i := by
  change ((stdBasis n).equiv (dualRealBasis hL) (Equiv.refl (Fin n))) (stdBasis n i) = _
  rw [Module.Basis.equiv_apply, Equiv.refl_apply]

lemma inner_latticeCLE_dualCLE {n : ℕ} {L : Submodule ℤ (Euc n)} (hL : IsFullRankLattice L)
    (x y : Euc n) : ⟪latticeCLE hL x, dualCLE hL y⟫ = ⟪x, y⟫ := by
  have hx : x = ∑ i : Fin n, (x i) • stdBasis n i := by
    have := ((stdBasis n).sum_repr x).symm
    simpa [stdBasis_repr_apply] using this
  have hy : y = ∑ j : Fin n, (y j) • stdBasis n j := by
    have := ((stdBasis n).sum_repr y).symm
    simpa [stdBasis_repr_apply] using this
  conv_lhs => rw [hx, hy]
  simp only [map_sum, map_smul, latticeCLE_apply_stdBasis, dualCLE_apply_stdBasis,
    sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right,
    inner_latticeRealBasis_dualRealBasis, mul_ite, mul_one, mul_zero]
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [mul_comm]

lemma basis_det_eq_linearMap_det {n : ℕ} (b : Module.Basis (Fin n) ℝ (Euc n)) :
    (stdBasis n).det b =
      LinearMap.det (((stdBasis n).equiv b (Equiv.refl (Fin n)) : Euc n ≃ₗ[ℝ] Euc n) :
        Euc n →ₗ[ℝ] Euc n) := by
  rw [(stdBasis n).det_apply, ← LinearMap.det_toMatrix (stdBasis n)]
  congr 1
  ext i j
  simp only [Module.Basis.toMatrix_apply, LinearMap.toMatrix_apply, LinearEquiv.coe_coe,
    Module.Basis.equiv_apply, Equiv.refl_apply]

lemma covol_eq_abs_det_latticeCLE {n : ℕ} {L : Submodule ℤ (Euc n)} (hL : IsFullRankLattice L) :
    covol L = |LinearMap.det ((latticeCLE hL : Euc n ≃L[ℝ] Euc n) : Euc n →ₗ[ℝ] Euc n)| := by
  have : DiscreteTopology L := hL.1
  have : IsZLattice ℝ L := hL.2
  have h1 := ZLattice.covolume_eq_det_mul_measureReal L volume (latticeBasis hL) (stdBasis n)
  rw [volume_real_fundamentalDomain_stdBasis, mul_one] at h1
  unfold covol
  rw [h1]
  congr 1
  have hfn : (((↑) : L → Euc n) ∘ ⇑(latticeBasis hL)) = ⇑(latticeRealBasis hL) := by
    funext i; exact (latticeRealBasis_apply hL i).symm
  rw [hfn, basis_det_eq_linearMap_det (latticeRealBasis hL)]
  rfl

lemma covol_eq_abs_det_span {n : ℕ} (b : Module.Basis (Fin n) ℝ (Euc n)) :
    covol (Submodule.span ℤ (Set.range b)) =
      |LinearMap.det (((stdBasis n).equiv b (Equiv.refl (Fin n)) : Euc n ≃ₗ[ℝ] Euc n) :
        Euc n →ₗ[ℝ] Euc n)| := by
  unfold covol
  rw [ZLattice.covolume_eq_measure_fundamentalDomain _ volume (ZSpan.isAddFundamentalDomain b volume),
    ZSpan.measureReal_fundamentalDomain b volume (stdBasis n),
    volume_real_fundamentalDomain_stdBasis, mul_one, basis_det_eq_linearMap_det b]

lemma det_latticeCLE_mul_det_dualCLE {n : ℕ} {L : Submodule ℤ (Euc n)} (hL : IsFullRankLattice L) :
    LinearMap.det ((latticeCLE hL : Euc n ≃L[ℝ] Euc n) : Euc n →ₗ[ℝ] Euc n) *
      LinearMap.det ((dualCLE hL : Euc n ≃L[ℝ] Euc n) : Euc n →ₗ[ℝ] Euc n) = 1 := by
  let b₀ := stdBasis n
  let M₁ := LinearMap.toMatrix b₀ b₀ ((latticeCLE hL : Euc n ≃L[ℝ] Euc n) : Euc n →ₗ[ℝ] Euc n)
  let M₂ := LinearMap.toMatrix b₀ b₀ ((dualCLE hL : Euc n ≃L[ℝ] Euc n) : Euc n →ₗ[ℝ] Euc n)
  have hprod : M₁ᵀ * M₂ = 1 := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, M₁, M₂,
      LinearMap.toMatrix_apply, b₀, stdBasis_repr_apply]
    have hL_i : ((latticeCLE hL : Euc n ≃L[ℝ] Euc n) : Euc n →ₗ[ℝ] Euc n) (stdBasis n i) =
        latticeRealBasis hL i := latticeCLE_apply_stdBasis hL i
    have hD_j : ((dualCLE hL : Euc n ≃L[ℝ] Euc n) : Euc n →ₗ[ℝ] Euc n) (stdBasis n j) =
        dualRealBasis hL j := dualCLE_apply_stdBasis hL j
    rw [hL_i, hD_j]
    have hinner : ∑ k : Fin n, latticeRealBasis hL i k * dualRealBasis hL j k =
        ⟪latticeRealBasis hL i, dualRealBasis hL j⟫ := by
      rw [PiLp.inner_apply]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp [mul_comm]
    rw [hinner, inner_latticeRealBasis_dualRealBasis]
  have hdet : M₁.det * M₂.det = 1 := by
    have := congrArg Matrix.det hprod
    rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at this
    exact this
  simpa [M₁, M₂, LinearMap.det_toMatrix] using hdet

/-- Covolume duality: `covol(L*) = covol(L)⁻¹`. -/
lemma covol_dualLattice {n : ℕ} {L : Submodule ℤ (Euc n)} (hL : IsFullRankLattice L) :
    covol (dualLattice L) = (covol L)⁻¹ := by
  rw [dualLattice_eq_span_dualRealBasis hL, covol_eq_abs_det_span (dualRealBasis hL),
    covol_eq_abs_det_latticeCLE hL]
  have hprod := det_latticeCLE_mul_det_dualCLE hL
  have h1 : |LinearMap.det ((latticeCLE hL : Euc n ≃L[ℝ] Euc n) : Euc n →ₗ[ℝ] Euc n)| *
      |LinearMap.det ((dualCLE hL : Euc n ≃L[ℝ] Euc n) : Euc n →ₗ[ℝ] Euc n)| = 1 := by
    rw [← abs_mul, hprod, abs_one]
  exact eq_inv_of_mul_eq_one_right h1

lemma intVec_eq_sum {n : ℕ} (k : Fin n → ℤ) :
    intVec k = ∑ i : Fin n, (k i : ℝ) • stdBasis n i := by
  have h := ((stdBasis n).sum_repr (intVec k)).symm
  simpa [stdBasis_repr_apply, intVec] using h

/-- Integer-coordinate bijection `(Fin n → ℤ) ≃ L` via `latticeCLE hL`. -/
def latticeIntEquiv {n : ℕ} {L : Submodule ℤ (Euc n)} (hL : IsFullRankLattice L) :
    (Fin n → ℤ) ≃ L where
  toFun k := ⟨latticeCLE hL (intVec k), by
    rw [intVec_eq_sum, map_sum]
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [map_smul, latticeCLE_apply_stdBasis, latticeRealBasis_apply, Int.cast_smul_eq_zsmul ℝ]
    exact Submodule.smul_mem _ _ (latticeBasis hL i).2⟩
  invFun v := fun i => (latticeBasis hL).repr v i
  left_inv k := by
    ext i
    have hmem : latticeCLE hL (intVec k) =
        ((∑ j : Fin n, k j • latticeBasis hL j : L) : Euc n) := by
      rw [intVec_eq_sum, map_sum, AddSubmonoidClass.coe_finsetSum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_smul, latticeCLE_apply_stdBasis, latticeRealBasis_apply, SetLike.val_smul,
        Int.cast_smul_eq_zsmul ℝ]
    have hsub : (⟨latticeCLE hL (intVec k), by
        rw [hmem]; exact (∑ j : Fin n, k j • latticeBasis hL j).2⟩ : L) =
        ∑ j : Fin n, k j • latticeBasis hL j := Subtype.ext hmem
    change (latticeBasis hL).repr ⟨latticeCLE hL (intVec k), _⟩ i = k i
    rw [hsub, map_sum]
    simp [Module.Basis.repr_self, Finsupp.single_apply]
  right_inv v := by
    apply Subtype.ext
    change latticeCLE hL (intVec (fun i => (latticeBasis hL).repr v i)) = (v : Euc n)
    rw [intVec_eq_sum, map_sum]
    have hv : (v : Euc n) = ∑ i : Fin n, (((latticeBasis hL).repr v i : ℤ) : ℝ) • latticeRealBasis hL i := by
      have h1 := congrArg Subtype.val ((latticeBasis hL).sum_repr v).symm
      rw [AddSubmonoidClass.coe_finsetSum] at h1
      rw [h1]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [SetLike.val_smul, latticeRealBasis_apply, Int.cast_smul_eq_zsmul ℝ]
    rw [hv]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, latticeCLE_apply_stdBasis]

@[simp]
lemma latticeIntEquiv_coe {n : ℕ} {L : Submodule ℤ (Euc n)} (hL : IsFullRankLattice L)
    (k : Fin n → ℤ) : ((latticeIntEquiv hL k : L) : Euc n) = latticeCLE hL (intVec k) := rfl

lemma lattice_countable {n : ℕ} {L : Submodule ℤ (Euc n)} (hL : IsFullRankLattice L) :
    Countable L := (Equiv.countable_iff (latticeIntEquiv hL)).mp inferInstance

/-- Integer-coordinate bijection `(Fin n → ℤ) ≃ dualLattice L` via `dualCLE hL`. -/
def dualIntEquiv {n : ℕ} {L : Submodule ℤ (Euc n)} (hL : IsFullRankLattice L) :
    (Fin n → ℤ) ≃ dualLattice L where
  toFun m := ⟨dualCLE hL (intVec m), by
    rw [dualLattice_eq_span_dualRealBasis hL, intVec_eq_sum, map_sum]
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [map_smul, dualCLE_apply_stdBasis, Int.cast_smul_eq_zsmul ℝ]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)⟩
  invFun w := fun i => (w.2 (latticeRealBasis hL i) (by
    rw [latticeRealBasis_apply]; exact (latticeBasis hL i).2)).choose
  left_inv m := by
    ext i
    have hval : ⟪dualCLE hL (intVec m), latticeRealBasis hL i⟫ = (m i : ℝ) := by
      rw [real_inner_comm, ← latticeCLE_apply_stdBasis hL i, inner_latticeCLE_dualCLE]
      simp [stdBasis, EuclideanSpace.basisFun_apply, PiLp.inner_apply, intVec]
    have hmem_m : dualCLE hL (intVec m) ∈ dualLattice L := by
      rw [dualLattice_eq_span_dualRealBasis hL, intVec_eq_sum, map_sum]
      refine Submodule.sum_mem _ fun j _ => ?_
      rw [map_smul, dualCLE_apply_stdBasis, Int.cast_smul_eq_zsmul ℝ]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
    have hch := (hmem_m (latticeRealBasis hL i)
      (by rw [latticeRealBasis_apply]; exact (latticeBasis hL i).2)).choose_spec
    exact Int.cast_injective (hch.symm.trans hval)
  right_inv w := by
    apply Subtype.ext
    change dualCLE hL (intVec (fun i => (w.2 (latticeRealBasis hL i)
      (by rw [latticeRealBasis_apply]; exact (latticeBasis hL i).2)).choose)) = w.1
    rw [intVec_eq_sum, map_sum]
    conv_rhs => rw [← (dualRealBasis hL).sum_repr w.1]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, dualCLE_apply_stdBasis]
    congr 1
    have hrep : (dualRealBasis hL).repr w.1 i = ⟪w.1, latticeRealBasis hL i⟫ :=
      (innerBilin n).dualBasis_repr_apply (innerBilin_nondegenerate n) (latticeRealBasis hL) w.1 i
    rw [hrep]
    exact (w.2 (latticeRealBasis hL i)
      (by rw [latticeRealBasis_apply]; exact (latticeBasis hL i).2)).choose_spec.symm

@[simp]
lemma dualIntEquiv_coe {n : ℕ} {L : Submodule ℤ (Euc n)} (hL : IsFullRankLattice L)
    (m : Fin n → ℤ) : ((dualIntEquiv hL m : dualLattice L) : Euc n) = dualCLE hL (intVec m) := rfl

lemma dualLattice_countable {n : ℕ} {L : Submodule ℤ (Euc n)} (hL : IsFullRankLattice L) :
    Countable (dualLattice L) := (Equiv.countable_iff (dualIntEquiv hL)).mp inferInstance

/-- Lattice scaling `c • L`. -/
def scaleLattice {n : ℕ} (c : ℝ) (L : Submodule ℤ (Euc n)) : Submodule ℤ (Euc n) :=
  L.map ((c • (LinearMap.id : Euc n →ₗ[ℝ] Euc n)).restrictScalars ℤ)

lemma mem_scaleLattice_iff {n : ℕ} {c : ℝ} {L : Submodule ℤ (Euc n)} (hc : c ≠ 0) (v : Euc n) :
    v ∈ scaleLattice c L ↔ c⁻¹ • v ∈ L := by
  simp only [scaleLattice, Submodule.mem_map, LinearMap.coe_restrictScalars, LinearMap.smul_apply,
    LinearMap.id_apply]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rwa [inv_smul_smul₀ hc]
  · intro hx
    exact ⟨c⁻¹ • v, hx, smul_inv_smul₀ hc v⟩

lemma scaleLattice_eq_span {n : ℕ} {c : ℝ} {L : Submodule ℤ (Euc n)} (hL : IsFullRankLattice L)
    (hc : c ≠ 0) :
    scaleLattice c L =
      Submodule.span ℤ (Set.range ((latticeRealBasis hL).unitsSMul (fun _ => Units.mk0 c hc))) := by
  conv_lhs => rw [← span_latticeRealBasis_eq hL]
  simp only [scaleLattice, Submodule.map_span, LinearMap.coe_restrictScalars]
  congr 1
  ext x
  simp [Module.Basis.unitsSMul_apply]

lemma scaleLattice_isFullRank {n : ℕ} {c : ℝ} {L : Submodule ℤ (Euc n)}
    (hL : IsFullRankLattice L) (hc : c ≠ 0) :
    IsFullRankLattice (scaleLattice c L) := by
  rw [scaleLattice_eq_span hL hc]
  exact ⟨inferInstance, inferInstance⟩

lemma covol_scaleLattice {n : ℕ} {c : ℝ} {L : Submodule ℤ (Euc n)}
    (hL : IsFullRankLattice L) (hc : 0 < c) :
    covol (scaleLattice c L) = c ^ n * covol L := by
  rw [scaleLattice_eq_span hL hc.ne', covol_eq_abs_det_span, covol_eq_abs_det_latticeCLE hL]
  let b1 := (latticeRealBasis hL).unitsSMul (fun _ => Units.mk0 c hc.ne')
  have hcomp : (((stdBasis n).equiv b1 (Equiv.refl (Fin n)) : Euc n ≃ₗ[ℝ] Euc n) :
      Euc n →ₗ[ℝ] Euc n) =
      c • ((latticeCLE hL : Euc n ≃L[ℝ] Euc n) : Euc n →ₗ[ℝ] Euc n) := by
    apply (stdBasis n).ext
    intro i
    change ((stdBasis n).equiv b1 (Equiv.refl (Fin n))) (stdBasis n i) =
      c • (latticeCLE hL) (stdBasis n i)
    rw [Module.Basis.equiv_apply, Equiv.refl_apply, latticeCLE_apply_stdBasis]
    simp [b1, Module.Basis.unitsSMul_apply]
  rw [hcomp, LinearMap.det_smul, finrank_euclideanSpace_fin, abs_mul, abs_pow, abs_of_pos hc]

/-- For `n ≥ 1`, every full-rank lattice attains its shortest nonzero vector length `λ₁(L) > 0`. -/
lemma exists_shortest_vector {n : ℕ} (hn : 1 ≤ n) {L : Submodule ℤ (Euc n)}
    (hL : IsFullRankLattice L) :
    ∃ v ∈ L, v ≠ 0 ∧ ‖v‖ = lambda1 L := by
  let b := latticeRealBasis hL
  let v₀ : Euc n := b ⟨0, hn⟩
  have hv₀_mem : v₀ ∈ L := by
    rw [← span_latticeRealBasis_eq hL]; exact Submodule.subset_span ⟨⟨0, hn⟩, rfl⟩
  have hv₀_ne : v₀ ≠ 0 := b.ne_zero ⟨0, hn⟩
  let S : Set (Euc n) := (L : Set (Euc n)) ∩ Metric.closedBall 0 ‖v₀‖
  have hS_fin : S.Finite := by
    have hLspan : (L : Set (Euc n)) = (Submodule.span ℤ (Set.range b) : Set (Euc n)) := by
      rw [span_latticeRealBasis_eq hL]
    have hS_eq : S = Metric.closedBall 0 ‖v₀‖ ∩ (Submodule.span ℤ (Set.range b) : Set (Euc n)) := by
      rw [Set.inter_comm, ← hLspan]
    rw [hS_eq]
    exact ZSpan.setFinite_inter b Metric.isBounded_closedBall
  let S₀ : Set (Euc n) := S \ {0}
  have hS₀_fin : S₀.Finite := hS_fin.sdiff
  have hv₀_S₀ : v₀ ∈ S₀ := ⟨⟨hv₀_mem, mem_closedBall_zero_iff.mpr le_rfl⟩, hv₀_ne⟩
  have hne : hS₀_fin.toFinset.Nonempty := ⟨v₀, hS₀_fin.mem_toFinset.mpr hv₀_S₀⟩
  rcases Finset.exists_min_image hS₀_fin.toFinset (fun v : Euc n => ‖v‖) hne with ⟨v, hv_mem, hv_min⟩
  have hv_S₀ : v ∈ S₀ := hS₀_fin.mem_toFinset.mp hv_mem
  refine ⟨v, hv_S₀.1.1, hv_S₀.2, ?_⟩
  unfold lambda1
  apply le_antisymm
  · refine le_csInf ⟨‖v‖, v, hv_S₀.1.1, hv_S₀.2, rfl⟩ ?_
    rintro r ⟨w, hwL, hw0, rfl⟩
    by_cases hw : ‖w‖ ≤ ‖v₀‖
    · exact hv_min w (hS₀_fin.mem_toFinset.mpr ⟨⟨hwL, by simpa using hw⟩, hw0⟩)
    · push Not at hw
      exact le_trans (hv_min v₀ (hS₀_fin.mem_toFinset.mpr hv₀_S₀)) hw.le
  · exact csInf_le ⟨0, by rintro _ ⟨_, _, _, rfl⟩; exact norm_nonneg _⟩ ⟨v, hv_S₀.1.1, hv_S₀.2, rfl⟩

lemma lambda1_pos {n : ℕ} (hn : 1 ≤ n) {L : Submodule ℤ (Euc n)} (hL : IsFullRankLattice L) :
    0 < lambda1 L := by
  rcases exists_shortest_vector hn hL with ⟨v, _, hv0, hv_eq⟩
  rw [← hv_eq]
  exact norm_pos_iff.mpr hv0

lemma lambda1_le_norm {n : ℕ} {L : Submodule ℤ (Euc n)} {v : Euc n} (hv : v ∈ L) (hv0 : v ≠ 0) :
    lambda1 L ≤ ‖v‖ :=
  csInf_le ⟨0, by rintro _ ⟨_, _, _, rfl⟩; exact norm_nonneg _⟩ ⟨v, hv, hv0, rfl⟩

lemma lambda1_scaleLattice {n : ℕ} (hn : 1 ≤ n) {c : ℝ} {L : Submodule ℤ (Euc n)}
    (hL : IsFullRankLattice L) (hc : 0 < c) :
    lambda1 (scaleLattice c L) = c * lambda1 L := by
  rcases exists_shortest_vector hn hL with ⟨v, hvL, hv0, hv_eq⟩
  rcases exists_shortest_vector hn (scaleLattice_isFullRank hL hc.ne') with ⟨w, hwL, hw0, hw_eq⟩
  apply le_antisymm
  · rw [← hv_eq]
    have hcv : c • v ∈ scaleLattice c L := by
      rw [mem_scaleLattice_iff hc.ne', inv_smul_smul₀ hc.ne']; exact hvL
    have hcv0 : c • v ≠ 0 := smul_ne_zero hc.ne' hv0
    calc lambda1 (scaleLattice c L) ≤ ‖c • v‖ := lambda1_le_norm hcv hcv0
      _ = c * ‖v‖ := by rw [norm_smul, Real.norm_of_nonneg hc.le]
  · rw [← hw_eq]
    have hwinv : c⁻¹ • w ∈ L := (mem_scaleLattice_iff hc.ne' w).mp hwL
    have hwinv0 : c⁻¹ • w ≠ 0 := smul_ne_zero (inv_ne_zero hc.ne') hw0
    have hle := lambda1_le_norm hwinv hwinv0
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hc.le)] at hle
    calc c * lambda1 L ≤ c * (c⁻¹ * ‖w‖) := mul_le_mul_of_nonneg_left hle hc.le
      _ = ‖w‖ := by field_simp [hc.ne']

/-- Cubic integer lattice `ℤ^n` inside `Euc n`. -/
def stdLattice (n : ℕ) : Submodule ℤ (Euc n) :=
  Submodule.span ℤ (Set.range (stdBasis n))

lemma stdLattice_isFullRank (n : ℕ) : IsFullRankLattice (stdLattice n) := by
  unfold stdLattice
  exact ⟨inferInstance, inferInstance⟩

lemma stdBasis_coord {n : ℕ} (j i : Fin n) :
    (stdBasis n j) i = if j = i then 1 else 0 := by
  rw [← stdBasis_repr_apply, Module.Basis.repr_self, Finsupp.single_apply]

lemma mem_stdLattice_iff {n : ℕ} (v : Euc n) :
    v ∈ stdLattice n ↔ ∀ i : Fin n, ∃ k : ℤ, v i = (k : ℝ) := by
  constructor
  · intro hv i
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
    · rintro _ ⟨j, rfl⟩
      rw [stdBasis_coord]
      split_ifs
      · exact ⟨1, by simp⟩
      · exact ⟨0, by simp⟩
    · exact ⟨0, by simp⟩
    · rintro x y _ _ ⟨kx, hkx⟩ ⟨ky, hky⟩
      exact ⟨kx + ky, by simp [hkx, hky]⟩
    · rintro a x _ ⟨kx, hkx⟩
      exact ⟨a * kx, by simp [hkx, zsmul_eq_mul]⟩
  · intro hv
    choose k hk using hv
    have hv_eq : v = ∑ i : Fin n, k i • stdBasis n i := by
      ext i
      rw [WithLp.ofLp_sum, Finset.sum_apply, hk i]
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji; simp [hji]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    rw [hv_eq]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

lemma covol_stdLattice (n : ℕ) : covol (stdLattice n) = 1 := by
  rw [stdLattice, covol_eq_abs_det_span (stdBasis n)]
  have h1 : (((stdBasis n).equiv (stdBasis n) (Equiv.refl (Fin n)) : Euc n ≃ₗ[ℝ] Euc n) :
      Euc n →ₗ[ℝ] Euc n) = LinearMap.id := by
    apply (stdBasis n).ext; intro i; simp
  rw [h1, LinearMap.det_id, abs_one]

lemma lambda1_stdLattice {n : ℕ} (hn : 1 ≤ n) : lambda1 (stdLattice n) = 1 := by
  apply le_antisymm
  · have hmem : stdBasis n ⟨0, hn⟩ ∈ stdLattice n := Submodule.subset_span ⟨⟨0, hn⟩, rfl⟩
    have hne : stdBasis n ⟨0, hn⟩ ≠ 0 := (stdBasis n).ne_zero ⟨0, hn⟩
    have hnorm : ‖stdBasis n ⟨0, hn⟩‖ = 1 := (EuclideanSpace.basisFun (Fin n) ℝ).norm_eq_one ⟨0, hn⟩
    simpa [hnorm] using lambda1_le_norm hmem hne
  · rcases exists_shortest_vector hn (stdLattice_isFullRank n) with ⟨v, hv, hv0, hv_eq⟩
    rw [← hv_eq]
    have hne_coord : ∃ i : Fin n, v i ≠ 0 := by
      by_contra hall; push Not at hall
      exact hv0 (by ext i; exact hall i)
    rcases hne_coord with ⟨i, hi⟩
    rcases (mem_stdLattice_iff v).mp hv i with ⟨k, hk⟩
    have hk0 : k ≠ 0 := by intro h0; apply hi; rw [hk, h0]; simp
    have habs : (1 : ℝ) ≤ |v i| := by
      rw [hk, ← Int.cast_abs]
      exact_mod_cast Int.one_le_abs hk0
    exact habs.trans (PiLp.norm_apply_le v i)

/-- Direct bijection `(Fin n → ℤ) ≃ stdLattice n`. -/
def stdIntEquiv (n : ℕ) : (Fin n → ℤ) ≃ stdLattice n where
  toFun k := ⟨intVec k, (mem_stdLattice_iff _).mpr fun i => ⟨k i, rfl⟩⟩
  invFun v := fun i => ((mem_stdLattice_iff v.1).mp v.2 i).choose
  left_inv k := by
    ext i
    exact Int.cast_injective (((mem_stdLattice_iff (intVec k)).mp
      ((mem_stdLattice_iff _).mpr fun j => ⟨k j, rfl⟩) i).choose_spec.symm)
  right_inv v := by
    apply Subtype.ext
    ext i
    exact (((mem_stdLattice_iff v.1).mp v.2 i).choose_spec).symm

/-! ### 2. Lattice Summability of Polynomial-Decay & Gaussian Functions -/

lemma summable_one_add_norm_rpow_lattice {n : ℕ} {L : Submodule ℤ (Euc n)}
    (hL : IsFullRankLattice L) {η : ℝ} (hη : 0 < η) (a : Euc n) :
    Summable (fun v : L => (1 + ‖(v : Euc n) + a‖) ^ (-(n : ℝ) - η)) := by
  have : DiscreteTopology L := hL.1
  have : IsZLattice ℝ L := hL.2
  have hrank : (Module.finrank ℤ L : ℝ) = (n : ℝ) := by
    rw [ZLattice.rank ℝ L, finrank_euclideanSpace_fin]
  have hr : -(n : ℝ) - η < -(Module.finrank ℤ L : ℝ) := by linarith
  have hbase := ZLattice.summable_norm_sub_rpow L (-(n : ℝ) - η) hr (-a)
  have hsub : ∀ v : L, ‖(v : Euc n) - (-a)‖ = ‖(v : Euc n) + a‖ := fun v => by rw [sub_neg_eq_add]
  refine Summable.of_norm_bounded_eventually hbase ?_
  have hfin : ({v : L | ‖(v : Euc n) + a‖ = 0}).Finite := by
    refine Set.Finite.subset (s := {v : L | (v : Euc n) = -a}) ?_ (fun v hv => by
      simp only [Set.mem_ofPred_eq] at hv ⊢
      exact eq_neg_of_add_eq_zero_left (norm_eq_zero.mp hv))
    exact Set.Finite.preimage (Subtype.val_injective.injOn) (Set.finite_singleton (-a))
  have hne_cofin : ∀ᶠ v : L in cofinite, ‖(v : Euc n) + a‖ ≠ 0 := by
    rw [Filter.eventually_cofinite]
    simpa only [not_not] using hfin
  filter_upwards [hne_cofin] with v hv
  have hpos : 0 < ‖(v : Euc n) + a‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hv)
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _), hsub v]
  exact Real.rpow_le_rpow_of_nonpos hpos (by linarith) (by linarith)

lemma summable_one_add_norm_rpow_int {n : ℕ} {η : ℝ} (hη : 0 < η) :
    Summable (fun k : Fin n → ℤ => (1 + ‖intVec k‖) ^ (-(n : ℝ) - η)) := by
  have hsum := summable_one_add_norm_rpow_lattice (stdLattice_isFullRank n) hη 0
  have hcomp := hsum.comp_injective (stdIntEquiv n).injective
  simpa [Function.comp_def, stdIntEquiv] using hcomp

lemma exp_neg_mul_sq_le_rpow {c s : ℝ} (hc : 0 < c) (hs : 0 ≤ s) :
    ∃ C : ℝ, 0 < C ∧ ∀ r : ℝ, 0 ≤ r → Real.exp (-c * r ^ 2) ≤ C * (1 + r) ^ (-s) := by
  let K : ℕ := Nat.ceil s
  have hsK : s ≤ (K : ℝ) := Nat.le_ceil s
  let C : ℝ := max ((2 : ℝ) ^ s) ((K.factorial : ℝ) * c ^ (-(K : ℝ)) * (2 : ℝ) ^ s)
  have hC : 0 < C := lt_of_lt_of_le (Real.rpow_pos_of_pos two_pos s) (le_max_left _ _)
  refine ⟨C, hC, fun r hr => ?_⟩
  by_cases hr1 : r ≤ 1
  · have h1 : (2 : ℝ) ^ (-s) ≤ (1 + r) ^ (-s) :=
      Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) (by linarith)
    calc Real.exp (-c * r ^ 2) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg r])
      _ = (2 : ℝ) ^ s * (2 : ℝ) ^ (-s) := by rw [← Real.rpow_add two_pos, add_neg_cancel, Real.rpow_zero]
      _ ≤ (2 : ℝ) ^ s * (1 + r) ^ (-s) := mul_le_mul_of_nonneg_left h1 (Real.rpow_pos_of_pos two_pos s).le
      _ ≤ C * (1 + r) ^ (-s) := mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (by linarith) _)
  · push Not at hr1
    have hpow : (c * r ^ 2) ^ K / (K.factorial : ℝ) ≤ Real.exp (c * r ^ 2) :=
      Real.pow_div_factorial_le_exp (c * r ^ 2) (by positivity) K
    have hK_le : r ^ K ≤ (r ^ 2) ^ K := by
      refine pow_le_pow_left₀ hr (by nlinarith) K
    have hexp_ge : c ^ K * r ^ K / (K.factorial : ℝ) ≤ Real.exp (c * r ^ 2) := by
      refine le_trans ?_ hpow
      rw [mul_pow]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hK_le (pow_nonneg hc.le K)) (by positivity)
    have hr_pos : 0 < r := lt_trans zero_lt_one hr1
    have hexp_le : Real.exp (-c * r ^ 2) ≤ (K.factorial : ℝ) * c ^ (-(K : ℝ)) * r ^ (-(K : ℝ)) := by
      rw [neg_mul, Real.exp_neg]
      have hpos_lhs : 0 < c ^ K * r ^ K / (K.factorial : ℝ) := by positivity
      have hinv := inv_anti₀ hpos_lhs hexp_ge
      refine hinv.trans_eq ?_
      rw [Real.rpow_neg hc.le, Real.rpow_neg hr_pos.le, Real.rpow_natCast, Real.rpow_natCast]
      field_simp [hc.ne', hr_pos.ne', (Nat.factorial_pos K).ne']
    have hr_rpow : r ^ (-(K : ℝ)) ≤ r ^ (-s) :=
      Real.rpow_le_rpow_of_exponent_le hr1.le (by linarith)
    have h2r : r ^ (-s) ≤ (2 : ℝ) ^ s * (1 + r) ^ (-s) := by
      have h1r : (1 + r) ^ (-s) ≥ (2 * r) ^ (-s) :=
        Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) (by linarith)
      rw [Real.mul_rpow two_pos.le hr_pos.le] at h1r
      have hmul := mul_le_mul_of_nonneg_left h1r (Real.rpow_pos_of_pos two_pos s).le
      rw [← mul_assoc, ← Real.rpow_add two_pos, add_neg_cancel, Real.rpow_zero, one_mul] at hmul
      exact hmul
    calc Real.exp (-c * r ^ 2)
        ≤ (K.factorial : ℝ) * c ^ (-(K : ℝ)) * r ^ (-(K : ℝ)) := hexp_le
      _ ≤ (K.factorial : ℝ) * c ^ (-(K : ℝ)) * r ^ (-s) :=
          mul_le_mul_of_nonneg_left hr_rpow (by positivity)
      _ ≤ (K.factorial : ℝ) * c ^ (-(K : ℝ)) * ((2 : ℝ) ^ s * (1 + r) ^ (-s)) :=
          mul_le_mul_of_nonneg_left h2r (by positivity)
      _ = ((K.factorial : ℝ) * c ^ (-(K : ℝ)) * (2 : ℝ) ^ s) * (1 + r) ^ (-s) := by ring
      _ ≤ C * (1 + r) ^ (-s) := mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg (by linarith) _)

lemma summable_exp_neg_mul_norm_sq_lattice {n : ℕ} {L : Submodule ℤ (Euc n)}
    (hL : IsFullRankLattice L) {c : ℝ} (hc : 0 < c) (a : Euc n) :
    Summable (fun v : L => Real.exp (-c * ‖(v : Euc n) + a‖ ^ 2)) := by
  rcases exp_neg_mul_sq_le_rpow hc (show (0 : ℝ) ≤ (n : ℝ) + 1 by positivity) with ⟨C, _, hC⟩
  have hbase := (summable_one_add_norm_rpow_lattice hL one_pos a).mul_left C
  refine Summable.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) (fun v => ?_) hbase
  simpa [show -(n : ℝ) - 1 = -((n : ℝ) + 1) by ring] using hC ‖(v : Euc n) + a‖ (norm_nonneg _)

/-! ### 3. Linear Change of Variables for Lebesgue Integrals & Fourier Transform -/

lemma measure_map_continuousLinearEquiv {n : ℕ} (e : Euc n ≃L[ℝ] Euc n) :
    Measure.map e volume =
      ENNReal.ofReal |LinearMap.det ((e.symm : Euc n ≃L[ℝ] Euc n) : Euc n →ₗ[ℝ] Euc n)| • volume := by
  ext s hs
  rw [Measure.map_apply e.continuous.measurable hs, Measure.smul_apply, smul_eq_mul,
    Measure.addHaar_preimage_continuousLinearEquiv]

lemma integral_comp_continuousLinearEquiv {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (e : Euc n ≃L[ℝ] Euc n) (g : Euc n → E) :
    ∫ x : Euc n, g (e x) =
      |LinearMap.det ((e : Euc n ≃L[ℝ] Euc n) : Euc n →ₗ[ℝ] Euc n)|⁻¹ • ∫ y : Euc n, g y := by
  have h1 : ∫ y : Euc n, g y ∂(Measure.map e volume) = ∫ x : Euc n, g (e x) :=
    MeasureTheory.integral_map_equiv (μ := (volume : Measure (Euc n)))
      e.toHomeomorph.toMeasurableEquiv g
  rw [← h1, measure_map_continuousLinearEquiv e, integral_smul_measure]
  have hdet : |LinearMap.det ((e.symm : Euc n ≃L[ℝ] Euc n) : Euc n →ₗ[ℝ] Euc n)| =
      |LinearMap.det ((e : Euc n ≃L[ℝ] Euc n) : Euc n →ₗ[ℝ] Euc n)|⁻¹ := by
    rw [← abs_inv]
    congr 1
    exact LinearEquiv.det_coe_symm e.toLinearEquiv
  rw [hdet, ENNReal.toReal_ofReal (inv_nonneg.mpr (abs_nonneg _))]

lemma fourier_comp_latticeCLE {n : ℕ} {L : Submodule ℤ (Euc n)} (hL : IsFullRankLattice L)
    (h : Euc n → ℂ) (y : Euc n) :
    𝓕 (fun x : Euc n => h (latticeCLE hL x)) y =
      (((covol L)⁻¹ : ℝ) : ℂ) * 𝓕 h (dualCLE hL y) := by
  rw [Real.fourier_eq, Real.fourier_eq]
  have hinner : ∀ x : Euc n, 𝐞 (-⟪x, y⟫) • h (latticeCLE hL x) =
      (fun v : Euc n => 𝐞 (-⟪v, dualCLE hL y⟫) • h v) (latticeCLE hL x) := fun x => by
    simp only [inner_latticeCLE_dualCLE]
  simp_rw [hinner]
  rw [integral_comp_continuousLinearEquiv (latticeCLE hL)
      (fun v : Euc n => 𝐞 (-⟪v, dualCLE hL y⟫) • h v),
    ← covol_eq_abs_det_latticeCLE hL, Complex.real_smul]

/-! ### 4. Multidimensional Poisson Summation on `ℤ^n` and Arbitrary Full-Rank Lattices -/

/-- Projection `(Fin n → ℝ) → UnitAddTorus (Fin n)`. -/
def torusProj (n : ℕ) (x : Fin n → ℝ) : UnitAddTorus (Fin n) :=
  fun i => (x i : AddCircle (1 : ℝ))

lemma continuous_torusProj (n : ℕ) : Continuous (torusProj n) :=
  continuous_pi fun i => continuous_quotient_mk'.comp (continuous_apply i)

lemma surjective_torusProj (n : ℕ) : Function.Surjective (torusProj n) := by
  intro t
  refine ⟨fun i => (QuotientAddGroup.mk_surjective (t i)).choose, ?_⟩
  ext i
  exact (QuotientAddGroup.mk_surjective (t i)).choose_spec

lemma isOpenMap_torusProj (n : ℕ) : IsOpenMap (torusProj n) := by
  intro U hU
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨x, hxU, rfl⟩
  have hmem : U ∈ 𝓝 x := hU.mem_nhds hxU
  rw [nhds_pi, Filter.mem_pi] at hmem
  rcases hmem with ⟨I, _, t, ht, hsub⟩
  have hopen_i : ∀ i : Fin n, ∃ s ⊆ t i, IsOpen s ∧ x i ∈ s := fun i =>
    mem_nhds_iff.mp (ht i)
  choose s hs_sub hs_open hs_mem using hopen_i
  have hbox_sub : Set.univ.pi s ⊆ U := by
    intro y hy
    exact hsub (fun i _ => hs_sub i (hy i (Set.mem_univ i)))
  have himg_eq : torusProj n '' (Set.univ.pi s) =
      Set.univ.pi (fun i : Fin n => ((↑) : ℝ → AddCircle (1 : ℝ)) '' s i) := by
    ext z
    simp only [Set.mem_image, Set.mem_pi, Set.mem_univ, forall_true_left]
    constructor
    · rintro ⟨y, hy, rfl⟩ i
      exact ⟨y i, hy i, rfl⟩
    · intro hz
      choose y hy_mem hy_eq using hz
      exact ⟨y, hy_mem, funext hy_eq⟩
  refine Filter.mem_of_superset (IsOpen.mem_nhds ?_ ?_) (Set.image_mono hbox_sub)
  · rw [himg_eq]
    exact isOpen_set_pi Set.finite_univ fun i _ => QuotientAddGroup.isOpenMap_coe _ (hs_open i)
  · exact ⟨x, fun i _ => hs_mem i, rfl⟩

lemma isQuotientMap_torusProj (n : ℕ) : Topology.IsQuotientMap (torusProj n) :=
  (isOpenMap_torusProj n).isQuotientMap (continuous_torusProj n) (surjective_torusProj n)

lemma torusProj_eq_iff {n : ℕ} (x y : Fin n → ℝ) :
    torusProj n x = torusProj n y ↔ ∃ k : Fin n → ℤ, y = x + fun i => (k i : ℝ) := by
  constructor
  · intro h
    have hcoord : ∀ i : Fin n, ∃ k : ℤ, y i = x i + (k : ℝ) := by
      intro i
      have hi : (x i : AddCircle (1 : ℝ)) = (y i : AddCircle (1 : ℝ)) := congrFun h i
      rw [QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff] at hi
      rcases hi with ⟨k, hk⟩
      refine ⟨k, ?_⟩
      simp only [zsmul_eq_mul, mul_one] at hk
      linarith
    choose k hk using hcoord
    exact ⟨k, funext hk⟩
  · rintro ⟨k, rfl⟩
    ext i
    simp only [torusProj, Pi.add_apply]
    have hper : ((x i + (k i : ℝ) : ℝ) : AddCircle (1 : ℝ)) = (x i : AddCircle (1 : ℝ)) := by
      rw [QuotientAddGroup.eq]
      rw [show -(x i + (k i : ℝ)) + x i = (-k i : ℤ) • (1 : ℝ) by simp]
      exact AddSubgroup.zsmul_mem_zmultiples _ _
    exact hper.symm

lemma mFourier_torusProj {n : ℕ} (m : Fin n → ℤ) (x : Fin n → ℝ) :
    UnitAddTorus.mFourier m (torusProj n x) =
      Complex.exp (2 * Real.pi * Complex.I * ((∑ i : Fin n, (m i : ℝ) * x i : ℝ) : ℂ)) := by
  simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk, torusProj, fourier_coe_apply,
    Complex.ofReal_sum, Finset.mul_sum, Complex.exp_sum]
  refine Finset.prod_congr rfl fun i _ => ?_
  congr 1
  push_cast
  ring

lemma mFourier_neg_torusProj {n : ℕ} (m : Fin n → ℤ) (x : Fin n → ℝ) :
    UnitAddTorus.mFourier (-m) (torusProj n x) =
      Complex.exp (((-2 * Real.pi * ⟪toEuc x, intVec m⟫ : ℝ) : ℂ) * Complex.I) := by
  rw [mFourier_torusProj]
  congr 1
  have hinner : ⟪toEuc x, intVec m⟫ = ∑ i : Fin n, (m i : ℝ) * x i := by
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [intVec]
  rw [hinner]
  simp only [Pi.neg_apply, Int.cast_neg, neg_mul, Finset.sum_neg_distrib]
  push_cast
  ring

/-- **Multidimensional Poisson summation on `ℤ^n`** for continuous functions with polynomial decay
`O((1 + ‖v‖)^(-n - η))` and summable Fourier lattice samples. -/
theorem std_poisson_summation {n : ℕ} {f : Euc n → ℂ} (hc : Continuous f)
    (hdecay : ∃ η : ℝ, 0 < η ∧ ∃ C : ℝ, 0 < C ∧
      ∀ v : Euc n, ‖f v‖ ≤ C * (1 + ‖v‖) ^ (-(n : ℝ) - η))
    (hhat : Summable (fun m : Fin n → ℤ => 𝓕 f (intVec m))) (a : Euc n) :
    ∑' k : Fin n → ℤ, f (a + intVec k) =
      ∑' m : Fin n → ℤ,
        𝓕 f (intVec m) * Complex.exp (2 * Real.pi * Complex.I * (⟪a, intVec m⟫ : ℂ)) := by
  rcases hdecay with ⟨η, hη, C, hC, hbound⟩
  -- Step 1: Locally uniform summability and continuity of periodization `g : (Fin n → ℝ) → ℂ`.
  have hsum_int : Summable (fun k : Fin n → ℤ => (1 + ‖intVec k‖) ^ (-(n : ℝ) - η)) :=
    summable_one_add_norm_rpow_int hη
  have hshift_bound : ∀ (R : ℝ), 0 ≤ R → ∀ (x : Fin n → ℝ), ‖toEuc x‖ ≤ R →
      ∀ (k : Fin n → ℤ),
        ‖f (toEuc (x + fun i => (k i : ℝ)))‖ ≤
          (C * (1 + R) ^ ((n : ℝ) + η)) * (1 + ‖intVec k‖) ^ (-(n : ℝ) - η) := by
    intro R hR x hx k
    have hadd : toEuc (x + fun i => (k i : ℝ)) = toEuc x + intVec k := rfl
    rw [hadd]
    have htri : 1 + ‖intVec k‖ ≤ (1 + R) * (1 + ‖toEuc x + intVec k‖) := by
      have h1 : ‖intVec k‖ ≤ ‖toEuc x + intVec k‖ + ‖toEuc x‖ := by
        have h := norm_le_norm_add_norm_sub' (intVec k) (-toEuc x)
        simp only [sub_neg_eq_add, norm_neg] at h
        rw [add_comm (intVec k), add_comm ‖toEuc x‖] at h
        exact h
      nlinarith [norm_nonneg (toEuc x + intVec k)]
    have hrpow : (1 + ‖toEuc x + intVec k‖) ^ (-(n : ℝ) - η) ≤
        (1 + R) ^ ((n : ℝ) + η) * (1 + ‖intVec k‖) ^ (-(n : ℝ) - η) := by
      have h1 := Real.rpow_le_rpow_of_nonpos (show 0 < 1 + ‖intVec k‖ by positivity)
        htri (show -(n : ℝ) - η ≤ 0 by linarith)
      rw [Real.mul_rpow (by linarith) (by positivity)] at h1
      have hmul := mul_le_mul_of_nonneg_left h1 (Real.rpow_pos_of_pos (by linarith : 0 < 1 + R) ((n : ℝ) + η)).le
      rw [← mul_assoc, ← Real.rpow_add (by linarith : 0 < 1 + R),
        show (n : ℝ) + η + (-(n : ℝ) - η) = 0 by ring, Real.rpow_zero, one_mul] at hmul
      exact hmul
    calc ‖f (toEuc x + intVec k)‖
        ≤ C * (1 + ‖toEuc x + intVec k‖) ^ (-(n : ℝ) - η) := hbound _
      _ ≤ C * ((1 + R) ^ ((n : ℝ) + η) * (1 + ‖intVec k‖) ^ (-(n : ℝ) - η)) :=
          mul_le_mul_of_nonneg_left hrpow hC.le
      _ = (C * (1 + R) ^ ((n : ℝ) + η)) * (1 + ‖intVec k‖) ^ (-(n : ℝ) - η) := by ring
  let g : (Fin n → ℝ) → ℂ := fun x => ∑' k : Fin n → ℤ, f (toEuc (x + fun i => (k i : ℝ)))
  have hg_cont : Continuous g := by
    rw [continuous_iff_continuousAt]
    intro x₀
    let R : ℝ := ‖toEuc x₀‖ + 1
    let S : Set (Fin n → ℝ) := {x | ‖toEuc x‖ ≤ R}
    have hS_nhds : S ∈ 𝓝 x₀ := by
      have hcont_norm : Continuous (fun x : Fin n → ℝ => ‖toEuc x‖) :=
        continuous_norm.comp (PiLp.continuous_toLp 2 (fun _ : Fin n => ℝ))
      refine Filter.mem_of_superset (IsOpen.mem_nhds (isOpen_lt hcont_norm continuous_const)
        (show ‖toEuc x₀‖ < R by dsimp only [R]; linarith)) (fun y hy => hy.le)
    have hcont_on : ContinuousOn g S := by
      refine continuousOn_tsum (u := fun k => (C * (1 + R) ^ ((n : ℝ) + η)) * (1 + ‖intVec k‖) ^ (-(n : ℝ) - η))
        (fun k => (hc.comp ((PiLp.continuous_toLp 2 (fun _ : Fin n => ℝ)).comp (continuous_id.add continuous_const))).continuousOn)
        (hsum_int.mul_left _) (fun k x hx => hshift_bound R (by dsimp only [R]; positivity) x hx k)
    exact hcont_on.continuousAt hS_nhds
  have hg_per : ∀ (x : Fin n → ℝ) (m : Fin n → ℤ), g (x + fun i => (m i : ℝ)) = g x := by
    intro x m
    dsimp only [g]
    have hfun : (fun k : Fin n → ℤ => f (toEuc ((x + fun i => (m i : ℝ)) + fun i => (k i : ℝ)))) =
        (fun k : Fin n → ℤ => f (toEuc (x + fun i => ((m + k) i : ℝ)))) := by
      funext k; congr 2; ext i; simp [add_assoc]
    rw [hfun]
    exact (Equiv.addLeft m).tsum_eq (fun k => f (toEuc (x + fun i => (k i : ℝ))))
  -- Step 2: Descend `g` to `G : C(UnitAddTorus (Fin n), ℂ)`.
  let Gfun : UnitAddTorus (Fin n) → ℂ :=
    fun t => g (surjective_torusProj n t).choose
  have hGfun_comp : ∀ x : Fin n → ℝ, Gfun (torusProj n x) = g x := by
    intro x
    have hspec : torusProj n (surjective_torusProj n (torusProj n x)).choose = torusProj n x :=
      (surjective_torusProj n (torusProj n x)).choose_spec
    rcases (torusProj_eq_iff _ _).mp hspec.symm with ⟨m, hm⟩
    dsimp only [Gfun]
    rw [hm, hg_per]
  have hG_cont : Continuous Gfun :=
    (isQuotientMap_torusProj n).continuous_iff.mpr (by simpa [Function.comp_def, hGfun_comp] using hg_cont)
  let G : C(UnitAddTorus (Fin n), ℂ) := ⟨Gfun, hG_cont⟩
  -- Step 3: Compute `mFourierCoeff G m = 𝓕 f (intVec m)`.
  have hf_int_euc : Integrable f volume := by
    have h1 := (integrable_one_add_norm (E := Euc n) (μ := (volume : Measure (Euc n)))
      (r := (n : ℝ) + η) (by rw [finrank_euclideanSpace_fin]; linarith)).const_mul C
    refine h1.mono' hc.aestronglyMeasurable (Eventually.of_forall fun v => ?_)
    have hexp : -(n : ℝ) - η = -((n : ℝ) + η) := by ring
    simpa [hexp] using hbound v
  have hf_int_pi : Integrable (fun y : Fin n → ℝ => f (toEuc y)) volume :=
    (PiLp.volume_preserving_toLp (Fin n)).integrable_comp_of_integrable hf_int_euc
  have hcoeff : ∀ m : Fin n → ℤ, UnitAddTorus.mFourierCoeff G m = 𝓕 f (intVec m) := by
    intro m
    let Q : Set (Fin n → ℝ) := {x : Fin n → ℝ | ∀ i : Fin n, x i ∈ Set.Ioc (0 : ℝ) 1}
    let Qk : (Fin n → ℤ) → Set (Fin n → ℝ) :=
      fun k => {y : Fin n → ℝ | ∀ i : Fin n, y i ∈ Set.Ioc (k i : ℝ) ((k i : ℝ) + 1)}
    have hQ_meas : MeasurableSet Q := by
      have : Q = Set.univ.pi (fun _ : Fin n => Set.Ioc (0 : ℝ) 1) := by ext x; simp [Q]
      rw [this]; exact MeasurableSet.univ_pi fun _ => measurableSet_Ioc
    have hQk_meas : ∀ k : Fin n → ℤ, MeasurableSet (Qk k) := fun k => by
      have : Qk k = Set.univ.pi (fun i : Fin n => Set.Ioc (k i : ℝ) ((k i : ℝ) + 1)) := by
        ext y; simp [Qk]
      rw [this]; exact MeasurableSet.univ_pi fun _ => measurableSet_Ioc
    have hQk_disj : Pairwise (Disjoint on Qk) := by
      intro k₁ k₂ hne
      change Disjoint (Qk k₁) (Qk k₂)
      rw [Set.disjoint_left]
      intro y hy₁ hy₂
      apply hne; ext i
      have h1 := hy₁ i; have h2 := hy₂ i
      have hlt1 : (k₁ i : ℝ) < (k₂ i : ℝ) + 1 := lt_of_lt_of_le h1.1 h2.2
      have hlt2 : (k₂ i : ℝ) < (k₁ i : ℝ) + 1 := lt_of_lt_of_le h2.1 h1.2
      have hi1 : k₁ i < k₂ i + 1 := by exact_mod_cast hlt1
      have hi2 : k₂ i < k₁ i + 1 := by exact_mod_cast hlt2
      omega
    have hQk_univ : (⋃ k : Fin n → ℤ, Qk k) = Set.univ := by
      ext y
      simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
      refine ⟨fun i => ⌈y i⌉ - 1, fun i => ?_⟩
      simp only [Set.mem_Ioc, Int.cast_sub, Int.cast_one, sub_add_cancel]
      exact ⟨by linarith [Int.ceil_lt_add_one (y i)], Int.le_ceil (y i)⟩
    have hshift_pre : ∀ k : Fin n → ℤ,
        (fun x : Fin n → ℝ => x + fun i => (k i : ℝ)) ⁻¹' Qk k = Q := by
      intro k; ext x
      simp only [Set.mem_preimage, Qk, Q, Set.mem_ofPred_eq, Set.mem_Ioc, Pi.add_apply]
      refine forall_congr' fun i => ⟨fun h => ⟨by linarith, by linarith⟩, fun h => ⟨by linarith, by linarith⟩⟩
    have hshift_meas : ∀ k : Fin n → ℤ, Measurable (fun x : Fin n → ℝ => x + fun i => (k i : ℝ)) :=
      fun k => measurable_id.add_const (fun i => (k i : ℝ))
    have hmap_Q : ∀ k : Fin n → ℤ,
        Measure.map (fun x : Fin n → ℝ => x + fun i => (k i : ℝ)) (volume.restrict Q) =
          volume.restrict (Qk k) := by
      intro k
      let c : Fin n → ℝ := fun i => (k i : ℝ)
      have hmp : MeasurePreserving (fun x : Fin n → ℝ => x + c) volume volume :=
        measurePreserving_add_right volume c
      ext s hs
      rw [Measure.map_apply (hshift_meas k) hs, Measure.restrict_apply (hs.preimage (hshift_meas k)),
        Measure.restrict_apply hs, ← hshift_pre k, ← Set.preimage_inter]
      exact hmp.measure_preimage (hs.inter (hQk_meas k)).nullMeasurableSet
    let e_m : (Fin n → ℝ) → ℂ := fun x => UnitAddTorus.mFourier (-m) (torusProj n x)
    have he_m_norm : ∀ x : Fin n → ℝ, ‖e_m x‖ = 1 := fun x => by
      dsimp only [e_m]
      rw [mFourier_neg_torusProj, Complex.norm_exp]
      simp [mul_re, ofReal_re, ofReal_im, I_re, I_im, Real.exp_zero]
    have he_m_per : ∀ (x : Fin n → ℝ) (k : Fin n → ℤ), e_m (x + fun i => (k i : ℝ)) = e_m x := by
      intro x k
      dsimp only [e_m]
      have hq : torusProj n (x + fun i => (k i : ℝ)) = torusProj n x :=
        ((torusProj_eq_iff x (x + fun i => (k i : ℝ))).mpr ⟨k, rfl⟩).symm
      rw [hq]
    have he_m_cont : Continuous e_m :=
      (UnitAddTorus.mFourier (-m)).continuous.comp (continuous_torusProj n)
    have hterm_int : Integrable (fun y : Fin n → ℝ => e_m y * f (toEuc y)) volume := by
      refine hf_int_pi.norm.mono' (he_m_cont.mul (hc.comp (PiLp.continuous_toLp 2 (fun _ : Fin n => ℝ)))).aestronglyMeasurable
        (Eventually.of_forall fun y => ?_)
      rw [norm_mul, he_m_norm, one_mul]
    rw [UnitAddTorus.mFourierCoeff_eq_integral G m 0]
    have hQ0 : {x : Fin n → ℝ | ∀ i : Fin n, x i ∈ Set.Ioc ((0 : Fin n → ℝ) i) ((0 : Fin n → ℝ) i + 1)} = Q := by
      ext x; simp [Q]
    rw [hQ0]
    have hrew : (∫ x in Q, UnitAddTorus.mFourier (-m) (fun i => (x i : AddCircle (1 : ℝ))) •
        G (fun i => (x i : AddCircle (1 : ℝ)))) =
        ∫ x in Q, ∑' k : Fin n → ℤ, e_m x * f (toEuc (x + fun i => (k i : ℝ))) := by
      refine setIntegral_congr_fun hQ_meas fun x _ => ?_
      change e_m x * Gfun (torusProj n x) = _
      rw [hGfun_comp x]
      exact (tsum_mul_left).symm
    rw [hrew]
    have htsum_swap : (∫ x in Q, ∑' k : Fin n → ℤ, e_m x * f (toEuc (x + fun i => (k i : ℝ)))) =
        ∑' k : Fin n → ℤ, ∫ x in Q, e_m x * f (toEuc (x + fun i => (k i : ℝ))) := by
      refine MeasureTheory.integral_tsum
        (fun k => (he_m_cont.mul (hc.comp ((PiLp.continuous_toLp 2 (fun _ : Fin n => ℝ)).comp
          (continuous_id.add continuous_const)))).aestronglyMeasurable) ?_
      have hterm_lint : ∀ k : Fin n → ℤ,
          (∫⁻ x in Q, ‖e_m x * f (toEuc (x + fun i => (k i : ℝ)))‖ₑ) =
            ∫⁻ y in Qk k, ‖f (toEuc y)‖ₑ := by
        intro k
        have hnorm : ∀ x, ‖e_m x * f (toEuc (x + fun i => (k i : ℝ)))‖ₑ =
            ‖f (toEuc (x + fun i => (k i : ℝ)))‖ₑ := fun x => by
          rw [enorm_mul, show ‖e_m x‖ₑ = 1 by rw [← ofReal_norm, he_m_norm, ENNReal.ofReal_one], one_mul]
        simp_rw [hnorm]
        have hmeas_g : Measurable (fun y : Fin n → ℝ => ‖f (toEuc y)‖ₑ) :=
          continuous_enorm.comp (hc.comp (PiLp.continuous_toLp 2 (fun _ : Fin n => ℝ))) |>.measurable
        rw [← hmap_Q k, lintegral_map hmeas_g (hshift_meas k)]
      simp_rw [hterm_lint]
      rw [← lintegral_iUnion hQk_meas hQk_disj, hQk_univ, Measure.restrict_univ]
      exact hf_int_pi.2.ne
    rw [htsum_swap]
    have hterm_eq : ∀ k : Fin n → ℤ,
        (∫ x in Q, e_m x * f (toEuc (x + fun i => (k i : ℝ)))) =
          ∫ y in Qk k, e_m y * f (toEuc y) := by
      intro k
      have h1 : (∫ x in Q, e_m x * f (toEuc (x + fun i => (k i : ℝ)))) =
          ∫ x in Q, (fun y => e_m y * f (toEuc y)) (x + fun i => (k i : ℝ)) := by
        refine setIntegral_congr_fun hQ_meas fun x _ => ?_
        dsimp only []
        rw [he_m_per x k]
      have haesm_g : AEStronglyMeasurable (fun y : Fin n → ℝ => e_m y * f (toEuc y))
          (Measure.map (fun x : Fin n → ℝ => x + fun i => (k i : ℝ)) (volume.restrict Q)) :=
        (he_m_cont.mul (hc.comp (PiLp.continuous_toLp 2 (fun _ : Fin n => ℝ)))).aestronglyMeasurable
      rw [h1, ← hmap_Q k, integral_map (hshift_meas k).aemeasurable haesm_g]
    simp_rw [hterm_eq]
    rw [← MeasureTheory.integral_iUnion hQk_meas hQk_disj hterm_int.integrableOn, hQk_univ,
      setIntegral_univ]
    -- Transfer back from `Fin n → ℝ` to `Euc n` to match `𝓕 f (intVec m)`:
    rw [Real.fourier_eq']
    have hcomp : ∫ y : Fin n → ℝ,
        Complex.exp (((-2 * Real.pi * ⟪toEuc y, intVec m⟫ : ℝ) : ℂ) * Complex.I) • f (toEuc y) =
        ∫ v : Euc n, Complex.exp (((-2 * Real.pi * ⟪v, intVec m⟫ : ℝ) : ℂ) * Complex.I) • f v :=
      (PiLp.volume_preserving_toLp (Fin n)).integral_comp
        (MeasurableEquiv.toLp 2 (Fin n → ℝ)).measurableEmbedding
        (fun v : Euc n => Complex.exp (((-2 * Real.pi * ⟪v, intVec m⟫ : ℝ) : ℂ) * Complex.I) • f v)
    rw [← hcomp]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp only [e_m, mFourier_neg_torusProj, smul_eq_mul]
  -- Step 4: Evaluate Fourier series at `torusProj n (WithLp.ofLp a)`!
  have hsumG : Summable (UnitAddTorus.mFourierCoeff G) := by
    have hfn : UnitAddTorus.mFourierCoeff G = fun m => 𝓕 f (intVec m) := funext hcoeff
    rwa [hfn]
  have hpt := (UnitAddTorus.hasSum_mFourier_series_apply_of_summable hsumG
    (torusProj n (WithLp.ofLp a))).tsum_eq.symm
  have hlhs : G (torusProj n (WithLp.ofLp a)) = ∑' k : Fin n → ℤ, f (a + intVec k) := by
    change Gfun (torusProj n (WithLp.ofLp a)) = _
    rw [hGfun_comp]
    rfl
  rw [hlhs] at hpt
  rw [hpt]
  refine tsum_congr fun m => ?_
  rw [hcoeff m, smul_eq_mul, mFourier_torusProj]
  have hinner : ⟪a, intVec m⟫ = ∑ i : Fin n, (m i : ℝ) * (WithLp.ofLp a i) := by
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [intVec]
  rw [hinner]

/-- **General lattice shifted Poisson summation** for any full-rank lattice `L ⊂ Euc n`:
`∑_{v ∈ L} h(a + v) = covol(L)⁻¹ ∑_{w ∈ L*} ĥ(w) e^{2πi ⟪a, w⟫}`. -/
theorem lattice_poisson_summation {n : ℕ} {L : Submodule ℤ (Euc n)} (hL : IsFullRankLattice L)
    {h : Euc n → ℂ} (hc : Continuous h)
    (hdecay : ∃ η : ℝ, 0 < η ∧ ∃ C : ℝ, 0 < C ∧
      ∀ v : Euc n, ‖h v‖ ≤ C * (1 + ‖v‖) ^ (-(n : ℝ) - η))
    (hhat : Summable (fun w : dualLattice L => 𝓕 h (w : Euc n))) (a : Euc n) :
    ∑' v : L, h (a + (v : Euc n)) =
      (((covol L)⁻¹ : ℝ) : ℂ) *
        ∑' w : dualLattice L,
          𝓕 h (w : Euc n) * Complex.exp (2 * Real.pi * Complex.I * (⟪a, (w : Euc n)⟫ : ℂ)) := by
  let e := latticeCLE hL
  let eStar := dualCLE hL
  let f : Euc n → ℂ := fun x => h (e x)
  have hf_cont : Continuous f := hc.comp e.continuous
  have hf_decay : ∃ η : ℝ, 0 < η ∧ ∃ C' : ℝ, 0 < C' ∧
      ∀ x : Euc n, ‖f x‖ ≤ C' * (1 + ‖x‖) ^ (-(n : ℝ) - η) := by
    rcases hdecay with ⟨η, hη, C, hC, hbound⟩
    let M : ℝ := ‖e.symm.toContinuousLinearMap‖
    have hM : 0 ≤ M := norm_nonneg _
    refine ⟨η, hη, C * (1 + M) ^ ((n : ℝ) + η), by positivity, fun x => ?_⟩
    have hx_le : ‖x‖ ≤ M * ‖e x‖ := by
      have := e.symm.toContinuousLinearMap.le_opNorm (e x)
      simpa [M] using this
    have h1x : 1 + ‖x‖ ≤ (1 + M) * (1 + ‖e x‖) := by
      nlinarith [norm_nonneg (e x)]
    have hrpow : (1 + ‖e x‖) ^ (-(n : ℝ) - η) ≤
        (1 + M) ^ ((n : ℝ) + η) * (1 + ‖x‖) ^ (-(n : ℝ) - η) := by
      have h1 := Real.rpow_le_rpow_of_nonpos (show 0 < 1 + ‖x‖ by positivity)
        h1x (show -(n : ℝ) - η ≤ 0 by linarith)
      rw [Real.mul_rpow (by linarith) (by positivity)] at h1
      have hmul := mul_le_mul_of_nonneg_left h1 (Real.rpow_pos_of_pos (by linarith : 0 < 1 + M) ((n : ℝ) + η)).le
      rw [← mul_assoc, ← Real.rpow_add (by linarith : 0 < 1 + M),
        show (n : ℝ) + η + (-(n : ℝ) - η) = 0 by ring, Real.rpow_zero, one_mul] at hmul
      exact hmul
    calc ‖h (e x)‖ ≤ C * (1 + ‖e x‖) ^ (-(n : ℝ) - η) := hbound (e x)
      _ ≤ C * ((1 + M) ^ ((n : ℝ) + η) * (1 + ‖x‖) ^ (-(n : ℝ) - η)) :=
          mul_le_mul_of_nonneg_left hrpow hC.le
      _ = (C * (1 + M) ^ ((n : ℝ) + η)) * (1 + ‖x‖) ^ (-(n : ℝ) - η) := by ring
  have hf_hat : Summable (fun m : Fin n → ℤ => 𝓕 f (intVec m)) := by
    have hrew : (fun m : Fin n → ℤ => 𝓕 f (intVec m)) =
        fun m => (((covol L)⁻¹ : ℝ) : ℂ) * 𝓕 h ((dualIntEquiv hL m : dualLattice L) : Euc n) := by
      funext m
      rw [dualIntEquiv_coe]
      exact fourier_comp_latticeCLE hL h (intVec m)
    rw [hrew]
    exact (hhat.comp_injective (dualIntEquiv hL).injective).mul_left _
  have hpois := std_poisson_summation hf_cont hf_decay hf_hat (e.symm a)
  have hlhs : ∑' v : L, h (a + (v : Euc n)) = ∑' k : Fin n → ℤ, f (e.symm a + intVec k) := by
    rw [← (latticeIntEquiv hL).tsum_eq]
    refine tsum_congr fun k => ?_
    simp only [f, map_add, e, ContinuousLinearEquiv.apply_symm_apply, latticeIntEquiv_coe]
  have hrhs : ∑' m : Fin n → ℤ, 𝓕 f (intVec m) *
        Complex.exp (2 * Real.pi * Complex.I * (⟪e.symm a, intVec m⟫ : ℂ)) =
      (((covol L)⁻¹ : ℝ) : ℂ) *
        ∑' w : dualLattice L,
          𝓕 h (w : Euc n) * Complex.exp (2 * Real.pi * Complex.I * (⟪a, (w : Euc n)⟫ : ℂ)) := by
    rw [← (dualIntEquiv hL).tsum_eq, ← tsum_mul_left]
    refine tsum_congr fun m => ?_
    rw [fourier_comp_latticeCLE hL h (intVec m), mul_assoc, dualIntEquiv_coe]
    have hinner : ⟪e.symm a, intVec m⟫ = ⟪a, eStar (intVec m)⟫ := by
      rw [← inner_latticeCLE_dualCLE hL (e.symm a) (intVec m)]
      simp [e, eStar]
    rw [hinner]
  rw [hlhs, hpois, hrhs]

/-! ### 5. Shifted & Modulated Complex Gaussian Poisson Summation -/

lemma fourier_complex_gaussian {n : ℕ} {z : ℂ} (hz : 0 < z.re) (ξ w : Euc n) :
    𝓕 (fun v : Euc n =>
        Complex.exp (-Real.pi * z * (‖v‖ ^ 2 : ℂ) + 2 * Real.pi * Complex.I * (⟪ξ, v⟫ : ℂ))) w =
      z ^ (-(n : ℂ) / 2) * Complex.exp (-Real.pi * (‖w - ξ‖ ^ 2 : ℂ) / z) := by
  have hbz : 0 < ((Real.pi : ℂ) * z).re := by
    simp [mul_re, Real.pi_pos, hz]
  have h1 := _root_.fourier_gaussian_innerProductSpace' (V := Euc n) (b := (Real.pi : ℂ) * z) hbz ξ w
  have hrew_fn : (fun v : Euc n =>
      Complex.exp (-((Real.pi : ℂ) * z) * (‖v‖ ^ 2 : ℂ) + 2 * (Real.pi : ℂ) * Complex.I * (⟪ξ, v⟫ : ℂ))) =
      (fun v : Euc n =>
        Complex.exp (-Real.pi * z * (‖v‖ ^ 2 : ℂ) + 2 * Real.pi * Complex.I * (⟪ξ, v⟫ : ℂ))) := by
    funext v; congr 1; ring
  rw [hrew_fn] at h1
  rw [h1, finrank_euclideanSpace_fin]
  have hpi0 : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
  have hz0 : z ≠ 0 := by intro h0; rw [h0, zero_re] at hz; exact lt_irrefl 0 hz
  have hpi_div : (Real.pi : ℂ) / ((Real.pi : ℂ) * z) = z⁻¹ := by
    field_simp [hpi0, hz0]
  have hcpow : (z⁻¹) ^ ((n : ℂ) / 2) = z ^ (-(n : ℂ) / 2) := by
    rw [Complex.inv_cpow_eq_ite]
    have harg : z.arg ≠ Real.pi := by
      have := Complex.arg_lt_pi_div_two_iff.mpr (Or.inl hz)
      linarith [Real.pi_pos]
    simp only [harg, ↓reduceIte, ← Complex.cpow_neg]
    congr 1; ring
  rw [hpi_div, hcpow]
  congr 2
  rw [norm_sub_rev]
  field_simp [hpi0, hz0]

lemma re_ofReal_sq (x : ℝ) : ((x : ℂ) ^ 2).re = x ^ 2 := by
  rw [← Complex.ofReal_pow, Complex.ofReal_re]

lemma im_ofReal_sq (x : ℝ) : ((x : ℂ) ^ 2).im = 0 := by
  rw [← Complex.ofReal_pow, Complex.ofReal_im]

/-- **Shifted & modulated complex Gaussian Poisson summation** on any full-rank lattice `L`:
`∑_{v ∈ L} exp(-π z ‖a + v‖² + 2πi ⟪ξ, a + v⟫)
  = covol(L)⁻¹ z^(-n/2) ∑_{w ∈ L*} exp(2πi ⟪a, w⟫ - π ‖w - ξ‖² / z)`. -/
theorem lattice_gaussian_poisson {n : ℕ} {L : Submodule ℤ (Euc n)} (hL : IsFullRankLattice L)
    {z : ℂ} (hz : 0 < z.re) (a ξ : Euc n) :
    ∑' v : L, Complex.exp (-Real.pi * z * (‖a + (v : Euc n)‖ ^ 2 : ℂ) +
        2 * Real.pi * Complex.I * (⟪ξ, a + (v : Euc n)⟫ : ℂ)) =
      (((covol L)⁻¹ : ℝ) : ℂ) * z ^ (-(n : ℂ) / 2) *
        ∑' w : dualLattice L,
          Complex.exp (2 * Real.pi * Complex.I * (⟪a, (w : Euc n)⟫ : ℂ) -
            Real.pi * (‖(w : Euc n) - ξ‖ ^ 2 : ℂ) / z) := by
  let h : Euc n → ℂ := fun v =>
    Complex.exp (-Real.pi * z * (‖v‖ ^ 2 : ℂ) + 2 * Real.pi * Complex.I * (⟪ξ, v⟫ : ℂ))
  have hc : Continuous h := by
    refine Complex.continuous_exp.comp ?_
    exact (continuous_const.mul ((Complex.continuous_ofReal.comp continuous_norm).pow 2)).add
      (continuous_const.mul (Complex.continuous_ofReal.comp ((continuous_const (y := ξ)).inner continuous_id)))
  have hdecay : ∃ η : ℝ, 0 < η ∧ ∃ C : ℝ, 0 < C ∧
      ∀ v : Euc n, ‖h v‖ ≤ C * (1 + ‖v‖) ^ (-(n : ℝ) - η) := by
    rcases exp_neg_mul_sq_le_rpow (mul_pos Real.pi_pos hz)
      (show (0 : ℝ) ≤ (n : ℝ) + 1 by positivity) with ⟨C, hC, hbound⟩
    refine ⟨1, one_pos, C, hC, fun v => ?_⟩
    dsimp only [h]
    rw [Complex.norm_exp]
    have hre : (-Real.pi * z * (‖v‖ ^ 2 : ℂ) + 2 * Real.pi * Complex.I * (⟪ξ, v⟫ : ℂ)).re =
        -(Real.pi * z.re) * ‖v‖ ^ 2 := by
      simp [add_re, mul_re, re_ofReal_sq, im_ofReal_sq, ofReal_re, ofReal_im, I_re, I_im]
    rw [hre]
    simpa [show -(n : ℝ) - 1 = -((n : ℝ) + 1) by ring] using hbound ‖v‖ (norm_nonneg _)
  have hinv_re : 0 < (z⁻¹).re := by
    rw [Complex.inv_re]
    exact div_pos hz (Complex.normSq_pos.mpr fun h0 => by rw [h0, zero_re] at hz; exact lt_irrefl 0 hz)
  have hhat : Summable (fun w : dualLattice L => 𝓕 h (w : Euc n)) := by
    have hrew : (fun w : dualLattice L => 𝓕 h (w : Euc n)) = fun w : dualLattice L =>
        z ^ (-(n : ℂ) / 2) * Complex.exp (-Real.pi * (‖(w : Euc n) - ξ‖ ^ 2 : ℂ) / z) := by
      funext w; exact fourier_complex_gaussian hz ξ (w : Euc n)
    rw [hrew]
    refine Summable.mul_left _ ?_
    have hbase := summable_exp_neg_mul_norm_sq_lattice (dualLattice_isFullRank hL)
      (mul_pos Real.pi_pos hinv_re) (-ξ)
    refine Summable.of_norm_bounded hbase fun w => ?_
    rw [Complex.norm_exp]
    have hre : (-Real.pi * (‖(w : Euc n) - ξ‖ ^ 2 : ℂ) / z).re =
        -(Real.pi * (z⁻¹).re) * ‖(w : Euc n) + (-ξ)‖ ^ 2 := by
      rw [div_eq_mul_inv, show (w : Euc n) + -ξ = (w : Euc n) - ξ by abel]
      simp [mul_re, re_ofReal_sq, im_ofReal_sq, ofReal_re, ofReal_im]; ring
    rw [hre]
  have hpois := lattice_poisson_summation hL hc hdecay hhat a
  rw [hpois, mul_assoc (((covol L)⁻¹ : ℝ) : ℂ)]
  congr 1
  rw [← tsum_mul_left]
  refine tsum_congr fun w => ?_
  rw [fourier_complex_gaussian hz ξ (w : Euc n), mul_assoc, ← Complex.exp_add]
  congr 2; ring

lemma ofReal_cpow_neg_div_two {t : ℝ} (ht : 0 < t) (n : ℕ) :
    (t : ℂ) ^ (-(n : ℂ) / 2) = ((t ^ (-((n : ℝ) / 2)) : ℝ) : ℂ) := by
  have hexp : -(n : ℂ) / 2 = ((-((n : ℝ) / 2) : ℝ) : ℂ) := by push_cast; ring
  rw [hexp, Complex.ofReal_cpow ht.le]

lemma tsum_eq_sum_add_tsum_compl_real {α : Type*} {f : α → ℝ} (hf : Summable f) (s : Finset α) :
    ∑' x : α, f x = (∑ x ∈ s, f x) + ∑' x : {x : α // x ∉ (s : Set α)}, f x := by
  have h1 := (hf.subtype (s : Set α)).tsum_add_tsum_compl (hf.subtype (s : Set α)ᶜ)
  have h2 : (∑' x : (s : Set α), f x) = ∑ x ∈ s, f x := by
    rw [tsum_fintype]
    exact Finset.sum_coe_sort s f
  rw [← h1]
  change (∑' x : (s : Set α), f x) + ∑' x : {x : α // x ∉ (s : Set α)}, f x = _
  rw [h2]

/-! ### 6. Consequences 1–3: Lattice Crossing Pair, Periodic Crossing Pair, and Cohn–Elkies Bound -/

/-- Helper: real lattice Gaussian Poisson summation. -/
lemma lattice_gaussian_poisson_real {n : ℕ} {L : Submodule ℤ (Euc n)} (hL : IsFullRankLattice L)
    {t : ℝ} (ht : 0 < t) :
    ∑' v : L, Real.exp (-Real.pi * t * ‖(v : Euc n)‖ ^ 2) =
      (covol L)⁻¹ * t ^ (-((n : ℝ) / 2)) *
        ∑' w : dualLattice L, Real.exp (-Real.pi * ‖(w : Euc n)‖ ^ 2 / t) := by
  have hC := lattice_gaussian_poisson hL (z := (t : ℂ)) (by simpa using ht) 0 0
  have hre := congrArg Complex.re hC
  have hL_eq : (∑' v : L, Complex.exp (-Real.pi * (t : ℂ) * (‖(0 : Euc n) + (v : Euc n)‖ ^ 2 : ℂ) +
        2 * Real.pi * Complex.I * (⟪(0 : Euc n), (0 : Euc n) + (v : Euc n)⟫ : ℂ))) =
      ((∑' v : L, Real.exp (-Real.pi * t * ‖(v : Euc n)‖ ^ 2) : ℝ) : ℂ) := by
    rw [Complex.ofReal_tsum]
    refine tsum_congr fun v => ?_
    rw [Complex.ofReal_exp]
    congr 1; simp
  have hR_eq : (∑' w : dualLattice L,
        Complex.exp (2 * Real.pi * Complex.I * (⟪(0 : Euc n), (w : Euc n)⟫ : ℂ) -
          Real.pi * (‖(w : Euc n) - 0‖ ^ 2 : ℂ) / (t : ℂ))) =
      ((∑' w : dualLattice L, Real.exp (-Real.pi * ‖(w : Euc n)‖ ^ 2 / t) : ℝ) : ℂ) := by
    rw [Complex.ofReal_tsum]
    refine tsum_congr fun w => ?_
    rw [Complex.ofReal_exp]
    congr 1; simp; ring
  have hpow := ofReal_cpow_neg_div_two ht n
  rw [hL_eq, hR_eq, hpow] at hre
  simpa [mul_re, ofReal_re, ofReal_im] using hre

/-- **Section 1 (Lattice crossing pair)**: Every full-rank lattice `L ⊂ ℝ^n` (`n ≥ 1`) gives a
`CrossingPair (n / 2) (π λ₁(L)² / (n / 2))` with `ν({0}) = covol(L)⁻¹` and
`1 + L_μ(m, z) = ∑_{v ∈ L} exp(-π z ‖v‖²)` for `Re z > 0`. -/
def latticeCrossingPair {n : ℕ} (hn : 1 ≤ n) {L : Submodule ℤ (Euc n)}
    (hL : IsFullRankLattice L) :
    CrossingPair ((n : ℝ) / 2) (Real.pi * (lambda1 L) ^ 2 / ((n : ℝ) / 2)) where
  μ := Measure.sum (fun v : {v : L // (v : Euc n) ≠ 0} =>
    Measure.dirac (Real.pi * ‖(v.1 : Euc n)‖ ^ 2 / ((n : ℝ) / 2)))
  ν := Measure.sum (fun w : dualLattice L =>
    ENNReal.ofReal ((covol L)⁻¹) • Measure.dirac (Real.pi * ‖(w : Euc n)‖ ^ 2 / ((n : ℝ) / 2)))
  hm := by positivity
  hq := by
    have hlam := lambda1_pos hn hL
    have hm : (0 : ℝ) < (n : ℝ) / 2 := by positivity
    positivity
  hμ_ne := by
    intro h0
    rcases exists_shortest_vector hn hL with ⟨v, hvL, hv0, _⟩
    have hval := congrArg (fun M : Measure ℝ => M Set.univ) h0
    simp only [Measure.sum_apply _ MeasurableSet.univ, Measure.dirac_apply' _ MeasurableSet.univ,
      Set.indicator_univ, Pi.one_apply, Measure.coe_zero, Pi.zero_apply] at hval
    have hpos : (0 : ENNReal) < ∑' _ : {v : L // (v : Euc n) ≠ 0}, (1 : ENNReal) :=
      lt_of_lt_of_le zero_lt_one
        (ENNReal.le_tsum (f := fun _ : {v : L // (v : Euc n) ≠ 0} => (1 : ENNReal)) ⟨⟨v, hvL⟩, hv0⟩)
    exact hpos.ne' hval
  hμ_supp := by
    rw [Measure.sum_apply _ measurableSet_Iio]
    refine ENNReal.tsum_eq_zero.mpr fun v => ?_
    rw [Measure.dirac_apply' _ measurableSet_Iio, Set.indicator_of_notMem]
    simp only [Set.mem_Iio, not_lt]
    have hle := lambda1_le_norm v.1.2 v.2
    have hsq : (lambda1 L) ^ 2 ≤ ‖(v.1 : Euc n)‖ ^ 2 :=
      pow_le_pow_left₀ (lambda1_pos hn hL).le hle 2
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsq Real.pi_pos.le) (by positivity)
  hν_supp := by
    rw [Measure.sum_apply _ measurableSet_Iio]
    refine ENNReal.tsum_eq_zero.mpr fun w => ?_
    simp only [Measure.smul_apply, smul_eq_mul, Measure.dirac_apply' _ measurableSet_Iio]
    rw [Set.indicator_of_notMem, mul_zero]
    simp only [Set.mem_Iio, not_lt]
    positivity
  hμ_int := by
    intro t ht
    have : Countable L := lattice_countable hL
    refine MeasureTheory.integrable_sum_measure (fun _ => integrable_dirac (by simp)) ?_
    have hm : (0 : ℝ) < (n : ℝ) / 2 := by positivity
    have hbase := (summable_exp_neg_mul_norm_sq_lattice hL (mul_pos Real.pi_pos ht) 0).subtype
      (fun v : L => (v : Euc n) ≠ 0)
    have hrew : (fun v : {v : L // (v : Euc n) ≠ 0} =>
        ∫ x : ℝ, ‖Real.exp (-((n : ℝ) / 2 * t * x))‖ ∂Measure.dirac (Real.pi * ‖(v.1 : Euc n)‖ ^ 2 / ((n : ℝ) / 2))) =
        fun v => Real.exp (-(Real.pi * t) * ‖(v.1 : Euc n) + 0‖ ^ 2) := by
      funext v
      rw [integral_dirac, Real.norm_of_nonneg (Real.exp_pos _).le]
      congr 1; simp; field_simp [hm.ne']
    rw [hrew]; exact hbase
  hν_int := by
    intro t ht
    have : Countable (dualLattice L) := dualLattice_countable hL
    have hd_pos : 0 < (covol L)⁻¹ := inv_pos.mpr (covol_pos hL)
    have hm : (0 : ℝ) < (n : ℝ) / 2 := by positivity
    refine MeasureTheory.integrable_sum_measure
      (fun _ => (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_lt_top.ne) ?_
    have hbase := (summable_exp_neg_mul_norm_sq_lattice (dualLattice_isFullRank hL)
      (mul_pos Real.pi_pos ht) 0).mul_left (covol L)⁻¹
    have hrew : (fun w : dualLattice L =>
        ∫ x : ℝ, ‖Real.exp (-((n : ℝ) / 2 * t * x))‖
          ∂(ENNReal.ofReal (covol L)⁻¹ • Measure.dirac (Real.pi * ‖(w : Euc n)‖ ^ 2 / ((n : ℝ) / 2)))) =
        fun w : dualLattice L => (covol L)⁻¹ * Real.exp (-(Real.pi * t) * ‖(w : Euc n) + 0‖ ^ 2) := by
      funext w
      rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal hd_pos.le, smul_eq_mul,
        Real.norm_of_nonneg (Real.exp_pos _).le]
      congr 2; simp; field_simp [hm.ne']
    rw [hrew]; exact hbase
  hcross := by
    intro t ht
    have : Countable L := lattice_countable hL
    have : Countable (dualLattice L) := dualLattice_countable hL
    have hm : (0 : ℝ) < (n : ℝ) / 2 := by positivity
    have hd_pos : 0 < (covol L)⁻¹ := inv_pos.mpr (covol_pos hL)
    have hν_int_t : Integrable (fun x : ℝ => Real.exp (-((n : ℝ) / 2 * t * x)))
        (Measure.sum (fun w : dualLattice L =>
          ENNReal.ofReal (covol L)⁻¹ • Measure.dirac (Real.pi * ‖(w : Euc n)‖ ^ 2 / ((n : ℝ) / 2)))) := by
      refine MeasureTheory.integrable_sum_measure
        (fun _ => (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_lt_top.ne) ?_
      have hbase := (summable_exp_neg_mul_norm_sq_lattice (dualLattice_isFullRank hL)
        (mul_pos Real.pi_pos ht) 0).mul_left (covol L)⁻¹
      have hrew : (fun w : dualLattice L =>
          ∫ x : ℝ, ‖Real.exp (-((n : ℝ) / 2 * t * x))‖
            ∂(ENNReal.ofReal (covol L)⁻¹ • Measure.dirac (Real.pi * ‖(w : Euc n)‖ ^ 2 / ((n : ℝ) / 2)))) =
          fun w : dualLattice L => (covol L)⁻¹ * Real.exp (-(Real.pi * t) * ‖(w : Euc n) + 0‖ ^ 2) := by
        funext w
        rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal hd_pos.le, smul_eq_mul,
          Real.norm_of_nonneg (Real.exp_pos _).le]
        congr 2; simp; field_simp [hm.ne']
      rw [hrew]; exact hbase
    have hμ_int_inv : Integrable (fun x : ℝ => Real.exp (-((n : ℝ) / 2 * (1 / t) * x)))
        (Measure.sum (fun v : {v : L // (v : Euc n) ≠ 0} =>
          Measure.dirac (Real.pi * ‖(v.1 : Euc n)‖ ^ 2 / ((n : ℝ) / 2)))) := by
      refine MeasureTheory.integrable_sum_measure (fun _ => integrable_dirac (by simp)) ?_
      have hbase := (summable_exp_neg_mul_norm_sq_lattice hL (mul_pos Real.pi_pos (one_div_pos.mpr ht)) 0).subtype
        (fun v : L => (v : Euc n) ≠ 0)
      have hrew : (fun v : {v : L // (v : Euc n) ≠ 0} =>
          ∫ x : ℝ, ‖Real.exp (-((n : ℝ) / 2 * (1 / t) * x))‖
            ∂Measure.dirac (Real.pi * ‖(v.1 : Euc n)‖ ^ 2 / ((n : ℝ) / 2))) =
          fun v => Real.exp (-(Real.pi * (1 / t)) * ‖(v.1 : Euc n) + 0‖ ^ 2) := by
        funext v
        rw [integral_dirac, Real.norm_of_nonneg (Real.exp_pos _).le]
        congr 1; simp; field_simp [hm.ne']
      rw [hrew]; exact hbase
    unfold laplaceReal
    rw [MeasureTheory.integral_sum_measure hν_int_t, MeasureTheory.integral_sum_measure hμ_int_inv]
    have hν_sum : (∑' w : dualLattice L,
        ∫ x : ℝ, Real.exp (-((n : ℝ) / 2 * t * x))
          ∂(ENNReal.ofReal (covol L)⁻¹ • Measure.dirac (Real.pi * ‖(w : Euc n)‖ ^ 2 / ((n : ℝ) / 2)))) =
        (covol L)⁻¹ * ∑' w : dualLattice L, Real.exp (-Real.pi * t * ‖(w : Euc n)‖ ^ 2) := by
      rw [← tsum_mul_left]
      refine tsum_congr fun w => ?_
      rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal hd_pos.le, smul_eq_mul]
      congr 2; field_simp [hm.ne']
    have hμ_sum : 1 + (∑' v : {v : L // (v : Euc n) ≠ 0},
        ∫ x : ℝ, Real.exp (-((n : ℝ) / 2 * (1 / t) * x))
          ∂Measure.dirac (Real.pi * ‖(v.1 : Euc n)‖ ^ 2 / ((n : ℝ) / 2))) =
        ∑' v : L, Real.exp (-Real.pi * (1 / t) * ‖(v : Euc n)‖ ^ 2) := by
      have hsum_all : Summable (fun v : L => Real.exp (-Real.pi * (1 / t) * ‖(v : Euc n)‖ ^ 2)) := by
        simpa [neg_mul] using summable_exp_neg_mul_norm_sq_lattice hL
          (mul_pos Real.pi_pos (one_div_pos.mpr ht)) 0
      rw [hsum_all.tsum_eq_add_tsum_ite (0 : L)]
      have h0_term : Real.exp (-Real.pi * (1 / t) * ‖((0 : L) : Euc n)‖ ^ 2) = 1 := by simp
      rw [h0_term]
      congr 1
      have hsub : (∑' v : L, if v = 0 then (0 : ℝ) else Real.exp (-Real.pi * (1 / t) * ‖(v : Euc n)‖ ^ 2)) =
          ∑' v : {v : L // (v : Euc n) ≠ 0}, Real.exp (-Real.pi * (1 / t) * ‖(v.1 : Euc n)‖ ^ 2) := by
        have h1 : (∑' v : {v : L // (v : Euc n) ≠ 0}, Real.exp (-Real.pi * (1 / t) * ‖(v.1 : Euc n)‖ ^ 2)) =
            ∑' v : L, ({v : L | (v : Euc n) ≠ 0} : Set L).indicator
              (fun v : L => Real.exp (-Real.pi * (1 / t) * ‖(v : Euc n)‖ ^ 2)) v :=
          tsum_subtype ({v : L | (v : Euc n) ≠ 0} : Set L)
            (fun v : L => Real.exp (-Real.pi * (1 / t) * ‖(v : Euc n)‖ ^ 2))
        rw [h1]
        refine tsum_congr fun v => ?_
        by_cases hv : v = 0
        · subst hv; simp
        · simp [hv]
      rw [hsub]
      refine tsum_congr fun v => ?_
      rw [integral_dirac]
      congr 1; field_simp [hm.ne']
    rw [hν_sum, hμ_sum]
    have hpois := lattice_gaussian_poisson_real hL (one_div_pos.mpr ht)
    have hpow_inv : (1 / t) ^ (-((n : ℝ) / 2)) = t ^ ((n : ℝ) / 2) := by
      rw [one_div, Real.inv_rpow ht.le, ← Real.rpow_neg ht.le, neg_neg]
    have hdiv_inv : ∀ w : dualLattice L,
        Real.exp (-Real.pi * ‖(w : Euc n)‖ ^ 2 / (1 / t)) =
          Real.exp (-Real.pi * t * ‖(w : Euc n)‖ ^ 2) := fun w => by
      congr 1; field_simp [ht.ne']
    simp_rw [hpow_inv, hdiv_inv] at hpois
    rw [hpois]
    have hcancel : t ^ (-((n : ℝ) / 2)) * ((covol L)⁻¹ * t ^ ((n : ℝ) / 2) *
        ∑' w : dualLattice L, Real.exp (-Real.pi * t * ‖(w : Euc n)‖ ^ 2)) =
        (covol L)⁻¹ * ∑' w : dualLattice L, Real.exp (-Real.pi * t * ‖(w : Euc n)‖ ^ 2) := by
      have hpow_mul : t ^ (-((n : ℝ) / 2)) * t ^ ((n : ℝ) / 2) = 1 := by
        rw [← Real.rpow_add ht, neg_add_cancel, Real.rpow_zero]
      calc t ^ (-((n : ℝ) / 2)) * ((covol L)⁻¹ * t ^ ((n : ℝ) / 2) *
            ∑' w : dualLattice L, Real.exp (-Real.pi * t * ‖(w : Euc n)‖ ^ 2))
          = (covol L)⁻¹ * (t ^ (-((n : ℝ) / 2)) * t ^ ((n : ℝ) / 2)) *
            ∑' w : dualLattice L, Real.exp (-Real.pi * t * ‖(w : Euc n)‖ ^ 2) := by ring
        _ = (covol L)⁻¹ * ∑' w : dualLattice L, Real.exp (-Real.pi * t * ‖(w : Euc n)‖ ^ 2) := by
            rw [hpow_mul, mul_one]
    exact hcancel.symm

lemma latticeCrossingPair_nu_zero {n : ℕ} (hn : 1 ≤ n) {L : Submodule ℤ (Euc n)}
    (hL : IsFullRankLattice L) :
    (latticeCrossingPair hn hL).ν.real {(0 : ℝ)} = (covol L)⁻¹ := by
  have hd_pos : 0 < (covol L)⁻¹ := inv_pos.mpr (covol_pos hL)
  have hm : (0 : ℝ) < (n : ℝ) / 2 := by positivity
  unfold Measure.real
  simp only [latticeCrossingPair]
  rw [Measure.sum_apply _ (measurableSet_singleton 0), tsum_eq_single (0 : dualLattice L)]
  · simp [Measure.smul_apply, ENNReal.toReal_ofReal hd_pos.le]
  · intro w hw
    simp only [Measure.smul_apply, smul_eq_mul]
    rw [Measure.dirac_apply' _ (measurableSet_singleton 0), Set.indicator_of_notMem, mul_zero]
    simp only [Set.mem_singleton_iff]
    have hw0 : (w : Euc n) ≠ 0 := fun h => hw (Subtype.ext h)
    have hpos : 0 < Real.pi * ‖(w : Euc n)‖ ^ 2 / ((n : ℝ) / 2) := by
      have := norm_pos_iff.mpr hw0; positivity
    exact hpos.ne'

lemma latticeCrossingPair_theta_eq {n : ℕ} (hn : 1 ≤ n) {L : Submodule ℤ (Euc n)}
    (hL : IsFullRankLattice L) {z : ℂ} (hz : 0 < z.re) :
    1 + laplaceComplex ((n : ℝ) / 2) (latticeCrossingPair hn hL).μ z =
      ∑' v : L, Complex.exp (-Real.pi * z * (‖(v : Euc n)‖ ^ 2 : ℂ)) := by
  have : Countable L := lattice_countable hL
  have hm : (0 : ℝ) < (n : ℝ) / 2 := by positivity
  have hint : Integrable (fun x : ℝ => Complex.exp (-(((n : ℝ) / 2 : ℝ) : ℂ) * z * (x : ℂ)))
      (latticeCrossingPair hn hL).μ := by
    refine ((latticeCrossingPair hn hL).hμ_int z.re hz).mono'
      (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).aestronglyMeasurable
      (Eventually.of_forall fun x => ?_)
    rw [Complex.norm_exp]
    have hre : (-(((n : ℝ) / 2 : ℝ) : ℂ) * z * (x : ℂ)).re = -((n : ℝ) / 2 * z.re * x) := by
      simp [mul_re, ofReal_re, ofReal_im]
    rw [hre]
  unfold laplaceComplex
  change Integrable _ (Measure.sum (fun v : {v : L // (v : Euc n) ≠ 0} =>
      Measure.dirac (Real.pi * ‖(v.1 : Euc n)‖ ^ 2 / ((n : ℝ) / 2)))) at hint
  change 1 + ∫ x : ℝ, Complex.exp (-(((n : ℝ) / 2 : ℝ) : ℂ) * z * (x : ℂ))
      ∂(Measure.sum (fun v : {v : L // (v : Euc n) ≠ 0} =>
        Measure.dirac (Real.pi * ‖(v.1 : Euc n)‖ ^ 2 / ((n : ℝ) / 2)))) = _
  rw [MeasureTheory.integral_sum_measure hint]
  have hsum_all : Summable (fun v : L => Complex.exp (-Real.pi * z * (‖(v : Euc n)‖ ^ 2 : ℂ))) := by
    refine Summable.of_norm_bounded (summable_exp_neg_mul_norm_sq_lattice hL (mul_pos Real.pi_pos hz) 0) fun v => ?_
    rw [Complex.norm_exp]
    have hre : (-Real.pi * z * (‖(v : Euc n)‖ ^ 2 : ℂ)).re = -(Real.pi * z.re) * ‖(v : Euc n) + 0‖ ^ 2 := by
      simp [mul_re, re_ofReal_sq, im_ofReal_sq, ofReal_re, ofReal_im]
    rw [hre]
  rw [hsum_all.tsum_eq_add_tsum_ite (0 : L)]
  have h0_term : Complex.exp (-Real.pi * z * (‖((0 : L) : Euc n)‖ ^ 2 : ℂ)) = 1 := by simp
  rw [h0_term]
  congr 1
  have hsub : (∑' v : L, if v = 0 then (0 : ℂ) else Complex.exp (-Real.pi * z * (‖(v : Euc n)‖ ^ 2 : ℂ))) =
      ∑' v : {v : L // (v : Euc n) ≠ 0}, Complex.exp (-Real.pi * z * (‖(v.1 : Euc n)‖ ^ 2 : ℂ)) := by
    have h1 : (∑' v : {v : L // (v : Euc n) ≠ 0}, Complex.exp (-Real.pi * z * (‖(v.1 : Euc n)‖ ^ 2 : ℂ))) =
        ∑' v : L, ({v : L | (v : Euc n) ≠ 0} : Set L).indicator
          (fun v : L => Complex.exp (-Real.pi * z * (‖(v : Euc n)‖ ^ 2 : ℂ))) v :=
      tsum_subtype ({v : L | (v : Euc n) ≠ 0} : Set L)
        (fun v : L => Complex.exp (-Real.pi * z * (‖(v : Euc n)‖ ^ 2 : ℂ)))
    rw [h1]
    refine tsum_congr fun v => ?_
    by_cases hv : v = 0
    · subst hv; simp
    · simp [hv]
  rw [hsub]
  refine tsum_congr fun v => ?_
  rw [integral_dirac]
  congr 1
  push_cast
  have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp [hnC]

/-- Elementary exponential-sum modulus identity:
`∑_{x ∈ S} ∑_{y ∈ S} exp(2πi ⟪x - y, w⟫) = (‖∑_{c ∈ S} exp(2πi ⟪w, c⟫)‖² : ℂ)`. -/
lemma sum_exp_inner_sub_eq_norm_sq {n : ℕ} (S : Finset (Euc n)) (w : Euc n) :
    ∑ x ∈ S, ∑ y ∈ S, Complex.exp (2 * Real.pi * Complex.I * (⟪x - y, w⟫ : ℂ)) =
      ((‖∑ c ∈ S, Complex.exp (2 * Real.pi * Complex.I * (⟪w, c⟫ : ℂ))‖ ^ 2 : ℝ) : ℂ) := by
  have hprod : ∑ x ∈ S, ∑ y ∈ S, Complex.exp (2 * Real.pi * Complex.I * (⟪x - y, w⟫ : ℂ)) =
      (∑ x ∈ S, Complex.exp (2 * Real.pi * Complex.I * (⟪w, x⟫ : ℂ))) *
        starRingEnd ℂ (∑ y ∈ S, Complex.exp (2 * Real.pi * Complex.I * (⟪w, y⟫ : ℂ))) := by
    rw [map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [← Complex.exp_conj, ← Complex.exp_add]
    congr 1
    rw [inner_sub_left, real_inner_comm x w, real_inner_comm y w]
    simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I, Complex.ofReal_sub]
    ring
  rw [hprod, Complex.mul_conj, Complex.normSq_eq_norm_sq]

/-- **Section 1 (Periodic point-set crossing pair, eqs. (3)–(4))**: Given a full-rank lattice `L`
and a nonempty finite set `S` of translates with minimum periodic distance at least `r > 0`,
constructs `CrossingPair (n / 2) (π r² / (n / 2))` with `ν({0}) = #S / covol(L)`. -/
def periodicCrossingPair {n : ℕ} (hn : 1 ≤ n) {L : Submodule ℤ (Euc n)}
    (hL : IsFullRankLattice L) {S : Finset (Euc n)} (hS : S.Nonempty)
    {r : ℝ} (hr : 0 < r)
    (hsep : ∀ v ∈ L, ∀ x ∈ S, ∀ y ∈ S, (v ≠ 0 ∨ x ≠ y) → r ≤ ‖(v : Euc n) + x - y‖) :
    CrossingPair ((n : ℝ) / 2) (Real.pi * r ^ 2 / ((n : ℝ) / 2)) where
  μ := Measure.sum (fun p : {p : L × S × S // (p.1 : Euc n) ≠ 0 ∨ p.2.1 ≠ p.2.2} =>
    ENNReal.ofReal (1 / (S.card : ℝ)) •
      Measure.dirac (Real.pi * ‖(p.1.1 : Euc n) + p.1.2.1 - p.1.2.2‖ ^ 2 / ((n : ℝ) / 2)))
  ν := Measure.sum (fun w : dualLattice L =>
    ENNReal.ofReal ((‖∑ c ∈ S, Complex.exp (2 * Real.pi * Complex.I * (⟪(w : Euc n), c⟫ : ℂ))‖ ^ 2) /
      ((S.card : ℝ) * covol L)) •
      Measure.dirac (Real.pi * ‖(w : Euc n)‖ ^ 2 / ((n : ℝ) / 2)))
  hm := by positivity
  hq := by
    have hm : (0 : ℝ) < (n : ℝ) / 2 := by positivity
    positivity
  hμ_ne := by
    intro h0
    rcases exists_shortest_vector hn hL with ⟨v, hvL, hv0, _⟩
    rcases hS with ⟨c₀, hc₀⟩
    have hN : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨c₀, hc₀⟩)
    have hval := congrArg (fun M : Measure ℝ => M Set.univ) h0
    simp only [Measure.sum_apply _ MeasurableSet.univ, Measure.smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, mul_one,
      Measure.coe_zero, Pi.zero_apply] at hval
    let p₀ : {p : L × S × S // (p.1 : Euc n) ≠ 0 ∨ p.2.1 ≠ p.2.2} :=
      ⟨(⟨v, hvL⟩, ⟨c₀, hc₀⟩, ⟨c₀, hc₀⟩), Or.inl hv0⟩
    have hpos : (0 : ENNReal) < ∑' _ : {p : L × S × S // (p.1 : Euc n) ≠ 0 ∨ p.2.1 ≠ p.2.2},
        ENNReal.ofReal (1 / (S.card : ℝ)) :=
      lt_of_lt_of_le (ENNReal.ofReal_pos.mpr (by positivity))
        (ENNReal.le_tsum (f := fun _ : {p : L × S × S // (p.1 : Euc n) ≠ 0 ∨ p.2.1 ≠ p.2.2} =>
          ENNReal.ofReal (1 / (S.card : ℝ))) p₀)
    exact hpos.ne' hval
  hμ_supp := by
    rw [Measure.sum_apply _ measurableSet_Iio]
    refine ENNReal.tsum_eq_zero.mpr fun p => ?_
    simp only [Measure.smul_apply, smul_eq_mul, Measure.dirac_apply' _ measurableSet_Iio]
    rw [Set.indicator_of_notMem, mul_zero]
    simp only [Set.mem_Iio, not_lt]
    have hdisj : (p.1.1 : Euc n) ≠ 0 ∨ (p.1.2.1 : Euc n) ≠ (p.1.2.2 : Euc n) := by
      rcases p.2 with h1 | h2
      · exact Or.inl h1
      · exact Or.inr (fun heq => h2 (Subtype.ext heq))
    have hle := hsep p.1.1.1 p.1.1.2 p.1.2.1.1 p.1.2.1.2 p.1.2.2.1 p.1.2.2.2 hdisj
    have hsq : r ^ 2 ≤ ‖(p.1.1 : Euc n) + p.1.2.1 - p.1.2.2‖ ^ 2 := pow_le_pow_left₀ hr.le hle 2
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsq Real.pi_pos.le) (by positivity)
  hν_supp := by
    rw [Measure.sum_apply _ measurableSet_Iio]
    refine ENNReal.tsum_eq_zero.mpr fun w => ?_
    simp only [Measure.smul_apply, smul_eq_mul, Measure.dirac_apply' _ measurableSet_Iio]
    rw [Set.indicator_of_notMem, mul_zero]
    simp only [Set.mem_Iio, not_lt]
    positivity
  hμ_int := by
    intro t ht
    have : Countable L := lattice_countable hL
    have hN : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hS.card_pos
    have hm : (0 : ℝ) < (n : ℝ) / 2 := by positivity
    refine MeasureTheory.integrable_sum_measure
      (fun _ => (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_lt_top.ne) ?_
    have hprod : Summable (fun p : L × S × S =>
        (1 / (S.card : ℝ)) * Real.exp (-(Real.pi * t) * ‖(p.1 : Euc n) + ((p.2.1 : Euc n) - (p.2.2 : Euc n))‖ ^ 2)) := by
      refine Summable.mul_left _ ?_
      rw [summable_prod_of_nonneg (fun _ => (Real.exp_pos _).le)]
      refine ⟨fun _ => Summable.of_finite, ?_⟩
      -- Sum over finite `S × S` first, then `L`!
      have hswap : (fun v : L => ∑' q : S × S,
          Real.exp (-(Real.pi * t) * ‖(v : Euc n) + ((q.1 : Euc n) - (q.2 : Euc n))‖ ^ 2)) =
          fun v : L => ∑ q : S × S, Real.exp (-(Real.pi * t) * ‖(v : Euc n) + ((q.1 : Euc n) - (q.2 : Euc n))‖ ^ 2) := by
        funext v; exact tsum_fintype _
      rw [hswap]
      exact summable_sum fun q _ =>
        summable_exp_neg_mul_norm_sq_lattice hL (mul_pos Real.pi_pos ht) ((q.1 : Euc n) - (q.2 : Euc n))
    have hsub := hprod.subtype (fun p : L × S × S => (p.1 : Euc n) ≠ 0 ∨ p.2.1 ≠ p.2.2)
    have hrew : (fun p : {p : L × S × S // (p.1 : Euc n) ≠ 0 ∨ p.2.1 ≠ p.2.2} =>
        ∫ x : ℝ, ‖Real.exp (-((n : ℝ) / 2 * t * x))‖
          ∂(ENNReal.ofReal (1 / (S.card : ℝ)) •
            Measure.dirac (Real.pi * ‖(p.1.1 : Euc n) + p.1.2.1 - p.1.2.2‖ ^ 2 / ((n : ℝ) / 2)))) =
        fun p => (1 / (S.card : ℝ)) *
          Real.exp (-(Real.pi * t) * ‖(p.1.1 : Euc n) + ((p.1.2.1 : Euc n) - (p.1.2.2 : Euc n))‖ ^ 2) := by
      funext p
      rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (by positivity), smul_eq_mul,
        Real.norm_of_nonneg (Real.exp_pos _).le]
      congr 2
      rw [add_sub_assoc]
      field_simp [hm.ne']
    rw [hrew]; exact hsub
  hν_int := by
    intro t ht
    have : Countable (dualLattice L) := dualLattice_countable hL
    have hN : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hS.card_pos
    have hd : 0 < covol L := covol_pos hL
    have hm : (0 : ℝ) < (n : ℝ) / 2 := by positivity
    refine MeasureTheory.integrable_sum_measure
      (fun _ => (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_lt_top.ne) ?_
    have hbase := (summable_exp_neg_mul_norm_sq_lattice (dualLattice_isFullRank hL)
      (mul_pos Real.pi_pos ht) 0).mul_left ((S.card : ℝ) / covol L)
    refine Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _) (fun w => ?_) hbase
    rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (by positivity), smul_eq_mul,
      Real.norm_of_nonneg (Real.exp_pos _).le]
    have htr : ‖∑ c ∈ S, Complex.exp (2 * Real.pi * Complex.I * (⟪(w : Euc n), c⟫ : ℂ))‖ ≤ (S.card : ℝ) := by
      calc ‖∑ c ∈ S, Complex.exp (2 * Real.pi * Complex.I * (⟪(w : Euc n), c⟫ : ℂ))‖
          ≤ ∑ c ∈ S, ‖Complex.exp (2 * Real.pi * Complex.I * (⟪(w : Euc n), c⟫ : ℂ))‖ := norm_sum_le _ _
        _ = ∑ _ ∈ S, (1 : ℝ) := by
            refine Finset.sum_congr rfl fun c _ => ?_
            rw [Complex.norm_exp]
            have : (2 * Real.pi * Complex.I * (⟪(w : Euc n), c⟫ : ℂ)).re = 0 := by
              simp [mul_re, ofReal_re, ofReal_im, I_re, I_im]
            rw [this, Real.exp_zero]
        _ = (S.card : ℝ) := by simp
    have hsq : ‖∑ c ∈ S, Complex.exp (2 * Real.pi * Complex.I * (⟪(w : Euc n), c⟫ : ℂ))‖ ^ 2 /
        ((S.card : ℝ) * covol L) ≤ (S.card : ℝ) / covol L := by
      have h1 := pow_le_pow_left₀ (norm_nonneg _) htr 2
      rw [div_le_div_iff₀ (mul_pos hN hd) hd]
      nlinarith [hd]
    have hexp : Real.exp (-((n : ℝ) / 2 * t * (Real.pi * ‖(w : Euc n)‖ ^ 2 / ((n : ℝ) / 2)))) =
        Real.exp (-(Real.pi * t) * ‖(w : Euc n) + 0‖ ^ 2) := by
      congr 1; simp; field_simp [hm.ne']
    rw [hexp]
    exact mul_le_mul_of_nonneg_right hsq (Real.exp_pos _).le
  hcross := by
    intro t ht
    have : Countable L := lattice_countable hL
    have : Countable (dualLattice L) := dualLattice_countable hL
    have hN : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hS.card_pos
    have hd : 0 < covol L := covol_pos hL
    have hm : (0 : ℝ) < (n : ℝ) / 2 := by positivity
    -- First compute `laplaceReal m ν t` as a sum over `dualLattice L`:
    have hν_int_t : Integrable (fun x : ℝ => Real.exp (-((n : ℝ) / 2 * t * x)))
        (Measure.sum (fun w : dualLattice L =>
          ENNReal.ofReal ((‖∑ c ∈ S, Complex.exp (2 * Real.pi * Complex.I * (⟪(w : Euc n), c⟫ : ℂ))‖ ^ 2) /
            ((S.card : ℝ) * covol L)) •
            Measure.dirac (Real.pi * ‖(w : Euc n)‖ ^ 2 / ((n : ℝ) / 2)))) := by
      refine MeasureTheory.integrable_sum_measure
        (fun _ => (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_lt_top.ne) ?_
      have hbase := (summable_exp_neg_mul_norm_sq_lattice (dualLattice_isFullRank hL)
        (mul_pos Real.pi_pos ht) 0).mul_left ((S.card : ℝ) / covol L)
      refine Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _) (fun w => ?_) hbase
      rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (by positivity), smul_eq_mul,
        Real.norm_of_nonneg (Real.exp_pos _).le]
      have htr : ‖∑ c ∈ S, Complex.exp (2 * Real.pi * Complex.I * (⟪(w : Euc n), c⟫ : ℂ))‖ ≤ (S.card : ℝ) := by
        calc _ ≤ ∑ c ∈ S, ‖Complex.exp (2 * Real.pi * Complex.I * (⟪(w : Euc n), c⟫ : ℂ))‖ := norm_sum_le _ _
          _ = (S.card : ℝ) := by
              have h1 : ∀ c ∈ S, ‖Complex.exp (2 * Real.pi * Complex.I * (⟪(w : Euc n), c⟫ : ℂ))‖ = 1 := fun c _ => by
                rw [Complex.norm_exp]; simp [mul_re, ofReal_re, ofReal_im, I_re, I_im]
              rw [Finset.sum_congr rfl h1]; simp
      have hsq : ‖∑ c ∈ S, Complex.exp (2 * Real.pi * Complex.I * (⟪(w : Euc n), c⟫ : ℂ))‖ ^ 2 /
          ((S.card : ℝ) * covol L) ≤ (S.card : ℝ) / covol L := by
        rw [div_le_div_iff₀ (mul_pos hN hd) hd]
        nlinarith [pow_le_pow_left₀ (norm_nonneg _) htr 2, hd]
      have hexp : Real.exp (-((n : ℝ) / 2 * t * (Real.pi * ‖(w : Euc n)‖ ^ 2 / ((n : ℝ) / 2)))) =
          Real.exp (-(Real.pi * t) * ‖(w : Euc n) + 0‖ ^ 2) := by
        congr 1; simp; field_simp [hm.ne']
      rw [hexp]; exact mul_le_mul_of_nonneg_right hsq (Real.exp_pos _).le
    have hμ_int_inv : Integrable (fun x : ℝ => Real.exp (-((n : ℝ) / 2 * (1 / t) * x)))
        (Measure.sum (fun p : {p : L × S × S // (p.1 : Euc n) ≠ 0 ∨ p.2.1 ≠ p.2.2} =>
          ENNReal.ofReal (1 / (S.card : ℝ)) •
            Measure.dirac (Real.pi * ‖(p.1.1 : Euc n) + p.1.2.1 - p.1.2.2‖ ^ 2 / ((n : ℝ) / 2)))) := by
      refine MeasureTheory.integrable_sum_measure
        (fun _ => (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_lt_top.ne) ?_
      have hprod : Summable (fun p : L × S × S =>
          (1 / (S.card : ℝ)) * Real.exp (-(Real.pi * (1 / t)) * ‖(p.1 : Euc n) + ((p.2.1 : Euc n) - (p.2.2 : Euc n))‖ ^ 2)) := by
        refine Summable.mul_left _ ?_
        rw [summable_prod_of_nonneg (fun _ => (Real.exp_pos _).le)]
        refine ⟨fun _ => Summable.of_finite, ?_⟩
        have hswap : (fun v : L => ∑' q : S × S,
            Real.exp (-(Real.pi * (1 / t)) * ‖(v : Euc n) + ((q.1 : Euc n) - (q.2 : Euc n))‖ ^ 2)) =
            fun v : L => ∑ q : S × S, Real.exp (-(Real.pi * (1 / t)) * ‖(v : Euc n) + ((q.1 : Euc n) - (q.2 : Euc n))‖ ^ 2) := by
          funext v; exact tsum_fintype _
        rw [hswap]
        exact summable_sum fun q _ =>
          summable_exp_neg_mul_norm_sq_lattice hL (mul_pos Real.pi_pos (one_div_pos.mpr ht))
            ((q.1 : Euc n) - (q.2 : Euc n))
      have hsub := hprod.subtype (fun p : L × S × S => (p.1 : Euc n) ≠ 0 ∨ p.2.1 ≠ p.2.2)
      have hrew : (fun p : {p : L × S × S // (p.1 : Euc n) ≠ 0 ∨ p.2.1 ≠ p.2.2} =>
          ∫ x : ℝ, ‖Real.exp (-((n : ℝ) / 2 * (1 / t) * x))‖
            ∂(ENNReal.ofReal (1 / (S.card : ℝ)) •
              Measure.dirac (Real.pi * ‖(p.1.1 : Euc n) + p.1.2.1 - p.1.2.2‖ ^ 2 / ((n : ℝ) / 2)))) =
          fun p => (1 / (S.card : ℝ)) *
            Real.exp (-(Real.pi * (1 / t)) * ‖(p.1.1 : Euc n) + ((p.1.2.1 : Euc n) - (p.1.2.2 : Euc n))‖ ^ 2) := by
        funext p
        rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (by positivity), smul_eq_mul,
          Real.norm_of_nonneg (Real.exp_pos _).le]
        congr 2; rw [add_sub_assoc]; field_simp [hm.ne']
      rw [hrew]; exact hsub
    -- Sum `lattice_gaussian_poisson` over `x ∈ S, y ∈ S` at `z = 1 / t`, `a = x - y`, `ξ = 0`!
    have hpois_xy : ∀ x y : Euc n,
        ∑' v : L, Complex.exp (-Real.pi * ((1 / t : ℝ) : ℂ) * (‖(x - y) + (v : Euc n)‖ ^ 2 : ℂ)) =
          (((covol L)⁻¹ : ℝ) : ℂ) * (((1 / t : ℝ) : ℂ) ^ (-(n : ℂ) / 2)) *
            ∑' w : dualLattice L,
              Complex.exp (2 * Real.pi * Complex.I * (⟪x - y, (w : Euc n)⟫ : ℂ) -
                Real.pi * (‖(w : Euc n)‖ ^ 2 : ℂ) / ((1 / t : ℝ) : ℂ)) := by
      intro x y
      simpa using lattice_gaussian_poisson hL (z := ((1 / t : ℝ) : ℂ))
        (by simpa using one_div_pos.mpr ht) (x - y) 0
    have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
    have hdiv_t : ∀ c : ℂ, c / ((1 / t : ℝ) : ℂ) = c * (t : ℂ) := fun c => by
      rw [Complex.ofReal_div, Complex.ofReal_one]
      field_simp [htC]
    have hsum_w : ∀ x y : Euc n, Summable (fun w : dualLattice L =>
        Complex.exp (2 * Real.pi * Complex.I * (⟪x - y, (w : Euc n)⟫ : ℂ) -
          Real.pi * (‖(w : Euc n)‖ ^ 2 : ℂ) / ((1 / t : ℝ) : ℂ))) := by
      intro x y
      refine Summable.of_norm_bounded (summable_exp_neg_mul_norm_sq_lattice (dualLattice_isFullRank hL)
        (mul_pos Real.pi_pos ht) 0) fun w => ?_
      rw [Complex.norm_exp]
      have hre : (2 * Real.pi * Complex.I * (⟪x - y, (w : Euc n)⟫ : ℂ) -
          Real.pi * (‖(w : Euc n)‖ ^ 2 : ℂ) / ((1 / t : ℝ) : ℂ)).re =
          -(Real.pi * t) * ‖(w : Euc n) + 0‖ ^ 2 := by
        rw [hdiv_t]
        simp [sub_re, mul_re, re_ofReal_sq, im_ofReal_sq, ofReal_re, ofReal_im, I_re, I_im]; ring
      rw [hre]
    have hsum_C : ∑ x ∈ S, ∑ y ∈ S,
          (∑' v : L, Complex.exp (-Real.pi * ((1 / t : ℝ) : ℂ) * (‖(x - y) + (v : Euc n)‖ ^ 2 : ℂ))) =
        (((covol L)⁻¹ : ℝ) : ℂ) * (((1 / t : ℝ) : ℂ) ^ (-(n : ℂ) / 2)) *
          ∑' w : dualLattice L,
            ((‖∑ c ∈ S, Complex.exp (2 * Real.pi * Complex.I * (⟪(w : Euc n), c⟫ : ℂ))‖ ^ 2 : ℝ) : ℂ) *
              Complex.exp (-Real.pi * (t : ℂ) * (‖(w : Euc n)‖ ^ 2 : ℂ)) := by
      simp_rw [hpois_xy, ← Finset.mul_sum]
      congr 1
      have h1 : ∀ x ∈ S, ∑ y ∈ S, (∑' w : dualLattice L,
          Complex.exp (2 * Real.pi * Complex.I * (⟪x - y, (w : Euc n)⟫ : ℂ) -
            Real.pi * (‖(w : Euc n)‖ ^ 2 : ℂ) / ((1 / t : ℝ) : ℂ))) =
          ∑' w : dualLattice L, ∑ y ∈ S,
            Complex.exp (2 * Real.pi * Complex.I * (⟪x - y, (w : Euc n)⟫ : ℂ) -
              Real.pi * (‖(w : Euc n)‖ ^ 2 : ℂ) / ((1 / t : ℝ) : ℂ)) := fun x _ =>
        (Summable.tsum_finsetSum (fun y _ => hsum_w x y)).symm
      rw [Finset.sum_congr rfl h1, ← Summable.tsum_finsetSum (fun x _ => summable_sum fun y _ => hsum_w x y)]
      refine tsum_congr fun w => ?_
      have hfac : ∀ x y : Euc n,
          Complex.exp (2 * Real.pi * Complex.I * (⟪x - y, (w : Euc n)⟫ : ℂ) -
            Real.pi * (‖(w : Euc n)‖ ^ 2 : ℂ) / ((1 / t : ℝ) : ℂ)) =
          Complex.exp (2 * Real.pi * Complex.I * (⟪x - y, (w : Euc n)⟫ : ℂ)) *
            Complex.exp (-Real.pi * (t : ℂ) * (‖(w : Euc n)‖ ^ 2 : ℂ)) := fun x y => by
        rw [← Complex.exp_add]
        congr 1
        rw [hdiv_t]
        ring
      simp_rw [hfac, ← Finset.sum_mul]
      rw [sum_exp_inner_sub_eq_norm_sq S (w : Euc n)]
    -- Take real parts and divide by `S.card`!
    have hre := congrArg Complex.re hsum_C
    have hpow : ((1 / t : ℝ) : ℂ) ^ (-(n : ℂ) / 2) = ((t ^ ((n : ℝ) / 2) : ℝ) : ℂ) := by
      rw [ofReal_cpow_neg_div_two (one_div_pos.mpr ht) n]
      congr 1
      rw [one_div, Real.inv_rpow ht.le, ← Real.rpow_neg ht.le, neg_neg]
    have hLHS_real : (∑ x ∈ S, ∑ y ∈ S,
          ∑' v : L, Complex.exp (-Real.pi * ((1 / t : ℝ) : ℂ) * (‖(x - y) + (v : Euc n)‖ ^ 2 : ℂ))).re =
        ∑ x ∈ S, ∑ y ∈ S, ∑' v : L, Real.exp (-Real.pi * (1 / t) * ‖(v : Euc n) + x - y‖ ^ 2) := by
      rw [Complex.re_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Complex.re_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      have hterm : (∑' v : L, Complex.exp (-Real.pi * ((1 / t : ℝ) : ℂ) * (‖(x - y) + (v : Euc n)‖ ^ 2 : ℂ))) =
          ((∑' v : L, Real.exp (-Real.pi * (1 / t) * ‖(v : Euc n) + x - y‖ ^ 2) : ℝ) : ℂ) := by
        rw [Complex.ofReal_tsum]
        refine tsum_congr fun v => ?_
        rw [Complex.ofReal_exp]
        congr 1
        have hadd : (x - y) + (v : Euc n) = (v : Euc n) + x - y := by abel
        rw [hadd]; push_cast; ring
      rw [hterm, Complex.ofReal_re]
    have hRHS_real : ((((covol L)⁻¹ : ℝ) : ℂ) * (((1 / t : ℝ) : ℂ) ^ (-(n : ℂ) / 2)) *
          ∑' w : dualLattice L,
            ((‖∑ c ∈ S, Complex.exp (2 * Real.pi * Complex.I * (⟪(w : Euc n), c⟫ : ℂ))‖ ^ 2 : ℝ) : ℂ) *
              Complex.exp (-Real.pi * (t : ℂ) * (‖(w : Euc n)‖ ^ 2 : ℂ))).re =
        (covol L)⁻¹ * t ^ ((n : ℝ) / 2) *
          ∑' w : dualLattice L,
            ‖∑ c ∈ S, Complex.exp (2 * Real.pi * Complex.I * (⟪(w : Euc n), c⟫ : ℂ))‖ ^ 2 *
              Real.exp (-Real.pi * t * ‖(w : Euc n)‖ ^ 2) := by
      rw [hpow]
      have htsum_eq : (∑' w : dualLattice L,
            ((‖∑ c ∈ S, Complex.exp (2 * Real.pi * Complex.I * (⟪(w : Euc n), c⟫ : ℂ))‖ ^ 2 : ℝ) : ℂ) *
              Complex.exp (-Real.pi * (t : ℂ) * (‖(w : Euc n)‖ ^ 2 : ℂ))) =
          ((∑' w : dualLattice L,
            ‖∑ c ∈ S, Complex.exp (2 * Real.pi * Complex.I * (⟪(w : Euc n), c⟫ : ℂ))‖ ^ 2 *
              Real.exp (-Real.pi * t * ‖(w : Euc n)‖ ^ 2) : ℝ) : ℂ) := by
        rw [Complex.ofReal_tsum]
        refine tsum_congr fun w => ?_
        rw [Complex.ofReal_mul, Complex.ofReal_exp]
        congr 2; push_cast; ring
      rw [htsum_eq]
      simp [mul_re, ofReal_re, ofReal_im]
    rw [hLHS_real, hRHS_real] at hre
    -- Now connect `laplaceReal` of `μ` and `ν` to the two sides of `hre`!
    unfold laplaceReal
    rw [MeasureTheory.integral_sum_measure hν_int_t, MeasureTheory.integral_sum_measure hμ_int_inv]
    have hν_eval : (∑' w : dualLattice L,
        ∫ x : ℝ, Real.exp (-((n : ℝ) / 2 * t * x))
          ∂(ENNReal.ofReal ((‖∑ c ∈ S, Complex.exp (2 * Real.pi * Complex.I * (⟪(w : Euc n), c⟫ : ℂ))‖ ^ 2) /
            ((S.card : ℝ) * covol L)) •
            Measure.dirac (Real.pi * ‖(w : Euc n)‖ ^ 2 / ((n : ℝ) / 2)))) =
        ((S.card : ℝ) * covol L)⁻¹ *
          ∑' w : dualLattice L,
            ‖∑ c ∈ S, Complex.exp (2 * Real.pi * Complex.I * (⟪(w : Euc n), c⟫ : ℂ))‖ ^ 2 *
              Real.exp (-Real.pi * t * ‖(w : Euc n)‖ ^ 2) := by
      rw [← tsum_mul_left]
      refine tsum_congr fun w => ?_
      rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (by positivity), smul_eq_mul]
      have hexp : Real.exp (-((n : ℝ) / 2 * t * (Real.pi * ‖(w : Euc n)‖ ^ 2 / ((n : ℝ) / 2)))) =
          Real.exp (-Real.pi * t * ‖(w : Euc n)‖ ^ 2) := by
        congr 1; field_simp [hm.ne']
      rw [hexp]; ring
    have hμ_eval : 1 + (∑' p : {p : L × S × S // (p.1 : Euc n) ≠ 0 ∨ p.2.1 ≠ p.2.2},
        ∫ x : ℝ, Real.exp (-((n : ℝ) / 2 * (1 / t) * x))
          ∂(ENNReal.ofReal (1 / (S.card : ℝ)) •
            Measure.dirac (Real.pi * ‖(p.1.1 : Euc n) + p.1.2.1 - p.1.2.2‖ ^ 2 / ((n : ℝ) / 2)))) =
        (S.card : ℝ)⁻¹ * ∑ x ∈ S, ∑ y ∈ S,
          ∑' v : L, Real.exp (-Real.pi * (1 / t) * ‖(v : Euc n) + x - y‖ ^ 2) := by
      let F : L × S × S → ℝ := fun p => Real.exp (-Real.pi * (1 / t) * ‖(p.1 : Euc n) + p.2.1 - p.2.2‖ ^ 2)
      have hF_v : ∀ x y : Euc n, Summable (fun v : L => Real.exp (-Real.pi * (1 / t) * ‖(v : Euc n) + x - y‖ ^ 2)) :=
        fun x y => by
          simpa [neg_mul, add_sub_assoc] using summable_exp_neg_mul_norm_sq_lattice hL
            (mul_pos Real.pi_pos (one_div_pos.mpr ht)) (x - y)
      have hprod_sum : Summable F := by
        rw [summable_prod_of_nonneg (fun _ => (Real.exp_pos _).le)]
        refine ⟨fun _ => Summable.of_finite, ?_⟩
        have hswap : (fun v : L => ∑' q : S × S, F (v, q)) = fun v : L => ∑ q : S × S, F (v, q) := by
          funext v; exact tsum_fintype _
        rw [hswap]
        exact summable_sum fun q _ => hF_v q.1 q.2
      have htot : ∑ x ∈ S, ∑ y ∈ S, ∑' v : L, Real.exp (-Real.pi * (1 / t) * ‖(v : Euc n) + x - y‖ ^ 2) =
          ∑' p : L × S × S, F p := by
        have h1 : ∀ x ∈ S, ∑ y ∈ S, ∑' v : L, Real.exp (-Real.pi * (1 / t) * ‖(v : Euc n) + x - y‖ ^ 2) =
            ∑' v : L, ∑ y ∈ S, Real.exp (-Real.pi * (1 / t) * ‖(v : Euc n) + x - y‖ ^ 2) :=
          fun x _ => (Summable.tsum_finsetSum (fun y _ => hF_v x y)).symm
        rw [Finset.sum_congr rfl h1, ← Summable.tsum_finsetSum (fun x _ => summable_sum fun y _ => hF_v x y),
          hprod_sum.tsum_prod]
        refine tsum_congr fun v => ?_
        rw [tsum_fintype, Fintype.sum_prod_type]
        rw [← Finset.sum_attach S]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [← Finset.sum_attach S]
        rfl
      rw [htot]
      let diag : Finset (L × S × S) := Finset.univ.image (fun x : S => ((0 : L), x, x))
      rw [tsum_eq_sum_add_tsum_compl_real hprod_sum diag]
      have hdiag_sum : ∑ p ∈ diag, F p = (S.card : ℝ) := by
        rw [Finset.sum_image (by intro a _ b _ h; exact (Prod.mk.inj (Prod.mk.inj h).2).1)]
        simp [F, Finset.card_attach]
      rw [hdiag_sum, mul_add, inv_mul_cancel₀ hN.ne']
      congr 1
      rw [← tsum_mul_left]
      let heq_sub : ({p : L × S × S // p ∉ (diag : Set (L × S × S))}) ≃
          {p : L × S × S // (p.1 : Euc n) ≠ 0 ∨ p.2.1 ≠ p.2.2} :=
        Equiv.subtypeEquivRight fun p => by
          simp only [Finset.mem_coe, diag, Finset.mem_image, Finset.mem_univ, true_and, not_exists]
          constructor
          · intro h
            by_contra hall; push Not at hall
            exact h p.2.1 (Prod.ext (Subtype.ext hall.1.symm) (Prod.ext rfl hall.2))
          · rintro (hv | hxy) x hx
            · have := congrArg Prod.fst hx; exact hv (by simp [← this])
            · have h2 := congrArg Prod.snd hx
              have h21 := congrArg Prod.fst h2
              have h22 := congrArg Prod.snd h2
              exact hxy (h21.symm.trans h22)
      rw [← heq_sub.tsum_eq]
      refine tsum_congr fun p => ?_
      rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (by positivity), smul_eq_mul]
      simp only [heq_sub, Equiv.subtypeEquivRight_apply_coe, one_div, F]
      congr 2
      have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp [hn0, ht.ne']
    rw [hν_eval, hμ_eval, hre]
    have hpow_c : t ^ (-((n : ℝ) / 2)) * t ^ ((n : ℝ) / 2) = 1 := by
      rw [← Real.rpow_add ht, neg_add_cancel, Real.rpow_zero]
    calc ((S.card : ℝ) * covol L)⁻¹ * _
        = (S.card : ℝ)⁻¹ * (covol L)⁻¹ * (1 * _) := by rw [mul_inv, one_mul]
      _ = (S.card : ℝ)⁻¹ * (covol L)⁻¹ * (t ^ (-((n : ℝ) / 2)) * t ^ ((n : ℝ) / 2) * _) := by
          rw [hpow_c]
      _ = t ^ (-((n : ℝ) / 2)) * ((S.card : ℝ)⁻¹ * ((covol L)⁻¹ * t ^ ((n : ℝ) / 2) * _)) := by ring

lemma periodicCrossingPair_nu_zero {n : ℕ} (hn : 1 ≤ n) {L : Submodule ℤ (Euc n)}
    (hL : IsFullRankLattice L) {S : Finset (Euc n)} (hS : S.Nonempty)
    {r : ℝ} (hr : 0 < r)
    (hsep : ∀ v ∈ L, ∀ x ∈ S, ∀ y ∈ S, (v ≠ 0 ∨ x ≠ y) → r ≤ ‖(v : Euc n) + x - y‖) :
    (periodicCrossingPair hn hL hS hr hsep).ν.real {(0 : ℝ)} = (S.card : ℝ) / covol L := by
  have hN : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hS.card_pos
  have hd : 0 < covol L := covol_pos hL
  have hm : (0 : ℝ) < (n : ℝ) / 2 := by positivity
  unfold Measure.real
  simp only [periodicCrossingPair]
  rw [Measure.sum_apply _ (measurableSet_singleton 0), tsum_eq_single (0 : dualLattice L)]
  · simp only [Measure.smul_apply, smul_eq_mul, ZeroMemClass.coe_zero, norm_zero, sq, mul_zero, zero_div,
      inner_zero_left, Complex.ofReal_zero, Complex.exp_zero, Finset.sum_const, nsmul_eq_mul,
      Complex.norm_natCast, mul_one]
    rw [Measure.dirac_apply' _ (measurableSet_singleton 0), Set.indicator_of_mem (Set.mem_singleton 0),
      Pi.one_apply, mul_one, ENNReal.toReal_ofReal (by positivity)]
    field_simp [hN.ne', hd.ne']
  · intro w hw
    simp only [Measure.smul_apply, smul_eq_mul]
    rw [Measure.dirac_apply' _ (measurableSet_singleton 0), Set.indicator_of_notMem, mul_zero]
    simp only [Set.mem_singleton_iff]
    have hw0 : (w : Euc n) ≠ 0 := fun h => hw (Subtype.ext h)
    have hpos : 0 < Real.pi * ‖(w : Euc n)‖ ^ 2 / ((n : ℝ) / 2) := by
      have := norm_pos_iff.mpr hw0; positivity
    exact hpos.ne'

/-- **Section 9 (Cohn–Elkies summation inequality on periodic packings)**:
For any Cohn–Elkies admissible `g` at radius `r` and any `r`-separated periodic point set `(L, S)`,
`#S / covol(L) ≤ g(0) / ĝ(0)`. -/
theorem ce_periodic_density_bound {n : ℕ} {L : Submodule ℤ (Euc n)}
    (hL : IsFullRankLattice L) {S : Finset (Euc n)} (hS : S.Nonempty)
    {r : ℝ} {g : Euc n → ℝ} (hg : IsCEAdmissible r g)
    (hsep : ∀ v ∈ L, ∀ x ∈ S, ∀ y ∈ S, (v ≠ 0 ∨ x ≠ y) → r ≤ ‖(v : Euc n) + x - y‖) :
    (S.card : ℝ) / covol L ≤ g 0 / (fourierReal g 0).re := by
  rcases hg with ⟨_, hg_cont, _, ⟨η, hη, C, hC, hdec_g, hdec_hat⟩, hg_nonpos, hg_hat_nn, hg_hat0_pos⟩
  have hN : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hS.card_pos
  have hd : 0 < covol L := covol_pos hL
  let h : Euc n → ℂ := fun v => (g v : ℂ)
  have hc : Continuous h := Complex.continuous_ofReal.comp hg_cont
  have hdecay : ∃ η' : ℝ, 0 < η' ∧ ∃ C' : ℝ, 0 < C' ∧
      ∀ v : Euc n, ‖h v‖ ≤ C' * (1 + ‖v‖) ^ (-(n : ℝ) - η') :=
    ⟨η, hη, C, hC, fun v => by simpa [h, Complex.norm_real] using hdec_g v⟩
  have hhat_sum : Summable (fun w : dualLattice L => 𝓕 h (w : Euc n)) := by
    refine Summable.of_norm_bounded
      ((summable_one_add_norm_rpow_lattice (dualLattice_isFullRank hL) hη 0).mul_left C) fun w => ?_
    simpa [h, fourierReal] using hdec_hat (w : Euc n)
  have hhat_w_sum : ∀ x y : Euc n, Summable (fun w : dualLattice L =>
      𝓕 h (w : Euc n) * Complex.exp (2 * Real.pi * Complex.I * (⟪x - y, (w : Euc n)⟫ : ℂ))) := by
    intro x y
    refine Summable.of_norm_bounded hhat_sum.norm fun w => ?_
    rw [norm_mul, Complex.norm_exp]
    have : (2 * Real.pi * Complex.I * (⟪x - y, (w : Euc n)⟫ : ℂ)).re = 0 := by
      simp [mul_re, ofReal_re, ofReal_im, I_re, I_im]
    rw [this, Real.exp_zero, mul_one]
  have hpois_xy : ∀ x y : Euc n,
      ∑' v : L, h ((x - y) + (v : Euc n)) =
        (((covol L)⁻¹ : ℝ) : ℂ) * ∑' w : dualLattice L,
          𝓕 h (w : Euc n) * Complex.exp (2 * Real.pi * Complex.I * (⟪x - y, (w : Euc n)⟫ : ℂ)) :=
    fun x y => lattice_poisson_summation hL hc hdecay hhat_sum (x - y)
  have hsum_C : ∑ x ∈ S, ∑ y ∈ S, (∑' v : L, h ((x - y) + (v : Euc n))) =
      (((covol L)⁻¹ : ℝ) : ℂ) * ∑' w : dualLattice L,
        𝓕 h (w : Euc n) *
          ((‖∑ c ∈ S, Complex.exp (2 * Real.pi * Complex.I * (⟪(w : Euc n), c⟫ : ℂ))‖ ^ 2 : ℝ) : ℂ) := by
    simp_rw [hpois_xy, ← Finset.mul_sum]
    congr 1
    have h1 : ∀ x ∈ S, ∑ y ∈ S, (∑' w : dualLattice L,
        𝓕 h (w : Euc n) * Complex.exp (2 * Real.pi * Complex.I * (⟪x - y, (w : Euc n)⟫ : ℂ))) =
        ∑' w : dualLattice L, ∑ y ∈ S,
          𝓕 h (w : Euc n) * Complex.exp (2 * Real.pi * Complex.I * (⟪x - y, (w : Euc n)⟫ : ℂ)) :=
      fun x _ => (Summable.tsum_finsetSum (fun y _ => hhat_w_sum x y)).symm
    rw [Finset.sum_congr rfl h1, ← Summable.tsum_finsetSum (fun x _ => summable_sum fun y _ => hhat_w_sum x y)]
    refine tsum_congr fun w => ?_
    simp_rw [← Finset.mul_sum]
    rw [sum_exp_inner_sub_eq_norm_sq S (w : Euc n)]
  have hre := congrArg Complex.re hsum_C
  -- Upper bound LHS by `N * g 0`:
  have hLHS_le : (∑ x ∈ S, ∑ y ∈ S, (∑' v : L, h ((x - y) + (v : Euc n)))).re ≤ (S.card : ℝ) * g 0 := by
    rw [Complex.re_sum]
    have hxy_le : ∀ x ∈ S, ∀ y ∈ S,
        (∑' v : L, h ((x - y) + (v : Euc n))).re ≤ if x = y then g 0 else 0 := by
      intro x hx y hy
      have hsum_v : Summable (fun v : L => g ((x - y) + (v : Euc n))) := by
        refine Summable.of_norm_bounded
          ((summable_one_add_norm_rpow_lattice hL hη (x - y)).mul_left C) fun v => ?_
        simpa [add_comm] using hdec_g ((x - y) + (v : Euc n))
      have hre_v : (∑' v : L, h ((x - y) + (v : Euc n))).re =
          ∑' v : L, g ((x - y) + (v : Euc n)) := by
        have : (∑' v : L, h ((x - y) + (v : Euc n))) =
            ((∑' v : L, g ((x - y) + (v : Euc n)) : ℝ) : ℂ) := by
          rw [Complex.ofReal_tsum]
        rw [this, Complex.ofReal_re]
      rw [hre_v]
      by_cases hxy : x = y
      · subst hxy
        simp only [↓reduceIte]
        rw [hsum_v.tsum_eq_add_tsum_ite (0 : L)]
        have h0 : g ((x - x) + ((0 : L) : Euc n)) = g 0 := by simp
        rw [h0]
        have hnonpos : (∑' v : L, if v = 0 then (0 : ℝ) else g ((x - x) + (v : Euc n))) ≤ 0 := by
          refine tsum_nonpos fun v => ?_
          split_ifs with hv
          · exact le_rfl
          · have hv0 : (v : Euc n) ≠ 0 := fun h => hv (Subtype.ext h)
            have hdist := hsep v.1 v.2 x hx x hx (Or.inl hv0)
            have hadd : (x - x) + (v : Euc n) = (v : Euc n) + x - x := by abel
            rw [hadd]
            exact hg_nonpos _ hdist
        linarith
      · simp only [hxy, ↓reduceIte]
        refine tsum_nonpos fun v => ?_
        have hdist := hsep v.1 v.2 x hx y hy (Or.inr hxy)
        have hadd : (x - y) + (v : Euc n) = (v : Euc n) + x - y := by abel
        rw [hadd]
        exact hg_nonpos _ hdist
    calc ∑ x ∈ S, (∑ y ∈ S, ∑' v : L, h ((x - y) + (v : Euc n))).re
        = ∑ x ∈ S, ∑ y ∈ S, (∑' v : L, h ((x - y) + (v : Euc n))).re := by
          refine Finset.sum_congr rfl fun x _ => Complex.re_sum _ _
      _ ≤ ∑ x ∈ S, ∑ y ∈ S, (if x = y then g 0 else 0) :=
          Finset.sum_le_sum fun x hx => Finset.sum_le_sum fun y hy => hxy_le x hx y hy
      _ = (S.card : ℝ) * g 0 := by
          simp [Finset.sum_ite_eq]
  -- Lower bound RHS by `d⁻¹ * N² * (fourierReal g 0).re`:
  have hRHS_ge : (covol L)⁻¹ * ((S.card : ℝ) ^ 2 * (fourierReal g 0).re) ≤
      ((((covol L)⁻¹ : ℝ) : ℂ) * ∑' w : dualLattice L,
        𝓕 h (w : Euc n) *
          ((‖∑ c ∈ S, Complex.exp (2 * Real.pi * Complex.I * (⟪(w : Euc n), c⟫ : ℂ))‖ ^ 2 : ℝ) : ℂ)).re := by
    have hsum_R : Summable (fun w : dualLattice L =>
        (fourierReal g (w : Euc n)).re *
          ‖∑ c ∈ S, Complex.exp (2 * Real.pi * Complex.I * (⟪(w : Euc n), c⟫ : ℂ))‖ ^ 2) := by
      refine Summable.of_nonneg_of_le (fun w => mul_nonneg (hg_hat_nn w.1).2 (sq_nonneg _))
        (fun w => ?_) (hhat_sum.norm.mul_right ((S.card : ℝ) ^ 2))
      have htr : ‖∑ c ∈ S, Complex.exp (2 * Real.pi * Complex.I * (⟪(w : Euc n), c⟫ : ℂ))‖ ≤ (S.card : ℝ) := by
        calc _ ≤ ∑ c ∈ S, ‖Complex.exp (2 * Real.pi * Complex.I * (⟪(w : Euc n), c⟫ : ℂ))‖ := norm_sum_le _ _
          _ = (S.card : ℝ) := by
              have h1 : ∀ c ∈ S, ‖Complex.exp (2 * Real.pi * Complex.I * (⟪(w : Euc n), c⟫ : ℂ))‖ = 1 := fun c _ => by
                rw [Complex.norm_exp]; simp [mul_re, ofReal_re, ofReal_im, I_re, I_im]
              rw [Finset.sum_congr rfl h1]; simp
      have hre_le : (fourierReal g (w : Euc n)).re ≤ ‖𝓕 h (w : Euc n)‖ :=
        Complex.re_le_norm (𝓕 h (w : Euc n))
      exact mul_le_mul hre_le (pow_le_pow_left₀ (norm_nonneg _) htr 2) (sq_nonneg _) (norm_nonneg _)
    have htsum_C : (∑' w : dualLattice L,
        𝓕 h (w : Euc n) *
          ((‖∑ c ∈ S, Complex.exp (2 * Real.pi * Complex.I * (⟪(w : Euc n), c⟫ : ℂ))‖ ^ 2 : ℝ) : ℂ)) =
        ((∑' w : dualLattice L,
          (fourierReal g (w : Euc n)).re *
            ‖∑ c ∈ S, Complex.exp (2 * Real.pi * Complex.I * (⟪(w : Euc n), c⟫ : ℂ))‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.ofReal_tsum]
      refine tsum_congr fun w => ?_
      have hreal : 𝓕 h (w : Euc n) = ((fourierReal g (w : Euc n)).re : ℂ) := by
        apply Complex.ext
        · rfl
        · exact (hg_hat_nn w.1).1
      rw [hreal, ← Complex.ofReal_mul]
    rw [htsum_C]
    simp only [mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hd.le)
    have hterm0 := hsum_R.le_tsum (0 : dualLattice L)
      (fun w _ => mul_nonneg (hg_hat_nn w.1).2 (sq_nonneg _))
    simpa [mul_comm] using hterm0
  have hineq : (covol L)⁻¹ * ((S.card : ℝ) ^ 2 * (fourierReal g 0).re) ≤ (S.card : ℝ) * g 0 :=
    hRHS_ge.trans (hre.symm.trans_le hLHS_le)
  rw [div_le_div_iff₀ hd hg_hat0_pos]
  have hmul := mul_le_mul_of_nonneg_left hineq hd.le
  rw [← mul_assoc, mul_inv_cancel₀ hd.ne', one_mul] at hmul
  nlinarith [hN]

/-! ### 7. Consequences 4–5: Signed Two-Point Identity (eq. 53) & Shifted Dual Theta Bound (eq. 56) -/

/-- Exact integer inner product `⟪v, w⟫ ∈ ℤ` for `v ∈ L, w ∈ L*`. -/
def dualPairingInt {n : ℕ} {L : Submodule ℤ (Euc n)} (v : L) (w : dualLattice L) : ℤ :=
  (w.2 v.1 v.2).choose

lemma dualPairingInt_cast {n : ℕ} {L : Submodule ℤ (Euc n)} (v : L) (w : dualLattice L) :
    (dualPairingInt v w : ℝ) = ⟪(v : Euc n), (w : Euc n)⟫ := by
  rw [real_inner_comm]
  exact (w.2 v.1 v.2).choose_spec.symm

lemma exp_pi_I_mul_int (k : ℤ) :
    Complex.exp (Real.pi * Complex.I * (k : ℂ)) = (((-1 : ℝ) ^ k : ℝ) : ℂ) := by
  have h1 : Complex.exp (Real.pi * Complex.I * (k : ℂ)) = (Complex.exp (Real.pi * Complex.I)) ^ k := by
    rw [← Complex.exp_int_mul, mul_comm]
  rw [h1, Complex.exp_pi_mul_I, Complex.ofReal_zpow, Complex.ofReal_neg, Complex.ofReal_one]

/-- **Section 11.1 (Signed two-point identity, eq. (53))**:
For `a > 0`, `b : ℝ`, and any full-rank lattice `L ⊂ ℝ^n`:
`‖∑_{v ∈ L} exp(-π (a + i b) ‖v‖²)‖² = ((2a)^(-n/2) / covol L) *
  ∑_{(v, w) ∈ L × L*} (-1)^{⟪v, w⟫} exp(-π a ‖v‖² / 2 - π ‖w - b v‖² / (2a))`,
with the double sum absolutely summable. -/
theorem lattice_two_point_identity {n : ℕ} {L : Submodule ℤ (Euc n)} (hL : IsFullRankLattice L)
    {a : ℝ} (ha : 0 < a) (b : ℝ) :
    Summable (fun p : L × dualLattice L =>
        Real.exp (-Real.pi * a * ‖(p.1 : Euc n)‖ ^ 2 / 2 -
          Real.pi * ‖(p.2 : Euc n) - b • (p.1 : Euc n)‖ ^ 2 / (2 * a))) ∧
    ‖∑' v : L, Complex.exp (-Real.pi * ((a : ℂ) + (b : ℂ) * Complex.I) * (‖(v : Euc n)‖ ^ 2 : ℂ))‖ ^ 2 =
      ((2 * a) ^ (-((n : ℝ) / 2)) / covol L) *
        ∑' p : L × dualLattice L,
          ((-1 : ℝ) ^ (dualPairingInt p.1 p.2)) *
            Real.exp (-Real.pi * a * ‖(p.1 : Euc n)‖ ^ 2 / 2 -
              Real.pi * ‖(p.2 : Euc n) - b • (p.1 : Euc n)‖ ^ 2 / (2 * a)) := by
  -- Step 1: Absolute summability of the double sum over `L × L*`.
  let θ : ℝ := min (1 / 2) (a ^ 2 / (4 * (b ^ 2 + 1)))
  have hθ_pos : 0 < θ := lt_min (by norm_num) (by positivity)
  have hθ_le_half : θ ≤ 1 / 2 := min_le_left _ _
  have hθ_le_b : θ ≤ a ^ 2 / (4 * (b ^ 2 + 1)) := min_le_right _ _
  have hquad_lb : ∀ (v : L) (w : dualLattice L),
      Real.pi * (a / 4) * ‖(v : Euc n)‖ ^ 2 + Real.pi * (θ / (4 * a)) * ‖(w : Euc n)‖ ^ 2 ≤
        Real.pi * a * ‖(v : Euc n)‖ ^ 2 / 2 + Real.pi * ‖(w : Euc n) - b • (v : Euc n)‖ ^ 2 / (2 * a) := by
    intro v w
    have htri : ‖(w : Euc n)‖ ≤ ‖(w : Euc n) - b • (v : Euc n)‖ + |b| * ‖(v : Euc n)‖ := by
      have h1 := norm_add_le ((w : Euc n) - b • (v : Euc n)) (b • (v : Euc n))
      rw [sub_add_cancel, norm_smul, Real.norm_eq_abs] at h1
      exact h1
    have hsq : ‖(w : Euc n)‖ ^ 2 ≤ 2 * ‖(w : Euc n) - b • (v : Euc n)‖ ^ 2 + 2 * b ^ 2 * ‖(v : Euc n)‖ ^ 2 := by
      have h1 : ‖(w : Euc n)‖ ^ 2 ≤ (‖(w : Euc n) - b • (v : Euc n)‖ + |b| * ‖(v : Euc n)‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) htri 2
      have h2 : (|b| * ‖(v : Euc n)‖) ^ 2 = b ^ 2 * ‖(v : Euc n)‖ ^ 2 := by
        rw [mul_pow, sq_abs]
      nlinarith [sq_nonneg (‖(w : Euc n) - b • (v : Euc n)‖ - |b| * ‖(v : Euc n)‖)]
    have hθb : θ * b ^ 2 / (2 * a) ≤ a / 4 := by
      have h1 : θ * (b ^ 2 + 1) ≤ a ^ 2 / 4 := by
        have hdiv : θ ≤ (a ^ 2 / 4) / (b ^ 2 + 1) := by
          refine hθ_le_b.trans_eq ?_; rw [div_mul_eq_div_div]
        exact (le_div_iff₀ (show 0 < b ^ 2 + 1 by positivity)).mp hdiv
      have h2 : θ * b ^ 2 ≤ a ^ 2 / 4 := by nlinarith [hθ_pos]
      rw [div_le_iff₀ (by positivity)]
      nlinarith [ha]
    have hterm1 : θ * ‖(w : Euc n) - b • (v : Euc n)‖ ^ 2 / (2 * a) ≤
        ‖(w : Euc n) - b • (v : Euc n)‖ ^ 2 / (2 * a) := by
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      nlinarith [sq_nonneg ‖(w : Euc n) - b • (v : Euc n)‖]
    have hterm2 : (θ / (4 * a)) * ‖(w : Euc n)‖ ^ 2 - (θ * b ^ 2 / (2 * a)) * ‖(v : Euc n)‖ ^ 2 ≤
        θ * ‖(w : Euc n) - b • (v : Euc n)‖ ^ 2 / (2 * a) := by
      have hmul := mul_le_mul_of_nonneg_left hsq (show 0 ≤ θ / (4 * a) by positivity)
      have hrw1 : θ / (4 * a) * (2 * ‖(w : Euc n) - b • (v : Euc n)‖ ^ 2 + 2 * b ^ 2 * ‖(v : Euc n)‖ ^ 2) =
          θ * ‖(w : Euc n) - b • (v : Euc n)‖ ^ 2 / (2 * a) + (θ * b ^ 2 / (2 * a)) * ‖(v : Euc n)‖ ^ 2 := by
        field_simp [ha.ne']; ring
      linarith
    have hcomb : (a / 4) * ‖(v : Euc n)‖ ^ 2 + (θ / (4 * a)) * ‖(w : Euc n)‖ ^ 2 ≤
        a * ‖(v : Euc n)‖ ^ 2 / 2 + ‖(w : Euc n) - b • (v : Euc n)‖ ^ 2 / (2 * a) := by
      have hv_bound : (θ * b ^ 2 / (2 * a)) * ‖(v : Euc n)‖ ^ 2 ≤ (a / 4) * ‖(v : Euc n)‖ ^ 2 :=
        mul_le_mul_of_nonneg_right hθb (sq_nonneg _)
      linarith
    have hmul := mul_le_mul_of_nonneg_left hcomb Real.pi_pos.le
    have hL : Real.pi * ((a / 4) * ‖(v : Euc n)‖ ^ 2 + (θ / (4 * a)) * ‖(w : Euc n)‖ ^ 2) =
        Real.pi * (a / 4) * ‖(v : Euc n)‖ ^ 2 + Real.pi * (θ / (4 * a)) * ‖(w : Euc n)‖ ^ 2 := by ring
    have hR : Real.pi * (a * ‖(v : Euc n)‖ ^ 2 / 2 + ‖(w : Euc n) - b • (v : Euc n)‖ ^ 2 / (2 * a)) =
        Real.pi * a * ‖(v : Euc n)‖ ^ 2 / 2 + Real.pi * ‖(w : Euc n) - b • (v : Euc n)‖ ^ 2 / (2 * a) := by ring
    linarith only [hmul, hL, hR]
  have hsum_abs : Summable (fun p : L × dualLattice L =>
      Real.exp (-Real.pi * a * ‖(p.1 : Euc n)‖ ^ 2 / 2 -
        Real.pi * ‖(p.2 : Euc n) - b • (p.1 : Euc n)‖ ^ 2 / (2 * a))) := by
    have hsum_v := summable_exp_neg_mul_norm_sq_lattice hL (mul_pos Real.pi_pos (by positivity : 0 < a / 4)) 0
    have hsum_w := summable_exp_neg_mul_norm_sq_lattice (dualLattice_isFullRank hL)
      (mul_pos Real.pi_pos (by positivity : 0 < θ / (4 * a))) 0
    have hprod := Summable.mul_of_nonneg hsum_v hsum_w (fun _ => (Real.exp_pos _).le) (fun _ => (Real.exp_pos _).le)
    refine Summable.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) (fun p => ?_) hprod
    simp only [add_zero, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have := hquad_lb p.1 p.2
    linarith
  refine ⟨hsum_abs, ?_⟩
  -- Step 2: Expand `‖Θ_L(a + ib)‖² = Θ_L(a + ib) * conj(Θ_L(a + ib))` as a double sum over `L × L`.
  let z : ℂ := (a : ℂ) + (b : ℂ) * Complex.I
  have hsum_z : Summable (fun x : L => Complex.exp (-Real.pi * z * (‖(x : Euc n)‖ ^ 2 : ℂ))) := by
    refine Summable.of_norm_bounded (summable_exp_neg_mul_norm_sq_lattice hL (mul_pos Real.pi_pos ha) 0) fun x => ?_
    rw [Complex.norm_exp]
    have hre : (-Real.pi * z * (‖(x : Euc n)‖ ^ 2 : ℂ)).re = -(Real.pi * a) * ‖(x : Euc n) + 0‖ ^ 2 := by
      simp [z, add_re, mul_re, re_ofReal_sq, im_ofReal_sq, ofReal_re, ofReal_im, I_re, I_im]
    rw [hre]
  have hsum_z_conj : Summable (fun y : L => starRingEnd ℂ (Complex.exp (-Real.pi * z * (‖(y : Euc n)‖ ^ 2 : ℂ)))) :=
    hsum_z.map (Complex.conjCLE.toLinearMap) Complex.continuous_conj
  let G_pair : L × L → ℂ := fun p =>
    Complex.exp (-Real.pi * z * (‖(p.1 : Euc n)‖ ^ 2 : ℂ)) *
      starRingEnd ℂ (Complex.exp (-Real.pi * z * (‖(p.2 : Euc n)‖ ^ 2 : ℂ)))
  have hnorm_sq_C : ((‖∑' x : L, Complex.exp (-Real.pi * z * (‖(x : Euc n)‖ ^ 2 : ℂ))‖ ^ 2 : ℝ) : ℂ) =
      ∑' p : L × L, G_pair p := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, Complex.conj_tsum]
    exact tsum_mul_tsum_of_summable_norm hsum_z.norm hsum_z_conj.norm
  -- Reindex `(v, y) ↦ (y + v, y)`:
  let reidx : L × L ≃ L × L :=
    { toFun := fun p => (p.2 + p.1, p.2)
      invFun := fun p => (p.1 - p.2, p.2)
      left_inv := fun ⟨v, y⟩ => Prod.ext (add_sub_cancel_left y v) rfl
      right_inv := fun ⟨x, y⟩ => Prod.ext (add_sub_cancel y x) rfl }
  have hG_sum : Summable G_pair :=
    Summable.of_norm_bounded (Summable.mul_of_nonneg hsum_z.norm hsum_z_conj.norm
      (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)) (fun p => by dsimp only [G_pair]; rw [norm_mul])
  have hprod_LL : Summable (G_pair ∘ reidx) := hG_sum.comp_injective reidx.injective
  rw [← reidx.tsum_eq] at hnorm_sq_C
  change _ = ∑' p : L × L, (G_pair ∘ reidx) p at hnorm_sq_C
  rw [hprod_LL.tsum_prod] at hnorm_sq_C
  change _ = ∑' v : L, ∑' y : L,
      Complex.exp (-Real.pi * z * (‖((y + v : L) : Euc n)‖ ^ 2 : ℂ)) *
        starRingEnd ℂ (Complex.exp (-Real.pi * z * (‖(y : Euc n)‖ ^ 2 : ℂ))) at hnorm_sq_C
  -- Step 3: For each fixed `v : L`, apply `lattice_gaussian_poisson` to the inner sum over `y : L`!
  have hinner_v : ∀ v : L,
      (∑' y : L, Complex.exp (-Real.pi * z * (‖((y + v : L) : Euc n)‖ ^ 2 : ℂ)) *
        starRingEnd ℂ (Complex.exp (-Real.pi * z * (‖(y : Euc n)‖ ^ 2 : ℂ)))) =
      (((2 * a) ^ (-((n : ℝ) / 2)) / covol L : ℝ) : ℂ) *
        ∑' w : dualLattice L,
          ((((-1 : ℝ) ^ (dualPairingInt v w)) *
            Real.exp (-Real.pi * a * ‖(v : Euc n)‖ ^ 2 / 2 -
              Real.pi * ‖(w : Euc n) - b • (v : Euc n)‖ ^ 2 / (2 * a)) : ℝ) : ℂ) := by
    intro v
    -- Rewrite each summand using `u = y + (1/2) v`:
    have hterm_y : ∀ y : L,
        Complex.exp (-Real.pi * z * (‖((y + v : L) : Euc n)‖ ^ 2 : ℂ)) *
          starRingEnd ℂ (Complex.exp (-Real.pi * z * (‖(y : Euc n)‖ ^ 2 : ℂ))) =
        Complex.exp (-Real.pi * (a : ℂ) * (‖(v : Euc n)‖ ^ 2 : ℂ) / 2) *
          Complex.exp (-Real.pi * ((2 * a : ℝ) : ℂ) * (‖((1 / 2 : ℝ) • (v : Euc n)) + (y : Euc n)‖ ^ 2 : ℂ) +
            2 * Real.pi * Complex.I * (⟪(-b) • (v : Euc n), ((1 / 2 : ℝ) • (v : Euc n)) + (y : Euc n)⟫ : ℂ)) := by
      intro y
      rw [← Complex.exp_conj, ← Complex.exp_add, ← Complex.exp_add]
      congr 1
      have hnorm_sum : ‖(y : Euc n) + (v : Euc n)‖ ^ 2 + ‖(y : Euc n)‖ ^ 2 =
          2 * ‖((1 / 2 : ℝ) • (v : Euc n)) + (y : Euc n)‖ ^ 2 + ‖(v : Euc n)‖ ^ 2 / 2 := by
        rw [norm_add_sq_real, norm_add_sq_real, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2),
          real_inner_smul_left, real_inner_comm (v : Euc n) (y : Euc n)]
        ring
      have hnorm_diff : ‖(y : Euc n) + (v : Euc n)‖ ^ 2 - ‖(y : Euc n)‖ ^ 2 =
          2 * ⟪(v : Euc n), ((1 / 2 : ℝ) • (v : Euc n)) + (y : Euc n)⟫ := by
        rw [norm_add_sq_real, inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
          real_inner_comm (v : Euc n) (y : Euc n)]
        ring
      have hnegb : ⟪(-b) • (v : Euc n), ((1 / 2 : ℝ) • (v : Euc n)) + (y : Euc n)⟫ =
          -b * ⟪(v : Euc n), ((1 / 2 : ℝ) • (v : Euc n)) + (y : Euc n)⟫ := by
        rw [real_inner_smul_left]
      have hcast_sum : (‖(y : Euc n) + (v : Euc n)‖ ^ 2 : ℂ) + (‖(y : Euc n)‖ ^ 2 : ℂ) =
          2 * (‖((1 / 2 : ℝ) • (v : Euc n)) + (y : Euc n)‖ ^ 2 : ℂ) + (‖(v : Euc n)‖ ^ 2 : ℂ) / 2 := by
        exact_mod_cast hnorm_sum
      have hcast_diff : (‖(y : Euc n) + (v : Euc n)‖ ^ 2 : ℂ) - (‖(y : Euc n)‖ ^ 2 : ℂ) =
          2 * (⟪(v : Euc n), ((1 / 2 : ℝ) • (v : Euc n)) + (y : Euc n)⟫ : ℂ) := by
        exact_mod_cast hnorm_diff
      simp only [z, Submodule.coe_add, map_mul, map_neg, map_add, map_pow, Complex.conj_ofReal,
        Complex.conj_I, hnegb, Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_ofNat]
      linear_combination -(Real.pi : ℂ) * (a : ℂ) * hcast_sum - (Real.pi : ℂ) * (b : ℂ) * Complex.I * hcast_diff
    simp_rw [hterm_y, tsum_mul_left]
    rw [lattice_gaussian_poisson hL (z := ((2 * a : ℝ) : ℂ)) (by simpa using mul_pos two_pos ha)
      ((1 / 2 : ℝ) • (v : Euc n)) ((-b) • (v : Euc n))]
    -- Replace `w` by `-w` in the dual lattice sum!
    rw [← (Equiv.neg (dualLattice L)).tsum_eq]
    have hpow_2a := ofReal_cpow_neg_div_two (mul_pos two_pos ha) n
    rw [hpow_2a]
    change Complex.exp (-Real.pi * (a : ℂ) * (‖(v : Euc n)‖ ^ 2 : ℂ) / 2) *
        ((((covol L)⁻¹ : ℝ) : ℂ) * (((2 * a) ^ (-((n : ℝ) / 2)) : ℝ) : ℂ) *
          ∑' w : dualLattice L, Complex.exp (2 * Real.pi * Complex.I * (⟪(1 / 2 : ℝ) • (v : Euc n), ((-w : dualLattice L) : Euc n)⟫ : ℂ) -
            Real.pi * (‖((-w : dualLattice L) : Euc n) - (-b) • (v : Euc n)‖ ^ 2 : ℂ) / ((2 * a : ℝ) : ℂ))) = _
    have hpref : Complex.exp (-Real.pi * (a : ℂ) * (‖(v : Euc n)‖ ^ 2 : ℂ) / 2) *
        ((((covol L)⁻¹ : ℝ) : ℂ) * (((2 * a) ^ (-((n : ℝ) / 2)) : ℝ) : ℂ) *
          ∑' w : dualLattice L, Complex.exp (2 * Real.pi * Complex.I * (⟪(1 / 2 : ℝ) • (v : Euc n), ((-w : dualLattice L) : Euc n)⟫ : ℂ) -
            Real.pi * (‖((-w : dualLattice L) : Euc n) - (-b) • (v : Euc n)‖ ^ 2 : ℂ) / ((2 * a : ℝ) : ℂ))) =
        (((2 * a) ^ (-((n : ℝ) / 2)) / covol L : ℝ) : ℂ) *
          ∑' w : dualLattice L,
            Complex.exp (-Real.pi * (a : ℂ) * (‖(v : Euc n)‖ ^ 2 : ℂ) / 2) *
              Complex.exp (2 * Real.pi * Complex.I * (⟪(1 / 2 : ℝ) • (v : Euc n), ((-w : dualLattice L) : Euc n)⟫ : ℂ) -
                Real.pi * (‖((-w : dualLattice L) : Euc n) - (-b) • (v : Euc n)‖ ^ 2 : ℂ) / ((2 * a : ℝ) : ℂ)) := by
      calc Complex.exp (-Real.pi * (a : ℂ) * (‖(v : Euc n)‖ ^ 2 : ℂ) / 2) *
            ((((covol L)⁻¹ : ℝ) : ℂ) * (((2 * a) ^ (-((n : ℝ) / 2)) : ℝ) : ℂ) *
              ∑' w : dualLattice L, Complex.exp (2 * Real.pi * Complex.I * (⟪(1 / 2 : ℝ) • (v : Euc n), ((-w : dualLattice L) : Euc n)⟫ : ℂ) -
                Real.pi * (‖((-w : dualLattice L) : Euc n) - (-b) • (v : Euc n)‖ ^ 2 : ℂ) / ((2 * a : ℝ) : ℂ)))
          = (((2 * a) ^ (-((n : ℝ) / 2)) / covol L : ℝ) : ℂ) *
            (Complex.exp (-Real.pi * (a : ℂ) * (‖(v : Euc n)‖ ^ 2 : ℂ) / 2) *
              ∑' w : dualLattice L, Complex.exp (2 * Real.pi * Complex.I * (⟪(1 / 2 : ℝ) • (v : Euc n), ((-w : dualLattice L) : Euc n)⟫ : ℂ) -
                Real.pi * (‖((-w : dualLattice L) : Euc n) - (-b) • (v : Euc n)‖ ^ 2 : ℂ) / ((2 * a : ℝ) : ℂ))) := by
            rw [Complex.ofReal_div, div_eq_mul_inv, Complex.ofReal_inv]; ring
        _ = _ := by rw [← tsum_mul_left]
    rw [hpref]
    congr 1
    refine tsum_congr fun w => ?_
    rw [← Complex.exp_add]
    have hnorm_neg : ‖((-w : dualLattice L) : Euc n) - (-b) • (v : Euc n)‖ =
        ‖(w : Euc n) - b • (v : Euc n)‖ := by
      have : ((-w : dualLattice L) : Euc n) - (-b) • (v : Euc n) = -((w : Euc n) - b • (v : Euc n)) := by
        simp [neg_smul, sub_eq_add_neg]; abel
      rw [this, norm_neg]
    have hinner_neg : ⟪(1 / 2 : ℝ) • (v : Euc n), ((-w : dualLattice L) : Euc n)⟫ =
        -(1 / 2 : ℝ) * (dualPairingInt v w : ℝ) := by
      rw [real_inner_smul_left, Submodule.coe_neg, inner_neg_right, ← dualPairingInt_cast v w]
      ring
    rw [hnorm_neg, hinner_neg]
    have hsplit_exp : -Real.pi * (a : ℂ) * (‖(v : Euc n)‖ ^ 2 : ℂ) / 2 +
        (2 * Real.pi * Complex.I * ((-(1 / 2 : ℝ) * (dualPairingInt v w : ℝ) : ℝ) : ℂ) -
          Real.pi * (‖(w : Euc n) - b • (v : Euc n)‖ ^ 2 : ℂ) / ((2 * a : ℝ) : ℂ)) =
        Real.pi * Complex.I * ((-dualPairingInt v w : ℤ) : ℂ) +
          ((-Real.pi * a * ‖(v : Euc n)‖ ^ 2 / 2 -
            Real.pi * ‖(w : Euc n) - b • (v : Euc n)‖ ^ 2 / (2 * a) : ℝ) : ℂ) := by
      push_cast; ring
    rw [hsplit_exp, Complex.exp_add, exp_pi_I_mul_int, ← Complex.ofReal_exp, ← Complex.ofReal_mul]
    congr 2
    rw [zpow_neg, ← inv_zpow, show (-1 : ℝ)⁻¹ = -1 by norm_num]
  simp_rw [hinner_v, tsum_mul_left] at hnorm_sq_C
  -- Combine the iterated sum over `v : L` then `w : dualLattice L` into the double sum over `L × dualLattice L`!
  have hsum_signed : Summable (fun p : L × dualLattice L =>
      ((-1 : ℝ) ^ (dualPairingInt p.1 p.2)) *
        Real.exp (-Real.pi * a * ‖(p.1 : Euc n)‖ ^ 2 / 2 -
          Real.pi * ‖(p.2 : Euc n) - b • (p.1 : Euc n)‖ ^ 2 / (2 * a))) := by
    refine Summable.of_norm_bounded hsum_abs fun p => ?_
    rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_eq_abs, abs_zpow, abs_neg,
      abs_one, one_zpow, one_mul]
  have hsum_signed_C : (∑' v : L, ∑' w : dualLattice L,
      ((((-1 : ℝ) ^ (dualPairingInt v w)) *
        Real.exp (-Real.pi * a * ‖(v : Euc n)‖ ^ 2 / 2 -
          Real.pi * ‖(w : Euc n) - b • (v : Euc n)‖ ^ 2 / (2 * a)) : ℝ) : ℂ)) =
      ((∑' p : L × dualLattice L,
        ((-1 : ℝ) ^ (dualPairingInt p.1 p.2)) *
          Real.exp (-Real.pi * a * ‖(p.1 : Euc n)‖ ^ 2 / 2 -
            Real.pi * ‖(p.2 : Euc n) - b • (p.1 : Euc n)‖ ^ 2 / (2 * a)) : ℝ) : ℂ) := by
    rw [hsum_signed.tsum_prod, Complex.ofReal_tsum]
    refine tsum_congr fun v => (Complex.ofReal_tsum _).symm
  rw [hsum_signed_C, ← Complex.ofReal_mul] at hnorm_sq_C
  exact Complex.ofReal_injective hnorm_sq_C

/-- **Section 11.2 (Shifted dual theta bound, eq. (56))**:
For `λ₀ > 0` and any `u : Euc n`,
`covol(L)⁻¹ ∑_{w ∈ L*} exp(-π λ₀ ‖w - u‖²) ≤ covol(L)⁻¹ ∑_{w ∈ L*} exp(-π λ₀ ‖w‖²)`. -/
theorem lattice_shifted_dual_theta_le {n : ℕ} {L : Submodule ℤ (Euc n)} (hL : IsFullRankLattice L)
    {lam0 : ℝ} (hlam0 : 0 < lam0) (u : Euc n) :
    (covol L)⁻¹ * ∑' w : dualLattice L, Real.exp (-Real.pi * lam0 * ‖(w : Euc n) - u‖ ^ 2) ≤
      (covol L)⁻¹ * ∑' w : dualLattice L, Real.exp (-Real.pi * lam0 * ‖(w : Euc n)‖ ^ 2) := by
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (covol_pos hL).le)
  have hLstar := dualLattice_isFullRank hL
  have hpois_u := lattice_gaussian_poisson hLstar (z := (lam0 : ℂ)) (by simpa using hlam0) (-u) 0
  have hpois_0 := lattice_gaussian_poisson hLstar (z := (lam0 : ℂ)) (by simpa using hlam0) 0 0
  have hnorm_u : (∑' w : dualLattice L, Real.exp (-Real.pi * lam0 * ‖(w : Euc n) - u‖ ^ 2)) =
      ‖∑' w : dualLattice L,
        Complex.exp (-Real.pi * (lam0 : ℂ) * (‖-u + (w : Euc n)‖ ^ 2 : ℂ) +
          2 * Real.pi * Complex.I * (⟪(0 : Euc n), -u + (w : Euc n)⟫ : ℂ))‖ := by
    have heq : (∑' w : dualLattice L,
        Complex.exp (-Real.pi * (lam0 : ℂ) * (‖-u + (w : Euc n)‖ ^ 2 : ℂ) +
          2 * Real.pi * Complex.I * (⟪(0 : Euc n), -u + (w : Euc n)⟫ : ℂ))) =
        ((∑' w : dualLattice L, Real.exp (-Real.pi * lam0 * ‖(w : Euc n) - u‖ ^ 2) : ℝ) : ℂ) := by
      rw [Complex.ofReal_tsum]
      refine tsum_congr fun w => ?_
      rw [Complex.ofReal_exp]
      congr 1
      have hsub : -u + (w : Euc n) = (w : Euc n) - u := by abel
      rw [hsub]; simp
    rw [heq, Complex.norm_real, Real.norm_of_nonneg (tsum_nonneg fun _ => (Real.exp_pos _).le)]
  have hnorm_0 : (∑' w : dualLattice L, Real.exp (-Real.pi * lam0 * ‖(w : Euc n)‖ ^ 2)) =
      (covol (dualLattice L))⁻¹ * lam0 ^ (-((n : ℝ) / 2)) *
        ∑' v : dualLattice (dualLattice L), Real.exp (-Real.pi * ‖(v : Euc n)‖ ^ 2 / lam0) := by
    have hre := congrArg Complex.re hpois_0
    have hL_eq : (∑' w : dualLattice L,
        Complex.exp (-Real.pi * (lam0 : ℂ) * (‖(0 : Euc n) + (w : Euc n)‖ ^ 2 : ℂ) +
          2 * Real.pi * Complex.I * (⟪(0 : Euc n), (0 : Euc n) + (w : Euc n)⟫ : ℂ))) =
        ((∑' w : dualLattice L, Real.exp (-Real.pi * lam0 * ‖(w : Euc n)‖ ^ 2) : ℝ) : ℂ) := by
      rw [Complex.ofReal_tsum]
      refine tsum_congr fun w => ?_
      rw [Complex.ofReal_exp]; congr 1; simp
    have hR_eq : (∑' v : dualLattice (dualLattice L),
        Complex.exp (2 * Real.pi * Complex.I * (⟪(0 : Euc n), (v : Euc n)⟫ : ℂ) -
          Real.pi * (‖(v : Euc n) - 0‖ ^ 2 : ℂ) / (lam0 : ℂ))) =
        ((∑' v : dualLattice (dualLattice L), Real.exp (-Real.pi * ‖(v : Euc n)‖ ^ 2 / lam0) : ℝ) : ℂ) := by
      rw [Complex.ofReal_tsum]
      refine tsum_congr fun v => ?_
      rw [Complex.ofReal_exp]; congr 1; simp; ring
    have hpow := ofReal_cpow_neg_div_two hlam0 n
    rw [hL_eq, hR_eq, hpow] at hre
    simpa [mul_re, ofReal_re, ofReal_im] using hre
  rw [hnorm_u, hpois_u, hnorm_0, norm_mul, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (inv_nonneg.mpr (covol_pos hLstar).le)]
  have hpow_norm : ‖(lam0 : ℂ) ^ (-(n : ℂ) / 2)‖ = lam0 ^ (-((n : ℝ) / 2)) := by
    rw [ofReal_cpow_neg_div_two hlam0 n, Complex.norm_real,
      Real.norm_of_nonneg (Real.rpow_pos_of_pos hlam0 _).le]
  rw [hpow_norm]
  refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (inv_nonneg.mpr (covol_pos hLstar).le)
    (Real.rpow_pos_of_pos hlam0 _).le)
  have hsum_v : Summable (fun v : dualLattice (dualLattice L) =>
      Real.exp (-Real.pi * ‖(v : Euc n)‖ ^ 2 / lam0)) := by
    have := summable_exp_neg_mul_norm_sq_lattice (dualLattice_isFullRank hLstar)
      (div_pos Real.pi_pos hlam0) 0
    simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using this
  have hsum_u : Summable (fun v : dualLattice (dualLattice L) =>
      Complex.exp (2 * Real.pi * Complex.I * (⟪-u, (v : Euc n)⟫ : ℂ) -
        Real.pi * (‖(v : Euc n) - 0‖ ^ 2 : ℂ) / (lam0 : ℂ))) := by
    refine Summable.of_norm_bounded hsum_v fun v => ?_
    rw [Complex.norm_exp]
    have hre : (2 * Real.pi * Complex.I * (⟪-u, (v : Euc n)⟫ : ℂ) -
        Real.pi * (‖(v : Euc n) - 0‖ ^ 2 : ℂ) / (lam0 : ℂ)).re =
        -Real.pi * ‖(v : Euc n)‖ ^ 2 / lam0 := by
      rw [sub_zero]
      simp [sub_re, mul_re, div_ofReal_re, re_ofReal_sq, im_ofReal_sq, ofReal_re, ofReal_im, I_re, I_im]; ring
    rw [hre]
  calc ‖∑' v : dualLattice (dualLattice L),
        Complex.exp (2 * Real.pi * Complex.I * (⟪-u, (v : Euc n)⟫ : ℂ) -
          Real.pi * (‖(v : Euc n) - 0‖ ^ 2 : ℂ) / (lam0 : ℂ))‖
      ≤ ∑' v : dualLattice (dualLattice L),
        ‖Complex.exp (2 * Real.pi * Complex.I * (⟪-u, (v : Euc n)⟫ : ℂ) -
          Real.pi * (‖(v : Euc n) - 0‖ ^ 2 : ℂ) / (lam0 : ℂ))‖ := norm_tsum_le_tsum_norm hsum_u.norm
    _ = ∑' v : dualLattice (dualLattice L), Real.exp (-Real.pi * ‖(v : Euc n)‖ ^ 2 / lam0) := by
        refine tsum_congr fun v => ?_
        rw [Complex.norm_exp]
        have hre : (2 * Real.pi * Complex.I * (⟪-u, (v : Euc n)⟫ : ℂ) -
            Real.pi * (‖(v : Euc n) - 0‖ ^ 2 : ℂ) / (lam0 : ℂ)).re =
            -Real.pi * ‖(v : Euc n)‖ ^ 2 / lam0 := by
          rw [sub_zero]
          simp [sub_re, mul_re, div_ofReal_re, re_ofReal_sq, im_ofReal_sq, ofReal_re, ofReal_im, I_re, I_im]; ring
        rw [hre]

end HermiteBeyondPiSq
