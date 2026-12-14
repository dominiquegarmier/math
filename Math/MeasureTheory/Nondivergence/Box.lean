module

public import Math.MeasureTheory.Nondivergence.Minors
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.Analysis.Matrix.Normed
import Mathlib.MeasureTheory.Group.GeometryOfNumbers
import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Bounded independent vectors in unimodular lattices

Minkowski's theorem provides a vector in a long thin box along each axis.
A lower bound for the length of each nonzero vector ensures that these
vectors stay independent. Their norms have a common upper bound.
-/

public section

open Set MeasureTheory Module Matrix
open scoped ENNReal MatrixGroups Matrix.Norms.Elementwise

namespace Ratner.Lattice

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- An axis-aligned box with product of half lengths greater than one
contains a nonzero vector of every unimodular lattice. -/
theorem exists_vector_in_box (g : SpecialLinearGroup ι ℝ) {a : ι → ℝ}
    (ha : ∀ i, 0 < a i) (hp : 1 < ∏ i, a i) :
    ∃ v : ι → ℝ, IsIntegralVector v ∧ v ≠ 0 ∧ ∀ i, |(g.val *ᵥ v) i| ≤ a i := by
  let b := Pi.basisFun ℝ ι
  let s := g.val.mulVecLin ⁻¹' Icc (-a) a
  have hc : Convex ℝ s := (convex_Icc _ _).linear_preimage _
  have hs (v) (hv : v ∈ s) : -v ∈ s := by
    change g.val.mulVecLin (-v) ∈ Icc (-a) a
    rw [map_neg]
    exact ⟨neg_le_neg hv.2, neg_le.mp hv.1⟩
  have hd : LinearMap.det g.val.mulVecLin = 1 := by rw [det_mulVecLin, g.property]
  have hv : volume (ZSpan.fundamentalDomain b) * 2 ^ finrank ℝ (ι → ℝ) < volume s := by
    have hF : volume (ZSpan.fundamentalDomain b) = 1 := by
      rw [ZSpan.fundamentalDomain_pi_basisFun, volume_pi_pi]
      simp
    unfold s
    rw [Measure.addHaar_preimage_linearMap volume (ne_of_eq_of_ne hd one_ne_zero),
      hd, inv_one, abs_one, ENNReal.ofReal_one, one_mul, hF, one_mul, finrank_pi]
    rw [← ENNReal.toReal_lt_toReal (by finiteness)
      (isCompact_Icc.measure_lt_top.ne)]
    rw [Real.volume_Icc_pi_toReal (show -a ≤ a from fun i ↦ neg_le_self (ha i).le)]
    simp only [Pi.neg_apply, sub_neg_eq_add, ← two_mul, Finset.prod_mul_distrib,
      Finset.prod_const, Finset.card_univ, ENNReal.toReal_pow, ENNReal.toReal_ofNat]
    exact lt_mul_of_one_lt_right (by positivity) hp
  have : Countable (Submodule.span ℤ (range b)).toAddSubgroup :=
    (b.restrictScalars ℤ).equivFun.injective.countable
  obtain ⟨v, hne, hmem⟩ := exists_ne_zero_mem_lattice_of_measure_mul_two_pow_lt_measure
    (ZSpan.isAddFundamentalDomain' b volume) hs hc hv
  have hv' : v.val ∈ Submodule.span ℤ (range b) := v.property
  refine ⟨v.val, ?_, fun he ↦ hne (Subtype.ext he), ?_⟩
  · intro i
    obtain ⟨z, hz⟩ := (b.mem_span_iff_repr_mem ℤ _).mp hv' i
    exact ⟨z, by simpa [b] using hz⟩
  intro i
  exact abs_le.mpr ⟨hmem.1 i, hmem.2 i⟩

/-- Matrices with diagonal entries bounded away from zero are invertible
when all the other entries are sufficiently small. -/
theorem exists_off_diag_bound (ι : Type*) [Fintype ι] [DecidableEq ι] {δ : ℝ}
    (hδ : 0 < δ) :
    ∃ r ∈ Ioo (0 : ℝ) δ, ∀ A : Matrix ι ι ℝ, (∀ i, δ ≤ |A i i|) →
      (∀ i j, i ≠ j → |A i j| ≤ r) → A.det ≠ 0 := by
  have ho : IsOpen {A : Matrix ι ι ℝ | A.det ≠ 0} :=
    isOpen_ne_fun continuous_id.matrix_det continuous_const
  obtain ⟨η, hη, h⟩ := Metric.isOpen_iff.mp ho 1 (by simp)
  let r := min (δ / 2) (η * δ / 2)
  have hr : r < η * δ := (min_le_right ..).trans_lt (half_lt_self (by positivity))
  refine ⟨r, ⟨by unfold r; positivity, (min_le_left ..).trans_lt (half_lt_self hδ)⟩, ?_⟩
  intro A hd he
  let D := diagonal (fun i ↦ (A i i)⁻¹)
  have hm : A * D ∈ Metric.ball (1 : Matrix ι ι ℝ) η := by
    rw [Metric.mem_ball, dist_eq_norm]
    apply (Matrix.norm_lt_iff hη).mpr
    intro i j
    have hp := hδ.trans_le (hd j)
    by_cases hij : i = j
    · subst i
      have hn : A j j ≠ 0 := abs_pos.mp hp
      simpa [D, mul_diagonal, hn] using hη
    unfold D
    rw [Matrix.sub_apply, one_apply_ne hij, sub_zero, Real.norm_eq_abs, mul_diagonal,
      abs_mul, abs_inv,
      ← div_eq_mul_inv, div_lt_iff₀ hp]
    exact (he i j hij).trans_lt (hr.trans_le (mul_le_mul_of_nonneg_left (hd j) hη.le))
  intro hz
  exact h hm (by rw [Matrix.det_mul, hz, zero_mul])

private theorem exists_near_axis {δ r : ℝ} (hr : r ∈ Ioo 0 δ)
    {g : SpecialLinearGroup ι ℝ}
    (h : ∀ v : ι → ℝ, IsIntegralVector v → v ≠ 0 → δ ≤ ‖g.val *ᵥ v‖) (j : ι) :
    ∃ v : ι → ℝ, IsIntegralVector v ∧ δ ≤ |(g.val *ᵥ v) j| ∧
      ∀ i, |(g.val *ᵥ v) i| ≤ if i = j then 2 / r ^ (Fintype.card ι - 1) else r := by
  let M := 2 / r ^ (Fintype.card ι - 1)
  let a (i : ι) := if i = j then M else r
  have hr0 := hr.1
  have hM : 0 < M := by unfold M; positivity
  have ha (i) : 0 < a i := by unfold a; split <;> assumption
  have hp : 1 < ∏ i, a i := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
    have he : ∏ i ∈ Finset.univ.erase j, a i = r ^ (Fintype.card ι - 1) := by
      calc
        _ = ∏ _ ∈ Finset.univ.erase j, r :=
          Finset.prod_congr rfl fun i hi ↦ ite_eq_right (Finset.mem_erase.mp hi).1
        _ = _ := by simp
    rw [he, show a j = M from ite_eq_left rfl]
    unfold M
    rw [div_mul_cancel₀ _ (by positivity)]
    norm_num
  obtain ⟨v, hv, hne, hbox⟩ := exists_vector_in_box g ha hp
  refine ⟨v, hv, ?_, hbox⟩
  by_contra! hsmall
  apply (h v hv hne).not_gt
  apply (pi_norm_lt_iff (hr.1.trans hr.2)).mpr
  intro i
  by_cases hij : i = j
  · subst i
    exact hsmall
  exact (hbox i).trans_lt (by rw [show a i = r from ite_eq_right hij]; exact hr.2)

/-- The matrix with the same entries viewed as real numbers. -/
@[expose] noncomputable def realMatrix (A : Matrix ι ι ℤ) : Matrix ι ι ℝ :=
  (Int.castRingHom ℝ).mapMatrix A

@[simp] theorem realMatrix_apply (A : Matrix ι ι ℤ) (i j : ι) :
    realMatrix A i j = A i j := rfl

@[simp] theorem det_realMatrix (A : Matrix ι ι ℤ) : (realMatrix A).det = A.det :=
  ((Int.castRingHom ℝ).map_det A).symm

/-- A uniform lower bound on nonzero vectors gives a basis of bounded
vectors over the reals. Its integer columns need not have determinant one. -/
theorem exists_bounded_frame (ι : Type*) [Fintype ι] [DecidableEq ι] {δ : ℝ} (hδ : 0 < δ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ g : SpecialLinearGroup ι ℝ,
      (∀ v : ι → ℝ, IsIntegralVector v → v ≠ 0 → δ ≤ ‖g.val *ᵥ v‖) →
      ∃ A : Matrix ι ι ℤ, A.det ≠ 0 ∧ ‖g.val * realMatrix A‖ ≤ M := by
  obtain ⟨r, hr, hdet⟩ := exists_off_diag_bound ι hδ
  let M := 2 / r ^ (Fintype.card ι - 1)
  have hM := hr.1.le.trans (le_max_right M r)
  refine ⟨max M r, hM, fun g h ↦ ?_⟩
  choose v hv hdiag hbox using exists_near_axis hr h
  choose z hz using fun i j ↦ hv j i
  let A := Matrix.of z
  have he (i j : ι) : (g.val * realMatrix A) i j = (g.val *ᵥ v j) i := by
    simp only [Matrix.mul_apply, realMatrix_apply, A, Matrix.of_apply, hz, mulVec, dotProduct]
  refine ⟨A, ?_, ?_⟩
  · have hne : (g.val * realMatrix A).det ≠ 0 := by
      apply hdet
      · exact fun i ↦ by rw [he]; exact hdiag i
      intro i j hij
      rw [he]
      exact (hbox j i).trans (by rw [ite_eq_right hij])
    simpa [det_mul] using hne
  apply (Matrix.norm_le_iff hM).mpr
  intro i j
  rw [he, Real.norm_eq_abs]
  apply (hbox j i).trans
  split
  · exact le_max_left ..
  · exact le_max_right ..

end Ratner.Lattice
