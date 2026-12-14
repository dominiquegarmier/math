module

public import Math.MeasureTheory.Nondivergence.Box
public import TauCeti.Topology.Algebra.Matrix.SpecialLinearGroup

/-!
# Finitely many classes of integral matrices with bounded nonzero determinant
-/

public section

open Set Matrix
open scoped MatrixGroups Matrix.Norms.Elementwise

namespace Ratner.Lattice

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Two integral matrices with the same nonzero determinant, congruent
entry by entry modulo this determinant, differ by left multiplication
by an integral matrix of determinant one. -/
theorem exists_unimodular_of_congruent {A B : Matrix ι ι ℤ}
    (hdet : A.det = B.det) (hne : B.det ≠ 0)
    (h : ∀ i j, B i j ≡ A i j [ZMOD B.det]) :
    ∃ U : Matrix ι ι ℤ, U.det = 1 ∧ U * B = A := by
  choose d hd using fun i j ↦ Int.modEq_iff_dvd.mp (h i j)
  let D := Matrix.of d
  have he : A - B = B.det • D := by
    ext i j
    exact hd i j
  let U := 1 + D * B.adjugate
  have hU : U * B = A := by
    unfold U
    rw [add_mul, one_mul, Matrix.mul_assoc, adjugate_mul, Matrix.mul_smul,
      mul_one, ← he, add_sub_cancel]
  refine ⟨U, mul_right_cancel₀ hne ?_, hU⟩
  rw [← det_mul, hU, hdet, one_mul]

/-- Integral matrices with nonzero determinant of bounded absolute value
belong to finitely many classes under left multiplication by SL over ℤ. -/
theorem exists_finite_representatives (ι : Type*) [Fintype ι] [DecidableEq ι] (N : ℕ) :
    ∃ S : Set (Matrix ι ι ℤ), S.Finite ∧
      ∀ A : Matrix ι ι ℤ, A.det ≠ 0 → |A.det| ≤ N →
        ∃ B ∈ S, B.det ≠ 0 ∧ ∃ U : Matrix ι ι ℤ, U.det = 1 ∧ U * B = A := by
  classical
  let P := {A : Matrix ι ι ℤ // A.det ≠ 0 ∧ |A.det| ≤ N}
  let I := Icc (-(N : ℤ)) (N : ℤ)
  let code (A : P) : I × (ι → ι → I) :=
    (⟨A.val.det, abs_le.mp A.property.2⟩, fun i j ↦ ⟨A.val i j % A.val.det, by
      have h₀ := Int.emod_nonneg (A.val i j) A.property.1
      have h₁ := Int.emod_lt (A.val i j) A.property.1
      rw [Int.natCast_natAbs] at h₁
      have h₂ := A.property.2
      change -(N : ℤ) ≤ _ ∧ _ ≤ (N : ℤ)
      exact ⟨le_trans (neg_nonpos.mpr (Int.natCast_nonneg N)) h₀, h₁.le.trans h₂⟩⟩)
  have : Finite I := (Set.finite_Icc ..).to_subtype
  choose rep hrep using fun c : range code ↦ c.property
  refine ⟨range (fun c ↦ (rep c).val), finite_range _, ?_⟩
  intro A hA hN
  let a : P := ⟨A, hA, hN⟩
  let c : range code := ⟨code a, mem_range_self a⟩
  let b := rep c
  have he : code b = code a := hrep c
  have hdet : b.val.det = A.det := congrArg (fun u ↦ u.1.val) he
  refine ⟨b.val, ⟨c, rfl⟩, b.property.1,
    exists_unimodular_of_congruent hdet.symm b.property.1 ?_⟩
  intro i j
  have hh : b.val i j % b.val.det = A i j % A.det :=
    congrArg (fun u ↦ (u.2 i j).val) he
  rwa [← hdet] at hh

/-- A lower bound on lengths gives compact representatives
modulo the integral special linear group. -/
theorem exists_compact_representatives (ι : Type*) [Fintype ι] [DecidableEq ι]
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ K : Set (SpecialLinearGroup ι ℝ), IsCompact K ∧
      ∀ g : SpecialLinearGroup ι ℝ,
        (∀ v : ι → ℝ, IsIntegralVector v → v ≠ 0 → δ ≤ ‖g.val *ᵥ v‖) →
        ∃ u : SpecialLinearGroup ι ℝ, (∀ i j, ∃ z : ℤ, (z : ℝ) = u.val i j) ∧ g * u ∈ K := by
  obtain ⟨M, -, hF⟩ := exists_bounded_frame ι hδ
  let D := Metric.closedBall (0 : Matrix ι ι ℝ) M
  have hd : IsCompact D := isCompact_closedBall _ _
  obtain ⟨R, hR⟩ := hd.bddAbove_image (f := fun A ↦ |A.det|)
    continuous_id.matrix_det.abs.continuousOn
  obtain ⟨N, hN⟩ := exists_nat_gt R
  obtain ⟨S, hS, hcover⟩ := exists_finite_representatives ι N
  refine ⟨⋃ B ∈ S, (Subtype.val : SpecialLinearGroup ι ℝ → Matrix ι ι ℝ) ⁻¹'
    ((· * (realMatrix B)⁻¹) '' D), ?_, ?_⟩
  · exact hS.isCompact_biUnion fun _ _ ↦ SpecialLinearGroup.isClosedEmbedding_val.isCompact_preimage
      (hd.image (continuous_id.mul continuous_const))
  intro g hg
  obtain ⟨A, ha, hA⟩ := hF g hg
  have hD : g.val * realMatrix A ∈ D := mem_closedBall_zero_iff.mpr hA
  have hb := (hR (mem_image_of_mem (fun A ↦ |A.det|) hD)).trans hN.le
  rw [det_mul, g.property, one_mul, det_realMatrix] at hb
  obtain ⟨B, hB, hne, U, hU, hUB⟩ := hcover A ha (by exact_mod_cast hb)
  let u : SpecialLinearGroup ι ℝ := ⟨realMatrix U, by simp [hU]⟩
  refine ⟨u, fun i j ↦ ⟨U i j, rfl⟩, mem_iUnion₂.mpr ⟨B, hB, g.val * realMatrix A, hD, ?_⟩⟩
  have hRA : realMatrix A = realMatrix U * realMatrix B := by
    rw [← hUB]
    exact map_mul _ _ _
  change g.val * realMatrix A * (realMatrix B)⁻¹ = g.val * realMatrix U
  have hunit : IsUnit (realMatrix B).det := isUnit_iff_ne_zero.mpr (by simpa using hne)
  rw [hRA, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hunit, mul_one]

end Ratner.Lattice
