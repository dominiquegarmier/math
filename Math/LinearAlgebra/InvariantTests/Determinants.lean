module

public import Math.LinearAlgebra.InvariantTests.Block
public import Math.LinearAlgebra.Unipotent.Adjoint
public import Math.LinearAlgebra.Unipotent.AlgebraicSet
import Mathlib.LinearAlgebra.Matrix.Adjugate

/-!
# Degree bounds for determinant tests

Multiplication by the determinant clears the denominator of the
adjoint action. A common degree bound covers projected determinants
on the defining space and on the whole matrix algebra.
-/

@[expose] public section

open Matrix Set Module

namespace Ratner

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A uniform bound for both kinds of determinants. -/
def testDegree (ι : Type*) [Fintype ι] : ℕ :=
  Fintype.card ι + Fintype.card ι * Fintype.card ι * (1 + Fintype.card ι)

/-- Conjugation multiplied by the determinant. -/
noncomputable def scaledAdjoint : GeneralLinearGroup ι ℝ →* End ℝ (Matrix ι ι ℝ) where
  toFun g := g.val.det • conjLinear g
  map_one' := by simp
  map_mul' := by
    intro g h
    rw [Units.val_mul, Matrix.det_mul, map_mul, smul_mul_assoc, mul_smul_comm, smul_smul]

theorem scaledAdjoint_apply (g : GeneralLinearGroup ι ℝ) (A : Matrix ι ι ℝ) :
    scaledAdjoint g A = g.val * A * g.val.adjugate := by
  have he : g.val.adjugate = g.val.det • (g⁻¹).val := by
    apply g.isUnit.mul_left_cancel
    rw [Matrix.mul_adjugate, Matrix.mul_smul, ← Units.val_mul, mul_inv_cancel, Units.val_one]
  change g.val.det • (conjLinear g A) = _
  rw [conjLinear_apply, he, Matrix.mul_smul]
  rfl

theorem scaledAdjoint_of_det {g : GeneralLinearGroup ι ℝ} (hg : g.val.det = 1) :
    scaledAdjoint g = conjLinear g := by
  change g.val.det • conjLinear g = _
  rw [hg, one_smul]

namespace BoundedPolynomial

local notation "coordGL" => matrixCoordinates (MonoidHom.id (GeneralLinearGroup ι ℝ))

theorem det_val : BoundedPolynomial coordGL (testDegree ι)
    (fun g : GeneralLinearGroup ι ℝ ↦ g.val.det) := by
  have hh := det (c := coordGL) (d := 1)
    (A := fun g : GeneralLinearGroup ι ℝ ↦ g.val) (fun i j ↦ coord (i, j))
  exact hh.mono (by rw [mul_one]; exact Nat.le_add_right _ _)

private theorem adjugate (i j : ι) : BoundedPolynomial coordGL (Fintype.card ι)
    (fun g : GeneralLinearGroup ι ℝ ↦ g.val.adjugate i j) := by
  simp only [Matrix.adjugate_apply]
  rw [← Nat.mul_one (Fintype.card ι)]
  apply det
  intro a b
  by_cases ha : a = j
  · simp only [Matrix.updateRow_apply, ha]
    exact (const _).mono (Nat.zero_le _)
  · simp only [Matrix.updateRow_apply, ha]
    exact coord (c := coordGL) (a, b)

private theorem scaled_entry (A : Matrix ι ι ℝ) (i j : ι) :
    BoundedPolynomial coordGL (1 + Fintype.card ι) (fun g ↦ scaledAdjoint g A i j) := by
  simp only [scaledAdjoint_apply, Matrix.mul_apply]
  apply sum
  intro k _
  apply mul _ (adjugate k j)
  exact sum _ fun l _ ↦ (coord (c := coordGL) (i, l)).mul_const _

theorem scaled_linear (A : Matrix ι ι ℝ) (l : Matrix ι ι ℝ →ₗ[ℝ] ℝ) :
    BoundedPolynomial coordGL (1 + Fintype.card ι) (fun g ↦ l (scaledAdjoint g A)) := by
  have he (g : GeneralLinearGroup ι ℝ) :
      l (scaledAdjoint g A) = ∑ i, ∑ j, scaledAdjoint g A i j * l (single i j 1) := by
    conv_lhs => rw [matrix_eq_sum_single (scaledAdjoint g A), map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [← smul_eq_mul, ← map_smul, smul_single, smul_eq_mul, mul_one]
  simp only [he]
  exact sum _ fun i _ ↦ sum _ fun j _ ↦ (scaled_entry A i j).mul_const _

theorem adjoint_block {D : Submodule ℝ (Matrix ι ι ℝ)} (π : Matrix ι ι ℝ →ₗ[ℝ] D) :
    BoundedPolynomial coordGL (testDegree ι)
      (fun g ↦ Ratner.blockDet π (scaledAdjoint g)) := by
  apply (blockDet π scaled_linear).mono
  apply le_trans _ (Nat.le_add_left _ _)
  apply Nat.mul_le_mul_right
  simpa only [finrank_matrix, finrank_self, mul_one] using D.finrank_le

theorem matrix_linear (v : ι → ℝ) (l : (ι → ℝ) →ₗ[ℝ] ℝ) :
    BoundedPolynomial coordGL 1 (fun g ↦ l (Matrix.toLin' g.val v)) := by
  have he (g : GeneralLinearGroup ι ℝ) :
      l (Matrix.toLin' g.val v) =
        ∑ i, (∑ j, g.val i j * v j) * l (Pi.basisFun ℝ ι i) := by
    have h := congrArg l ((Pi.basisFun ℝ ι).sum_repr (Matrix.toLin' g.val v)).symm
    simpa only [map_sum, map_smul, smul_eq_mul, Pi.basisFun_repr] using! h
  simp only [he]
  apply sum
  intro i _
  apply mul_const
  exact sum _ fun j _ ↦ (coord (c := coordGL) (i, j)).mul_const _

theorem matrix_block {D : Submodule ℝ (ι → ℝ)} (π : (ι → ℝ) →ₗ[ℝ] D) :
    BoundedPolynomial coordGL (testDegree ι)
      (fun g ↦ Ratner.blockDet π (Matrix.toLin' g.val)) := by
  apply (blockDet π (A := fun g : GeneralLinearGroup ι ℝ ↦ Matrix.toLin' g.val)
    matrix_linear).mono
  rw [mul_one]
  apply le_trans _ (Nat.le_add_right _ _)
  simpa only [finrank_pi] using D.finrank_le

end BoundedPolynomial

end Ratner
