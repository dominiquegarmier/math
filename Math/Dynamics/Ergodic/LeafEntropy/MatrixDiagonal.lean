module

public import Math.Dynamics.Ergodic.LeafEntropy.DiagonalGrowth
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# A diagonal adjoint action from a matrix eigenbasis

In an eigenbasis with positive eigenvalues, conjugation multiplies
entry `(i, j)` by the ratio of eigenvalues `d i / d j`.
-/

@[expose] public section

open Matrix Module
open scoped Matrix.Norms.Operator

namespace Ratner.LeafEntropy

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The entries of a matrix indexed by ordered pairs. -/
def entriesEquiv : Matrix ι ι ℝ ≃ₗ[ℝ] (ι × ι → ℝ) where
  toFun X ij := X ij.1 ij.2
  invFun f := Matrix.of fun i j ↦ f (i, j)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Matrix entries in a given basis as a linear coordinate system. -/
noncomputable def matrixCoordinates (b : Basis ι ℝ (ι → ℝ)) :
    Matrix ι ι ℝ ≃L[ℝ] (ι × ι → ℝ) :=
  ((Matrix.toLin'.trans (LinearMap.toMatrix b b)).trans entriesEquiv).toContinuousLinearEquiv

theorem matrixCoordinates_apply (b : Basis ι ℝ (ι → ℝ)) (X : Matrix ι ι ℝ) (i j : ι) :
    matrixCoordinates b X (i, j) = LinearMap.toMatrix b b (Matrix.mulVecLin X) i j := rfl

private theorem toMatrix_mul (b : Basis ι ℝ (ι → ℝ)) (X Y : Matrix ι ι ℝ) :
    LinearMap.toMatrix b b (Matrix.mulVecLin (X * Y)) =
      LinearMap.toMatrix b b (Matrix.mulVecLin X) *
        LinearMap.toMatrix b b (Matrix.mulVecLin Y) := by
  rw [Matrix.mulVecLin_mul, LinearMap.toMatrix_comp b b b]

private theorem toMatrix_eigenbasis (b : Basis ι ℝ (ι → ℝ)) {X : Matrix ι ι ℝ}
    {d : ι → ℝ} (he : ∀ i, X *ᵥ b i = d i • b i) :
    LinearMap.toMatrix b b (Matrix.mulVecLin X) = Matrix.diagonal d := by
  ext i j
  rw [LinearMap.toMatrix_apply, Matrix.mulVecLin_apply, he, map_smul, b.repr_self,
    Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul, Matrix.diagonal_apply]
  by_cases h : i = j <;> simp [h, Ne.symm]

/-- Conjugation by a split matrix acts diagonally on the matrix algebra. -/
noncomputable def DiagonalAction.ofMatrix {s : (Matrix ι ι ℝ)ˣ}
    (b : Basis ι ℝ (ι → ℝ)) {d : ι → ℝ} (hd : ∀ i, 0 < d i)
    (he : ∀ i, (s : Matrix ι ι ℝ) *ᵥ b i = d i • b i) :
    DiagonalAction (conjLinear s) (ι × ι) where
  e := matrixCoordinates b
  scale ij := d ij.1 / d ij.2
  positive ij := div_pos (hd _) (hd _)
  diagonal X := by
    rintro ⟨i, j⟩
    have hm : conjLinear s X * s.val = s.val * X := by
      rw [conjLinear_apply, mul_assoc, Units.inv_val, mul_one]
    have h := congrArg (fun Y ↦ LinearMap.toMatrix b b (Matrix.mulVecLin Y) i j) hm
    rw [toMatrix_mul, toMatrix_mul, toMatrix_eigenbasis b he, Matrix.mul_diagonal,
      Matrix.diagonal_mul] at h
    rw [div_mul_eq_mul_div, eq_div_iff (hd j).ne']
    exact h

end Ratner.LeafEntropy
