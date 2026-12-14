module

public import Math.LinearAlgebra.InvariantTests.Determinants
public import Math.Dynamics.Ergodic.Opposite.Stabilizer
public import Mathlib.Analysis.Matrix.Normed

/-!
# Projected determinants detect subspace invariance

If a linear map sends a vector of a subspace outside that subspace,
choose a retraction with kernel containing the image vector. The
projected determinant then vanishes. This gives polynomial tests
that detect the full stabilizer of a subspace under conjugation.
-/

public section

open Set Matrix Module
open scoped Matrix.Norms.Operator

namespace Ratner.Opposite

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {D : Submodule ℝ V}

private theorem exists_retraction_killing {x : V} (hx : x ∉ D) :
    ∃ π : V →ₗ[ℝ] D, π.comp D.subtype = LinearMap.id ∧ π x = 0 := by
  obtain ⟨f, hf, hker⟩ := Submodule.exists_le_ker_of_notMem hx
  obtain ⟨q, hq⟩ := D.subtype.exists_leftInverse_of_injective D.ker_subtype
  let π := q - f.smulRight ((f x)⁻¹ • q x)
  refine ⟨π, ?_, ?_⟩
  · apply LinearMap.ext
    intro y
    have h0 : f y.val = 0 := hker y.property
    have h1 : q y.val = y := LinearMap.congr_fun hq y
    simp [π, h0, h1]
  · simp [π, smul_inv_smul₀ hf]

/-- Nonzero projected determinants for all retractions imply invariance. -/
theorem mapsTo_of_blockDet [FiniteDimensional ℝ V] {A : Module.End ℝ V}
    (h : ∀ π : V →ₗ[ℝ] D, π.comp D.subtype = LinearMap.id → blockDet π A ≠ 0) :
    ∀ x ∈ D, A x ∈ D := by
  intro x hx
  by_contra hn
  obtain ⟨π, hπ, h0⟩ := exists_retraction_killing hn
  apply h π hπ
  rw [blockDet, LinearMap.det_eq_zero_iff_ker_ne_bot]
  intro hk
  have hm : (⟨x, hx⟩ : D) ∈ LinearMap.ker (π.comp (A.comp D.subtype)) := h0
  rw [hk, Submodule.mem_bot] at hm
  have hz : x = 0 := congrArg Subtype.val hm
  exact hn (by rw [hz, map_zero]; exact D.zero_mem)

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {M : Submodule ℝ (Matrix ι ι ℝ)} {g : GeneralLinearGroup ι ℝ}

/-- Multiplication by the determinant does not change the invariant subspaces. -/
theorem scaledAdjoint_mem_iff {x : Matrix ι ι ℝ} :
    scaledAdjoint g x ∈ M ↔ conjLinear g x ∈ M := by
  change g.val.det • conjLinear g x ∈ M ↔ _
  exact M.smul_mem_iff ((Matrix.isUnit_iff_isUnit_det _).mp g.isUnit).ne_zero

theorem blockDet_mul_of_mem (π : Matrix ι ι ℝ →ₗ[ℝ] M)
    (hπ : π.comp M.subtype = LinearMap.id)
    (x : GeneralLinearGroup ι ℝ) (hg : g ∈ spaceStabilizer M) :
    blockDet π (scaledAdjoint (x * g)) =
      blockDet π (scaledAdjoint g) * blockDet π (scaledAdjoint x) := by
  have hm : ∀ y ∈ M, scaledAdjoint g y ∈ M :=
    fun y hy ↦ scaledAdjoint_mem_iff.mpr (hg.1 y hy)
  rw [map_mul, End.mul_eq_comp, blockDet_comp π _ hm, blockDet_restrict π hπ hm]

end Ratner.Opposite
