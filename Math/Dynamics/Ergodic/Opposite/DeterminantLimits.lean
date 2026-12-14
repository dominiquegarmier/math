module

public import Math.Dynamics.Ergodic.Opposite.PolynomialConjugation
public import Math.Dynamics.Ergodic.Opposite.BlockDetection
public import Math.Dynamics.Ergodic.Opposite.FactorTangent

/-!
# An algebraic test for the product of two subgroups

Apply every projected determinant to the backward conjugation orbit.
The simultaneous convergence set is algebraic. A contracting element
in that set preserves the tested subspace. Right multiplication by
a stabilizer element preserves convergence when the split element
also stabilizes the subspace.
-/

@[expose] public section

open Set Filter Matrix Ratner.LeafEntropy
open scoped Topology Matrix.Norms.Operator

namespace Ratner.Opposite

variable {G ι : Type*} [Group G] [Fintype ι] [DecidableEq ι]
  {ρ : G →* GeneralLinearGroup ι ℝ} {s : G} {D : Submodule ℝ (Matrix ι ι ℝ)}

/-- Convergence of every projected determinant along backward conjugation. -/
def determinantLimits (ρ : G →* GeneralLinearGroup ι ℝ) (s : G)
    (D : Submodule ℝ (Matrix ι ι ℝ)) : Set G :=
  {x | ∀ π : Matrix ι ι ℝ →ₗ[ℝ] D, π.comp D.subtype = LinearMap.id →
    x ∈ backwardLimits s (fun g ↦ blockDet π (scaledAdjoint (ρ g)))}

theorem boundedPolynomial_block (ρ : G →* GeneralLinearGroup ι ℝ)
    (π : Matrix ι ι ℝ →ₗ[ℝ] D) :
    BoundedPolynomial (matrixCoordinates ρ) (testDegree ι)
      (fun g ↦ blockDet π (scaledAdjoint (ρ g))) :=
  (BoundedPolynomial.adjoint_block π).comp ρ fun i ↦
    BoundedPolynomial.coord (c := matrixCoordinates ρ) i

/-- The simultaneous determinant test is algebraic in matrix coordinates. -/
theorem algebraicSet_determinantLimits (ρ : G →* GeneralLinearGroup ι ℝ) (s : G)
    (D : Submodule ℝ (Matrix ι ι ℝ)) :
    AlgebraicSet (matrixCoordinates ρ) (determinantLimits ρ s D) := by
  intro x hx π hπ
  apply algebraicSet_backwardLimits (boundedPolynomial_block ρ π) s x
  exact fun p hp ↦ hx p fun y hy ↦ hp y (hy π hπ)

/-- On the contracting subgroup, the tests imply invariance. -/
theorem mem_spaceStabilizer_of_determinantLimits [TopologicalSpace G] [IsTopologicalGroup G]
    (hρ : Continuous ρ) {w : G} (hw : w ∈ contractingSubgroup s)
    (h : w ∈ determinantLimits ρ s D) : ρ w ∈ spaceStabilizer D := by
  apply mem_spaceStabilizer_of_mapsTo
  have hm : ∀ x ∈ D, scaledAdjoint (ρ w) x ∈ D := by
    apply mapsTo_of_blockDet
    intro π hπ
    have he := eq_one_value_of_backwardLimits hρ (boundedPolynomial_block ρ π) hw (h π hπ)
    rw [map_one, map_one, blockDet_one π hπ] at he
    exact he ▸ one_ne_zero
  exact fun x hx ↦ scaledAdjoint_mem_iff.mp (hm x hx)

/-- Right multiplication by a stabilizer element preserves the limit tests. -/
theorem mul_mem_determinantLimits (hs : ρ s ∈ spaceStabilizer D) {b k : G}
    (hb : b ∈ determinantLimits ρ s D) (hk : ρ k ∈ spaceStabilizer D) :
    b * k ∈ determinantLimits ρ s D := by
  intro π hπ
  obtain ⟨a, ha⟩ := hb π hπ
  refine ⟨_, (ha.const_mul (blockDet π (scaledAdjoint (ρ k)))).congr' ?_⟩
  apply Eventually.of_forall
  intro n
  have ht : ρ (s ^ n) ∈ spaceStabilizer D := by rw [map_pow]; exact pow_mem hs n
  simp only [← mul_assoc, map_mul ρ, blockDet_mul_of_mem π hπ _ ht,
    blockDet_mul_of_mem π hπ _ hk]
  ring

/-- A matrix with no negative coordinates passes every limit test. -/
theorem mem_determinantLimits_of_nonnegative {κ : Type*} [Fintype κ]
    (C : DiagonalAction (conjLinear (ρ s)) κ) {b : G}
    (hb : (ρ b).val ∈ nonpositive C.inverse) : b ∈ determinantLimits ρ s D := by
  obtain ⟨z, hz⟩ := (mem_nonpositive_iff_tendsto C.inverse).mp hb
  let u (n : ℕ) := (s ^ n)⁻¹ * b * s ^ n
  have ht : Tendsto (fun n ↦ (ρ (u n)).val) atTop (𝓝 z) := by
    refine hz.congr' (Eventually.of_forall fun n ↦ ?_)
    simp only [u, ← FunLike.coe_pow_eq_iterate, ← map_pow, map_inv, ← Units.val_mul,
      conjLinear_apply, inv_pow, map_mul]
    rfl
  have hcoord : Tendsto (matrixCoordinates ρ ∘ u) atTop (𝓝 (Function.uncurry z)) := by
    rw [tendsto_pi_nhds]
    intro i
    exact ((continuous_id.matrix_elem i.1 i.2).continuousAt.tendsto.comp ht)
  intro π _
  exact exists_limit_of_boundedPolynomial ((boundedPolynomial_block ρ π).comp u
    (fun i ↦ BoundedPolynomial.coord (c := matrixCoordinates ρ ∘ u) i)) hcoord

end Ratner.Opposite
