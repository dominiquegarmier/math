module

public import Math.Dynamics.Ergodic.Opposite.DeterminantLimits
public import Math.Dynamics.Ergodic.Opposite.Ambient

/-!
# The algebraic obstruction for Step 2 of MT94, §10.5

If the restricted core misses a contracting direction, the product
of the nonnegative subgroup and the opposite subgroup is contained
in a proper algebraic set. The determinant tests of the full core
give such a set. Its intersection with the contracting subgroup is
exactly the opposite subgroup.
-/

@[expose] public section

open Set Filter Matrix Ratner.LeafEntropy
open scoped Topology Matrix.Norms.Operator Pointwise

namespace Ratner.Opposite

variable {G ι : Type*} [Group G] [Fintype ι] [DecidableEq ι]
  {ρ : G →* GeneralLinearGroup ι ℝ} {s : G}
  {κ : Type*} [Fintype κ] {P : Subgroup G}
  (C : DiagonalAction (conjLinear (ρ s)) κ)

/-- The algebraic tests for the full core. -/
noncomputable def coreTests (P : Subgroup G) : Set G :=
  determinantLimits ρ s (coreSpace C (P.map ρ))

theorem algebraicSet_coreTests (P : Subgroup G) :
    AlgebraicSet (matrixCoordinates ρ) (coreTests C P) :=
  algebraicSet_determinantLimits _ _ _

theorem subset_coreTests (hn : s ∈ Subgroup.normalizer (P : Set G)) :
    {g : G | (ρ g).val ∈ nonpositive C.inverse} * (restrictedGroup C P : Set G) ⊆
      coreTests C P := by
  rintro _ ⟨b, hb, k, hk, rfl⟩
  exact mul_mem_determinantLimits (mem_spaceStabilizer_coreSpace C (map_mem_normalizer ρ hn))
    (mem_determinantLimits_of_nonnegative C hb) hk.2

variable [TopologicalSpace G] [IsTopologicalGroup G] (hρ : Topology.IsClosedEmbedding ρ)

include hρ

/-- Among contracting elements, the determinant tests detect the opposite subgroup. -/
theorem contracting_inter_coreTests (hn : s ∈ Subgroup.normalizer (P : Set G)) :
    (contractingSubgroup s : Set G) ∩ coreTests C P = (restrictedGroup C P : Set G) := by
  ext w
  constructor
  · rintro ⟨hw, h⟩
    exact ⟨(map_mem_contracting_iff hρ s w).mpr hw,
      mem_spaceStabilizer_of_determinantLimits hρ.continuous hw h⟩
  · intro hw
    refine ⟨restrictedGroup_le C hρ P hw, subset_coreTests C hn ⟨1, ?_, w, hw, one_mul w⟩⟩
    change (ρ 1).val ∈ nonpositive C.inverse
    rw [map_one]
    exact one_mem_nonpositive _

/-- When the obstruction is the full group, all negative directions lie in the core. -/
theorem negative_le_of_coreTests_eq_univ [ConnectedSpace P] (hc : IsClosed (P : Set G))
    (hn : s ∈ Subgroup.normalizer (P : Set G)) (he : coreTests C P = univ) :
    ∀ x ∈ ambientSpace ρ, Tendsto (fun n ↦ (conjLinear (ρ s))^[n] x) atTop (𝓝 0) →
      x ∈ restrictedSpace C P := by
  have ht := contracting_inter_coreTests C hρ hn
  rw [he, inter_univ] at ht
  have hle : contractingSubgroup s ≤ restrictedGroup C P := ht.le
  intro x hx hv
  have hm := (mem_lie_contractingSubgroup C hρ).mpr ⟨hx, hv⟩
  exact ((mem_lie_restrictedGroup C hρ hc x).mp
    (Subgroup.linearLieSubalgebra_mono (Subgroup.map_mono hle) hm)).1

/-- Missing a contracting direction gives a proper algebraic obstruction. -/
theorem exists_algebraic_obstruction [ConnectedSpace P] (hc : IsClosed (P : Set G))
    (hn : s ∈ Subgroup.normalizer (P : Set G))
    (hneg : ¬ ∀ x ∈ ambientSpace ρ, Tendsto (fun n ↦ (conjLinear (ρ s))^[n] x)
      atTop (𝓝 0) → x ∈ restrictedSpace C P) :
    ∃ S : Set G, AlgebraicSet (matrixCoordinates ρ) S ∧ S ≠ univ ∧
      {g : G | (ρ g).val ∈ nonpositive C.inverse} * (restrictedGroup C P : Set G) ⊆ S := by
  exact ⟨coreTests C P, algebraicSet_coreTests C P, fun h ↦
    hneg (negative_le_of_coreTests_eq_univ C hρ hc hn h), subset_coreTests C hn⟩

end Ratner.Opposite
