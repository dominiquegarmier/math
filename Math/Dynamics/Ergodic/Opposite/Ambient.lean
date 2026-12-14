module

public import Math.Dynamics.Ergodic.Opposite.RestrictionGL

/-!
# Contraction groups inside an ambient linear group

In a closed representation, the Lie algebra of a contraction group is
the contracting part of the ambient Lie algebra. Its image is connected.
A closed subgroup that contains this Lie algebra therefore contains
the full contraction group.
-/

@[expose] public section

open Set Filter Ratner.LeafEntropy
open scoped Topology

namespace Ratner.Opposite

attribute [local instance] TauCeti.normedAlgebraRatOfReal
attribute [local instance 100] LieRing.ofAssociativeRing

variable {E : Type*} [NormedRing E] [NormedAlgebra ℝ E] [FiniteDimensional ℝ E]
  {G ι : Type*} [Group G] [Fintype ι] {ρ : G →* Eˣ} {s : G} {P : Subgroup G}
  (C : DiagonalAction (conjLinear (ρ s)) ι)

/-- The Lie algebra of the image of the ambient group. -/
noncomputable abbrev ambientSpace (ρ : G →* Eˣ) : Submodule ℝ E :=
  ρ.range.linearLieSubalgebra.toSubmodule

theorem ambientSpace_invariant (ρ : G →* Eˣ) (s : G) :
    ∀ x ∈ ambientSpace ρ, conjLinear (ρ s) x ∈ ambientSpace ρ :=
  fun _ hx ↦ Subgroup.conj_mem_linearLieSubalgebra
    (show ρ s ∈ ρ.range from ⟨s, rfl⟩) hx

variable [TopologicalSpace G] [IsTopologicalGroup G] (hρ : Topology.IsClosedEmbedding ρ)

include hρ

omit [NormedAlgebra ℝ E] [FiniteDimensional ℝ E] in
theorem map_contractingSubgroup (s : G) :
    (contractingSubgroup s).map ρ = ρ.range ⊓ contractingSubgroup (ρ s) := by
  have h : contractingSubgroup s = (contractingSubgroup (ρ s)).comap ρ := by
    ext g
    exact (map_mem_contracting_iff hρ s g).symm
  rw [h, Subgroup.map_comap_eq]

include C

theorem mem_lie_contractingSubgroup {x : E} :
    x ∈ lieSpace ρ (contractingSubgroup s) ↔
      x ∈ ambientSpace ρ ∧ Tendsto (fun n ↦ (conjLinear (ρ s))^[n] x) atTop (𝓝 0) := by
  change x ∈ ((contractingSubgroup s).map ρ).linearLieSubalgebra ↔ _
  rw [map_contractingSubgroup hρ, Subgroup.linearLieSubalgebra_inf hρ.isClosed_range
    (closed_contracting C), LieSubalgebra.mem_inf, mem_lie_contracting C]
  rfl

theorem connected_map_contractingSubgroup :
    ConnectedSpace ((contractingSubgroup s).map ρ) := by
  have hc := isClosed_contractingSubgroup (C.splitCoordinates hρ)
  have hc' : IsClosed ((contractingSubgroup s).map ρ : Set Eˣ) := hρ.isClosedMap _ hc
  apply connected_of_contracting hc' (map_mem_normalizer ρ (mem_normalizer_contractingSubgroup s))
  rw [map_contractingSubgroup hρ]
  exact inf_le_right

/-- It suffices to check the contracting directions in the Lie algebra. -/
theorem contractingSubgroup_le_of_lie {H : Subgroup G} (hc : IsClosed (H : Set G))
    (h : ∀ x ∈ ambientSpace ρ, Tendsto (fun n ↦ (conjLinear (ρ s))^[n] x) atTop (𝓝 0) →
      x ∈ lieSpace ρ H) : contractingSubgroup s ≤ H := by
  have hm := connected_map_contractingSubgroup C hρ
  have hk := isClosed_contractingSubgroup (C.splitCoordinates hρ)
  have he : (contractingSubgroup s).map ρ ≤ H.map ρ := by
    refine Subgroup.le_of_linearLieSubalgebra_le (hρ.isClosedMap _ hk)
      (isPreconnected_iff_preconnectedSpace.mpr inferInstance) (hρ.isClosedMap _ hc) ?_
    intro x hx
    obtain ⟨ha, ht⟩ := (mem_lie_contractingSubgroup C hρ).mp hx
    exact h _ ha ht
  exact (Subgroup.map_le_map_iff_of_injective hρ.injective).mp he

end Ratner.Opposite
