module

public import Math.Dynamics.Ergodic.Opposite.Ambient
public import Math.Dynamics.Ergodic.Opposite.DetWeights

/-!
# Equality with the full opposite groups

If every negative direction belongs to the core, the opposite subgroup
is the full contracting group. Determinant one on the ambient Lie algebra
and on the core then forces equality on the expanding side as well.
-/

public section

open Set Filter Ratner.LeafEntropy
open scoped Topology

namespace Ratner.Opposite

attribute [local instance] TauCeti.normedAlgebraRatOfReal
attribute [local instance 100] LieRing.ofAssociativeRing

variable {E : Type*} [NormedRing E] [NormedAlgebra ℝ E] [FiniteDimensional ℝ E]
  {G ι : Type*} [Group G] [Fintype ι] {ρ : G →* Eˣ} {s : G} {P : Subgroup G}
  (C : DiagonalAction (conjLinear (ρ s)) ι)

variable [TopologicalSpace G] [IsTopologicalGroup G] (hρ : Topology.IsClosedEmbedding ρ)
  (hn : s ∈ Subgroup.normalizer (P : Set G)) (hc : IsClosed (P : Set G))
  (hp : P ≤ contractingSubgroup s⁻¹)
  (hneg : ∀ x ∈ ambientSpace ρ, Tendsto (fun n ↦ (conjLinear (ρ s))^[n] x) atTop (𝓝 0) →
    x ∈ restrictedSpace C P)
  (ha1 : LinearMap.det ((conjLinear (ρ s)).restrict (ambientSpace_invariant ρ s)) = 1)
  (hd1 : LinearMap.det ((conjLinear (ρ s)).restrict (restrictedSpace_invariant C hn)) = 1)

include hρ hneg

include hc in
/-- All negative directions in the core imply equality of the contracting groups. -/
theorem restrictedGroup_eq_contracting [ConnectedSpace P] :
    restrictedGroup C P = contractingSubgroup s := by
  refine le_antisymm (restrictedGroup_le C hρ P)
    (contractingSubgroup_le_of_lie C hρ (isClosed_restrictedGroup C hρ P) ?_)
  exact fun x hx ht ↦ (mem_lie_restrictedGroup C hρ hc x).mpr ⟨hneg x hx ht, ht⟩

include hp ha1 hd1

/-- The expanding Lie algebra is full. -/
theorem mem_lie_of_expanding {x : E} (hx : x ∈ ambientSpace ρ)
    (ht : Tendsto (fun n ↦ (conjLinear (ρ s⁻¹))^[n] x) atTop (𝓝 0)) :
    x ∈ lieSpace ρ P := by
  have hi : conjLinear (ρ s) * conjLinear (ρ s⁻¹) = 1 := by
    rw [← map_mul, ← map_mul, mul_inv_cancel, map_one, map_one]
  have he := expanding_le_of_det_eq_one C (ambientSpace_invariant ρ s)
    (restrictedSpace_invariant C hn) inf_le_left hneg ha1 hd1
  exact (mem_lie_iff_restrictedSpace_and_tendsto C hρ hp x).mpr
    ⟨he ⟨hx, (C.tendsto_inv_iff hi x).mp ht⟩, ht⟩

include hc in
/-- The expanding subgroup is the full contraction group for the inverse. -/
theorem expanding_eq_of_det_eq_one : P = contractingSubgroup s⁻¹ := by
  refine le_antisymm hp (contractingSubgroup_le_of_lie C.inverse hρ hc ?_)
  exact fun _ hx ht ↦ mem_lie_of_expanding C hρ hn hp hneg ha1 hd1 hx ht

end Ratner.Opposite
