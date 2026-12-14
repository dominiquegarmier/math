module

public import Math.Dynamics.Ergodic.Opposite.Ambient
public import Math.Dynamics.Ergodic.Opposite.ExpandingStabilizer

/-!
# The core contains the Lie algebra of the measure stabilizer

Consider a closed subgroup normalized by the split element. Take its
intersection with the full expanding group. The Lie algebra of the
intersection consists of the positive weights in the subgroup.
The remaining weights lie in the nonpositive space. Invariance under
the intersection then places the entire Lie algebra in the core.
-/

public section

open Set Filter MeasureTheory Ratner.LeafEntropy
open scoped Topology

namespace Ratner.Opposite

attribute [local instance] TauCeti.normedAlgebraRatOfReal
attribute [local instance 100] LieRing.ofAssociativeRing

variable {E : Type*} [NormedRing E] [NormedAlgebra ℝ E] [FiniteDimensional ℝ E]
  {G ι : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [Fintype ι]
  {ρ : G →* Eˣ} {s : G} {K : Subgroup G} (hρ : Topology.IsClosedEmbedding ρ)
  (C : DiagonalAction (conjLinear (ρ s)) ι)

include hρ C

/-- The Lie algebra of the expanding part of a closed subgroup. -/
theorem mem_lie_inf_expanding (hc : IsClosed (K : Set G)) {v : E} :
    v ∈ lieSpace ρ (K ⊓ contractingSubgroup s⁻¹) ↔
      v ∈ lieSpace ρ K ∧ v ∈ C.part ⊤ (1 < ·) := by
  have he : (K ⊓ contractingSubgroup s⁻¹).map ρ =
      K.map ρ ⊓ contractingSubgroup (ρ s)⁻¹ := by
    rw [Subgroup.map_inf _ _ _ hρ.injective, map_contractingSubgroup hρ,
      map_inv, ← inf_assoc, inf_eq_left.mpr (Subgroup.map_le_range ρ K)]
  have hw : IsClosed (contractingSubgroup (ρ s)⁻¹ : Set Eˣ) := by
    rw [← map_inv]
    exact closed_contracting C.inverse
  change v ∈ ((K ⊓ contractingSubgroup s⁻¹).map ρ).linearLieSubalgebra ↔ _
  rw [he, Subgroup.linearLieSubalgebra_inf (hρ.isClosedMap _ hc) hw, LieSubalgebra.mem_inf,
    mem_lie_expanding C]
  rfl

/-- Splitting off the positive weights leaves only nonpositive weights. -/
theorem lie_le_nonpositive_sup (hc : IsClosed (K : Set G))
    (hn : s ∈ Subgroup.normalizer (K : Set G)) :
    lieSpace ρ K ≤ nonpositive C ⊔ lieSpace ρ (K ⊓ contractingSubgroup s⁻¹) := by
  refine C.le_of_weight_vectors (fun _ hx ↦
    Subgroup.conj_mem_linearLieSubalgebra_of_mem_normalizer (map_mem_normalizer ρ hn) hx) ?_
  intro r x hx h
  rcases le_or_gt r 1 with hr | hr
  · exact Submodule.mem_sup_left ((mem_nonpositive C).mpr fun i hi ↦
      h i (ne_of_gt (hr.trans_lt hi)))
  · refine Submodule.mem_sup_right ((mem_lie_inf_expanding hρ C hc).mpr ⟨hx, ?_⟩)
    exact C.mem_part.mpr ⟨Submodule.mem_top, fun i hi ↦ h i fun he ↦ hi (he.symm ▸ hr)⟩

/-- The full Lie algebra lies in the core of the expanding part. -/
theorem lie_le_core_expanding (hc : IsClosed (K : Set G))
    (hn : s ∈ Subgroup.normalizer (K : Set G)) :
    lieSpace ρ K ≤ coreSpace C ((K ⊓ contractingSubgroup s⁻¹).map ρ) := by
  intro x hx
  refine (mem_coreSpace C).mpr fun p hp ↦ lie_le_nonpositive_sup hρ C hc hn ?_
  exact Subgroup.conj_mem_linearLieSubalgebra (Subgroup.map_mono inf_le_left hp) hx

/-- The same inclusion holds after restriction to the ambient Lie algebra. -/
theorem lie_le_restrictedSpace (hc : IsClosed (K : Set G))
    (hn : s ∈ Subgroup.normalizer (K : Set G)) :
    lieSpace ρ K ≤ restrictedSpace C (K ⊓ contractingSubgroup s⁻¹) := by
  intro x hx
  exact ⟨Subgroup.linearLieSubalgebra_mono (Subgroup.map_le_range ρ K) hx,
    lie_le_core_expanding hρ C hc hn hx⟩

end Ratner.Opposite
