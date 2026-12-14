module

public import Math.Dynamics.Ergodic.Opposite.ContractionExp

/-!
# The opposite subgroup in a closed linear group

Intersect the core with the Lie algebra of the ambient group. Pull back
the opposite matrix subgroup along the representation. Its image is the
intersection with the ambient group.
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

/-- The invariant core inside the Lie algebra of the ambient group. -/
noncomputable def restrictedSpace (P : Subgroup G) : Submodule ℝ E :=
  ρ.range.linearLieSubalgebra.toSubmodule ⊓ coreSpace C (P.map ρ)

/-- The opposite subgroup in the ambient group. -/
noncomputable def restrictedGroup (P : Subgroup G) : Subgroup G :=
  (negativeGroup C (P.map ρ)).comap ρ

theorem mem_restrictedSpace {x : E} :
    x ∈ restrictedSpace C P ↔ x ∈ ρ.range.linearLieSubalgebra ∧ x ∈ coreSpace C (P.map ρ) :=
  Iff.rfl

theorem map_restrictedGroup (P : Subgroup G) :
    (restrictedGroup C P).map ρ = ρ.range ⊓ negativeGroup C (P.map ρ) :=
  Subgroup.map_comap_eq ρ _

omit [NormedAlgebra ℝ E] [FiniteDimensional ℝ E] in
theorem map_mem_normalizer {s : G} (ρ : G →* Eˣ) (hn : s ∈ Subgroup.normalizer (P : Set G)) :
    ρ s ∈ Subgroup.normalizer (P.map ρ : Set Eˣ) :=
  Subgroup.le_normalizer_map ρ (Subgroup.mem_map_of_mem ρ hn)

/-- The split element normalizes the opposite subgroup. -/
theorem mem_normalizer_restrictedGroup (hn : s ∈ Subgroup.normalizer (P : Set G)) :
    s ∈ Subgroup.normalizer (restrictedGroup C P : Set G) :=
  Subgroup.le_normalizer_comap ρ (mem_normalizer_negativeGroup C (map_mem_normalizer ρ hn))

/-- The split element preserves the restricted space. -/
theorem restrictedSpace_invariant (hn : s ∈ Subgroup.normalizer (P : Set G)) :
    ∀ x ∈ restrictedSpace C P, conjLinear (ρ s) x ∈ restrictedSpace C P := by
  intro x hx
  exact ⟨Subgroup.conj_mem_linearLieSubalgebra (show ρ s ∈ ρ.range from ⟨s, rfl⟩) hx.1,
    coreSpace_invariant C (map_mem_normalizer ρ hn) _ hx.2⟩

/-- Every member of `P` preserves the restricted space. -/
theorem restrictedSpace_invariant_of_mem {p : G} (hp : p ∈ P) :
    ∀ x ∈ restrictedSpace C P, conjLinear (ρ p) x ∈ restrictedSpace C P := by
  intro x hx
  exact ⟨Subgroup.conj_mem_linearLieSubalgebra (show ρ p ∈ ρ.range from ⟨p, rfl⟩) hx.1,
    (le_spaceStabilizer_coreSpace C (P.map ρ) (Subgroup.mem_map_of_mem ρ hp)).1 _ hx.2⟩

variable [TopologicalSpace G] [IsTopologicalGroup G] (hρ : Topology.IsClosedEmbedding ρ)

include hρ in
omit [NormedAlgebra ℝ E] [FiniteDimensional ℝ E] in
theorem map_mem_contracting_iff (a x : G) :
    ρ x ∈ contractingSubgroup (ρ a) ↔ x ∈ contractingSubgroup a := by
  rw [mem_contractingSubgroup_iff, mem_contractingSubgroup_iff,
    hρ.isEmbedding.tendsto_nhds_iff (y := (1 : G))]
  simp only [Function.comp_def, map_mul, map_inv, map_pow, map_one]

include hρ in
theorem restrictedGroup_le (P : Subgroup G) : restrictedGroup C P ≤ contractingSubgroup s :=
  fun x hx ↦ (map_mem_contracting_iff hρ s x).mp (negativeGroup_le C (P.map ρ) hx)

include hρ in
omit [IsTopologicalGroup G] in
theorem isClosed_restrictedGroup (P : Subgroup G) :
    IsClosed (restrictedGroup C P : Set G) :=
  (isClosed_negativeGroup C (P.map ρ)).preimage hρ.continuous

include hρ in
omit [IsTopologicalGroup G] in
/-- The opposite subgroup is connected in the ambient topology. -/
theorem connected_restrictedGroup (hn : s ∈ Subgroup.normalizer (P : Set G)) :
    ConnectedSpace (restrictedGroup C P) := by
  apply isConnected_iff_connectedSpace.mp
  refine ⟨⟨1, (restrictedGroup C P).one_mem⟩, hρ.isEmbedding.isInducing.isPreconnected_image.mp ?_⟩
  rw [← Subgroup.coe_map]
  have hm : (restrictedGroup C P).map ρ ≤ contractingSubgroup (ρ s) := by
    rw [map_restrictedGroup]
    exact inf_le_right.trans (negativeGroup_le _ _)
  have hc : IsClosed ((restrictedGroup C P).map ρ : Set Eˣ) :=
    hρ.isClosedMap _ (isClosed_restrictedGroup C hρ P)
  have := connected_of_contracting hc
    (map_mem_normalizer ρ (mem_normalizer_restrictedGroup C hn)) hm
  exact isPreconnected_iff_preconnectedSpace.mpr inferInstance

include hρ in
omit [IsTopologicalGroup G] in
/-- The Lie algebra of the pulled back subgroup is the negative part of the restricted core. -/
theorem mem_lie_restrictedGroup [ConnectedSpace P] (hc : IsClosed (P : Set G)) (x : E) :
    x ∈ lieSpace ρ (restrictedGroup C P) ↔ x ∈ restrictedSpace C P ∧
      Tendsto (fun n ↦ (conjLinear (ρ s))^[n] x) atTop (𝓝 0) := by
  have hc' : IsClosed (P.map ρ : Set Eˣ) := hρ.isClosedMap _ hc
  have : ConnectedSpace (P.map ρ) := isConnected_iff_connectedSpace.mp
    ((isConnected_iff_connectedSpace.mpr (inferInstance : ConnectedSpace P)).image ρ
      hρ.continuous.continuousOn)
  change x ∈ ((restrictedGroup C P).map ρ).linearLieSubalgebra ↔ _
  rw [map_restrictedGroup, Subgroup.linearLieSubalgebra_inf hρ.isClosed_range
    (isClosed_negativeGroup C _), LieSubalgebra.mem_inf, mem_lie_negativeGroup C hc',
    mem_restrictedSpace, and_assoc]

include hρ in
/-- The Lie algebra of `P` is the positive part of the restricted core. -/
theorem mem_lie_iff_restrictedSpace_and_tendsto (hp : P ≤ contractingSubgroup s⁻¹) (x : E) :
    x ∈ lieSpace ρ P ↔ x ∈ restrictedSpace C P ∧
      Tendsto (fun n ↦ (conjLinear (ρ s⁻¹))^[n] x) atTop (𝓝 0) := by
  have hm : P.map ρ ≤ contractingSubgroup (ρ s)⁻¹ := by
    rintro _ ⟨p, hp', rfl⟩
    rw [← map_inv]
    exact (map_mem_contracting_iff hρ s⁻¹ p).mpr (hp hp')
  have he := mem_lie_iff_coreSpace_and_tendsto C hm (x := x)
  rw [mem_restrictedSpace, map_inv]
  constructor
  · intro hx
    exact ⟨⟨Subgroup.linearLieSubalgebra_mono (Subgroup.map_le_range ρ P) hx,
      (he.mp hx).1⟩, (he.mp hx).2⟩
  · exact fun hx ↦ he.mpr ⟨hx.1.2, hx.2⟩

end Ratner.Opposite
