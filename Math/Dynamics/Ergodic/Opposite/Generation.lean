module

public import Math.Dynamics.Ergodic.Opposite.FullGroups

/-!
# Generation by the opposite groups and the centralizer

In a connected linear group, a closed subgroup that contains both
contraction groups and the centralizer of the split element is the
entire group. It contains every exponential line of pure weight.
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
  {H : Subgroup G}

local instance completeGenerationAlgebra : CompleteSpace E :=
  FiniteDimensional.completeSpace ℝ E

include hρ in
omit [IsTopologicalGroup G] in
private theorem mem_lie_of_fixed (hc : IsClosed (H : Set G))
    (hz : Subgroup.centralizer {s} ≤ H) {x : E}
    (hx : x ∈ ambientSpace ρ) (he : conjLinear (ρ s) x = x) : x ∈ lieSpace ρ H := by
  have hm : IsClosed (H.map ρ : Set Eˣ) := hρ.isClosedMap _ hc
  have hr : IsClosed (ρ.range : Set Eˣ) := hρ.isClosed_range
  change x ∈ (H.map ρ).linearLieSubalgebra
  rw [Subgroup.mem_linearLieSubalgebra_iff hm, Subgroup.mem_linearLieAlgebra_iff]
  intro t
  obtain ⟨g, hg⟩ := MonoidHom.mem_range.mp (Subgroup.mem_linearLieAlgebra_iff.mp
    ((Subgroup.mem_linearLieSubalgebra_iff hr).mp hx) t)
  refine Subgroup.mem_map.mpr ⟨g, hz (Subgroup.mem_centralizer_singleton_iff.mpr ?_), hg⟩
  apply Commute.of_map hρ.injective
  have h := semiconj_expUnit (ρ s) (t • x)
  rw [map_smul, he, ← hg, TauCeti.ContinuousAut.conj_apply] at h
  exact (eq_mul_inv_iff_mul_eq.mp h)

include C hρ in
/-- A closed subgroup containing both contraction groups and the centralizer
of the split element contains the whole connected group. -/
theorem eq_top_of_le_opposites [ConnectedSpace G] (hc : IsClosed (H : Set G))
    (hn : contractingSubgroup s ≤ H) (hp : contractingSubgroup s⁻¹ ≤ H)
    (hz : Subgroup.centralizer {s} ≤ H) : H = ⊤ := by
  have hconn : IsPreconnected (ρ.range : Set Eˣ) := isPreconnected_range hρ.continuous
  have hm : IsClosed (H.map ρ : Set Eˣ) := hρ.isClosedMap _ hc
  have hle : ambientSpace ρ ≤ lieSpace ρ H := by
    apply C.le_of_weight_vectors (ambientSpace_invariant ρ s)
    intro r x hx hw
    rcases lt_trichotomy r 1 with hr | rfl | hr
    · have ht : Tendsto (fun n ↦ (conjLinear (ρ s))^[n] x) atTop (𝓝 0) :=
        (C.tendsto_iff _).mpr fun i hi ↦ hw i (fun he ↦ hi (he.symm ▸ hr))
      exact Subgroup.linearLieSubalgebra_mono (Subgroup.map_mono hn)
        ((mem_lie_contractingSubgroup C hρ).mpr ⟨hx, ht⟩)
    · exact mem_lie_of_fixed hρ hc hz hx (by simpa using apply_weight C hw)
    · have hi : conjLinear (ρ s) * conjLinear (ρ s⁻¹) = 1 := by
        rw [← map_mul, ← map_mul, mul_inv_cancel, map_one, map_one]
      have ht : Tendsto (fun n ↦ (conjLinear (ρ s⁻¹))^[n] x) atTop (𝓝 0) :=
        (C.tendsto_inv_iff hi _).mpr fun i hi ↦ hw i (fun he ↦ hi (he.symm ▸ hr))
      exact Subgroup.linearLieSubalgebra_mono (Subgroup.map_mono hp)
        ((mem_lie_contractingSubgroup C.inverse hρ).mpr ⟨hx, ht⟩)
  have hh := Subgroup.le_of_linearLieSubalgebra_le
    (show IsClosed (ρ.range : Set Eˣ) from hρ.isClosed_range) hconn hm hle
  apply top_unique
  intro g _
  obtain ⟨k, hk, he⟩ := Subgroup.mem_map.mp (hh (show ρ g ∈ ρ.range from ⟨g, rfl⟩))
  exact hρ.injective he ▸ hk

end Ratner.Opposite
