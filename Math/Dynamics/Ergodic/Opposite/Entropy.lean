module

public import Math.Dynamics.Ergodic.Opposite.RestrictionGL
public import Math.Dynamics.Ergodic.LeafEntropy.DetInvariance
public import Math.Dynamics.Ergodic.LeafEntropy.ExteriorFixed

/-!
# Opposite invariance for a closed linear representation

The core gives a canonical opposite subgroup and a determinant test.
A nonzero exterior vector records the determinant. Every unipotent
member of the expanding subgroup fixes this vector.
-/

public section

open Set Filter MeasureTheory MulAction Ratner.LeafEntropy
open scoped Topology

namespace Ratner.Opposite

variable {E : Type*} [NormedRing E] [NormedAlgebra ℝ E] [FiniteDimensional ℝ E]
  {G ι : Type*} [Group G] [Fintype ι] {ρ : G →* Eˣ} {s : G} {P : Subgroup G}
  (C : DiagonalAction (conjLinear (ρ s)) ι)

/-- Every unipotent member of the expanding group fixes the exterior vector of the core. -/
theorem fixes_restrictedSpace_vector {p : G} (hp : p ∈ P) (hu : IsNilpotent ((ρ p : E) - 1)) :
    exteriorRepresentation (conjLinear.comp ρ) (Module.finrank ℝ (restrictedSpace C P)) p
      (volumeVector (restrictedSpace C P)) = volumeVector (restrictedSpace C P) :=
  conj_volumeVector_of_unipotent (restrictedSpace_invariant_of_mem C hp) hu

/-- The split element acts on the exterior vector by the determinant on the core. -/
theorem map_restrictedSpace_vector (hn : s ∈ Subgroup.normalizer (P : Set G)) :
    exteriorRepresentation (conjLinear.comp ρ) (Module.finrank ℝ (restrictedSpace C P)) s
      (volumeVector (restrictedSpace C P)) =
      LinearMap.det ((conjLinear (ρ s)).restrict (restrictedSpace_invariant C hn)) •
        volumeVector (restrictedSpace C P) :=
  map_volumeVector (restrictedSpace_invariant C hn)

variable
  [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G]
  [SecondCountableTopology G] {X : Type*} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [StandardBorelSpace X] [Nonempty X] [MulAction G X] [ContinuousSMul G X]
  [IsPretransitive G X] [∀ x : X, DiscreteTopology (stabilizer G x)]
  {μ : Measure X} [IsFiniteMeasure μ] [NeZero μ] [ConnectedSpace P]
  (hρ : Topology.IsClosedEmbedding ρ) (hs : MeasurePreserving (s • ·) μ μ)
  (hn : s ∈ Subgroup.normalizer (P : Set G)) (hc : IsClosed (P : Set G))
  (hp : P ≤ contractingSubgroup s⁻¹) (hi : SMulInvariantMeasure P X μ)

include hρ hs hc hp hi in
/-- In a closed linear representation, a lower bound on the core determinant
and the leaf support condition force opposite invariance and determinant one. -/
theorem restrictedGroup_invariance
    {Z : Set X} (hZ : ∀ᵐ x ∂μ, x ∈ Z)
    (ho : ∀ x ∈ Z, ∀ y ∈ Z, y ∈ orbit (contractingSubgroup s) x →
      y ∈ orbit (restrictedGroup C P) x)
    (hb : 1 ≤ |LinearMap.det ((conjLinear (ρ s)).restrict (restrictedSpace_invariant C hn))|) :
    SMulInvariantMeasure (restrictedGroup C P) X μ ∧
      LinearMap.det ((conjLinear (ρ s)).restrict (restrictedSpace_invariant C hn)) = 1 := by
  let := borel G
  let : BorelSpace G := ⟨rfl⟩
  exact opposite_invariance_of_det C hρ hs (restrictedSpace_invariant C hn)
    (mem_normalizer_restrictedGroup C hn) (isClosed_restrictedGroup C hρ P)
    (inv_mem hn) hc (restrictedGroup_le C hρ P) hp (mem_lie_restrictedGroup C hρ hc)
    (mem_lie_iff_restrictedSpace_and_tendsto C hρ hp) hi hZ ho hb

end Ratner.Opposite
