module

public import Math.Dynamics.Ergodic.Opposite.CoreSubgroup

/-!
# Invariance of the core under connected symmetries

The restricted core is a Lie subalgebra. Its Lie algebra stabilizer
therefore contains it. Every connected subgroup of the measure
stabilizer preserves both the core and its restriction. This gives
the unipotent invariance in the determinant argument of MT94, §8.1.
-/

public section

open Set MeasureTheory Ratner.LeafEntropy

namespace Ratner.Opposite

attribute [local instance] TauCeti.normedAlgebraRatOfReal
attribute [local instance 100] LieRing.ofAssociativeRing

variable {E : Type*} [NormedRing E] [NormedAlgebra ℝ E] [FiniteDimensional ℝ E]
  {G ι : Type*} [Group G] [Fintype ι] {ρ : G →* Eˣ} {s : G} {P : Subgroup G}
  (C : DiagonalAction (conjLinear (ρ s)) ι)

/-- The restricted core is closed under commutators. -/
theorem restrictedSpace_commutator {x y : E}
    (hx : x ∈ restrictedSpace C P) (hy : y ∈ restrictedSpace C P) :
    x * y - y * x ∈ restrictedSpace C P :=
  ⟨ρ.range.linearLieSubalgebra.lie_mem hx.1 hy.1, coreSpace_commutator C hx.2 hy.2⟩

theorem restrictedSpace_le_lie_stabilizer (P : Subgroup G) :
    restrictedSpace C P ≤ (spaceStabilizer (restrictedSpace C P)).linearLieSubalgebra.toSubmodule :=
  fun _ hx ↦ mem_lie_spaceStabilizer.mpr fun _ hy ↦ restrictedSpace_commutator C hx hy

variable [TopologicalSpace G] {U K : Subgroup G} [ConnectedSpace U]
  (hρ : Topology.IsClosedEmbedding ρ)

include hρ in
/-- To check invariance under a connected subgroup of a closed subgroup,
it suffices to check the Lie algebra of the closed subgroup. -/
theorem map_le_spaceStabilizer_of_lie {D : Submodule ℝ E} (hu : U ≤ K)
    (hc : IsClosed (K : Set G))
    (hl : lieSpace ρ K ≤ (spaceStabilizer D).linearLieSubalgebra.toSubmodule) :
    U.map ρ ≤ spaceStabilizer D := by
  have hp : IsPreconnected (U.map ρ : Set Eˣ) :=
    (isPreconnected_iff_preconnectedSpace.mpr (inferInstance : PreconnectedSpace U)).image _
      hρ.continuous.continuousOn
  have hle := (U.map ρ).topologicalClosure_minimal (Subgroup.map_mono hu) (hρ.isClosedMap _ hc)
  refine (U.map ρ).le_topologicalClosure.trans
    (Subgroup.le_of_linearLieSubalgebra_le (Subgroup.isClosed_topologicalClosure _)
      hp.closure (isClosed_spaceStabilizer D) ?_)
  exact (Subgroup.linearLieSubalgebra_mono hle).trans hl

variable [IsTopologicalGroup G] {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
  [BorelSpace X] [MulAction G X] [ContinuousSMul G X] [HasOuterApproxClosed X]
  [FirstCountableTopology G] {μ : Measure X} [IsFiniteMeasure μ]
  (hs : s ∈ μ.smulStabilizer G) (hu : U ≤ μ.smulStabilizer G)

include hρ C hs hu

/-- Connected measure symmetries preserve the full core. -/
theorem map_le_spaceStabilizer_core :
    U.map ρ ≤ spaceStabilizer (coreSpace C ((expandingStabilizer s μ).map ρ)) :=
  map_le_spaceStabilizer_of_lie hρ hu (μ.isClosed_smulStabilizer G)
    ((lie_le_core_expanding hρ C (μ.isClosed_smulStabilizer G)
      (Subgroup.le_normalizer hs)).trans (coreSpace_le_lie_stabilizer C _))

/-- Connected measure symmetries preserve the restricted core. -/
theorem map_le_spaceStabilizer_restricted :
    U.map ρ ≤ spaceStabilizer (restrictedSpace C (expandingStabilizer s μ)) :=
  map_le_spaceStabilizer_of_lie hρ hu (μ.isClosed_smulStabilizer G)
    ((lie_le_restrictedSpace hρ C (μ.isClosed_smulStabilizer G)
      (Subgroup.le_normalizer hs)).trans (restrictedSpace_le_lie_stabilizer C _))

/-- Invariance in the form required by the adjoint determinant bound. -/
theorem restrictedSpace_invariant_of_symmetries :
    ∀ u ∈ U.map ρ, ∀ x ∈ restrictedSpace C (expandingStabilizer s μ),
      conjLinear u x ∈ restrictedSpace C (expandingStabilizer s μ) :=
  fun _ hm ↦ (map_le_spaceStabilizer_restricted C hρ hs hu hm).1

end Ratner.Opposite
