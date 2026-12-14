module

public import Math.Dynamics.Ergodic.LeafEntropy.Bump
public import Math.Dynamics.Ergodic.LeafEntropy.TotalEntropy
import Mathlib.Topology.Algebra.Group.OpenMapping
import Mathlib.Topology.Baire.LocallyCompactRegular

/-!
# Entropy on a split contracting group

The full contracting group has an increasing subordinate partition
whose conditional entropy is the total entropy. The construction uses
a compact box, an integrable mesh based on returns, and recurrence of
the support. See Margulis and Tomanov (1994), §9, Lemma 9.2 and
Proposition 9.3.
-/

public section

open MeasureTheory MulAction
open scoped ENNReal

namespace Ratner.LeafEntropy

variable {X V G E ι : Type*} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
  [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [StandardBorelSpace X] [Nonempty X]
  [Group V] [TopologicalSpace V] [IsTopologicalGroup V] [LocallyCompactSpace V]
  [SecondCountableTopology V] [MeasurableSpace V] [BorelSpace V]
  [MulAction V X] [ContinuousSMul V X]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  [LocallyCompactSpace G] [SigmaCompactSpace G] [MulAction G X] [ContinuousSMul G X]
  [IsPretransitive G X] [∀ x : X, DiscreteTopology (stabilizer G x)]
  [NormedRing E] [NormedAlgebra ℝ E] [Fintype ι]
  {μ : Measure X} [IsProbabilityMeasure μ] {A : ExpandingAction μ V}
  (F : FullStableAction A G) (C : SplitCoordinates F.D E ι)

include C in
/-- **Full stable entropy.** A split linear action on a transitive
space with discrete stabilizers admits an increasing partition on
the full contracting leaves which computes the total entropy. -/
theorem FullStableAction.contracting_subordinate_entropy (hT : Ergodic A.T.symm μ) :
    ∃ η : SubordinatePartition μ V StableLabel, η.Increasing A.T ∧
      conditionalLabelEntropy μ (η.label ∘ A.T) η.label = TauCeti.measureEntropy μ A.T.symm := by
  obtain ⟨z, hz⟩ := (show ∀ᵐ x ∂μ, x ∈ μ.support from Measure.support_mem_ae).exists
  obtain ⟨L, hL, hK, hU, hsmall⟩ := C.exists_localBox z
  obtain ⟨a, ha, ha1, hrate⟩ := C.exists_rate
  obtain ⟨r, hr, hreg⟩ := C.exists_stable_bump L ha ha1 hrate hK
  have hpos := C.measure_bump_one_ne_zero L (μ := μ) (hL.symm ▸ hz) hK
    (isOpenMap_smul_of_sigmaCompact L.center) hr
  obtain ⟨q, hq, hmesh⟩ := C.exists_scalar_mesh L
  exact F.exists_subordinate_of_coordinates hT hq ha ha1 (C.tendsto_of_compact hU)
    (C.measurable_bump L r) (C.bump_mem L r) hreg hpos (C.bump_pos_subset L r)
    (C.measurable_scalar L) (C.scalar_mem L hsmall) (C.stableCoordinateOn_scalar L ha ha1 hrate)
    hmesh

include C in
/-- On the full stable group, the log Haar factor bounds total entropy.
Equality is equivalent to invariance under this group. -/
theorem FullStableAction.measureEntropy_bound_and_equality [T2Space V]
    (hT : Ergodic A.T.symm μ) :
    TauCeti.measureEntropy μ A.T.symm ≤ ENNReal.ofReal (Real.log A.factor.toReal) ∧
    (TauCeti.measureEntropy μ A.T.symm = ENNReal.ofReal (Real.log A.factor.toReal) ↔
      SMulInvariantMeasure V X μ) := by
  obtain ⟨η, hinc, he⟩ := F.contracting_subordinate_entropy C hT
  have := discreteTopology_stabilizer_of_embedding F.ι F.closed F.action
  obtain ⟨hle, -, hiff⟩ := leaf_entropy_bound_and_equality A Measure.haar η hinc
  rw [← he]
  exact ⟨hle, hiff⟩

end Ratner.LeafEntropy
