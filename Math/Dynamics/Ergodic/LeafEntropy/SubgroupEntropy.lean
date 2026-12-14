module

public import Math.Dynamics.Ergodic.LeafEntropy.SubgroupAction

/-!
# Total entropy for a group element

Use a single split element `s` acting by left multiplication. The full
contracting group computes total entropy. For any closed normalized
subgroup of it, invariance gives a lower bound. The orbit support
condition gives the matching upper bound and equality criterion.
-/

public section

open MeasureTheory Set MulAction TauCeti.ContinuousAut
open scoped ENNReal

namespace Ratner.LeafEntropy

variable {G X E ι : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [StandardBorelSpace X] [Nonempty X] [MulAction G X] [ContinuousSMul G X]
  [IsPretransitive G X] [∀ x : X, DiscreteTopology (stabilizer G x)]
  [NormedRing E] [NormedAlgebra ℝ E] [Fintype ι]
  {μ : Measure X} [IsProbabilityMeasure μ] {s : G}
  (C : SplitCoordinates (conj s) E ι) (hs : Ergodic (s • ·) μ)

include C hs in
private theorem exists_stable_partition :
    ∃ η : SubordinatePartition μ (contractingSubgroup s) StableLabel,
      η.Increasing (s⁻¹ • ·) ∧
      conditionalLabelEntropy μ (η.label ∘ (s⁻¹ • ·)) η.label =
        TauCeti.measureEntropy μ (s • ·) := by
  have hc := isClosed_contractingSubgroup C
  have := hc.locallyCompactSpace
  have : SecondCountableTopology (contractingSubgroup s) :=
    Topology.IsEmbedding.subtypeVal.secondCountableTopology
  exact (ambientAction hs.toMeasurePreserving hc).contracting_subordinate_entropy C hs

include C hs in
/-- **Contracting subordinate entropy.** For a split symmetry, there is
an increasing partition on the full contracting group with conditional
entropy equal to total entropy. Both entropies use Tau Ceti definitions. -/
theorem contracting_subordinate_entropy :
    ∃ η : SubordinatePartition μ (contractingSubgroup s) StableLabel,
      η.Increasing (s⁻¹ • ·) ∧
      TauCeti.conditionalLabelEntropy μ (η.label ∘ (s⁻¹ • ·)) η.label =
        TauCeti.measureEntropy μ (s • ·) := by
  obtain ⟨η, hi, he⟩ := exists_stable_partition C hs
  refine ⟨η, hi, ?_⟩
  rw [← conditionalLabelEntropy_eq_tauCeti (η.measurable.comp (measurable_const_smul s⁻¹))
    η.measurable]
  exact he

variable {H : Subgroup G} (hn : s ∈ Subgroup.normalizer (H : Set G))
  (hc : IsClosed (H : Set G)) (h : H ≤ contractingSubgroup s)

include C hs h in
/-- Invariance under a normalized contracting subgroup gives the lower
bound without any restriction on the support. -/
theorem log_expansionFactor_le_measureEntropy (hi : SMulInvariantMeasure H X μ) :
    ENNReal.ofReal (Real.log (expansionFactor s H hn hc).toReal) ≤
      TauCeti.measureEntropy μ (s • ·) := by
  have hw := isClosed_contractingSubgroup C
  have := hw.locallyCompactSpace
  have := hc.locallyCompactSpace
  have : SecondCountableTopology (contractingSubgroup s) :=
    Topology.IsEmbedding.subtypeVal.secondCountableTopology
  have : SecondCountableTopology H := Topology.IsEmbedding.subtypeVal.secondCountableTopology
  have := discreteTopology_stabilizer_of_embedding (X := X) (contractingSubgroup s).subtype
    (Topology.IsClosedEmbedding.subtypeVal hw) (fun _ _ ↦ rfl)
  obtain ⟨η, hinc, -⟩ := exists_stable_partition C hs
  exact log_factor_le_measureEntropy_of_embedding (subgroupAction hs.toMeasurePreserving hn h)
    (Subgroup.inclusion h) (isClosedEmbedding_inclusion h hc) (fun _ _ ↦ rfl)
    (fullAction hs.toMeasurePreserving) η rfl hinc hi

include C hs h in
/-- If almost every full contracting leaf meets the conull set only in
the smaller orbit, the log Haar factor bounds the total entropy above.
Equality holds precisely for invariant probabilities. -/
theorem measureEntropy_le_of_support {Z : Set X} (hZ : ∀ᵐ x ∂μ, x ∈ Z)
    (ho : ∀ x ∈ Z, ∀ y ∈ Z, y ∈ orbit (contractingSubgroup s) x → y ∈ orbit H x) :
    TauCeti.measureEntropy μ (s • ·) ≤
      ENNReal.ofReal (Real.log (expansionFactor s H hn hc).toReal) ∧
    (TauCeti.measureEntropy μ (s • ·) = ENNReal.ofReal (Real.log (expansionFactor s H hn hc).toReal)
      ↔ SMulInvariantMeasure H X μ) := by
  have hw := isClosed_contractingSubgroup C
  have := hw.locallyCompactSpace
  have := hc.locallyCompactSpace
  have : SecondCountableTopology (contractingSubgroup s) :=
    Topology.IsEmbedding.subtypeVal.secondCountableTopology
  have : SecondCountableTopology H := Topology.IsEmbedding.subtypeVal.secondCountableTopology
  have := discreteTopology_stabilizer_of_embedding (X := X) (contractingSubgroup s).subtype
    (Topology.IsClosedEmbedding.subtypeVal hw) (fun _ _ ↦ rfl)
  obtain ⟨η, hinc, he⟩ := exists_stable_partition C hs
  exact measureEntropy_bound_and_equality_of_support (subgroupAction hs.toMeasurePreserving hn h)
    (Subgroup.inclusion h) (isClosedEmbedding_inclusion h hc) (fun _ _ ↦ rfl)
    (fullAction hs.toMeasurePreserving) η rfl hinc he hZ ho

end Ratner.LeafEntropy
