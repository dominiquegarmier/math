module

public import Math.Dynamics.Ergodic.LeafEntropy.Restriction
public import Math.Dynamics.Ergodic.LeafEntropy.Equality

/-!
# Entropy on a smaller contracting leaf

Compare the entropy on a larger leaf with the Haar factor on a smaller
one. Under the orbit support condition, the upper bound is sharp exactly
for invariant measures. Without that condition, invariance still gives
a lower bound. See Margulis and Tomanov (1994), §9, Theorem 9.7.
-/

public section

open MeasureTheory MulAction Set
open scoped ENNReal

namespace Ratner.LeafEntropy

variable {X V W Y : Type*} [Group V] [TopologicalSpace V] [MulAction V X]
  [Group W] [TopologicalSpace W] [MulAction W X]
  (ι : V →* W) (hi : Topology.IsClosedEmbedding ι)
  (ha : ∀ (v : V) (x : X), ι v • x = v • x)
  [∀ x : X, DiscreteTopology (stabilizer W x)]

include hi ha in
/-- Discrete stabilizers pass to the smaller group. -/
theorem discreteTopology_stabilizer_of_embedding (x : X) :
    DiscreteTopology (stabilizer V x) := by
  have he := hi.isEmbedding.comp
    (Topology.IsEmbedding.subtypeVal (p := fun v ↦ v ∈ stabilizer V x))
  apply (he.codRestrict (stabilizer W x) ?_).discreteTopology
  intro v
  change ι v • x = x
  rw [ha]
  exact v.property

variable [MeasurableSpace X] [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
  [SecondCountableTopology X] [BorelSpace X] [StandardBorelSpace X] [Nonempty X]
  [IsTopologicalGroup V] [T2Space V] [LocallyCompactSpace V]
  [SecondCountableTopology V] [MeasurableSpace V] [BorelSpace V] [ContinuousSMul V X]
  [T2Space W] [LocallyCompactSpace W] [SecondCountableTopology W] [ContinuousSMul W X]
  [MeasurableSpace Y] [StandardBorelSpace Y] {μ : Measure X} [IsProbabilityMeasure μ]
  (B : ExpandingAction μ W) (A : ExpandingAction μ V) (η : SubordinatePartition μ W Y)

include hi ha B in
/-- An increasing partition on the larger group restricts to an increasing
partition on the smaller group. Its entropy bounds the entropy on the
smaller leaves and agrees with it under the orbit support condition. -/
theorem contracting_leaf_support_reduction (hinc : η.Increasing A.T) :
    ∃ ξ : SubordinatePartition μ V (Y × (Finset ℕ → ℝ≥0∞)),
      ξ.Increasing A.T ∧
      (∀ᵐ x ∂μ, atom ξ.label x = atom η.label x ∩ orbit V x) ∧
      conditionalLabelEntropy μ (ξ.label ∘ A.T) ξ.label ≤
        conditionalLabelEntropy μ (η.label ∘ A.T) η.label ∧
      (conditionalLabelEntropy μ (ξ.label ∘ A.T) ξ.label ≤
        ENNReal.ofReal (Real.log A.factor.toReal)) ∧
      (conditionalLabelEntropy μ (ξ.label ∘ A.T) ξ.label =
        ENNReal.ofReal (Real.log A.factor.toReal) ↔ SMulInvariantMeasure V X μ) ∧
      (∀ s : Set X, (∀ᵐ x ∂μ, x ∈ s) →
        (∀ x ∈ s, ∀ y ∈ s, y ∈ orbit W x → y ∈ orbit V x) →
        conditionalLabelEntropy μ (η.label ∘ A.T) η.label =
          conditionalLabelEntropy μ (ξ.label ∘ A.T) ξ.label) := by
  have := A.right_invariant Measure.haar
  have := discreteTopology_stabilizer_of_embedding ι hi ha
  obtain ⟨ξ, he⟩ := exists_subordinate_inter_orbit ι hi ha Measure.haar η B.ae_free
  have hξ := increasing_inter_orbit A hinc he
  obtain ⟨hle, -, hiff⟩ := leaf_entropy_bound_and_equality A Measure.haar ξ hξ
  exact ⟨ξ, hξ, he, conditionalLabelEntropy_le_inter_orbit A he, hle, hiff,
    fun _ ↦ conditionalLabelEntropy_eq_of_support A he⟩

end Ratner.LeafEntropy
