module

public import Math.Dynamics.Ergodic.LeafEntropy.GeneratorRate
public import Math.Dynamics.Ergodic.LeafEntropy.Restriction

/-!
# Removing exceptional points from future atoms

A measurable future atom may lie on one leaf only after removing a
null set. Restrict it to the actual orbit. This preserves the entropy
and the leaf interior, and makes the orbit containment exact.
-/

public section

open MeasureTheory MulAction Set
open scoped ENNReal Topology

namespace Ratner.LeafEntropy

variable {X V Z : Type*} [TopologicalSpace X] [T2Space X]
  [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [StandardBorelSpace X] [Nonempty X]
  [Group V] [TopologicalSpace V] [IsTopologicalGroup V]
  [LocallyCompactSpace V] [SecondCountableTopology V] [MeasurableSpace V] [BorelSpace V]
  [MulAction V X] [ContinuousSMul V X]
  [MeasurableSpace Z] [Countable Z] [MeasurableSingletonClass Z]
  {μ : Measure X} [IsProbabilityMeasure μ]
  (A : ExpandingAction μ V) {b : X → Z}

/-- A conull orbit condition suffices. Almost every restricted
atom is bounded even when it contains points outside that conull set. -/
theorem ExpandingAction.exists_subordinate_of_restricted_future (hb : Measurable b)
    (hfin : TauCeti.countablePartitionEntropy μ b ≠ ∞)
    (hk : ∀ᵐ x ∂μ, ∃ K : Set V, IsCompact K ∧ leafSet V (futureLabel A.T.symm b) x ⊆ K)
    (hopen : ∀ᵐ x ∂μ, leafSet V (futureLabel A.T.symm b) x ∈ 𝓝 1)
    {u : Set X} (hu : ∀ᵐ x ∂μ, x ∈ u)
    (ho : ∀ x ∈ u, ∀ y ∈ u,
      futureLabel A.T.symm b y = futureLabel A.T.symm b x → y ∈ orbit V x) :
    ∃ η : SubordinatePartition μ V ((ℕ → Z) × (Finset ℕ → ℝ≥0∞)), η.Increasing A.T ∧
      conditionalLabelEntropy μ (η.label ∘ A.T) η.label = TauCeti.measureEntropy μ A.T.symm := by
  let a := futureLabel A.T.symm b
  have ha : Measurable a := measurable_futureLabel A.T.symm hb
  have := A.right_invariant Measure.haar
  obtain ⟨η, he⟩ := exists_subordinate_orbitLabel Measure.haar ha hk hopen
  refine ⟨η, ?_, ?_⟩
  · filter_upwards [he, A.preserving.quasiMeasurePreserving.ae he] with x hx htx
    intro y hy
    change A.T y ∈ atom η.label (A.T x) at hy
    rw [hx]
    rw [htx] at hy
    obtain ⟨hy, v, hv⟩ := hy
    refine ⟨(atom_futureLabel_comp A.T.symm b x).trans_subset inter_subset_right hy,
      A.D.symm v, A.T.injective ?_⟩
    rw [A.equivariant, A.D.apply_symm_apply]
    exact hv
  · let s := {x | x ∈ u ∧ atom η.label x = atom a x ∩ orbit V x}
    have hs : ∀ᵐ x ∂μ, x ∈ s := hu.and he
    have hc : ∀ x ∈ s, ∀ y ∈ s, η.label y = η.label x ↔ a y = a x := by
      intro x hx y hy
      change y ∈ atom η.label x ↔ y ∈ atom a x
      rw [hx.2]
      exact ⟨And.left, fun h ↦ ⟨h, ho x hx.1 y hy.1 h⟩⟩
    rw [A.measureEntropy_eq_partitionEntropyRate_of_support hb hfin hu ho,
      ← conditionalLabelEntropy_comp_futureLabel A.T.symm A.preserving_symm hb hfin]
    exact conditionalLabelEntropy_congr_of_atoms (s := s ∩ A.T ⁻¹' s) η.measurable
      (η.measurable.comp A.T.measurable) ha (hs.and (A.preserving.quasiMeasurePreserving.ae hs))
      (fun x hx y hy ↦ hc x hx.1 y hy.1)
      (fun x hx y hy ↦ hc (A.T x) hx.2 (A.T y) hy.2)

end Ratner.LeafEntropy
