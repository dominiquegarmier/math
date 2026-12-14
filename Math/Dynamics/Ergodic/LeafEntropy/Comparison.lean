module

public import Math.Dynamics.Ergodic.LeafEntropy.Free
public import Math.Dynamics.Ergodic.LeafEntropy.Conditional

/-!
# The contracting leaf entropy bound

The normalized Haar masses of the finer atoms have a prescribed mean
information. The logarithm inequality bounds the conditional entropy.
Equality determines the conditional distribution of the finer label.
-/

public section

open MeasureTheory Set MulAction
open scoped ENNReal

namespace Ratner.LeafEntropy

variable {X V Y : Type*} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
  [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [StandardBorelSpace X] [Nonempty X]
  [Group V] [TopologicalSpace V] [IsTopologicalGroup V] [T2Space V]
  [LocallyCompactSpace V] [SecondCountableTopology V] [MeasurableSpace V] [BorelSpace V]
  [MulAction V X] [ContinuousSMul V X] [MeasurableSpace Y] [MeasurableEq Y]
  {μ : Measure X} [IsProbabilityMeasure μ]
  (A : ExpandingAction μ V) (m : Measure V) [m.IsHaarMeasure]
  (η : SubordinatePartition μ V Y)

/-- Conditional probabilities and conditional Haar probabilities have the
same fine label distribution on almost every coarse atom. -/
@[expose] def SameFineLaw : Prop :=
  ∀ᵐ x ∂μ, (conditionalMeasure μ η.label x).map (η.label ∘ A.T) =
    (normalizedLeaf m η.label x).map (η.label ∘ A.T)

/-- The conditional entropy is bounded by the logarithm of the Haar modulus.
Equality holds precisely when the labels have the same conditional laws. -/
theorem entropy_bound_and_equality_fine [∀ x : X, DiscreteTopology (stabilizer V x)]
    (hinc : η.Increasing A.T) :
    conditionalLabelEntropy μ (η.label ∘ A.T) η.label ≤ ENNReal.ofReal (Real.log A.factor.toReal) ∧
    (conditionalLabelEntropy μ (η.label ∘ A.T) η.label =
      ENNReal.ofReal (Real.log A.factor.toReal) ↔ SameFineLaw A m η) := by
  have := A.right_invariant m
  have ha := η.measurable
  have hb := ha.comp A.T.measurable
  apply conditionalLabelEntropy_bound_and_equality A.preserving ha hb
    (η.ae_isProbabilityMeasure_normalizedLeaf m A.ae_free) _
    (measurable_normalizedLeaf_atom m ha hb) (measurable_leafVolume m ha)
    (η.ae_leafVolume_ne_zero m) (η.ae_leafVolume_ne_top m A.ae_free)
    A.factor_ge_one A.factor_ne_top
  · filter_upwards [hinc] with x hx using A.normalizedLeaf_comp_atom m ha hx
  filter_upwards [η.ae_atom_subset_orbit, ae_mem_atom ha μ] with x ho hmem
  filter_upwards [hmem] with y hy using normalizedLeaf_eq_of_mem m hy (ho hy)

end Ratner.LeafEntropy
