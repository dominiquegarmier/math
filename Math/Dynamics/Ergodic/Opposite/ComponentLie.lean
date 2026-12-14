module

public import Math.Dynamics.Ergodic.Opposite.ComponentGraph
public import Math.Dynamics.Ergodic.Opposite.RestrictionGL

/-!
# A measurable graph of infinitesimal symmetries

The Lie algebra of a closed component stabilizer has a countable test.
It suffices to check the exponential curve at rational times. Project
the graph over an open set to find all components whose Lie algebra
meets that set.
-/

public section

open Set MeasureTheory TauCeti Ratner.LeafEntropy
open scoped Topology

namespace Ratner.Opposite

attribute [local instance] TauCeti.normedAlgebraRatOfReal
attribute [local instance 100] LieRing.ofAssociativeRing

variable {E : Type*} [NormedRing E] [NormedAlgebra ℝ E] [FiniteDimensional ℝ E]
variable {G X : Type*} [Group G] [TopologicalSpace G]
  [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] [StandardBorelSpace X]
  [MulAction G X] [ContinuousSMul G X] (P : Subgroup G) (μ : Measure X) [IsFiniteMeasure μ]
  [SecondCountableTopology G] [SecondCountableTopology X] [HasOuterApproxClosed X]
  {ρ : G →* Eˣ} (hρ : Topology.IsClosedEmbedding ρ)

local instance completeComponentAlgebra : CompleteSpace E :=
  FiniteDimensional.completeSpace ℝ E

theorem mem_lie_iff_rational {H : Subgroup Eˣ} (hc : IsClosed (H : Set Eˣ)) {v : E} :
    v ∈ H.linearLieSubalgebra ↔ ∀ q : ℚ, TauCeti.expUnit ((q : ℝ) • v) ∈ H := by
  rw [Subgroup.mem_linearLieSubalgebra_iff hc, Subgroup.mem_linearLieAlgebra_iff]
  refine ⟨fun h q ↦ h _, fun h t ↦ ?_⟩
  exact Rat.denseRange_cast.induction_on (p := fun r : ℝ ↦ TauCeti.expUnit (r • v) ∈ H) t
    (hc.preimage (TauCeti.continuous_expUnit.comp (continuous_id.smul continuous_const))) h

include hρ

/-- The Lie algebras of the component stabilizers have a measurable graph. -/
theorem measurableSet_component_lie [MeasurableSpace E] [BorelSpace E] :
    MeasurableSet {p : E × X | p.1 ∈ lieSpace ρ
      ((actionComponentKernel P μ p.2).smulStabilizer G)} := by
  let := borel Eˣ
  let : BorelSpace Eˣ := ⟨rfl⟩
  let H := fun x ↦ ((actionComponentKernel P μ x).smulStabilizer G).map ρ
  let f (q : ℚ) (p : E × X) := (TauCeti.expUnit ((q : ℝ) • p.1), p.2)
  have hm (q : ℚ) : Measurable (f q) := by
    exact (TauCeti.continuous_expUnit.measurable.comp
      (measurable_const.smul measurable_fst)).prodMk measurable_snd
  have hc (x : X) : IsClosed (H x : Set Eˣ) :=
    hρ.isClosedMap _ (Measure.isClosed_smulStabilizer G _)
  convert MeasurableSet.iInter (fun q : ℚ ↦
    (measurableSet_image_stabilizer P μ hρ).preimage (hm q)) using 1
  ext ⟨v, x⟩
  rw [mem_iInter]
  exact mem_lie_iff_rational (hc x)

/-- Open hit events for the component Lie algebras are measurable up to null sets. -/
theorem nullMeasurableSet_meets_component_lie (U : Set E) (hu : IsOpen U) :
    NullMeasurableSet (meets (fun x ↦ lieSpace ρ
      ((actionComponentKernel P μ x).smulStabilizer G)) U) μ := by
  let := borel E
  let : BorelSpace E := ⟨rfl⟩
  have := FiniteDimensional.completeSpace ℝ E
  exact nullMeasurableSet_meets (measurableSet_component_lie P μ hρ) hu

end Ratner.Opposite
