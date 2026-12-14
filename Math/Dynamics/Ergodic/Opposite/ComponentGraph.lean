module

public import Math.Dynamics.Ergodic.Action.NormalizerReturns
public import Math.Dynamics.Ergodic.Opposite.ReturnEvents
import Math.Dynamics.Ergodic.Action.UniversalComponents
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Coding
import TauCeti.MeasureTheory.Group.Action
import TauCeti.Probability.Kernel.ConditionalExpectation

/-!
# The graph of the component stabilizer

To test whether a transformation fixes the component probability it
suffices to compare the masses of a fixed countable family of sets.
These evaluations are jointly measurable in the point and the group element.
-/

public section

open Set Filter MeasureTheory ProbabilityTheory TauCeti
open scoped Topology

namespace Ratner.Opposite

variable {G X : Type*} [Group G] [TopologicalSpace G]
  [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] [StandardBorelSpace X]
  [MulAction G X] [ContinuousSMul G X] (P : Subgroup G) (μ : Measure X) [IsFiniteMeasure μ]

/-- The graph of the component stabilizer is measurable. -/
theorem measurableSet_component_stabilizer [MeasurableSpace G] [MeasurableSMul₂ G X] :
    MeasurableSet {p : G × X | p.1 ∈ (actionComponentKernel P μ p.2).smulStabilizer G} := by
  let κ : Kernel (G × X) X :=
    (actionComponentKernel P μ).comap Prod.snd (measurable_snd.mono le_rfl aeSMulInvariants_le)
  let S (A : MeasureTheory.ProbabilityMeasureCodeIndex X) :=
    {p : G × X | κ p ((p.1 • ·) ⁻¹' A.val) = κ p A.val}
  have hm (A : MeasureTheory.ProbabilityMeasureCodeIndex X) : MeasurableSet (S A) := by
    have ha := MeasureTheory.measurableSet_probabilityMeasureCodeIndex A
    have ht : MeasurableSet {p : (G × X) × X | p.1.1 • p.2 ∈ A.val} :=
      ha.preimage (measurable_fst.fst.smul measurable_snd)
    exact measurableSet_eq_fun (Kernel.measurable_kernel_prodMk_left (κ := κ) ht)
      (κ.measurable_coe ha)
  convert MeasurableSet.iInter hm using 1
  ext p
  rw [mem_iInter]
  constructor
  · intro hp A
    have h : MeasurePreserving (p.1 • ·) (κ p) (κ p) := hp
    exact h.measure_preimage
      (MeasureTheory.measurableSet_probabilityMeasureCodeIndex A).nullMeasurableSet
  · intro h
    have he : Measurable (p.1 • · : X → X) := (continuous_const_smul _).measurable
    have : IsProbabilityMeasure ((κ p).map (p.1 • ·)) :=
      (Measure.isProbabilityMeasure_map_iff he.aemeasurable).mpr inferInstance
    refine ⟨he, probability_ext_code fun A ↦ ?_⟩
    rw [Measure.map_apply he (MeasureTheory.measurableSet_probabilityMeasureCodeIndex A)]
    exact h A

theorem measurableSet_image_stabilizer {Y : Type*} [TopologicalSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] [Group Y]
    [SecondCountableTopology X] {ρ : G →* Y} (hρ : Topology.IsClosedEmbedding ρ) :
    MeasurableSet {p : Y × X | p.1 ∈ ((actionComponentKernel P μ p.2).smulStabilizer G).map ρ} := by
  let := borel G
  let : BorelSpace G := ⟨rfl⟩
  have he : MeasurableEmbedding (Prod.map ρ (id : X → X)) :=
    hρ.measurableEmbedding.prodMap MeasurableEmbedding.id
  convert he.measurableSet_image.mpr (measurableSet_component_stabilizer P μ) using 1
  ext ⟨y, x⟩
  simp [Subgroup.mem_map, Set.mem_image]

end Ratner.Opposite
