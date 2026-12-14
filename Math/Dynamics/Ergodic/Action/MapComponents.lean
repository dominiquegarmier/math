module

public import Math.Dynamics.Ergodic.Action.ComponentUniqueness
public import Math.Dynamics.Ergodic.Action.UniversalComponents

/-!
# Transporting components through a family of maps

Suppose that a map sends ergodic probabilities to ergodic probabilities
and its image distribution is carried by the common domain of a component
map. The image of almost every component is then the component of the
image point.
-/

public section

open MeasureTheory Set Filter TauCeti ProbabilityTheory

namespace Ratner

variable {X : Type*} [MeasurableSpace X] [StandardBorelSpace X]

variable [TopologicalSpace X] [BorelSpace X] [HasOuterApproxClosed X]
  {G : Type*} [Group G] [TopologicalSpace G] [FirstCountableTopology G]
  [TopologicalSpace.SeparableSpace G] [MulAction G X] [ContinuousSMul G X]
  {μ : Measure X} [IsFiniteMeasure μ] [SMulInvariantMeasure G X μ]

variable (G) in
/-- A component selector valid on the image recovers the images of
the original components. -/
theorem ae_map_actionComponentKernel
    {F : X → Measure X} (hF : Measurable F) (hprob : ∀ x, IsProbabilityMeasure (F x))
    {f : X → X} (hf : MeasurableEmbedding f) {S : Set X}
    (hs : ∀ᵐ x ∂μ, f x ∈ S)
    (hsel : ∀ η : Measure X, IsProbabilityMeasure η → ErgodicSMul G X η →
      (∀ᵐ x ∂η, f x ∈ S) → ∀ᵐ x ∂η, F (f x) = η.map f) :
    ∀ᵐ x ∂μ, F (f x) = (actionComponentKernel G μ x).map f := by
  have he : ∀ᵐ x ∂μ, ∀ᵐ y ∂actionComponentKernel G μ x,
      F (f y) = (actionComponentKernel G μ x).map f := by
    filter_upwards [ae_ae_component_of_ae G hs,
      ae_ergodicSMul_actionComponentKernel_of_continuousSMul (G := G) (μ := μ)]
      with x hx hx'
    exact hsel _ inferInstance hx' hx
  have ht (A : MeasureTheory.ProbabilityMeasureCodeIndex X) : ∀ᵐ x ∂μ,
      F (f x) A.val = (actionComponentKernel G μ x).map f A.val := by
    have hm := MeasureTheory.measurableSet_probabilityMeasureCodeIndex A
    have hm' := Kernel.measurable_coe (actionComponentKernel G μ) (hf.measurable hm)
    simp only [hf.map_apply]
    apply ae_of_ae_component (p := fun x v ↦ F (f x) A.val = v) hm'
      (measurableSet_eq_fun ((Measure.measurable_coe hm).comp (hF.comp hf.measurable))
        (hm'.mono aeSMulInvariants_le le_rfl))
    filter_upwards [he] with x hx
    filter_upwards [hx] with y hy
    rw [hy, hf.map_apply]
  filter_upwards [ae_all_iff.mpr ht] with x hx
  have := hprob (f x)
  have : IsProbabilityMeasure ((actionComponentKernel G μ x).map f) :=
    (Measure.isProbabilityMeasure_map_iff hf.measurable.aemeasurable).mpr inferInstance
  exact probability_ext_code hx

end Ratner
