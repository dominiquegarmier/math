module

public import Math.Dynamics.Ergodic.Action.Decomposition
public import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Coding
import TauCeti.MeasureTheory.Group.Action
import TauCeti.MeasureTheory.Group.ErgodicExtreme
import TauCeti.Probability.Kernel.ConditionalExpectation

/-!
# A common domain for the ergodic component map

The invariant tests from the mean ergodic theorem identify all ergodic
probabilities supported on a single conull set. Countability of the
acting group lets us impose invariance of each test at every point
of this set. The probabilities may be mutually singular.
-/

public section

open MeasureTheory Set Filter TauCeti ProbabilityTheory

namespace Ratner

variable {X : Type*} [MeasurableSpace X] [StandardBorelSpace X]

/-- A countable family of evaluations determines a probability. -/
theorem probability_ext_code {η ν : Measure X} [IsProbabilityMeasure η] [IsProbabilityMeasure ν]
    (h : ∀ A : MeasureTheory.ProbabilityMeasureCodeIndex X, η A.val = ν A.val) : η = ν := by
  have he : (⟨η, inferInstance⟩ : ProbabilityMeasure X) = ⟨ν, inferInstance⟩ := by
    apply MeasureTheory.probabilityMeasureCode_injective
    funext A
    exact (MeasureTheory.probabilityMeasureCode_apply _ A).trans
      ((h A).trans (MeasureTheory.probabilityMeasureCode_apply ⟨ν, inferInstance⟩ A).symm)
  exact congrArg (fun p : ProbabilityMeasure X ↦ (p : Measure X)) he

variable (D : Type*) [Group D] [Countable D] [MulAction D X] [MeasurableConstSMul D X]
  (μ : Measure X) [IsFiniteMeasure μ] [SMulInvariantMeasure D X μ]

private theorem exists_conull_component_test {A : Set X} (ha : MeasurableSet A) :
    ∃ Q : Set X, (∀ᵐ x ∂μ, x ∈ Q) ∧
      ∀ η : Measure X, IsProbabilityMeasure η → ErgodicSMul D X η →
        (∀ᵐ x ∂η, x ∈ Q) → ∀ᵐ x ∂η, (actionComponentKernel D μ x) A = η A := by
  obtain ⟨f, S, hf, hs, htest⟩ := exists_conull_indicator_test (G := D) (μ := μ) ha
  have hl := aeSMulInvariants_le (M := D) (μ := μ)
  have hm := hf.mono hl le_rfl
  have he := (aestronglyMeasurable_aeSMulInvariants_iff hm.aestronglyMeasurable
    (fun d : D ↦ (measurePreserving_smul d μ).quasiMeasurePreserving)).mp
      (hf.stronglyMeasurable.aestronglyMeasurable)
  let Q := {x | x ∈ S ∧ (∀ d : D, f (d • x) = f x) ∧
    (actionComponentKernel D μ x).real A = f x}
  refine ⟨Q, ?_, ?_⟩
  · filter_upwards [hs, ae_all_iff.mpr he, Probability.ae_ae_condExpKernel hl hs,
      Probability.ae_ae_eq_condExpKernel_of_measurable (μ := μ) hl hf,
      ae_smulInvariantMeasure_actionComponentKernel (M := D) (μ := μ)]
      with x hx h1 h2 h3 h4
    exact ⟨hx, h1, htest _ inferInstance h4 h2 _ h3⟩
  intro η hη her hq
  obtain ⟨a, heq⟩ := ErgodicSMul.ae_eq_const_of_forall_ae_eq_comp_smul₀ D
    (μ := η) hm.nullMeasurable (fun d ↦ hq.mono fun x hx ↦ hx.2.1 d)
  have hv := htest η hη her.toSMulInvariantMeasure (hq.mono fun _ h ↦ h.1) a heq
  filter_upwards [hq, heq] with x hx h
  apply (measureReal_eq_measureReal_iff (measure_ne_top _ _) (measure_ne_top _ _)).mp
  exact hx.2.2.trans (h.trans hv.symm)

/-- Every ergodic probability carried by this one conull set is recovered
by the component kernel, even if it is singular with respect to `μ`. -/
theorem exists_conull_for_ergodic_components :
    ∃ Q : Set X, (∀ᵐ x ∂μ, x ∈ Q) ∧
      ∀ η : Measure X, IsProbabilityMeasure η → ErgodicSMul D X η →
        (∀ᵐ x ∂η, x ∈ Q) → ∀ᵐ x ∂η, actionComponentKernel D μ x = η := by
  choose Q hQ ht using fun A : MeasureTheory.ProbabilityMeasureCodeIndex X ↦
    exists_conull_component_test D μ (MeasureTheory.measurableSet_probabilityMeasureCodeIndex A)
  refine ⟨⋂ A, Q A, ?_, ?_⟩
  · exact (ae_all_iff.mpr hQ).mono fun _ h ↦ mem_iInter.mpr h
  intro η hη her h
  filter_upwards [ae_all_iff.mpr fun A ↦ ht A η hη her
    (h.mono fun _ hx ↦ mem_iInter.mp hx A)] with x hx
  exact probability_ext_code hx

end Ratner
