module

public import Math.Dynamics.Ergodic.Action.Decomposition

/-!
# Uniqueness via ergodic decomposition

To identify all invariant probabilities carried by a set, it suffices
to identify the ergodic probabilities carried by that set.
-/

public section

open Filter MeasureTheory ProbabilityTheory TauCeti Set

namespace Ratner

variable {X : Type*} [mX : MeasurableSpace X] [StandardBorelSpace X]
  {μ ν : Measure X}

/-- Every almost everywhere statement holds almost everywhere in almost
every component. The predicate need not be measurable. -/
theorem ae_ae_component_of_ae (M : Type*) [SMul M X] [IsFiniteMeasure ν] {P : X → Prop}
    (h : ∀ᵐ x ∂ν, P x) :
    ∀ᵐ x ∂ν, ∀ᵐ y ∂actionComponentKernel M ν x, P y := by
  obtain ⟨s, hs, hm, hz⟩ := exists_measurable_superset_of_null (ae_iff.mp h)
  have hmeas : Measurable (fun x ↦ actionComponentKernel M ν x s) :=
    (Kernel.measurable_coe _ hm).mono aeSMulInvariants_le le_rfl
  rw [measure_eq_lintegral_actionComponentKernel (M := M) hm, lintegral_eq_zero_iff hmeas] at hz
  exact hz.mono fun _ hx ↦ ae_iff.mpr (measure_mono_null hs hx)

/-- If an almost everywhere condition identifies each ergodic probability,
it also identifies each invariant probability satisfying that condition. -/
theorem eq_of_ae_of_ergodic_unique (G : Type*) [Group G] [TopologicalSpace G]
    [FirstCountableTopology G] [TopologicalSpace.SeparableSpace G]
    [TopologicalSpace X] [BorelSpace X] [HasOuterApproxClosed X]
    [MulAction G X] [ContinuousSMul G X] [IsProbabilityMeasure ν] [SMulInvariantMeasure G X ν]
    {P : X → Prop} (h : ∀ᵐ x ∂ν, P x) (hu : ∀ η : Measure X, IsProbabilityMeasure η →
      ErgodicSMul G X η → (∀ᵐ x ∂η, P x) → η = μ) :
    ν = μ := by
  have he : ∀ᵐ x ∂ν, actionComponentKernel G ν x = μ := by
    filter_upwards [ae_ae_component_of_ae G h,
      ae_ergodicSMul_actionComponentKernel_of_continuousSMul (G := G) (μ := ν)] with x hx her
    exact hu _ inferInstance her hx
  ext s hs
  rw [measure_eq_lintegral_actionComponentKernel (M := G) hs]
  apply (lintegral_congr_ae (g := fun _ ↦ μ s) ?_).trans (by simp)
  exact he.mono fun x hx ↦ congrArg (· s) hx

end Ratner
