module

public import Math.Dynamics.Ergodic.LeafEntropy.Conditional

/-!
# Comparing measurable labels up to null sets

Refining the conditioning label can only reduce the conditional entropy.
It is enough to have the refinement on a set of full measure. In particular,
two labels with the same atoms there give the same conditional entropy.
-/

public section

open MeasureTheory Filter Set
open scoped ENNReal

namespace Ratner.LeafEntropy

variable {X Y Z W R : Type*} [MeasurableSpace X] [StandardBorelSpace X] [Nonempty X]
  [MeasurableSpace Y] [MeasurableEq Y] [MeasurableSpace Z] [MeasurableEq Z]
  [MeasurableSpace W] [MeasurableEq W]
  {μ : Measure X} [IsProbabilityMeasure μ] {s : Set X}
  {a : X → Y} {b : X → Z} {c : X → W} {d : X → R}

omit [MeasurableEq W] in
/-- If the conditional law on `a` stays in the same `c`-atom, then the
conditional entropy given `a` is at most that given `c`. -/
theorem conditionalLabelEntropy_mono_of_ae (ha : Measurable a) (hb : Measurable b)
    (hc : Measurable c)
    (h : ∀ᵐ x ∂μ, ∀ᵐ y ∂conditionalMeasure μ a x, c y = c x) :
    conditionalLabelEntropy μ b a ≤ conditionalLabelEntropy μ b c := by
  by_cases htop : conditionalLabelEntropy μ b c = ∞
  · exact htop.symm ▸ le_top
  have hm := measurable_conditionalMass (μ := μ) hb hc
  have hne : ∀ᵐ x ∂μ, conditionalMass μ b c x ≠ 0 := by
    filter_upwards [ae_lt_top (measurable_atomInformation.comp hm) htop] with x hx
    intro he
    simp [he] at hx
  have hconst : ∀ᵐ x ∂μ, ∀ᵐ y ∂conditionalMeasure μ a x,
      conditionalMeasure μ c y = conditionalMeasure μ c x := by
    filter_upwards [h] with x hx
    filter_upwards [hx] with y hy using congrArg (ProbabilityTheory.condDistrib id c μ) hy
  have hr := lintegral_conditionalMass_ratio_le (ν := conditionalMeasure μ c) ha hb
    (Eventually.of_forall fun _ ↦ inferInstance) hconst hm
  rw [measure_univ] at hr
  exact (information_bound_and_equality (measurable_conditionalMass hb ha) hm
    (Eventually.of_forall conditionalMass_le_one) hne
    (Eventually.of_forall conditionalMass_le_one) hr htop).1

omit [MeasurableEq W] in
/-- Refinement on a set of full measure suffices. -/
theorem conditionalLabelEntropy_mono (ha : Measurable a) (hb : Measurable b)
    (hc : Measurable c) (hs : ∀ᵐ x ∂μ, x ∈ s)
    (h : ∀ x ∈ s, ∀ y ∈ s, a y = a x → c y = c x) :
    conditionalLabelEntropy μ b a ≤ conditionalLabelEntropy μ b c := by
  apply conditionalLabelEntropy_mono_of_ae ha hb hc
  filter_upwards [hs, ae_conditionalMeasure ha hs, ae_mem_atom ha μ] with x hx hys hm
  filter_upwards [hys, hm] with y hy hya using h x hx y hy hya

omit [MeasurableEq Y] [MeasurableEq Z] [MeasurableSpace Z] in
/-- Observed atoms that agree on a set of full measure have equal information. -/
theorem conditionalLabelEntropy_congr_left (ha : Measurable a) (hs : ∀ᵐ x ∂μ, x ∈ s)
    (h : ∀ x ∈ s, ∀ y ∈ s, b y = b x ↔ d y = d x) :
    conditionalLabelEntropy μ b a = conditionalLabelEntropy μ d a := by
  apply lintegral_congr_ae
  filter_upwards [hs, ae_conditionalMeasure ha hs] with x hx hys
  apply congrArg atomInformation
  apply measure_congr
  filter_upwards [hys] with y hy using h x hx y hy

/-- Conditional entropy is unchanged when both partitions agree on a
set of full measure. The label spaces can be different. -/
theorem conditionalLabelEntropy_congr_of_atoms (ha : Measurable a) (hb : Measurable b)
    (hc : Measurable c) (hs : ∀ᵐ x ∂μ, x ∈ s)
    (hac : ∀ x ∈ s, ∀ y ∈ s, a y = a x ↔ c y = c x)
    (hbd : ∀ x ∈ s, ∀ y ∈ s, b y = b x ↔ d y = d x) :
    conditionalLabelEntropy μ b a = conditionalLabelEntropy μ d c := by
  rw [← conditionalLabelEntropy_congr_left hc hs hbd]
  exact le_antisymm
    (conditionalLabelEntropy_mono ha hb hc hs fun x hx y hy ↦ (hac x hx y hy).mp)
    (conditionalLabelEntropy_mono hc hb ha hs fun x hx y hy ↦ (hac x hx y hy).mpr)

end Ratner.LeafEntropy
