module

public import Math.Dynamics.Ergodic.LeafEntropy.AtomRatio
public import Math.Dynamics.Ergodic.LeafEntropy.Information
public import Mathlib.Probability.Kernel.CondDistrib

/-!
# Conditional entropy for labels with uncountably many values

Conditioning on the label `a` gives a probability on the atom of `a`
through the current point. The conditional entropy of `b` given `a`
integrates the information of the atom of `b` under that probability.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace Ratner.LeafEntropy

variable {X Y Z : Type*} [MeasurableSpace X] [StandardBorelSpace X] [Nonempty X]
  [MeasurableSpace Y] [MeasurableSpace Z]
  {μ : Measure X} [IsFiniteMeasure μ] {a : X → Y} {b : X → Z}

/-- The conditional distribution at the observed label. -/
noncomputable abbrev conditionalMeasure (μ : Measure X) [IsFiniteMeasure μ]
    (a : X → Y) (x : X) : Measure X :=
  condDistrib id a μ (a x)

theorem measurable_conditionalMeasure (ha : Measurable a) :
    Measurable (conditionalMeasure μ a) :=
  (condDistrib id a μ).measurable.comp ha

theorem conditionalMeasure_eq_of_mem {x y : X} (h : y ∈ atom a x) :
    conditionalMeasure μ a y = conditionalMeasure μ a x :=
  congrArg (condDistrib id a μ) (mem_atom.mp h)

/-- Disintegration into the conditional measures. -/
theorem lintegral_conditionalMeasure (ha : Measurable a) {f : X → ℝ≥0∞}
    (hf : Measurable f) :
    ∫⁻ x, ∫⁻ y, f y ∂conditionalMeasure μ a x ∂μ = ∫⁻ x, f x ∂μ := by
  rw [← lintegral_map (hf.lintegral_kernel (κ := condDistrib id a μ)) ha,
    ← Measure.lintegral_bind (condDistrib id a μ).measurable.aemeasurable hf.aemeasurable,
    condDistrib_comp_map ha.aemeasurable aemeasurable_id, Measure.map_id]

/-- Almost every conditional law inherits each almost sure property. -/
theorem ae_conditionalMeasure (ha : Measurable a) {p : X → Prop}
    (hp : ∀ᵐ x ∂μ, p x) : ∀ᵐ x ∂μ, ∀ᵐ y ∂conditionalMeasure μ a x, p y := by
  have he := condDistrib_comp_map (μ := μ) ha.aemeasurable aemeasurable_id
  rw [Measure.map_id] at he
  exact ae_of_ae_map ha.aemeasurable (Measure.ae_ae_of_ae_comp
    (p := p) (κ := condDistrib id a μ) (by rw [he]; exact hp))

/-- The conditional measure gives full mass to the observed atom. -/
theorem ae_mem_atom [MeasurableEq Y] (ha : Measurable a) (μ : Measure X)
    [IsFiniteMeasure μ] : ∀ᵐ x ∂μ, ∀ᵐ y ∂conditionalMeasure μ a x, y ∈ atom a x := by
  have h : ∀ᵐ p ∂(μ.map a ⊗ₘ condDistrib id a μ), a p.2 = p.1 := by
    rw [compProd_map_condDistrib ha.aemeasurable aemeasurable_id]
    apply (ae_map_iff (ha.prodMk measurable_id).aemeasurable
      (measurableSet_eq_fun (ha.comp measurable_snd) measurable_fst)).mpr
    exact Filter.Eventually.of_forall fun _ ↦ rfl
  exact ae_of_ae_map ha.aemeasurable (Measure.ae_ae_of_ae_compProd h)

/-- The probability of the observed atom of `b` given `a`. -/
noncomputable def conditionalMass (μ : Measure X) [IsFiniteMeasure μ] (b : X → Z)
    (a : X → Y) (x : X) : ℝ≥0∞ :=
  conditionalMeasure μ a x (atom b x)

/-- The conditional entropy of a fine label `b` given a coarse label `a`. -/
noncomputable def conditionalLabelEntropy (μ : Measure X) [IsFiniteMeasure μ]
    (b : X → Z) (a : X → Y) : ℝ≥0∞ :=
  ∫⁻ x, atomInformation (conditionalMass μ b a x) ∂μ

omit [MeasurableSpace Z] in
theorem conditionalMass_le_one (x : X) : conditionalMass μ b a x ≤ 1 :=
  prob_le_one

theorem measurable_conditionalMass [MeasurableEq Z] (hb : Measurable b)
    (ha : Measurable a) : Measurable (conditionalMass μ b a) :=
  measurable_kernel_atom hb ((condDistrib id a μ).comap a ha)

/-- A label contributes no further entropy when it is already known. -/
theorem conditionalLabelEntropy_self [MeasurableEq Y] (ha : Measurable a)
    (μ : Measure X) [IsFiniteMeasure μ] : conditionalLabelEntropy μ a a = 0 := by
  unfold conditionalLabelEntropy
  rw [← lintegral_zero (μ := μ)]
  apply lintegral_congr_ae
  filter_upwards [ae_mem_atom ha μ] with x hx
  have he : conditionalMass μ a a x = 1 :=
    (prob_compl_eq_zero_iff (measurableSet_atom ha x)).mp (ae_iff.mp hx)
  rw [he, atomInformation_one]

omit [MeasurableSpace Z] in
/-- A different version of the conditional law gives the same entropy. -/
theorem conditionalLabelEntropy_congr_kernel (ha : Measurable a) {κ : Y → Measure X}
    (hκ : κ =ᵐ[μ.map a] condDistrib id a μ) :
    conditionalLabelEntropy μ b a =
      ∫⁻ x, atomInformation (κ (a x) (atom b x)) ∂μ := by
  apply lintegral_congr_ae
  filter_upwards [ae_of_ae_map ha.aemeasurable hκ] with x hx
  exact congrArg (fun ν : Measure X ↦ atomInformation (ν (atom b x))) hx.symm

variable [MeasurableEq Y] [MeasurableEq Z]

/-- The mean ratio estimate for comparison laws on the coarse atoms.
The comparison law only has to be constant along almost every coarse atom. -/
theorem lintegral_conditionalMass_ratio_le {ν : X → Measure X} (ha : Measurable a)
    (hb : Measurable b) (hν : ∀ᵐ x ∂μ, IsProbabilityMeasure (ν x))
    (hconst : ∀ᵐ x ∂μ, ∀ᵐ y ∂conditionalMeasure μ a x, ν y = ν x)
    (hm : Measurable (fun x ↦ ν x (atom b x))) :
    ∫⁻ x, ν x (atom b x) / conditionalMass μ b a x ∂μ ≤ μ univ := by
  have hdiv : Measurable (fun x ↦ ν x (atom b x) / conditionalMass μ b a x) :=
    hm.div (measurable_conditionalMass hb ha)
  rw [← lintegral_conditionalMeasure ha hdiv]
  calc
    _ ≤ ∫⁻ _x, (1 : ℝ≥0∞) ∂μ := by
      apply lintegral_mono_ae
      filter_upwards [hν, hconst, ae_mem_atom ha μ] with x hx hc hmem
      have h := lintegral_atom_ratio_le (conditionalMeasure μ a x) (ν x) hb
      rw [measure_univ] at h
      apply le_trans _ h
      apply lintegral_mono_ae
      filter_upwards [hc, hmem] with y hy hya
      rw [conditionalMass, conditionalMeasure_eq_of_mem hya, hy]
    _ = μ univ := by rw [lintegral_const, one_mul]

/-- Equality of the observed masses identifies almost every conditional
distribution of the fine label. -/
theorem conditionalMass_ae_eq_iff_map {ν : X → Measure X} (ha : Measurable a)
    (hb : Measurable b) (hν : ∀ᵐ x ∂μ, IsProbabilityMeasure (ν x))
    (hconst : ∀ᵐ x ∂μ, ∀ᵐ y ∂conditionalMeasure μ a x, ν y = ν x)
    (hne : ∀ᵐ x ∂μ, ν x (atom b x) ≠ 0) :
    (conditionalMass μ b a =ᵐ[μ] fun x ↦ ν x (atom b x)) ↔
      ∀ᵐ x ∂μ, (conditionalMeasure μ a x).map b = (ν x).map b := by
  constructor
  · intro he
    filter_upwards [hν, hconst, ae_mem_atom ha μ, ae_conditionalMeasure ha hne,
      ae_conditionalMeasure ha he] with x hx hc hmem hn he'
    apply map_eq_of_atom_eq hb
    · filter_upwards [hc, hn] with y hy hyn
      rw [← hy]
      exact hyn
    filter_upwards [hc, hmem, he'] with y hy hya hye
    rw [← hy, ← conditionalMeasure_eq_of_mem hya]
    exact hye
  · intro he
    filter_upwards [he] with x hx
    have hs := measurableSet_singleton (b x)
    have he' := congrArg (fun ρ : Measure Z ↦ ρ {b x}) hx
    rw [Measure.map_apply hb hs, Measure.map_apply hb hs] at he'
    exact he'

/-- Comparison with normalized leaf volumes. Equality identifies the entire
conditional law of the refined label on almost every coarse atom. -/
theorem conditionalLabelEntropy_bound_and_equality {μ : Measure X} [IsProbabilityMeasure μ]
    {T : X → X} (hT : MeasurePreserving T μ μ) (ha : Measurable a) (hb : Measurable b)
    {ν : X → Measure X} (hν : ∀ᵐ x ∂μ, IsProbabilityMeasure (ν x))
    (hconst : ∀ᵐ x ∂μ, ∀ᵐ y ∂conditionalMeasure μ a x, ν y = ν x)
    (hm : Measurable (fun x ↦ ν x (atom b x)))
    {w : X → ℝ≥0∞} (hw : Measurable w) (hw0 : ∀ᵐ x ∂μ, w x ≠ 0)
    (hwf : ∀ᵐ x ∂μ, w x ≠ ∞) {c : ℝ≥0∞} (hc : 1 ≤ c) (hcf : c ≠ ∞)
    (he : ∀ᵐ x ∂μ, ν x (atom b x) = w (T x) / (c * w x)) :
    conditionalLabelEntropy μ b a ≤ ENNReal.ofReal (Real.log c.toReal) ∧
    (conditionalLabelEntropy μ b a = ENNReal.ofReal (Real.log c.toReal) ↔
      ∀ᵐ x ∂μ, (conditionalMeasure μ a x).map b = (ν x).map b) := by
  have hQ1 : ∀ᵐ x ∂μ, ν x (atom b x) ≤ 1 := by
    filter_upwards [hν] with x hx using prob_le_one
  obtain ⟨hne, hmean⟩ := information_of_volume_ratio (Q := fun x ↦ ν x (atom b x))
    hT hw hw0 hwf hc hcf he hQ1
  have hratio := lintegral_conditionalMass_ratio_le ha hb hν hconst hm
  rw [measure_univ] at hratio
  rw [← hmean, ← conditionalMass_ae_eq_iff_map ha hb hν hconst hne]
  exact information_bound_and_equality (measurable_conditionalMass hb ha) hm
    (Filter.Eventually.of_forall conditionalMass_le_one) hne hQ1 hratio
    (hmean.symm ▸ ENNReal.ofReal_ne_top)

end Ratner.LeafEntropy
