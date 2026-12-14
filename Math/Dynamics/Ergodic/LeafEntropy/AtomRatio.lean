module

public import Mathlib.Probability.Kernel.MeasurableLIntegral
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Ratios of atom weights on a measurable space

The ratio of the comparison mass to the observed mass has mean at most
the total comparison mass. A diagonal integral proves this without an
enumeration of the atoms. It also handles zero denominators. A second
application to restricted measures identifies the full distribution of
the observed label in the equality case.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace Ratner.LeafEntropy

variable {X Y : Type*} {a : X → Y}

/-- The atom of a label that contains the given point. -/
def atom (a : X → Y) (x : X) : Set X := {y | a y = a x}

@[simp] theorem mem_atom {x y : X} : y ∈ atom a x ↔ a y = a x := Iff.rfl

theorem atom_eq_of_mem {x y : X} (h : y ∈ atom a x) : atom a y = atom a x := by
  simp [atom, mem_atom.mp h]

variable [MeasurableSpace X] [MeasurableSpace Y] [MeasurableEq Y]

theorem measurableSet_atom (ha : Measurable a) (x : X) : MeasurableSet (atom a x) :=
  measurableSet_eq_fun ha measurable_const

/-- Evaluating a measurable probability kernel at the atom of the
current point gives a measurable function. -/
theorem measurable_kernel_atom (ha : Measurable a) (κ : Kernel X X) [IsSFiniteKernel κ] :
    Measurable (fun x ↦ κ x (atom a x)) := by
  let F : X → X → ℝ≥0∞ := fun x ↦ (atom a x).indicator 1
  have hF : Measurable (Function.uncurry F) := by
    have hm := measurableSet_eq_fun (ha.comp (measurable_snd (α := X)))
      (ha.comp measurable_fst)
    exact measurable_one.indicator hm
  have he (x : X) : κ x (atom a x) = ∫⁻ y, F x y ∂κ x :=
    (lintegral_indicator_one (measurableSet_atom ha x)).symm
  simp_rw [he]
  exact hF.lintegral_kernel_prod_right

/-- The mean ratio is at most the comparison mass. A point of zero measured
mass and positive comparison mass contributes infinity to the ratio. -/
theorem lintegral_atom_ratio_le (μ ν : Measure X) [SFinite μ] [SFinite ν]
    (ha : Measurable a) :
    ∫⁻ x, ν (atom a x) / μ (atom a x) ∂μ ≤ ν univ := by
  let F : X → X → ℝ≥0∞ := fun x y ↦ (atom a x).indicator 1 y * (μ (atom a x))⁻¹
  have hF : Measurable (Function.uncurry F) := by
    have hm := measurableSet_eq_fun (ha.comp (measurable_snd (α := X)))
      (ha.comp measurable_fst)
    have hp : Measurable (fun x ↦ μ (atom a x)) := measurable_kernel_atom ha (Kernel.const X μ)
    exact (measurable_one.indicator hm).mul (hp.comp measurable_fst).inv
  have hsymm (x y : X) : F x y = F y x := by
    by_cases h : a y = a x
    · have he : atom a y = atom a x := by simp [atom, h]
      simp [F, he, h]
    · simp [F, h, Ne.symm h]
  have hratio (ν : Measure X) (x : X) :
      (∫⁻ y, F x y ∂ν) = ν (atom a x) / μ (atom a x) := by
    unfold F
    rw [lintegral_mul_const _ (measurable_one.indicator (measurableSet_atom ha x)),
      lintegral_indicator_one (measurableSet_atom ha x), div_eq_mul_inv]
  simp_rw [← hratio]
  rw [lintegral_lintegral_swap hF.aemeasurable]
  calc
    _ ≤ ∫⁻ _y, (1 : ℝ≥0∞) ∂ν := by
      apply lintegral_mono
      intro y
      simp_rw [hsymm _ y, hratio]
      exact ENNReal.div_self_le_one
    _ = ν univ := by rw [lintegral_const, one_mul]

/-- If the observed atoms have positive comparison mass and the masses
agree almost everywhere, the two label laws coincide on every measurable set. -/
theorem map_eq_of_atom_eq {μ ν : Measure X} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (ha : Measurable a) (hne : ∀ᵐ x ∂μ, ν (atom a x) ≠ 0)
    (he : ∀ᵐ x ∂μ, μ (atom a x) = ν (atom a x)) : μ.map a = ν.map a := by
  apply Measure.eq_of_le_of_measure_univ_eq _ (by
    rw [Measure.map_apply ha MeasurableSet.univ, Measure.map_apply ha MeasurableSet.univ,
      preimage_univ, measure_univ, measure_univ])
  apply Measure.le_iff.mpr
  intro s hs
  rw [Measure.map_apply ha hs, Measure.map_apply ha hs]
  let t := a ⁻¹' s
  have ht : MeasurableSet t := ha hs
  calc
    _ = ∫⁻ x, t.indicator 1 x ∂μ := (lintegral_indicator_one ht).symm
    _ ≤ ∫⁻ x, (ν.restrict t) (atom a x) / μ (atom a x) ∂μ := by
      apply lintegral_mono_ae
      filter_upwards [hne, he] with x hx hex
      by_cases hxt : x ∈ t
      · have hsub : atom a x ⊆ t := fun y hy ↦ Set.mem_preimage.mpr
          (by rw [mem_atom.mp hy]; exact hxt)
        rw [indicator_of_mem hxt, Measure.restrict_apply (measurableSet_atom ha x),
          inter_eq_left.mpr hsub, hex, ENNReal.div_self hx (measure_ne_top _ _)]
        exact le_rfl
      rw [indicator_of_notMem hxt]
      exact bot_le
    _ ≤ ν.restrict t univ := lintegral_atom_ratio_le μ (ν.restrict t) ha
    _ = ν (a ⁻¹' s) := Measure.restrict_apply_univ _

end Ratner.LeafEntropy
