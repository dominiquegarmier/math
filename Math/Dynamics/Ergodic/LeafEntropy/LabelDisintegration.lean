module

public import Math.Dynamics.Ergodic.LeafEntropy.AtomRatio

/-!
# Recovering a measure from restrictions to atoms

Suppose two probabilities have the same label distribution. Almost every
observed atom has positive probability. Averaging the normalized restrictions
of one probability over points sampled from the other recovers the first
probability. The proof uses the atom ratio estimate on a set and its complement.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace Ratner.LeafEntropy

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableEq Y]
  {ρ ν : Measure X} [IsProbabilityMeasure ρ] [IsProbabilityMeasure ν]
  {a : X → Y} {s : Set X}

omit [IsProbabilityMeasure ρ] in
private theorem lintegral_ratio_le_of_map_eq (ha : Measurable a)
    (he : ρ.map a = ν.map a) (γ : Measure X) [IsFiniteMeasure γ] :
    ∫⁻ x, γ (atom a x) / ν (atom a x) ∂ρ ≤ γ univ := by
  let f := fun y : Y ↦ (γ.map a) {y} / (ν.map a) {y}
  have hm (δ : Measure X) [IsFiniteMeasure δ] : Measurable (fun y ↦ (δ.map a) {y}) :=
    measurable_kernel_atom measurable_id (Kernel.const Y (δ.map a))
  have hf : Measurable f := (hm γ).div (hm ν)
  have h (x : X) : f (a x) = γ (atom a x) / ν (atom a x) := by
    unfold f
    rw [Measure.map_apply ha (measurableSet_singleton _),
      Measure.map_apply ha (measurableSet_singleton _)]
    rfl
  simp_rw [← h]
  rw [← lintegral_map hf ha, he, lintegral_map hf ha]
  simp_rw [h]
  exact lintegral_atom_ratio_le ν γ ha

/-- A probability can be recovered by sampling a label under any probability
with the same label law, then using its own normalized restriction. -/
theorem lintegral_normalized_restrict_of_map_eq (ha : Measurable a)
    (he : ρ.map a = ν.map a) (hne : ∀ᵐ x ∂ρ, ν (atom a x) ≠ 0) (hs : MeasurableSet s) :
    ∫⁻ x, ν (s ∩ atom a x) / ν (atom a x) ∂ρ = ν s := by
  have hle (t : Set X) (ht : MeasurableSet t) :
      ∫⁻ x, ν (t ∩ atom a x) / ν (atom a x) ∂ρ ≤ ν t := by
    have h := lintegral_ratio_le_of_map_eq ha he (ν.restrict t)
    rw [Measure.restrict_apply_univ] at h
    simpa only [Measure.restrict_apply' ht, inter_comm] using h
  refine le_antisymm (hle s hs) ?_
  apply ENNReal.le_of_add_le_add_right (measure_ne_top ν sᶜ)
  calc
    _ = ∫⁻ _x, (1 : ℝ≥0∞) ∂ρ := by
      rw [measure_add_measure_compl hs, lintegral_const, measure_univ, measure_univ, one_mul]
    _ = ∫⁻ x, ν (s ∩ atom a x) / ν (atom a x) +
        ν (sᶜ ∩ atom a x) / ν (atom a x) ∂ρ := by
      apply lintegral_congr_ae
      filter_upwards [hne] with x hx
      rw [← ENNReal.add_div, inter_comm s, inter_comm sᶜ, ← Set.sdiff_eq,
        measure_inter_add_sdiff _ hs, ENNReal.div_self hx (measure_ne_top _ _)]
    _ ≤ _ := by
      have hm (γ : Measure X) [IsFiniteMeasure γ] : Measurable (fun x ↦ γ (atom a x)) :=
        measurable_kernel_atom ha (Kernel.const X γ)
      have hs' : Measurable (fun x ↦ ν (s ∩ atom a x)) := by
        simpa only [Measure.restrict_apply' hs, inter_comm] using hm (ν.restrict s)
      have hdiv : Measurable (fun x ↦ ν (s ∩ atom a x) / ν (atom a x)) := hs'.div (hm ν)
      rw [lintegral_add_left hdiv]
      exact add_le_add le_rfl (hle sᶜ hs.compl)

end Ratner.LeafEntropy
