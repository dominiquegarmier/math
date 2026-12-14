module

public import Mathlib.MeasureTheory.Measure.Hausdorff
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Group.Integral

/-!
# Haar measure in local coordinates

Suppose that right translations in a chart have a uniform Lipschitz bound.
Compare two compact sets in the chart. Integrate the volume of their
intersection after right translation. Inversion exchanges the two sets.
-/

public section

open MeasureTheory MeasureTheory.Measure Set Filter TopologicalSpace
open scoped Topology NNReal ENNReal

namespace Ratner.LeafEntropy

variable {G V : Type*} [Group G] [NormedAddCommGroup V] [NormedSpace ℝ V]
  [MeasurableSpace V] [BorelSpace V]
  {φ : V → G} {A B U : Set V} {K : ℝ≥0}

/-- A uniform Lipschitz bound for all right translations that stay in the chart. -/
@[expose] def ControlsTranslations (φ : V → G) (U : Set V) (K : ℝ≥0) : Prop :=
  ∀ g : G, ∀ x ∈ U, ∀ y ∈ U, ∀ z ∈ U, ∀ w ∈ U, φ z = φ x * g → φ w = φ y * g →
    dist z w ≤ K * dist x y

private theorem ControlsTranslations.overlap_le (hc : ControlsTranslations φ U K)
    (ha : A ⊆ U) (hb : B ⊆ U) (g : G) :
    μH[Module.finrank ℝ V] {x | x ∈ A ∧ φ x * g ∈ φ '' B} ≤
      (K : ℝ≥0∞) ^ Module.finrank ℝ V *
        μH[Module.finrank ℝ V] {y | y ∈ B ∧ φ y * g⁻¹ ∈ φ '' A} := by
  let T := {y | y ∈ B ∧ φ y * g⁻¹ ∈ φ '' A}
  let f := fun y ↦ Function.invFunOn φ A (φ y * g⁻¹)
  have hf (y) (hy : y ∈ T) : f y ∈ A ∧ φ (f y) = φ y * g⁻¹ :=
    Function.invFunOn_pos hy.2
  have hl : LipschitzOnWith K f T := by
    refine lipschitzOnWith_iff_dist_le_mul.mpr fun y hy z hz ↦ ?_
    exact hc g⁻¹ y (hb hy.1) z (hb hz.1) (f y) (ha (hf y hy).1) (f z) (ha (hf z hz).1)
      (hf y hy).2 (hf z hz).2
  have hi : {x | x ∈ A ∧ φ x * g ∈ φ '' B} ⊆ f '' T := by
    rintro x ⟨hx, y, hy, hxy⟩
    have he : φ x = φ y * g⁻¹ := by rw [hxy, mul_inv_cancel_right]
    have ht : y ∈ T := ⟨hy, x, hx, he⟩
    refine ⟨y, ht, dist_le_zero.mp ?_⟩
    simpa using hc g⁻¹ y (hb hy) y (hb hy) (f y) (ha (hf y ht).1) x (ha hx)
      (hf y ht).2 he
  refine (measure_mono hi).trans ?_
  simpa only [ENNReal.rpow_natCast] using
    hl.hausdorffMeasure_image_le (Nat.cast_nonneg (α := ℝ) (Module.finrank ℝ V))

variable [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] [FiniteDimensional ℝ V]

private theorem overlap_integral (m : Measure G) [m.IsHaarMeasure]
    (ν : Measure V) [ν.IsAddHaarMeasure] (hφ : Continuous φ) (ha : IsCompact A)
    (hb : IsCompact B) :
    (∫⁻ g, ν {x | x ∈ A ∧ φ x * g ∈ φ '' B} ∂m) = m (φ '' B) * ν A := by
  let S := {p : G × V | p.2 ∈ A ∧ φ p.2 * p.1 ∈ φ '' B}
  have hs : MeasurableSet S := (ha.measurableSet.preimage measurable_snd).inter
    ((hb.image hφ).measurableSet.preimage (hφ.comp continuous_snd |>.mul continuous_fst).measurable)
  change (∫⁻ g, ν (Prod.mk g ⁻¹' S) ∂m) = _
  rw [← Measure.prod_apply hs, Measure.prod_apply_symm hs,
    ← lintegral_indicator_const ha.measurableSet]
  refine lintegral_congr fun x ↦ ?_
  by_cases hx : x ∈ A
  · rw [indicator_of_mem hx, ← measure_preimage_mul m (φ x) (φ '' B)]
    congr 1
    ext g
    simp [S, hx]
  · simp [S, hx]

/-- Compare the volumes of two compact sets with the Haar measures of their images. -/
theorem ControlsTranslations.measure_mul_le (hc : ControlsTranslations φ U K)
    (m : Measure G) [m.IsHaarMeasure] [m.IsInvInvariant] (hφ : Continuous φ)
    (ha : IsCompact A) (hb : IsCompact B) (haU : A ⊆ U) (hbU : B ⊆ U) :
    m (φ '' B) * μH[Module.finrank ℝ V] A ≤
      (K : ℝ≥0∞) ^ Module.finrank ℝ V * (m (φ '' A) * μH[Module.finrank ℝ V] B) := by
  let ν : Measure V := μH[Module.finrank ℝ V]
  rw [← overlap_integral m ν hφ ha hb, ← overlap_integral m ν hφ hb ha,
    ← lintegral_inv_eq_self (μ := m) (fun g ↦ ν {x | x ∈ B ∧ φ x * g ∈ φ '' A}),
    ← lintegral_const_mul' _ _ (ENNReal.pow_ne_top ENNReal.coe_ne_top)]
  exact lintegral_mono (hc.overlap_le haU hbU)

end Ratner.LeafEntropy
