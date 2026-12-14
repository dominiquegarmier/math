module

public import Mathlib.MeasureTheory.Measure.Regular
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.Topology.Metrizable.Urysohn

/-!
# Compact sets of continuity

Apply inner regularity to the image measure on the graph. Projection
to the first coordinate gives a compact subset of any prescribed conull
set on which the original function is continuous.
-/

public section

open MeasureTheory Set Filter
open scoped ENNReal

namespace Ratner

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
  [TopologicalSpace Y] [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y]
  [BorelSpace X] [BorelSpace Y]

/-- Lusin's theorem with a prescribed conull domain. -/
theorem exists_isCompact_continuousOn {μ : Measure X} [IsFiniteMeasure μ]
    {f : X → Y} (hf : Measurable f) {A : Set X} (hA : ∀ᵐ x ∂μ, x ∈ A)
    {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ C ⊆ A, IsCompact C ∧ μ Cᶜ < ε ∧ ContinuousOn f C := by
  let g : X → X × Y := fun x ↦ (x, f x)
  have hg : Measurable g := measurable_id.prodMk hf
  have h : ∀ᵐ z ∂μ.map g, z.1 ∈ A ∧ f z.1 = z.2 := by
    obtain ⟨N, hn, hm, hz⟩ := exists_measurable_superset_of_null (ae_iff.mp hA)
    have hs : ∀ᵐ z ∂μ.map g, z.1 ∈ Nᶜ ∧ f z.1 = z.2 := by
      apply (ae_map_iff (p := fun z ↦ z.1 ∈ Nᶜ ∧ f z.1 = z.2) hg.aemeasurable
        ((hm.compl.preimage measurable_fst).inter
        (measurableSet_eq_fun (hf.comp measurable_fst) measurable_snd))).mpr
      have hN : ∀ᵐ x ∂μ, x ∉ N := by simpa [ae_iff] using hz
      filter_upwards [hN] with x hx
      exact ⟨hx, rfl⟩
    exact hs.mono fun _ hz ↦ ⟨by_contra fun hx ↦ hz.1 (hn hx), hz.2⟩
  obtain ⟨B, hB, hm, hz⟩ := exists_measurable_superset_of_null (ae_iff.mp h)
  have hb (z : X × Y) (hz : z ∈ Bᶜ) : z.1 ∈ A ∧ f z.1 = z.2 :=
    by_contra fun he ↦ hz (hB he)
  obtain ⟨K, hK, hc, hlt⟩ := hm.compl.exists_isCompact_sdiff_lt
    (measure_ne_top (μ.map g) _) hε
  refine ⟨Prod.fst '' K, ?_, hc.image continuous_fst, ?_, ?_⟩
  · rintro _ ⟨z, h, rfl⟩
    exact (hb z (hK h)).1
  · have he : μ (Prod.fst '' K)ᶜ ≤ μ.map g Kᶜ := by
      rw [Measure.map_apply hg hc.measurableSet.compl]
      exact measure_mono fun x hx h ↦ hx ⟨g x, h, rfl⟩
    apply he.trans_lt
    have hs : Kᶜ ⊆ (Bᶜ \ K) ∪ B := by grind
    apply lt_of_le_of_lt ((measure_mono hs).trans (measure_union_le _ _))
    simpa [hz] using hlt
  · rw [continuousOn_iff_isClosed]
    intro t ht
    refine ⟨Prod.fst '' (K ∩ Prod.snd ⁻¹' t),
      ((hc.inter_right (ht.preimage continuous_snd)).image continuous_fst).isClosed, ?_⟩
    ext x
    constructor
    · rintro ⟨hx, ⟨z, hz, rfl⟩⟩
      have hzt : z.2 ∈ t := (hb z (hK hz)).2 ▸ show f z.1 ∈ t from hx
      exact ⟨⟨z, ⟨hz, hzt⟩, rfl⟩, z, hz, rfl⟩
    · rintro ⟨⟨z, ⟨hz, ht⟩, rfl⟩, hx⟩
      exact ⟨by simpa only [mem_preimage, (hb z (hK hz)).2] using ht, hx⟩

end Ratner
