module

public import Math.Dynamics.Ergodic.LeafEntropy.ChartComparison
public import Math.Dynamics.Ergodic.LeafEntropy.Modulus
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.MeasureTheory.Measure.Haar.Unimodular

/-!
# Haar factors in a linear chart

A contracting linear map and the group automorphism in the chart have
the same volume factor. Use a compact neighborhood of zero and its image
under the n-th iterate. The comparison constant is independent of n.
-/

public section

open MeasureTheory MeasureTheory.Measure Set Filter TopologicalSpace
open scoped Topology NNReal ENNReal

namespace Ratner.LeafEntropy

private theorem le_of_pow_le_const_mul_pow {a b c : ℝ≥0∞}
    (ha : a ≠ ∞) (hb : b ≠ ∞) (hc : c ≠ ∞) (h : ∀ n : ℕ, a ^ n ≤ c * b ^ n) :
    a ≤ b := by
  by_cases hb0 : b = 0
  · simpa [hb0] using h 1
  rw [← ENNReal.toReal_le_toReal ha hb]
  have hp := ENNReal.toReal_pos hb0 hb
  by_contra! he
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt c.toReal ((one_lt_div hp).mpr he)
  rw [div_pow, lt_div_iff₀ (pow_pos hp _)] at hn
  have hl := ENNReal.toReal_mono (ENNReal.mul_ne_top hc (ENNReal.pow_ne_top hb)) (h n)
  rw [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_pow] at hl
  exact hn.not_ge hl

variable {G V : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  {φ : V → G} {F : Module.End ℝ V} {D : G ≃ₜ* G}
  (m : Measure G) [m.IsHaarMeasure]

private theorem image_measure_pos (he : Function.Semiconj φ F D)
    (hF : ∀ x, Tendsto (fun n ↦ F^[n] x) atTop (𝓝 0))
    (ho : range φ ∈ 𝓝 1) {A : Set V} (ha : A ∈ 𝓝 0) : 0 < m (φ '' A) := by
  have hi : range φ ⊆ ⋃ n : ℕ, D^[n] ⁻¹' (φ '' A) := by
    rintro _ ⟨x, rfl⟩
    obtain ⟨n, hn⟩ := ((hF x).eventually (eventually_mem_set.mpr ha)).exists
    exact mem_iUnion.mpr ⟨n, F^[n] x, hn, he.iterate_right n x⟩
  by_contra! hz
  refine (m.measure_pos_of_mem_nhds ho).ne' (measure_mono_null hi (measure_iUnion_null ?_))
  intro n
  rw [show (⇑D) = D.symm.symm from rfl, measure_preimage_iterate_symm, nonpos_iff_eq_zero.mp hz,
    mul_zero]

private theorem image_measure_iterate (he : Function.Semiconj φ F D) (A : Set V) (n : ℕ) :
    m (φ '' (F^[n] '' A)) = (mulEquivHaarChar D : ℝ≥0∞) ^ n * m (φ '' A) := by
  rw [← measure_preimage_iterate_symm m D]
  congr 1
  have h₁ : Function.LeftInverse D.symm D := D.symm_apply_apply
  have h₂ : Function.LeftInverse D D.symm := D.apply_symm_apply
  ext g
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    rw [mem_preimage, he.iterate_right n x, h₁.iterate n]
    exact mem_image_of_mem _ hx
  · rintro ⟨x, hx, h⟩
    exact ⟨F^[n] x, mem_image_of_mem _ hx, by rw [he.iterate_right n x, h, h₂.iterate n]⟩

variable [FiniteDimensional ℝ V]

include m in
/-- Compute the Haar factor of a contracting automorphism in a linear chart. -/
theorem haarChar_eq_abs_det (hφ : Continuous φ) (ho : range φ ∈ 𝓝 1)
    (he : Function.Semiconj φ F D)
    (hF : ∀ x, Tendsto (fun n ↦ F^[n] x) atTop (𝓝 0))
    (hD : ∀ g, Tendsto (fun n ↦ D^[n] g) atTop (𝓝 1))
    {U : Set V} (hu : U ∈ 𝓝 0) {K : ℝ≥0} (hc : ControlsTranslations φ U K) :
    (mulEquivHaarChar D : ℝ≥0∞) = ENNReal.ofReal |LinearMap.det F| := by
  let := borel V
  let : BorelSpace V := ⟨rfl⟩
  let ν : Measure V := μH[Module.finrank ℝ V]
  let c := (K : ℝ≥0∞) ^ Module.finrank ℝ V
  let a : ℝ≥0∞ := mulEquivHaarChar D
  let b := ENNReal.ofReal |LinearMap.det F|
  have : m.IsMulRightInvariant := isMulRightInvariant_of_contracting m (D := D.symm) hD
  have : m.IsInvInvariant := isInvInvariant_of_isMulRightInvariant m
  have hp (n : ℕ) : a ^ n ≤ c * b ^ n ∧ b ^ n ≤ c * a ^ n := by
    have hcont : Continuous F^[n] := F.continuous_of_finiteDimensional.iterate n
    have h0 : F^[n] 0 = 0 := by rw [← FunLike.coe_pow_eq_iterate, map_zero]
    have ht : U ∩ F^[n] ⁻¹' U ∈ 𝓝 0 :=
      inter_mem hu (hcont.continuousAt.preimage_mem_nhds (by rw [h0]; exact hu))
    obtain ⟨A, ha, hn, has⟩ :=
      exists_compact_subset isOpen_interior (mem_interior_iff_mem_nhds.mpr ht)
    replace hn := mem_interior_iff_mem_nhds.mp hn
    replace has := has.trans interior_subset
    have hA : A ⊆ U := has.trans inter_subset_left
    have hB : F^[n] '' A ⊆ U := image_subset_iff.mpr (has.trans inter_subset_right)
    have hμ : m (φ '' (F^[n] '' A)) = a ^ n * m (φ '' A) := image_measure_iterate m he A n
    have hν : ν (F^[n] '' A) = b ^ n * ν A := by
      rw [← FunLike.coe_pow_eq_iterate, addHaar_image_linearMap, map_pow, abs_pow,
        ENNReal.ofReal_pow (abs_nonneg _)]
    have hp := (image_measure_pos m he hF ho hn).ne'
    have hq := (ν.measure_pos_of_mem_nhds hn).ne'
    have hm := (ha.image hφ).measure_lt_top (μ := m) |>.ne
    have hv := ha.measure_lt_top (μ := ν) |>.ne
    have h₁ : m (φ '' (F^[n] '' A)) * ν A ≤ c * (m (φ '' A) * ν (F^[n] '' A)) :=
      hc.measure_mul_le m hφ ha (ha.image hcont) hA hB
    have h₂ : m (φ '' A) * ν (F^[n] '' A) ≤ c * (m (φ '' (F^[n] '' A)) * ν A) :=
      hc.measure_mul_le m hφ (ha.image hcont) ha hB hA
    rw [hμ, hν, mul_left_comm (m (φ '' A))] at h₁ h₂
    simp only [← mul_assoc, ENNReal.mul_le_mul_iff_left hq hv,
      ENNReal.mul_le_mul_iff_left hp hm] at h₁ h₂
    exact ⟨h₁, h₂⟩
  have hc' : c ≠ ∞ := ENNReal.pow_ne_top ENNReal.coe_ne_top
  exact le_antisymm (le_of_pow_le_const_mul_pow ENNReal.coe_ne_top ENNReal.ofReal_ne_top hc'
    (fun n ↦ (hp n).1)) (le_of_pow_le_const_mul_pow ENNReal.ofReal_ne_top ENNReal.coe_ne_top hc'
      (fun n ↦ (hp n).2))

end Ratner.LeafEntropy
