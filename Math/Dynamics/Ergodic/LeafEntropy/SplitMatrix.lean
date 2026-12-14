module

public import Math.Dynamics.Ergodic.LeafEntropy.DiagonalGrowth
public import Math.Dynamics.Ergodic.LeafEntropy.MatrixDet

/-!
# Comparison of the opposite Haar factors

Let the Lie algebras of the two subgroups be the positive and negative
parts of one invariant subspace. The ratio of their expansion factors
is the absolute determinant on this subspace.
-/

public section

open Set MeasureTheory Filter TopologicalSpace
open scoped Topology ENNReal

namespace Ratner.LeafEntropy

variable {E G ι : Type*} [NormedRing E] [NormedAlgebra ℝ E] [FiniteDimensional ℝ E]
  [Group G] [Fintype ι] {ρ : G →* Eˣ} {s : G} {D : Submodule ℝ E} {N P : Subgroup G}
  (C : DiagonalAction (conjLinear (ρ s)) ι)
  (hd : ∀ x ∈ D, conjLinear (ρ s) x ∈ D)
  (hn : s ∈ Subgroup.normalizer (N : Set G)) (hp : s⁻¹ ∈ Subgroup.normalizer (P : Set G))
  (hneg : ∀ x, x ∈ lieSpace ρ N ↔ x ∈ D ∧
    Tendsto (fun n ↦ (conjLinear (ρ s))^[n] x) atTop (𝓝 0))
  (hpos : ∀ x, x ∈ lieSpace ρ P ↔ x ∈ D ∧
    Tendsto (fun n ↦ (conjLinear (ρ s⁻¹))^[n] x) atTop (𝓝 0))

include C hneg hpos in
/-- Only strictly contracting and expanding weights contribute to the determinant. -/
theorem det_eq_lieSpace_mul (hp' : s ∈ Subgroup.normalizer (P : Set G)) :
    LinearMap.det ((conjLinear (ρ s)).restrict hd) =
      LinearMap.det ((conjLinear (ρ s)).restrict (conjLinear_mem_lieSpace ρ hn)) *
      LinearMap.det ((conjLinear (ρ s)).restrict (conjLinear_mem_lieSpace ρ hp')) := by
  have hN : C.part D (· < 1) = lieSpace ρ N := by
    ext x
    rw [hneg, C.tendsto_iff, C.mem_part]
  have hP : C.part D (1 < ·) = lieSpace ρ P := by
    ext x
    have hi : conjLinear (ρ s) * conjLinear (ρ s⁻¹) = 1 := by
      rw [← map_mul, ← map_mul, mul_inv_cancel, map_one, map_one]
    rw [hpos, C.tendsto_inv_iff hi, C.mem_part]
  rw [C.det_eq_mul hd, det_restrict_congr _ (conjLinear_mem_lieSpace ρ hn) hN,
    det_restrict_congr _ (conjLinear_mem_lieSpace ρ hp') hP]

variable [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  (hρ : Topology.IsClosedEmbedding ρ)
  (hN : IsClosed (N : Set G)) (hP : IsClosed (P : Set G))
  (hnc : N ≤ contractingSubgroup s) (hpc : P ≤ contractingSubgroup s⁻¹)

include C hneg hpos hρ hnc hpc in
/-- The determinant on the invariant subspace compares the two Haar factors. -/
theorem det_mul_expansionFactor :
    ENNReal.ofReal |LinearMap.det ((conjLinear (ρ s)).restrict hd)| *
      expansionFactor s N hn hN = expansionFactor s⁻¹ P hp hP := by
  have := hN.locallyCompactSpace
  have hp' : s ∈ Subgroup.normalizer (P : Set G) := inv_mem_iff.mp hp
  have hf (x) (hx : x ∈ lieSpace ρ N) := ((hneg x).mp hx).2
  have hg (x) (hx : x ∈ lieSpace ρ P) := ((hpos x).mp hx).2
  rw [det_eq_lieSpace_mul C hd hn hneg hpos hp', abs_mul, ENNReal.ofReal_mul (abs_nonneg _),
    expansionFactor_inv_eq_abs_det hρ hp hP hpc hg hp',
    expansionFactor_eq_inv_abs_det hρ hn hN hnc hf, ← haarChar_eq_lieSpace_det hρ hn hN hnc hf,
    mul_right_comm, ENNReal.mul_inv_cancel (by exact_mod_cast (mulEquivHaarChar_pos _).ne')
      ENNReal.coe_ne_top, one_mul]

include C hd hneg hpos hρ hnc hpc

/-- A lower determinant bound of one gives the comparison used for entropy. -/
theorem expansionFactor_le_iff_one_le_det :
    expansionFactor s N hn hN ≤ expansionFactor s⁻¹ P hp hP ↔
      1 ≤ |LinearMap.det ((conjLinear (ρ s)).restrict hd)| := by
  have := hN.locallyCompactSpace
  have h0 : expansionFactor s N hn hN ≠ 0 := by
    exact ENNReal.coe_ne_zero.mpr (mulEquivHaarChar_pos (N.normalizerConj ⟨s, hn⟩).symm).ne'
  have ht : expansionFactor s N hn hN ≠ ∞ := ENNReal.coe_ne_top
  rw [← det_mul_expansionFactor C hd hn hp hneg hpos hρ hN hP hnc hpc,
    ← ENNReal.ofReal_le_ofReal_iff (abs_nonneg _),
    ENNReal.ofReal_one]
  simpa only [one_mul] using ENNReal.mul_le_mul_iff_left (a := 1)
    (b := ENNReal.ofReal |LinearMap.det ((conjLinear (ρ s)).restrict hd)|) h0 ht

/-- Equality of the opposite Haar factors forces absolute determinant one. -/
theorem expansionFactor_eq_iff_abs_det_eq_one :
    expansionFactor s N hn hN = expansionFactor s⁻¹ P hp hP ↔
      |LinearMap.det ((conjLinear (ρ s)).restrict hd)| = 1 := by
  have := hN.locallyCompactSpace
  have h0 : expansionFactor s N hn hN ≠ 0 := by
    exact ENNReal.coe_ne_zero.mpr (mulEquivHaarChar_pos (N.normalizerConj ⟨s, hn⟩).symm).ne'
  have ht : expansionFactor s N hn hN ≠ ∞ := ENNReal.coe_ne_top
  rw [← det_mul_expansionFactor C hd hn hp hneg hpos hρ hN hP hnc hpc,
    eq_comm, ← ENNReal.ofReal_eq_one]
  simpa only [one_mul] using ENNReal.mul_left_inj
    (a := ENNReal.ofReal |LinearMap.det ((conjLinear (ρ s)).restrict hd)|) (b := 1) h0 ht

/-- Equality also determines the signed determinant because the scales are positive. -/
theorem expansionFactor_eq_iff_det_eq_one :
    expansionFactor s N hn hN = expansionFactor s⁻¹ P hp hP ↔
      LinearMap.det ((conjLinear (ρ s)).restrict hd) = 1 := by
  rw [expansionFactor_eq_iff_abs_det_eq_one C hd hn hp hneg hpos hρ hN hP hnc hpc,
    abs_of_nonneg (C.det_nonneg hd)]

end Ratner.LeafEntropy
