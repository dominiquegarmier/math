module

public import Math.Dynamics.Ergodic.LeafEntropy.SubgroupEntropy
import TauCeti.Dynamics.Ergodic.MeasureEntropy.Iterate

/-!
# Comparing opposite contracting groups

An invariant subgroup for the inverse map gives a lower bound. The
support hypothesis gives an upper bound for the forward map. Both maps
have the same total entropy. The reverse inequality on Haar factors
therefore forces equality and invariance under the opposite subgroup.
-/

public section

open MeasureTheory Set MulAction TauCeti.ContinuousAut
open scoped ENNReal

namespace Ratner.LeafEntropy

private theorem log_factor_le_iff {a b : ℝ≥0∞} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hfa : a ≠ ∞) (hfb : b ≠ ∞) :
    ENNReal.ofReal (Real.log a.toReal) ≤ ENNReal.ofReal (Real.log b.toReal) ↔ a ≤ b := by
  have hpa : 0 < a.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le ha).ne' hfa
  have hpb : 1 ≤ b.toReal := by simpa using ENNReal.toReal_mono hfb hb
  rw [ENNReal.ofReal_le_ofReal_iff (Real.log_nonneg hpb),
    Real.log_le_log_iff hpa (zero_lt_one.trans_le hpb), ENNReal.toReal_le_toReal hfa hfb]

variable {G X E ι : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [StandardBorelSpace X] [Nonempty X] [MulAction G X] [ContinuousSMul G X]
  [IsPretransitive G X] [∀ x : X, DiscreteTopology (stabilizer G x)]
  [NormedRing E] [NormedAlgebra ℝ E] [Fintype ι]
  {μ : Measure X} [IsProbabilityMeasure μ] {s : G}
  (C : SplitCoordinates (conj s) E ι) (hs : Ergodic (s • ·) μ)
  {N P : Subgroup G}
  (hn : s ∈ Subgroup.normalizer (N : Set G)) (hN : IsClosed (N : Set G))
  (hp : s⁻¹ ∈ Subgroup.normalizer (P : Set G)) (hP : IsClosed (P : Set G))
  (hnc : N ≤ contractingSubgroup s) (hpc : P ≤ contractingSubgroup s⁻¹)

include C hs hnc hpc in
/-- If `P` preserves the measure and the forward contracting leaves
meet the support in `N`-orbits, the Haar factor of `P` is at most
that of `N`. Equality implies invariance under `N`. -/
theorem opposite_factor_le_and_equality (hi : SMulInvariantMeasure P X μ)
    {Z : Set X} (hZ : ∀ᵐ x ∂μ, x ∈ Z)
    (ho : ∀ x ∈ Z, ∀ y ∈ Z, y ∈ orbit (contractingSubgroup s) x → y ∈ orbit N x) :
    expansionFactor s⁻¹ P hp hP ≤ expansionFactor s N hn hN ∧
    (expansionFactor s N hn hN ≤ expansionFactor s⁻¹ P hp hP →
      SMulInvariantMeasure N X μ ∧ TauCeti.measureEntropy μ (s • ·) =
        ENNReal.ofReal (Real.log (expansionFactor s N hn hN).toReal)) := by
  have he : Ergodic (MeasurableEquiv.smul s) μ := hs
  have he' : Ergodic (s⁻¹ • ·) μ := by
    have h := he.symm
    rwa [smul_symm, MeasurableEquiv.smul_apply] at h
  have hlow := log_expansionFactor_le_measureEntropy C.inverse he' hp hP hpc hi
  have heq := TauCeti.measureEntropy_symm (MeasurableEquiv.smul s) he.toMeasurePreserving
  rw [smul_symm, MeasurableEquiv.smul_apply, MeasurableEquiv.smul_apply] at heq
  rw [heq] at hlow
  obtain ⟨hupp, hiff⟩ := measureEntropy_le_of_support C hs hn hN hnc hZ ho
  have := hN.locallyCompactSpace
  have := hP.locallyCompactSpace
  let AN := subgroupAction hs.toMeasurePreserving hn hnc
  let AP := subgroupAction he'.toMeasurePreserving hp hpc
  refine ⟨(log_factor_le_iff AP.factor_ge_one AN.factor_ge_one AP.factor_ne_top
    AN.factor_ne_top).mp (hlow.trans hupp), fun h ↦ ?_⟩
  have hequal := le_antisymm hupp
    (((log_factor_le_iff AN.factor_ge_one AP.factor_ge_one AN.factor_ne_top
      AP.factor_ne_top).mpr h).trans hlow)
  exact ⟨hiff.mp hequal, hequal⟩

end Ratner.LeafEntropy
