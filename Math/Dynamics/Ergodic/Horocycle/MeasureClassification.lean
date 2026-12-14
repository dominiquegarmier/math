module

public import Math.Dynamics.Ergodic.Horocycle.Geodesic
public import Math.Dynamics.Ergodic.Horocycle.TransverseReturns
public import Math.Dynamics.Ergodic.IdentifyMeasure
import Math.Dynamics.Ergodic.Action.Contraction
import Mathlib.Topology.Metrizable.Urysohn

/-!
# Measure classification for real horocycles

The upper horocycle flow on a transitive `SL(2, ℝ)` space of finite volume has
two types of ergodic probabilities. One is normalized time on a periodic orbit.
The other is the invariant probability of the whole space.

The shear comparison supplies the additional diagonal symmetry in the second
case. Its contracting group and the existing symmetries cover an open set.
The geodesic map is ergodic for the ambient probability, so the contraction
argument identifies the two probabilities.
-/

public section

open Filter MeasureTheory Set Matrix.SpecialLinearGroup
open scoped Topology MatrixGroups

namespace Ratner.Horocycle

/-- Gauss decomposition on the open set where the first entry is positive. -/
theorem eq_lower_mul_dilation_mul_upper {g : SL(2, ℝ)} (hg : 0 < g 0 0) :
    g = lower (g 1 0 / g 0 0) * (dilation (2 * Real.log (g 0 0)) * upper ((g 0 0)⁻¹ * g 0 1)) := by
  have h := (upperLeftSection_mul_transvection_eq_iff g (Units.mk0 _ hg.ne')).mpr rfl
  rw [upperLeftSection_eq_lower_mul_dilation hg, Units.val_inv_eq_inv_val, Units.val_mk0,
    mul_assoc] at h
  exact h.symm

variable {X : Type*} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
  [SecondCountableTopology X] [MulAction SL(2, ℝ) X] [ContinuousSMul SL(2, ℝ) X]
  [MulAction.IsPretransitive SL(2, ℝ) X] [MeasurableSpace X] [BorelSpace X]
  (μ : Measure X) [IsProbabilityMeasure μ] [SMulInvariantMeasure SL(2, ℝ) X μ]
  {ν : Measure X} [IsProbabilityMeasure ν]

/-- Any probability invariant under both the upper flow and all dilations
equals the ambient probability. Ergodicity of the candidate is unnecessary. -/
theorem eq_of_dilation_invariant [SMulInvariantMeasure upperSubgroup X ν]
    (h : ∀ s, MeasurePreserving (dilation s • ·) ν ν) :
    ν = μ := by
  have ho : IsOpen {g : SL(2, ℝ) | 0 < g 0 0} :=
    isOpen_lt continuous_const (continuous_subtypeVal.matrix_elem 0 0)
  apply eq_of_open_contraction_mul_stabilizer (ergodic_dilation zero_lt_one) (h 1) ho
    ⟨1, by simp⟩
  intro g hg
  refine ⟨_, _, eq_lower_mul_dilation_mul_upper hg, tendsto_dilation_conj_lower zero_lt_one _, ?_⟩
  have hu (t : ℝ) : MeasurePreserving (upper t • ·) ν ν :=
    measurePreserving_smul (⟨_, t, rfl⟩ : upperSubgroup) ν
  simpa only [mul_smul, Function.comp_def] using
    (h (2 * Real.log (g 0 0))).comp (hu ((g 0 0)⁻¹ * g 0 1))

variable [ErgodicSMul upperSubgroup X ν]

/-- An ergodic horocycle probability that gives zero mass to the periodic
points equals the invariant probability on the transitive space. -/
theorem eq_of_ae_no_period (h : ∀ᵐ x ∂ν, ¬ ∃ t : ℝ, 0 < t ∧ upper t • x = x) : ν = μ :=
  eq_of_dilation_invariant μ ((periodic_or_dilation_invariant (μ := ν)).resolve_left
    (not_not.mpr (measure_eq_zero_iff_ae_notMem.mpr h)))

/-- **Measure classification for real horocycles.** An ergodic probability
is the ambient probability or the normalized measure of a periodic orbit. -/
theorem measure_dichotomy :
    ν = μ ∨ ∃ (x : X) (p : ℝ), 0 < p ∧ upper p • x = x ∧
      ν = timeAverageMeasure (fun t ↦ upper t • x) p := by
  have : ErgodicSMul (Subgroup.oneParameterRange upper
      (transvection_coeff_zero _) (transvection_add _)) X ν :=
    inferInstanceAs (ErgodicSMul upperSubgroup X ν)
  rcases periodic_or_dilation_invariant (μ := ν) with h | h
  · exact Or.inr (eq_timeAverageMeasure_of_returns continuous_upper
      (transvection_coeff_zero _) (transvection_add _) h)
  exact Or.inl (eq_of_dilation_invariant μ h)

include μ in
/-- The closed homogeneous orbit conclusion of §4.2.5 for the upper horocycle
subgroup. This applies in particular to every lattice quotient of real SL₂. -/
theorem ratner_measure_classification : ν.HasClosedHomogeneousOrbit upperSubgroup := by
  have : ErgodicSMul (Subgroup.oneParameterRange upper
      (transvection_coeff_zero _) (transvection_add _)) X ν :=
    inferInstanceAs (ErgodicSMul upperSubgroup X ν)
  rcases periodic_or_dilation_invariant (μ := ν) with h | h
  · exact hasClosedHomogeneousOrbit_of_returns continuous_upper
      (transvection_coeff_zero _) (transvection_add _) h
  rw [eq_of_dilation_invariant μ h]
  have := connectedSpace_sl2
  exact hasClosedHomogeneousOrbit_of_isPretransitive (fun g : SL(2, ℝ) ↦
    measurePreserving_smul g μ) _

end Ratner.Horocycle
