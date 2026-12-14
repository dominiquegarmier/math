module

public import Math.Dynamics.Ergodic.PeriodicOrbit

/-!
# Rescaling the time parameter

A positive change of speed gives exactly the same distribution on the
corresponding time interval.
-/

public section

open MeasureTheory Set
open scoped ProbabilityTheory

namespace Ratner

variable {X Y : Type*} [MeasurableSpace X]
  [MeasurableSpace Y]
  {q : ℝ → X} {r : ℝ → Y} {c : ℝ}

/-- Scaling both the parameter and the interval preserves the normalized
Lebesgue distribution. -/
theorem map_cond_Ioc_mul (hc : 0 < c) (T : ℝ) :
    (volume[|Ioc 0 T]).map (c * ·) = volume[|Ioc 0 (c * T)] := by
  ext s hs
  rw [Measure.map_apply (measurable_const_mul c) hs,
    ProbabilityTheory.cond_apply measurableSet_Ioc,
    ProbabilityTheory.cond_apply measurableSet_Ioc]
  have hpre : Ioc 0 T ∩ (c * ·) ⁻¹' s = (c * ·) ⁻¹' (Ioc 0 (c * T) ∩ s) := by
    ext x
    simp [mul_pos_iff_of_pos_left hc, mul_le_mul_iff_right₀ hc]
  rw [hpre, Real.volume_preimage_mul_left hc.ne', Real.volume_Ioc, Real.volume_Ioc,
    sub_zero, sub_zero, abs_of_pos (inv_pos.mpr hc), ENNReal.ofReal_inv_of_pos hc,
    ENNReal.ofReal_mul hc.le, ENNReal.mul_inv
      (Or.inl (ENNReal.ofReal_pos.mpr hc).ne') (Or.inl ENNReal.ofReal_ne_top)]
  ac_rfl

/-- A measurable map that multiplies time by a positive constant transports
time average measures to time average measures on the target trajectory. -/
theorem map_timeAverageMeasure_mul {F : X → Y} (hF : Measurable F)
    (hq : Measurable q) (hr : Measurable r) (hc : 0 < c)
    (h : ∀ t, F (q t) = r (c * t)) (T : ℝ) :
    (timeAverageMeasure q T).map F = timeAverageMeasure r (c * T) := by
  have he : F ∘ q = r ∘ (c * ·) := funext h
  rw [timeAverageMeasure, timeAverageMeasure, Measure.map_map hF hq, he,
    ← Measure.map_map hr (measurable_const_mul c), map_cond_Ioc_mul hc]

end Ratner
