module

public import Math.Dynamics.Ergodic.Horocycle.Conjugation
public import Math.Dynamics.Ergodic.Action.ThickPart
public import Math.Dynamics.Ergodic.PeriodicOrbit
import TauCeti.MeasureTheory.Group.Lattice.SpecialLinearTwo.Basic

/-!
# No escape of mass for nonperiodic horocycles

For every positive error tolerance there is a common compact set in which
each nonperiodic horocycle eventually spends the required fraction of its
time. The time at which the estimate starts can depend on the orbit.
-/

public section

open Filter MeasureTheory Set Matrix.SpecialLinearGroup
open scoped Topology MatrixGroups ENNReal

namespace Ratner.Horocycle

variable {X : Type*} [MulAction SL(2, ℝ) X] {x : X}

/-- A small element in the moving stabilizer corresponds to a small value
of one of the coordinate paths. -/
theorem mem_thinPart_iff {δ t : ℝ} :
    upper t • x ∈ thinPart X (smallSet δ) ↔
      ∃ g : traceStabilizers x, ‖vector (conjugate t g.val)‖ < δ := by
  constructor
  · rintro ⟨g, hg, hne, hfix⟩
    have h : g ∈ traceStabilizers (upper t • x) := ⟨hfix, hne, hg.1⟩
    have hi := conjugate_mem_traceStabilizers h (-t)
    rw [← mul_smul, show upper (-t) = (upper t)⁻¹ from (transvection_inv _ _).symm,
      inv_mul_cancel, one_smul] at hi
    refine ⟨⟨conjugate (-t) g, hi⟩, ?_⟩
    simpa only [← conjugate_add, add_neg_cancel, conjugate_zero] using hg.2
  rintro ⟨g, hg⟩
  have h := conjugate_mem_traceStabilizers g.property t
  exact ⟨_, ⟨h.2.2, hg⟩, h.2.1, h.1⟩

/-- An upper bound for the time spent in the thin part before time `T`. -/
theorem eventually_volume_thinPart_le (X : Type*) [MulAction SL(2, ℝ) X]
    [∀ y : X, DiscreteTopology (MulAction.stabilizer SL(2, ℝ) y)]
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ ∈ Ioo (0 : ℝ) (1 / 64), ∀ x : X, (¬ ∃ p : ℝ, 0 < p ∧ upper p • x = x) →
      ∀ᶠ T : ℝ in atTop,
        volume {t ∈ Icc 0 T | upper t • x ∈ thinPart X (smallSet δ)} ≤ ENNReal.ofReal (ε * T) := by
  obtain ⟨δ, hδ, h⟩ := exists_family_sublevel_bound.{0, 0} (Fin 3) 2 hε
    (show (0 : ℝ) < 1 / 64 by norm_num)
  refine ⟨δ, hδ, fun x hx ↦ ?_⟩
  filter_upwards [eventually_exists_le_vector_conjugate hx, eventually_gt_atTop 0]
    with T hT hpos
  have hv := h _ (fun i : traceStabilizers x ↦ isPolynomialPath_vector_conjugate i.val)
    (proportionalWhenSmall_vector_conjugate x) hpos (fun i ↦ hT i.val i.property)
  simpa only [sub_zero, mem_thinPart_iff] using hv

variable [∀ y : X, DiscreteTopology (MulAction.stabilizer SL(2, ℝ) y)]
  [TopologicalSpace X] [ContinuousSMul SL(2, ℝ) X] [T2Space X] [LocallyCompactSpace X]
  [MeasurableSpace X] [BorelSpace X] [MulAction.IsPretransitive SL(2, ℝ) X]

/-- The normalized time averages give the thin part arbitrarily small mass,
with a common threshold for all nonperiodic trajectories. -/
theorem eventually_timeAverageMeasure_thinPart_le {ε : ℝ} (hε : 0 < ε) :
    ∃ δ ∈ Ioo (0 : ℝ) (1 / 64), ∀ x : X, (¬ ∃ p : ℝ, 0 < p ∧ upper p • x = x) →
      ∀ᶠ T : ℝ in atTop,
        timeAverageMeasure (fun t ↦ upper t • x) T (thinPart X (smallSet δ)) ≤
          ENNReal.ofReal ε := by
  obtain ⟨δ, hδ, h⟩ := eventually_volume_thinPart_le X hε
  refine ⟨δ, hδ, fun x hx ↦ ?_⟩
  have hc : Continuous (fun t ↦ upper t • x) := continuous_upper.smul continuous_const
  have ho : IsOpen (thinPart X (smallSet δ)) := isOpen_thinPart (isOpen_smallSet δ)
  filter_upwards [h x hx, eventually_gt_atTop 0] with T hT ht
  rw [timeAverageMeasure, Measure.map_apply hc.measurable ho.measurableSet,
    ProbabilityTheory.cond_apply measurableSet_Ioc, Real.volume_Ioc, sub_zero,
    ENNReal.inv_mul_le_iff (ENNReal.ofReal_pos.mpr ht).ne' ENNReal.ofReal_ne_top,
    ← ENNReal.ofReal_mul ht.le, mul_comm T]
  refine le_trans (measure_mono ?_) hT
  exact fun _ h ↦ ⟨Ioc_subset_Icc_self h.1, h.2⟩

variable [SecondCountableTopology X] (μ : Measure X) [IsProbabilityMeasure μ]
  [SMulInvariantMeasure SL(2, ℝ) X μ]

include μ in
/-- **No escape of mass.** For each tolerance one compact set works for
all nonperiodic starting points. The initial time can depend on the point. -/
theorem exists_compact_timeAverageMeasure_compl_le {ε : ℝ} (hε : 0 < ε) :
    ∃ K : Set X, IsCompact K ∧ ∀ x : X, (¬ ∃ p : ℝ, 0 < p ∧ upper p • x = x) →
      ∀ᶠ T : ℝ in atTop, timeAverageMeasure (fun t ↦ upper t • x) T Kᶜ ≤ ENNReal.ofReal ε := by
  obtain ⟨δ, hδ, h⟩ := eventually_timeAverageMeasure_thinPart_le (X := X) hε
  refine ⟨(thinPart X (smallSet δ))ᶜ, isCompact_compl_thinPart μ volume
    (isOpen_smallSet δ) (one_mem_smallSet hδ.1), ?_⟩
  rwa [compl_compl]

end Ratner.Horocycle
