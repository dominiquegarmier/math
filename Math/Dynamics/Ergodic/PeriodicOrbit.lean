module

public import Math.Dynamics.Ergodic.HomogeneousOrbit
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Probability.ConditionalProbability

/-!
# Equidistribution on a periodic orbit

The normalized image of Lebesgue measure on one period gives the invariant
probability. The error in the integral is a continuous periodic function.
The parameter subgroup need not be closed in the ambient group.
-/

public section

open Filter MeasureTheory Set
open scoped Topology ProbabilityTheory

noncomputable section

/-- A continuous periodic observable has a time average equal to its mean over one period. -/
theorem Function.Periodic.tendsto_intervalIntegral_div {f : ℝ → ℝ} {p : ℝ}
    (hper : Function.Periodic f p) (hf : Continuous f) (hp : 0 < p) :
    Tendsto (fun T : ℝ ↦ (∫ t in (0 : ℝ)..T, f t) / T) atTop
      (𝓝 ((∫ t in (0 : ℝ)..p, f t) / p)) := by
  let m := (∫ t in (0 : ℝ)..p, f t) / p
  let R := fun T : ℝ ↦ (∫ t in (0 : ℝ)..T, f t) - T * m
  have hi (a b : ℝ) : IntervalIntegrable f volume a b := hf.intervalIntegrable a b
  have hc : Continuous R :=
    (intervalIntegral.continuous_primitive hi 0).sub (continuous_id.mul continuous_const)
  have hR : Function.Periodic R p := by
    intro t
    dsimp [R]
    rw [hper.intervalIntegral_add_eq_add 0 t hi, zero_add, add_mul,
      show p * m = ∫ t in (0 : ℝ)..p, f t from mul_div_cancel₀ _ hp.ne']
    abel
  have hk : IsCompact (range R) := by
    rw [← hR.image_Icc hp 0]
    exact isCompact_Icc.image hc
  obtain ⟨C, hC⟩ := hk.exists_bound_of_continuousOn (continuous_id.continuousOn)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (.of_forall fun _ ↦ norm_nonneg _)
    ?_ ((tendsto_const_nhds (x := C)).div_atTop tendsto_id)
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
  change ‖_ / T - m‖ ≤ C / T
  rw [show (∫ t in (0 : ℝ)..T, f t) / T - m = R T / T by
    dsimp [R]
    rw [sub_div, mul_div_cancel_left₀ _ hT.ne'],
    norm_div, Real.norm_of_nonneg hT.le]
  exact div_le_div_of_nonneg_right (hC _ (mem_range_self T)) hT.le

namespace Ratner

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
  {q : ℝ → X} {p : ℝ}

/-- The image of uniform probability on `(0,T]` along `q`, for positive `T`. -/
@[expose] def timeAverageMeasure (q : ℝ → X) (T : ℝ) : Measure X :=
  (volume[|Ioc 0 T]).map q

/-- A positive averaging time gives a probability measure. -/
theorem isProbabilityMeasure_timeAverageMeasure (hq : Continuous q) (hp : 0 < p) :
    IsProbabilityMeasure (timeAverageMeasure q p) := by
  apply (Measure.isProbabilityMeasure_map_iff hq.measurable.aemeasurable).mpr
  apply ProbabilityTheory.cond_isProbabilityMeasure_of_finite
  · simpa [Real.volume_Ioc] using hp
  · simp [Real.volume_Ioc]

/-- Integrating an observable against the time average gives its interval average. -/
theorem integral_timeAverageMeasure (hq : Continuous q) (hp : 0 < p)
    {f : X → ℝ} (hf : Continuous f) :
    (∫ y, f y ∂timeAverageMeasure q p) = (∫ t in (0 : ℝ)..p, f (q t)) / p := by
  rw [timeAverageMeasure, integral_map hq.measurable.aemeasurable hf.aestronglyMeasurable,
    ProbabilityTheory.cond, integral_smul_measure, Real.volume_Ioc, sub_zero, ENNReal.toReal_inv,
    ENNReal.toReal_ofReal hp.le, intervalIntegral.integral_of_le hp.le, smul_eq_mul, div_eq_inv_mul]

/-- A measurable set containing the trajectory has full measure in each time average. -/
theorem timeAverageMeasure_compl_eq_zero (hq : Continuous q) {s : Set X}
    (hs : MeasurableSet s) (hsq : range q ⊆ s) (T : ℝ) :
    timeAverageMeasure q T sᶜ = 0 := by
  rw [timeAverageMeasure, Measure.map_apply hq.measurable hs.compl,
    show q ⁻¹' sᶜ = ∅ from eq_empty_of_forall_notMem fun t ht ↦ ht (hsq (mem_range_self t)),
    measure_empty]

/-- A shift of the time origin preserves the law of a periodic trajectory. -/
theorem measurePreserving_timeAverageMeasure_of_periodic [HasOuterApproxClosed X]
    (hq : Continuous q) (hp : 0 < p) (hper : Function.Periodic q p)
    {F : X → X} (hc : Continuous F) {s : ℝ} (he : ∀ t, F (q t) = q (s + t)) :
    MeasurePreserving F (timeAverageMeasure q p) (timeAverageMeasure q p) := by
  have := isProbabilityMeasure_timeAverageMeasure hq hp
  refine ⟨hc.measurable, ext_of_forall_integral_eq_of_IsFiniteMeasure fun f ↦ ?_⟩
  rw [integral_map hc.measurable.aemeasurable f.continuous.aestronglyMeasurable,
    integral_timeAverageMeasure (f := fun x ↦ f (F x)) hq hp (f.continuous.comp hc),
    integral_timeAverageMeasure hq hp f.continuous]
  have h : Function.Periodic (fun t ↦ f (q t)) p := fun t ↦ congrArg f (hper t)
  simp only [he]
  rw [intervalIntegral.integral_comp_add_left (fun t ↦ f (q t)) s, add_zero,
    h.intervalIntegral_add_eq s 0, zero_add]

variable {G : Type*} [Group G] [MulAction G X] {u : ℝ → G} {x : X}

omit [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] in
/-- A return to the starting point gives a period of the entire trajectory. -/
theorem periodic_smul_of_return (hmul : ∀ s t, u (s + t) = u s * u t) (hx : u p • x = x) :
    Function.Periodic (fun t ↦ u t • x) p := by
  intro t
  simp only [hmul, mul_smul, hx]

variable [TopologicalSpace G] [ContinuousSMul G X]

omit [MeasurableSpace X] [BorelSpace X] in
/-- The trajectory of a periodic point is compact. -/
theorem isCompact_range_of_return (hu : Continuous u) (hmul : ∀ s t, u (s + t) = u s * u t)
    (hp : 0 < p) (hx : u p • x = x) : IsCompact (range (fun t ↦ u t • x)) := by
  rw [← (periodic_smul_of_return hmul hx).image_Icc hp 0]
  exact isCompact_Icc.image (hu.smul continuous_const)

variable [IsTopologicalGroup G]

/-- A periodic trajectory equidistributes on its own orbit. The closure of the image
subgroup is a closed connected witness even if the image itself is not closed. -/
theorem equidistributes_of_return [T2Space X] [HasOuterApproxClosed X] [FirstCountableTopology G]
    (hu : Continuous u) (hu0 : u 0 = 1) (hmul : ∀ s t, u (s + t) = u s * u t)
    (hp : 0 < p) (hx : u p • x = x) : Equidistributes u x := by
  let H := Subgroup.oneParameterRange u hu0 hmul
  let L := H.topologicalClosure
  let q := fun t ↦ u t • x
  have hq : Continuous q := hu.smul continuous_const
  let ν := timeAverageMeasure q p
  have hν : IsProbabilityMeasure ν := isProbabilityMeasure_timeAverageMeasure hq hp
  have hL : ConnectedSpace L :=
    isConnected_iff_connectedSpace.mp (isConnected_range hu).closure
  have hmem (t : ℝ) : u t ∈ L := H.le_topologicalClosure (show u t ∈ H from ⟨t, rfl⟩)
  have hc : IsClosed (range q) := (isCompact_range_of_return hu hmul hp hx).isClosed
  have heq : MulAction.orbit L x = range q := by
    have h : MapsTo (· • x) (H : Set G) (range q) := by
      rintro _ ⟨t, rfl⟩
      exact ⟨t, rfl⟩
    refine Set.Subset.antisymm ?_ fun _ ⟨t, ht⟩ ↦ ⟨⟨u t, hmem t⟩, ht⟩
    rintro _ ⟨l, rfl⟩
    exact hc.closure_subset (h.closure (continuous_id.smul continuous_const) l.property)
  have hper := periodic_smul_of_return hmul hx
  refine ⟨L, H.isClosed_topologicalClosure, hL, hmem, heq.symm ▸ hc,
    hc.closure_eq.trans heq.symm, ν, hν, ?_, ?_, ?_⟩
  · rw [heq]
    exact timeAverageMeasure_compl_eq_zero hq hc.measurableSet Set.Subset.rfl _
  · have hsub : H ≤ ν.smulStabilizer G := by
      rintro _ ⟨s, rfl⟩
      exact measurePreserving_timeAverageMeasure_of_periodic hq hp hper
        (continuous_const_smul (u s)) (s := s) fun t ↦ by simp only [q, hmul, mul_smul]
    exact fun l ↦ H.topologicalClosure_minimal hsub (ν.isClosed_smulStabilizer G) l.property
  · intro f hf _
    rw [show ν = timeAverageMeasure q p from rfl, integral_timeAverageMeasure hq hp hf]
    exact (hper.comp f).tendsto_intervalIntegral_div (hf.comp hq) hp

/-- The measure classification conclusion holds if periodic points have positive
measure. The periods can vary with the point. -/
theorem hasClosedHomogeneousOrbit_of_returns [T2Space X] [SecondCountableTopology X]
    [HasOuterApproxClosed X] [FirstCountableTopology G] (hu : Continuous u) (hu0 : u 0 = 1)
    (hmul : ∀ s t, u (s + t) = u s * u t) {ν : Measure X} [IsProbabilityMeasure ν]
    [ErgodicSMul (Subgroup.oneParameterRange u hu0 hmul) X ν]
    (h : ν {y | ∃ t : ℝ, 0 < t ∧ u t • y = y} ≠ 0) :
    ν.HasClosedHomogeneousOrbit (Subgroup.oneParameterRange u hu0 hmul) := by
  have : ConnectedSpace (Subgroup.oneParameterRange u hu0 hmul) :=
    isConnected_iff_connectedSpace.mp (isConnected_range hu)
  apply ErgodicSMul.hasClosedHomogeneousOrbit_of_frequently_isClosed
  refine fun hz ↦ h (measure_mono_null ?_ hz)
  rintro y ⟨t, ht, hy⟩
  rw [mem_ofPred_eq, orbit_oneParameterRange]
  exact (isCompact_range_of_return hu hmul ht hy).isClosed

end Ratner

end
