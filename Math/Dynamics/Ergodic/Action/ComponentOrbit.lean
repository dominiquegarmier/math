module

public import Math.Dynamics.Ergodic.Action.Decomposition
public import Math.Dynamics.Ergodic.GenericPoint
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import TauCeti.Probability.Kernel.ConditionalExpectation

/-!
# Generic points and orbit closures on ergodic components

The point and its component occur together in the disintegration identity.
A countable basis detects equality of the orbit closure and the support.
A countable family of tests suffices for convergence of the time averages.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set TauCeti
open scoped Topology

namespace Ratner

variable {X : Type*} [mX : MeasurableSpace X] [StandardBorelSpace X]
  {μ : Measure X} [IsFiniteMeasure μ]

/-- If a property holds in almost every component for almost every point, it holds
almost everywhere for the original measure. The parameter must be measurable
for the invariant σ-algebra. -/
private theorem ae_of_ae_component {M : Type*} [SMul M X]
    {Y : Type*} [MeasurableSpace Y] [MeasurableEq Y] {f : X → Y} {p : X → Y → Prop}
    (hf : Measurable[aeSMulInvariants M μ] f) (hp : MeasurableSet {x | p x (f x)})
    (h : ∀ᵐ x ∂μ, ∀ᵐ y ∂actionComponentKernel M μ x, p y (f x)) :
    ∀ᵐ x ∂μ, p x (f x) := by
  have hm := aeSMulInvariants_le (M := M) (μ := μ)
  rw [ae_iff]
  change μ {x | p x (f x)}ᶜ = 0
  rw [measure_eq_lintegral_actionComponentKernel (M := M) hp.compl]
  refine (lintegral_congr_ae (g := fun _ ↦ 0) ?_).trans (by simp)
  filter_upwards [h, TauCeti.Probability.ae_ae_eq_condExpKernel_of_measurable (μ := μ) hm hf]
    with x hx he
  exact ae_iff.mp ((hx.and he).mono fun y hy ↦ (show p y (f y) by rw [hy.2]; exact hy.1))

variable [TopologicalSpace X] [BorelSpace X] [SecondCountableTopology X]
  [HasOuterApproxClosed X]

section Orbit

variable (H : Type*) [Group H] [MulAction H X] [TopologicalSpace H]
  [FirstCountableTopology H] [TopologicalSpace.SeparableSpace H] [ContinuousSMul H X]
  [SMulInvariantMeasure H X μ]

/-- A typical orbit visits an open set if and only if the corresponding component
assigns positive measure to that set. -/
theorem ae_exists_smul_mem_iff_component_pos {s : Set X} (hs : IsOpen s) :
    ∀ᵐ x ∂μ, (∃ g : H, g • x ∈ s) ↔ 0 < actionComponentKernel H μ x s := by
  let F := fun x ↦ actionComponentKernel H μ x s
  have hm : Measurable[aeSMulInvariants H μ] F := Kernel.measurable_coe _ hs.measurableSet
  apply ae_of_ae_component (p := fun x b ↦ (∃ g : H, g • x ∈ s) ↔ 0 < b) hm
  · have ho : IsOpen {x : X | ∃ g : H, g • x ∈ s} := by
      rw [show {x : X | ∃ g : H, g • x ∈ s} = ⋃ g : H, (g • ·) ⁻¹' s by ext; simp]
      exact isOpen_iUnion fun g ↦ hs.preimage (continuous_const_smul g)
    exact ho.measurableSet.iff
      (measurableSet_lt measurable_const (hm.mono aeSMulInvariants_le le_rfl))
  filter_upwards [ae_ergodicSMul_actionComponentKernel_of_continuousSMul (G := H) (μ := μ)]
    with x hx
  let ν := actionComponentKernel H μ x
  by_cases h : ν s = 0
  · filter_upwards [Measure.support_mem_ae (μ := ν)] with y hy
    refine ⟨fun ⟨g, hg⟩ ↦ ?_, fun hp ↦ (hp.ne' h).elim⟩
    have hmem : g • y ∈ ν.support := Measure.orbit_subset_support hy ⟨g, rfl⟩
    exact (Measure.mem_support_iff_forall _).mp hmem s (hs.mem_nhds hg)
  · filter_upwards [ErgodicSMul.ae_exists_smul_mem_of_isOpen H hs h] with y hy
    exact ⟨fun _ ↦ pos_of_ne_zero h, fun _ ↦ hy⟩

open TopologicalSpace in
/-- Almost every orbit is dense in the support of its own ergodic component.
This statement does not require the original measure to be ergodic. -/
theorem ae_closure_orbit_eq_component_support :
    ∀ᵐ x ∂μ, closure (MulAction.orbit H x) = (actionComponentKernel H μ x).support := by
  have hb := isBasis_countableBasis X
  have h : ∀ᵐ x ∂μ, ∀ s ∈ countableBasis X, (∃ g : H, g • x ∈ s) ↔
      0 < actionComponentKernel H μ x s :=
    (ae_ball_iff (countable_countableBasis X)).mpr fun s hs ↦
      ae_exists_smul_mem_iff_component_pos H (hb.isOpen hs)
  filter_upwards [h] with x hx
  ext y
  rw [mem_closure_iff, Measure.mem_support_iff_forall]
  constructor
  · intro hy s hs
    obtain ⟨t, ht, hyt, hts⟩ := hb.mem_nhds_iff.mp hs
    obtain ⟨_, hzt, g, rfl⟩ := hy t (hb.isOpen ht) hyt
    exact ((hx t ht).mp ⟨g, hzt⟩).trans_le (measure_mono hts)
  · intro hy s hs hys
    obtain ⟨t, ht, hyt, hts⟩ := hb.mem_nhds_iff.mp (hs.mem_nhds hys)
    obtain ⟨g, hg⟩ := (hx t ht).mpr (hy t ((hb.isOpen ht).mem_nhds hyt))
    exact ⟨g • x, hts hg, g, rfl⟩

end Orbit

variable {G : Type*} [Group G] [TopologicalSpace G] [SecondCountableTopology G]
  [MulAction G X] [ContinuousSMul G X]

/-- If every ergodic probability for this action is homogeneous, the orbit
closure conclusion holds almost everywhere for any finite invariant measure. -/
theorem ae_hasHomogeneousOrbitClosure_of_classification (U : Subgroup G)
    [SMulInvariantMeasure U X μ] (hclass : ∀ ν : Measure X, IsProbabilityMeasure ν →
      ErgodicSMul U X ν → ν.HasClosedHomogeneousOrbit U) :
    ∀ᵐ x ∂μ, HasHomogeneousOrbitClosure U x := by
  have : SecondCountableTopology U := inferInstanceAs (SecondCountableTopology (U : Set G))
  filter_upwards [ae_closure_orbit_eq_component_support U (μ := μ),
    ae_ergodicSMul_actionComponentKernel_of_continuousSMul (G := U) (μ := μ)] with x hx he
  exact hasHomogeneousOrbitClosure_of_support (hclass _ inferInstance he) hx

variable {u : ℝ → G} (hu : Continuous u) (hu0 : u 0 = 1)
  (hmul : ∀ s t, u (s + t) = u s * u t)
  [SMulInvariantMeasure (Subgroup.oneParameterRange u hu0 hmul) X μ]

omit [SecondCountableTopology X] in
include hu in
/-- For a finite invariant measure, the limiting average of a bounded continuous
observable is its mean on the starting point's ergodic component. -/
theorem ae_tendsto_timeAverage_component {f : X → ℝ} {M : ℝ}
    (hf : Continuous f) (hb : ∀ x, ‖f x‖ ≤ M) :
    ∀ᵐ x ∂μ, Tendsto (fun T ↦ timeAverage u f T x) atTop
      (𝓝 (∫ y, f y ∂actionComponentKernel (Subgroup.oneParameterRange u hu0 hmul) μ x)) := by
  let U := Subgroup.oneParameterRange u hu0 hmul
  have : SecondCountableTopology U := inferInstanceAs (SecondCountableTopology (U : Set G))
  let F := fun x ↦ ∫ y, f y ∂actionComponentKernel U μ x
  have hF : Measurable[aeSMulInvariants U μ] F :=
    (hf.stronglyMeasurable.integral_kernel (κ := actionComponentKernel U μ)).measurable
  suffices h : ∀ᵐ x ∂μ, Tendsto (fun n : ℕ ↦ timeAverage u f n x) atTop (𝓝 (F x)) from
    h.mono fun _ hx ↦ tendsto_timeAverage_of_natCast hu hf hb hx
  apply ae_of_ae_component
    (p := fun x b ↦ Tendsto (fun n : ℕ ↦ timeAverage u f n x) atTop (𝓝 b)) hF
  · exact measurableSet_tendsto_fun (f := fun n : ℕ ↦ timeAverage u f n)
      (fun n ↦ ((continuous_timeIntegral hu hf 0 n).div_const _).measurable)
      (hF.mono aeSMulInvariants_le le_rfl)
  filter_upwards [ae_ergodicSMul_actionComponentKernel_of_continuousSMul (G := U) (μ := μ)]
    with x hx
  exact ae_tendsto_timeAverage_natCast hu hu0 hmul hf hb

variable [LocallyCompactSpace X] [T2Space X]

include hu in
/-- Almost every point of an invariant measure is generic for its own component,
simultaneously for all compactly supported continuous tests. -/
theorem ae_isGeneric_component :
    ∀ᵐ x ∂μ, IsGeneric u (actionComponentKernel (Subgroup.oneParameterRange u hu0 hmul) μ x) x := by
  let U := Subgroup.oneParameterRange u hu0 hmul
  obtain ⟨D, hD, hd⟩ := TopologicalSpace.exists_countable_dense C(OnePoint X, ℝ)
  have h : ∀ᵐ x ∂μ, ∀ F ∈ D, Tendsto (fun T ↦ timeAverage u (fun y : X ↦ F y) T x)
      atTop (𝓝 (∫ y : X, F y ∂actionComponentKernel U μ x)) := by
    rw [ae_ball_iff hD]
    exact fun F _ ↦ ae_tendsto_timeAverage_component hu hu0 hmul
      (F.continuous.comp OnePoint.continuous_coe) (fun y ↦ F.norm_coe_le_norm y)
  exact h.mono fun _ hx ↦ isGeneric_of_dense hu hd hx

include hu in
/-- If every ergodic probability of the flow is homogeneous, almost every point
of any finite invariant measure equidistributes on its own orbit closure. -/
theorem ae_equidistributes_of_classification (hclass : ∀ ν : Measure X, IsProbabilityMeasure ν →
    ErgodicSMul (Subgroup.oneParameterRange u hu0 hmul) X ν →
    ν.HasClosedHomogeneousOrbit (Subgroup.oneParameterRange u hu0 hmul)) :
    ∀ᵐ x ∂μ, Equidistributes u x := by
  let U := Subgroup.oneParameterRange u hu0 hmul
  have : SecondCountableTopology U := inferInstanceAs (SecondCountableTopology (U : Set G))
  filter_upwards [ae_isGeneric_component (μ := μ) hu hu0 hmul,
    ae_closure_orbit_eq_component_support U (μ := μ),
    ae_ergodicSMul_actionComponentKernel_of_continuousSMul (G := U) (μ := μ)] with x hx hc he
  rw [show U = Subgroup.oneParameterRange u hu0 hmul from rfl, orbit_oneParameterRange] at hc
  exact hx.equidistributes_of_orbitClosure hu0 hmul hc (hclass _ inferInstance he)

end Ratner
