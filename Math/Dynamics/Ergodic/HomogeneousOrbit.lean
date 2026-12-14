module

public import Math.Dynamics.Ergodic.HomogeneousMeasure
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Homogeneous orbit closures and equidistribution

The orbit and time average conclusions of §4.2 of the Tau Ceti roadmap make sense
for any continuous group action. For an ergodic probability, homogeneity gives
the orbit closure conclusion at almost every point.
-/

@[expose] public section

open MeasureTheory MulAction Set Filter
open scoped Topology

namespace Subgroup

variable {G : Type*} [Group G] (u : ℝ → G) (hu0 : u 0 = 1)
  (hmul : ∀ s t, u (s + t) = u s * u t)

/-- The subgroup traced out by a one-parameter group, before taking its closure. -/
def oneParameterRange : Subgroup G where
  carrier := range u
  one_mem' := ⟨0, hu0⟩
  mul_mem' := by
    rintro _ _ ⟨s, rfl⟩ ⟨t, rfl⟩
    exact ⟨s + t, hmul s t⟩
  inv_mem' := by
    rintro _ ⟨t, rfl⟩
    exact ⟨-t, eq_inv_of_mul_eq_one_left (by rw [← hmul, neg_add_cancel, hu0])⟩

end Subgroup

namespace Ratner

variable {G X : Type*} [Group G] [TopologicalSpace G] [TopologicalSpace X]
  [MeasurableSpace X] [MulAction G X]

/-- The orbit closure is a single orbit of a closed connected group that contains
the acting subgroup. This orbit carries an invariant probability. -/
def HasHomogeneousOrbitClosure (U : Subgroup G) (x : X) : Prop :=
  ∃ L : Subgroup G, U ≤ L ∧ IsClosed (L : Set G) ∧ ConnectedSpace L ∧
    closure (orbit U x) = orbit L x ∧
    ∃ ν : Measure X, IsProbabilityMeasure ν ∧ ν (orbit L x)ᶜ = 0 ∧
      ∀ l : L, MeasurePreserving (fun y : X ↦ l • y) ν ν

/-- The trajectory is dense in a closed homogeneous orbit, and its time averages
converge to the integrals for an invariant probability on this orbit. -/
def Equidistributes (u : ℝ → G) (x : X) : Prop :=
  ∃ L : Subgroup G, IsClosed (L : Set G) ∧ ConnectedSpace L ∧
    (∀ t, u t ∈ L) ∧ IsClosed (orbit L x) ∧
    closure (range (fun t : ℝ ↦ u t • x)) = orbit L x ∧
    ∃ ν : Measure X, IsProbabilityMeasure ν ∧ ν (orbit L x)ᶜ = 0 ∧
      (∀ l : L, MeasurePreserving (fun y : X ↦ l • y) ν ν) ∧
      ∀ f : X → ℝ, Continuous f → HasCompactSupport f →
        Tendsto (fun T : ℝ ↦ (∫ t in (0 : ℝ)..T, f (u t • x)) / T)
          atTop (𝓝 (∫ y, f y ∂ν))

omit [TopologicalSpace G] [TopologicalSpace X] [MeasurableSpace X] in
/-- The orbit of the image subgroup is the range of the trajectory. -/
theorem orbit_oneParameterRange (u : ℝ → G) (hu0 : u 0 = 1)
    (hmul : ∀ s t, u (s + t) = u s * u t) (x : X) :
    orbit (Subgroup.oneParameterRange u hu0 hmul) x = range (fun t ↦ u t • x) := by
  ext y
  constructor
  · rintro ⟨⟨g, t, rfl⟩, rfl⟩
    exact ⟨t, rfl⟩
  · rintro ⟨t, rfl⟩
    exact ⟨⟨u t, t, rfl⟩, rfl⟩

/-- Equidistribution gives the orbit closure conclusion for the image subgroup. -/
theorem Equidistributes.hasHomogeneousOrbitClosure {u : ℝ → G} {x : X}
    (h : Equidistributes u x) (hu0 : u 0 = 1) (hmul : ∀ s t, u (s + t) = u s * u t) :
    HasHomogeneousOrbitClosure (Subgroup.oneParameterRange u hu0 hmul) x := by
  obtain ⟨L, hc, hconn, hU, -, he, ν, hν, hs, hi, -⟩ := h
  refine ⟨L, ?_, hc, hconn, ?_, ν, hν, hs, hi⟩
  · rintro _ ⟨t, rfl⟩
    exact hU t
  · rwa [orbit_oneParameterRange]

/-- If the measure is homogeneous, any point of the support can serve as the
base point. The orbit through that point equals the entire support. -/
theorem _root_.MeasureTheory.Measure.HasClosedHomogeneousOrbit.exists_orbit_eq_support
    [BorelSpace X] [ContinuousSMul G X] {U : Subgroup G} {μ : Measure X}
    (h : μ.HasClosedHomogeneousOrbit U) {x : X} (hx : x ∈ μ.support) :
    ∃ L : Subgroup G, U ≤ L ∧ IsClosed (L : Set G) ∧ ConnectedSpace L ∧
      orbit L x = μ.support ∧ μ (orbit L x)ᶜ = 0 ∧
      ∀ l : L, MeasurePreserving (fun y : X ↦ l • y) μ μ := by
  obtain ⟨L, y, hUL, hc, hconn, hclosed, hμ, hp⟩ := h
  have : SMulInvariantMeasure L X μ :=
    ⟨fun l _ hs ↦ (hp l).measure_preimage hs.nullMeasurableSet⟩
  have hs := Measure.support_subset_of_isClosed hclosed (μ := μ) hμ
  have he : orbit L x = orbit L y := orbit_eq_iff.mpr (hs hx)
  have heq : orbit L x = μ.support :=
    Set.Subset.antisymm (Measure.orbit_subset_support hx) (he.symm ▸ hs)
  exact ⟨L, hUL, hc, hconn, heq, he.symm ▸ hμ, hp⟩

/-- A point with dense orbit in the support of a homogeneous probability
has a homogeneous orbit closure. -/
theorem hasHomogeneousOrbitClosure_of_support [BorelSpace X] [ContinuousSMul G X]
    {U : Subgroup G} {μ : Measure X} [IsProbabilityMeasure μ] (h : μ.HasClosedHomogeneousOrbit U)
    {x : X} (hx : closure (orbit U x) = μ.support) : HasHomogeneousOrbitClosure U x := by
  have hxs : x ∈ μ.support := hx ▸ subset_closure (mem_orbit_self (M := U) x)
  obtain ⟨L, hUL, hc, hconn, heq, hμ, hp⟩ := h.exists_orbit_eq_support hxs
  exact ⟨L, hUL, hc, hconn, hx.trans heq.symm, μ, inferInstance, hμ, hp⟩

/-- Under measure classification, almost every point of an ergodic probability
has a homogeneous orbit closure. This does not yet treat exceptional trajectories. -/
theorem ae_hasHomogeneousOrbitClosure [BorelSpace X] [SecondCountableTopology X]
    [ContinuousSMul G X] {U : Subgroup G} {μ : Measure X} [IsProbabilityMeasure μ]
    [ErgodicSMul U X μ] (h : μ.HasClosedHomogeneousOrbit U) :
    ∀ᵐ x ∂μ, HasHomogeneousOrbitClosure U x := by
  exact (ErgodicSMul.ae_closure_orbit_eq_support U (μ := μ)).mono fun _ hx ↦
    hasHomogeneousOrbitClosure_of_support h hx

end Ratner
