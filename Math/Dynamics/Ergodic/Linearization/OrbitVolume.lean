module

public import Math.Dynamics.Ergodic.Normal.ClosedOrbit
public import Math.Dynamics.Ergodic.Normal.Finite
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Math.Dynamics.Ergodic.Nondivergence.Unimodular
import Math.Topology.Algebra.Group.DiscreteStabilizer
import Mathlib.Topology.Algebra.ProperAction.Basic

/-!
# Volume of orbit charts

For an invariant probability on an orbit with discrete stabilizer, the lift
that counts all representatives is a Haar measure. It is invariant under
both left and right translations.
-/

public section

open Set MeasureTheory MulAction Topology
open scoped ENNReal

namespace Ratner

variable {G X : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [SecondCountableTopology G] [T2Space G]
  [TopologicalSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
  [MulAction G X] [ContinuousSMul G X] {μ ν : Measure X} {y : X}
  [IsProbabilityMeasure μ] [SMulInvariantMeasure G X μ] [DiscreteTopology (stabilizer G y)]

section Lift

variable [MeasurableSpace G] [BorelSpace G] (a : OrbitLift G y μ)

/-- Counting all lifts of an invariant probability gives a Haar measure. -/
theorem OrbitLift.isHaarMeasure : a.measure.IsHaarMeasure := by
  have : SecondCountableTopology (stabilizer G y) :=
    inferInstanceAs (SecondCountableTopology (stabilizer G y : Set G))
  have : Countable (stabilizer G y) := countable_of_Lindelof_of_discrete
  have := a.isLocallyFiniteMeasure
  have := a.neZero
  have : a.measure.IsMulLeftInvariant :=
    ⟨fun g ↦ a.map_mul_left (measurePreserving_smul g μ)⟩
  exact {}

/-- The lift is also right invariant. -/
theorem OrbitLift.isMulRightInvariant : a.measure.IsMulRightInvariant := by
  have := a.isHaarMeasure
  let _ := borel (G ⧸ stabilizer G y)
  have : BorelSpace (G ⧸ stabilizer G y) := ⟨rfl⟩
  obtain ⟨m, hm, hm'⟩ := exists_quotient_probability_of_orbit a.full
  let x₀ : G ⧸ stabilizer G y := QuotientGroup.mk 1
  have := discreteTopology_stabilizer_quotient (stabilizer G y) x₀
  exact isMulRightInvariant_of_discrete_stabilizer a.measure m x₀

end Lift

/-- An injective compact chart has the same volume at any other point
of the same orbit where the chart is injective. -/
theorem measure_compact_chart_eq_of_mem_orbit (hy : μ (orbit G y)ᶜ = 0)
    {z : X} (hz : z ∈ orbit G y) {V : Set G} (hv : IsCompact V)
    (hi : InjOn (fun g : G ↦ g • y) V) (hj : InjOn (fun g : G ↦ g • z) V) :
    μ ((fun g : G ↦ g • y) '' V) = μ ((fun g : G ↦ g • z) '' V) := by
  let _ := borel G
  have : BorelSpace G := ⟨rfl⟩
  have : SecondCountableTopology (stabilizer G y) :=
    inferInstanceAs (SecondCountableTopology (stabilizer G y : Set G))
  have : Countable (stabilizer G y) := countable_of_Lindelof_of_discrete
  obtain ⟨σ, hσ, hs⟩ := exists_measurable_orbit_section G y
  let a : OrbitLift G y μ := ⟨σ, hσ, hs, hy⟩
  have := a.isMulRightInvariant
  have he (U : Set G) (hu : IsCompact U) (hinj : InjOn (fun g : G ↦ g • y) U) :
      a.measure U = μ ((fun g : G ↦ g • y) '' U) :=
    a.measure_eq_of_injOn hu.measurableSet
      (hu.image (continuous_id.smul continuous_const)).measurableSet hinj (fun _ _ ↦ Iff.rfl)
  obtain ⟨g, rfl⟩ := hz
  have hj' : InjOn (fun k : G ↦ k • y) ((· * g) '' V) := by
    rintro _ ⟨b, hb, rfl⟩ _ ⟨c, hc, rfl⟩ hh
    exact congrArg (· * g) (hj hb hc (by simpa only [mul_smul] using hh))
  have hh := he ((· * g) '' V) (hv.image (continuous_id.mul_const g)) hj'
  rw [image_image, image_mul_right, measure_preimage_mul_right, he V hv hi] at hh
  simpa only [mul_smul] using hh

/-- An orbit with discrete stabilizer carries at most one invariant probability. -/
theorem invariant_probability_unique_of_orbit [IsProbabilityMeasure ν]
    [SMulInvariantMeasure G X ν] (hμ : μ (orbit G y)ᶜ = 0) (hν : ν (orbit G y)ᶜ = 0) :
    μ = ν := by
  let _ := borel G
  have : BorelSpace G := ⟨rfl⟩
  have : SecondCountableTopology (stabilizer G y) :=
    inferInstanceAs (SecondCountableTopology (stabilizer G y : Set G))
  have : Countable (stabilizer G y) := countable_of_Lindelof_of_discrete
  obtain ⟨σ, hσ, hs⟩ := exists_measurable_orbit_section G y
  let a : OrbitLift G y μ := ⟨σ, hσ, hs, hμ⟩
  let b : OrbitLift G y ν := ⟨σ, hσ, hs, hν⟩
  have := a.isHaarMeasure
  have := b.isHaarMeasure
  have he := Measure.isMulLeftInvariant_eq_smul a.measure b.measure
  let c := a.measure.haarScalarFactor b.measure
  have hc : (c : ℝ≥0∞) = 1 := by
    have hh := a.measure_transversal
    rw [he, show a.transversal = b.transversal from rfl, smul_apply,
      b.measure_transversal, measure_univ, measure_univ] at hh
    simpa [c] using hh
  ext U hu
  have ha := a.measure_preimage_transversal 1 hu
  have hb := b.measure_preimage_transversal 1 hu
  rw [he, show a.transversal = b.transversal from rfl, smul_apply, hb] at ha
  simpa [← show c = a.measure.haarScalarFactor b.measure from rfl, hc] using ha.symm

end Ratner
