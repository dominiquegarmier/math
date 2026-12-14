module

public import Math.Dynamics.Ergodic.Horocycle.MeasureClassification
public import Math.Dynamics.Ergodic.Horocycle.PeriodicAvoidance
public import Math.Dynamics.Ergodic.TimeAverageLimit
import Math.Dynamics.Ergodic.Action.ComponentUniqueness
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.Topology.Metrizable.Urysohn
import TauCeti.Topology.MetricSpace.Polish.LocallyCompact

/-!
# Orbit closure and equidistribution of every real horocycle

Every weak limit of the averages along a nonperiodic horocycle gives zero
mass to points of bounded period. Hence almost every ergodic component
of the limit is the ambient probability. Nondivergence then implies weak
convergence to that probability, whose support is the whole space.
-/

public section

open Filter MeasureTheory Set Matrix.SpecialLinearGroup
open scoped Topology MatrixGroups

namespace Ratner.Horocycle

variable {X : Type*} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
  [MulAction SL(2, ℝ) X] [ContinuousSMul SL(2, ℝ) X]
  [MulAction.IsPretransitive SL(2, ℝ) X] [MeasurableSpace X] [BorelSpace X]
  [∀ y : X, DiscreteTopology (MulAction.stabilizer SL(2, ℝ) y)]
  {x : X} {ν : ProbabilityMeasure X}

/-- Every weak limit along a nonperiodic orbit gives zero mass to the set of
all periodic points. -/
theorem ae_no_period_of_tendsto_timeAverageProbability
    (hx : ¬ ∃ p : ℝ, 0 < p ∧ upper p • x = x)
    {l : Filter ℝ} [l.NeBot] (hl : l ≤ atTop)
    (h : Tendsto (timeAverageProbability (q := fun t ↦ upper t • x)
      (continuous_upper.smul continuous_const)) l (𝓝 ν)) [HasOuterApproxClosed X] :
    ∀ᵐ y ∂(ν : Measure X), ¬ ∃ p : ℝ, 0 < p ∧ upper p • y = y := by
  have he (n : ℕ) : (ν : Measure X) {y | ∃ p : ℝ, 0 < p ∧ p ≤ n ∧ upper p • y = y} = 0 := by
    apply measure_zero_of_tendsto_of_avoidance hl h
    intro ε hε
    obtain ⟨V, ho, hV, hsmall⟩ :=
      exists_open_timeAverageMeasure_le_of_bounded_periods (X := X) n hε
    refine ⟨V, ho, ?_, hsmall x hx⟩
    rintro y ⟨p, hp, hpn, he⟩
    exact hV y p hp hpn he
  filter_upwards [ae_all_iff.mpr fun n ↦ measure_eq_zero_iff_ae_notMem.mp (he n)]
    with y hy
  rintro ⟨p, hp, hpy⟩
  obtain ⟨n, hn⟩ := exists_nat_ge p
  exact hy n ⟨p, hp, hn, hpy⟩

variable [SecondCountableTopology X] (μ : Measure X) [IsProbabilityMeasure μ]
  [SMulInvariantMeasure SL(2, ℝ) X μ]

/-- The time averages of every nonperiodic point converge weakly to the
invariant probability of the whole space. -/
theorem tendsto_timeAverageProbability_of_no_period
    (hx : ¬ ∃ p : ℝ, 0 < p ∧ upper p • x = x) :
    Tendsto (timeAverageProbability (q := fun t ↦ upper t • x)
      (continuous_upper.smul continuous_const)) atTop (𝓝 ⟨μ, inferInstance⟩) := by
  have := TauCeti.polishSpace_of_weaklyLocallyCompactSpace X
  apply tendsto_timeAverageProbability_of_unique_limit
  · intro ε hε
    obtain ⟨K, hk, h⟩ := exists_compact_timeAverageMeasure_compl_le μ hε
    exact ⟨K, hk, h x hx⟩
  intro l _ hl ν h
  have hi : SMulInvariantMeasure upperSubgroup X (ν : Measure X) := by
    constructor
    rintro ⟨_, t, rfl⟩ S hs
    exact (measurePreserving_of_tendsto_timeAverageProbability continuous_upper
      (transvection_add _) hl h t).measure_preimage hs.nullMeasurableSet
  have : SecondCountableTopology upperSubgroup :=
    inferInstanceAs (SecondCountableTopology (upperSubgroup : Set SL(2, ℝ)))
  exact eq_of_ae_of_ergodic_unique upperSubgroup
    (ae_no_period_of_tendsto_timeAverageProbability hx hl h)
    (fun η _ _ hfree ↦ eq_of_ae_no_period μ hfree)

/-- The forward trajectory of every nonperiodic point has the ambient
distribution against compactly supported continuous tests. -/
theorem isGeneric_of_no_period (hx : ¬ ∃ p : ℝ, 0 < p ∧ upper p • x = x) :
    IsGeneric upper μ x :=
  isGeneric_of_tendsto_timeAverageProbability continuous_upper
    (tendsto_timeAverageProbability_of_no_period μ hx)

include μ

/-- Every nonperiodic horocycle is dense. -/
theorem closure_range_eq_univ_of_no_period (hx : ¬ ∃ p : ℝ, 0 < p ∧ upper p • x = x) :
    closure (range (fun t ↦ upper t • x)) = univ := by
  have hs : μ.support ⊆ closure (range (fun t ↦ upper t • x)) :=
    support_subset_closure_range_of_tendsto le_rfl
      (tendsto_timeAverageProbability_of_no_period μ hx)
  rw [support_eq_univ_of_isPretransitive μ SL(2, ℝ)] at hs
  exact eq_univ_of_univ_subset hs

/-- **Equidistribution of real horocycles.** Every starting point is generic
for the homogeneous probability on its orbit closure. -/
theorem ratner_equidistribution (x : X) : Equidistributes upper x := by
  by_cases hp : ∃ p : ℝ, 0 < p ∧ upper p • x = x
  · obtain ⟨p, hp, hx⟩ := hp
    exact equidistributes_of_return continuous_upper (transvection_coeff_zero _)
      (transvection_add _) hp hx
  have := connectedSpace_sl2
  apply (isGeneric_of_no_period μ hp).equidistributes_of_orbitClosure
    (transvection_coeff_zero _) (transvection_add _)
  · rw [closure_range_eq_univ_of_no_period μ hp, support_eq_univ_of_isPretransitive μ SL(2, ℝ)]
  exact hasClosedHomogeneousOrbit_of_isPretransitive
    (fun g : SL(2, ℝ) ↦ measurePreserving_smul g μ) _

/-- **Orbit closure of real horocycles.** Each orbit closure is a closed
homogeneous orbit of finite volume. -/
theorem ratner_orbit_closure (x : X) : HasHomogeneousOrbitClosure upperSubgroup x :=
  (ratner_equidistribution μ x).hasHomogeneousOrbitClosure
    (transvection_coeff_zero _) (transvection_add _)

end Ratner.Horocycle
