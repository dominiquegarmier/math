module

public import Math.Dynamics.Ergodic.Linearization.Null
import Math.Dynamics.Ergodic.Action.Recurrence
import Math.Dynamics.Ergodic.Action.ComponentUniqueness
import Math.Topology.Algebra.Group.DiscreteStabilizer
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.Topology.Metrizable.Urysohn
import TauCeti.Topology.MetricSpace.Polish.LocallyCompact

/-!
# Identifying the ergodic components of a weak limit

Assume measure classification for the given flow. Singular avoidance
bounds the dimension of each component from below, and support in the
initial orbit bounds it from above. Equality of dimensions identifies
the subgroup. Uniqueness of invariant probability identifies the measure.
-/

public section

open Set Filter Topology Metric MeasureTheory MulAction
open scoped ENNReal

namespace Ratner

variable {k d : ℕ} {G R X : Type*} [Group G] [TopologicalSpace G]
  [MulAction G X] [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X] [ContinuousSMul G X] {x : X} {u : ℝ → G}
  (h₀ : u 0 = 1) (hm : ∀ s t, u (s + t) = u s * u t)
  {η : Measure X} [IsProbabilityMeasure η]

/-- For an ergodic probability almost every forward tail is dense
in the support. Recurrence under the time-one map gives this property
even if the time-one map is not ergodic. -/
theorem ae_dense_forward_tails [ErgodicSMul (Subgroup.oneParameterRange u h₀ hm) X η] :
    ∀ᵐ y ∂η, ∀ T : ℝ, η.support ⊆ closure ((fun t ↦ u t • y) '' Ici T) := by
  let U := Subgroup.oneParameterRange u h₀ hm
  have hp : MeasurePreserving (u 1 • ·) η η :=
    measurePreserving_smul (⟨u 1, 1, rfl⟩ : U) η
  have he (n : ℕ) : u 1 ^ n = u n := by
    induction n with
    | zero => simp [h₀]
    | succ n ih => rw [pow_succ, ih, Nat.cast_succ, hm]
  filter_upwards [ErgodicSMul.ae_closure_orbit_eq_support U (μ := η),
    hp.conservative.ae_frequently_mem_inter MeasurableSet.univ] with y hd hr
  intro T
  rw [← hd, orbit_oneParameterRange]
  refine closure_minimal ?_ isClosed_closure
  rintro _ ⟨s, rfl⟩
  apply mem_closure_iff_nhds.mpr
  intro V hv
  have hv' := (continuous_const_smul (u s)).continuousAt hv
  obtain ⟨n, hn, ht⟩ := ((hr (mem_univ _) _ hv').and_eventually
    (tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (T - s)))).exists
  rw [smul_iterate, he] at hn
  exact ⟨_, hn.2, s + n, by rw [mem_Ici]; linarith, by simp [hm, mul_smul]⟩

variable [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
  [LocallyCompactSpace X] [T2Space X] [IsPretransitive G X] [DiscreteTopology (stabilizer G x)]
  [NormedRing R] [NormedAlgebra ℝ R] [FiniteDimensional ℝ R] {ρ : G →* Rˣ}
  (hρ : IsClosedEmbedding ρ) {M : Subgroup G} (hv : HasFiniteVolumeOrbit M x)
  (μ : Measure X) [IsProbabilityMeasure μ] [SMulInvariantMeasure M X μ]
  (hμ : μ (orbit M x)ᶜ = 0)

omit [LocallyCompactSpace X] in
include hρ hv hμ in
private theorem eq_of_ae_dimension [ErgodicSMul (Subgroup.oneParameterRange u h₀ hm) X η]
    (hh : η.HasClosedHomogeneousOrbit (Subgroup.oneParameterRange u h₀ hm))
    (ha : ∀ᵐ y ∂η, y ∈ orbit M x ∧ ∀ J : Subgroup G, HasFiniteVolumeOrbit J y →
      (∀ t, u t ∈ J) → HasDenseTails u J y →
      Module.finrank ℝ (linearTangent ρ M) ≤ Module.finrank ℝ (linearTangent ρ J)) :
    η = μ := by
  have hs : η.support ⊆ orbit M x :=
    Measure.support_subset_of_isClosed hv.orbit_closed (ha.mono fun _ hy ↦ hy.1)
  obtain ⟨y, ⟨hy, hdim⟩, hs', hd⟩ := (ha.and ((show ∀ᵐ y ∂η,
    y ∈ η.support from Measure.support_mem_ae).and
    (ae_dense_forward_tails h₀ hm))).exists
  obtain ⟨J, huJ, hj, hconn, he, hη, hp⟩ := hh.exists_orbit_eq_support hs'
  have hinv : SMulInvariantMeasure J X η :=
    ⟨fun j _ hS ↦ (hp j).measure_preimage hS.nullMeasurableSet⟩
  have hv' : HasFiniteVolumeOrbit J y :=
    ⟨hj, hconn, he.symm ▸ Measure.isClosed_support, η, inferInstance, hinv, hη⟩
  have hd' := hdim J hv' (fun t ↦ huJ (show u t ∈ Subgroup.oneParameterRange u h₀ hm from
    ⟨t, rfl⟩)) (fun T ↦ he.subset.trans (hd T))
  have : ConnectedSpace M := hv.connected
  have := discreteTopology_stabilizer_of_isPretransitive (G := G) x y
  have : SecondCountableTopology (stabilizer G y) :=
    inferInstanceAs (SecondCountableTopology (stabilizer G y : Set G))
  have : Countable (stabilizer G y) := countable_of_Lindelof_of_discrete
  have he' := orbit_eq_iff.mpr hy
  have heq := eq_of_orbit_subset_of_finrank_le hρ hj hv.closed
    ((he.subset.trans hs).trans he'.symm.subset) hd'
  subst J
  have : SecondCountableTopology M := inferInstanceAs (SecondCountableTopology (M : Set G))
  have : LocallyCompactSpace M := hv.closed.locallyCompactSpace
  have := discreteTopology_stabilizer_subgroup (y := x) M
  rw [he'] at hη
  exact invariant_probability_unique_of_orbit hη hμ

variable {v : R} (hc : Continuous u) (hu : IsPolynomialLine ρ u v d)
  (hM : ∀ t, u t ∈ M)
  (hmin : ∀ J : Subgroup G, HasFiniteVolumeOrbit J x → v ∈ linearTangent ρ J →
    Module.finrank ℝ (linearTangent ρ M) ≤ Module.finrank ℝ (linearTangent ρ J))
  (hclass : ∀ η : Measure X, IsProbabilityMeasure η →
    ErgodicSMul (Subgroup.oneParameterRange u h₀ hm) X η →
    η.HasClosedHomogeneousOrbit (Subgroup.oneParameterRange u h₀ hm))

include hρ hv hμ hc hu hM hmin hclass in
/-- Under measure classification, every probability limit of the
time averages is the homogeneous probability on a minimal subgroup orbit. -/
theorem weak_limit_eq_of_measure_classification {l : Filter ℝ} [l.NeBot] (hl : l ≤ atTop)
    {ν : ProbabilityMeasure X} (ht : Tendsto (timeAverageProbability (q := fun t ↦ u t • x)
      (hc.smul continuous_const)) l (𝓝 ν)) :
    (ν : Measure X) = μ := by
  have := TauCeti.polishSpace_of_weaklyLocallyCompactSpace X
  let U := Subgroup.oneParameterRange u h₀ hm
  have : SecondCountableTopology U := inferInstanceAs (SecondCountableTopology (U : Set G))
  have : SMulInvariantMeasure U X (ν : Measure X) := by
    constructor
    rintro ⟨_, t, rfl⟩ S hs
    exact (measurePreserving_of_tendsto_timeAverageProbability hc hm hl ht t).measure_preimage
      hs.nullMeasurableSet
  have hs : (ν : Measure X).support ⊆ orbit M x := by
    refine (support_subset_closure_range_of_tendsto hl ht).trans
      (closure_minimal ?_ hv.orbit_closed)
    rintro _ ⟨t, rfl⟩
    exact ⟨⟨_, hM t⟩, rfl⟩
  have ha : ∀ᵐ y ∂(ν : Measure X), y ∈ orbit M x :=
    Filter.mem_of_superset Measure.support_mem_ae hs
  have hd := ae_dimension_le_of_tendsto_timeAverageProbability hρ hu hc hl ht hmin
  exact eq_of_ae_of_ergodic_unique U (ha.and hd) fun η hη he hy ↦
    eq_of_ae_dimension h₀ hm hρ hv μ hμ (hclass η hη he) hy

variable (htight : ∀ ε : ℝ, 0 < ε → ∃ K : Set X, IsCompact K ∧
  ∀ᶠ T in atTop, timeAverageMeasure (fun t ↦ u t • x) T Kᶜ ≤ ENNReal.ofReal ε)

include hρ hv hμ hc hu hM hmin hclass htight in
/-- Tightness makes the weak limit an actual limit for every
bounded continuous test. -/
theorem tendsto_timeAverageProbability_of_measure_classification :
    Tendsto (timeAverageProbability (q := fun t ↦ u t • x) (hc.smul continuous_const))
      atTop (𝓝 ⟨μ, inferInstance⟩) := by
  exact tendsto_timeAverageProbability_of_unique_limit _ htight μ fun hl _ ht ↦
    weak_limit_eq_of_measure_classification h₀ hm hρ hv μ hμ hc hu hM hmin hclass hl ht

include hρ hc hu hclass htight in
/-- Measure classification and tightness imply equidistribution
for each polynomial line contained in a closed finite-volume orbit. -/
theorem equidistributes_of_measure_classification_of_tight
    (hvol : ∃ J : Subgroup G, HasFiniteVolumeOrbit J x ∧ ∀ t, u t ∈ J) :
    Equidistributes u x := by
  classical
  let P (k : ℕ) := ∃ J : Subgroup G, HasFiniteVolumeOrbit J x ∧
    (∀ t, u t ∈ J) ∧ Module.finrank ℝ (linearTangent ρ J) = k
  have hex : ∃ k, P k := by
    obtain ⟨J, hJ, h⟩ := hvol
    exact ⟨_, J, hJ, h, rfl⟩
  obtain ⟨M, hM, hmem, he⟩ := Nat.find_spec hex
  have hmin (J : Subgroup G) (hJ : HasFiniteVolumeOrbit J x) (hv : v ∈ linearTangent ρ J) :
      Module.finrank ℝ (linearTangent ρ M) ≤ Module.finrank ℝ (linearTangent ρ J) := by
    rw [he]
    exact Nat.find_min' hex ⟨J, hJ, (hu.mem_linearTangent_iff hρ hJ.closed).mp hv, rfl⟩
  obtain ⟨σ, hp, hi, hσ⟩ := hM.probability
  have ht := tendsto_timeAverageProbability_of_measure_classification
    h₀ hm hρ hM σ hσ hc hu hmem hmin hclass htight
  refine ⟨M, hM.closed, hM.connected, hmem, hM.orbit_closed, ?_, σ, hp, hσ,
    fun m ↦ measurePreserving_smul m σ, isGeneric_of_tendsto_timeAverageProbability hc ht⟩
  refine Subset.antisymm (closure_minimal ?_ hM.orbit_closed) ?_
  · rintro _ ⟨t, rfl⟩
    exact ⟨⟨_, hmem t⟩, rfl⟩
  obtain ⟨y, hy, hs⟩ := ((show ∀ᵐ y ∂σ, y ∈ orbit M x from hσ).and
    (show ∀ᵐ y ∂σ, y ∈ σ.support from Measure.support_mem_ae)).exists
  rw [← orbit_eq_iff.mpr hy]
  exact (Measure.orbit_subset_support hs).trans
    (support_subset_closure_range_of_tendsto le_rfl ht)

end Ratner
