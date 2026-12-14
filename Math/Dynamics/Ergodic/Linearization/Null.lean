module

public import Math.Dynamics.Ergodic.Linearization.Avoidance
public import Math.Dynamics.Ergodic.Linearization.Countable
public import Math.Dynamics.Ergodic.TimeAverageLimit
import Math.Dynamics.Ergodic.Normal.OrbitSection
import Mathlib.Topology.Metrizable.Urysohn

/-!
# Singular avoidance for weak limits

A weak limit of the time averages gives zero mass to points with
a dense line on a smaller closed orbit of finite volume. First pass
from compact sets of lifts to all lifts. Then use countability of the
possible subgroups at the fixed base point.
-/

public section

open Set Filter Topology Metric MeasureTheory MulAction
open scoped NNReal ENNReal

namespace Ratner

variable {k d : ℕ} {G R X : Type*} [Group G] [NormedRing R] [NormedAlgebra ℝ R]
  [FiniteDimensional ℝ R] {ρ : G →* Rˣ} {H : Subgroup G}
  [TopologicalSpace G] [IsTopologicalGroup G] [MulAction G X] {x : X}
  [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] [T2Space X]
  [ContinuousSMul G X] [DiscreteTopology (stabilizer G x)] [LocallyCompactSpace X]
  [SecondCountableTopology X] [IsPretransitive G X]

omit [LocallyCompactSpace X] [SecondCountableTopology X] [IsPretransitive G X] in
/-- A Borel set of lifts has null image if each compact subset
has null image. The stabilizer must be discrete. -/
theorem measure_image_smul_eq_zero_of_compact [MeasurableSpace G] [BorelSpace G]
    {ν : Measure X} [IsFiniteMeasure ν] {S : Set G} (hs : MeasurableSet S)
    (h : ∀ K : Set G, IsCompact K → K ⊆ S → ν ((fun g : G ↦ g • x) '' K) = 0) :
    ν ((fun g : G ↦ g • x) '' S) = 0 := by
  have : SecondCountableTopology (stabilizer G x) :=
    inferInstanceAs (SecondCountableTopology (stabilizer G x : Set G))
  have : Countable (stabilizer G x) := countable_of_Lindelof_of_discrete
  obtain ⟨σ, hσ, he⟩ := exists_measurable_orbit_section G x
  let f (γ : stabilizer G x) (y : X) := σ y * γ.val
  have hf (γ) : Measurable (f γ) := hσ.mul_const _
  let A (γ) := orbit G x ∩ (f γ ⁻¹' S)
  have hsub : (fun g : G ↦ g • x) '' S ⊆ ⋃ γ, A γ := by
    rintro y ⟨g, hg, rfl⟩
    have hy := he _ (mem_orbit x g)
    have hγ : (σ (g • x))⁻¹ * g ∈ stabilizer G x := by
      rw [mem_stabilizer_iff, mul_smul, inv_smul_eq_iff, hy]
    refine mem_iUnion.mpr ⟨⟨_, hγ⟩, mem_orbit x g, ?_⟩
    change σ (g • x) * ((σ (g • x))⁻¹ * g) ∈ S
    rwa [mul_inv_cancel_left]
  refine measure_mono_null hsub (measure_iUnion_null fun γ ↦ ?_)
  let μ := ν.restrict (orbit G x)
  have ha : ν (A γ) = μ.map (f γ) S := by
    rw [Measure.map_apply (hf γ) hs, Measure.restrict_apply (hs.preimage (hf γ)), inter_comm]
  rw [ha, hs.measure_eq_iSup_isCompact]
  apply nonpos_iff_eq_zero.mp
  refine iSup_le fun K ↦ iSup_le fun hK ↦ iSup_le fun hk ↦ ?_
  rw [Measure.map_apply (hf γ) hk.measurableSet]
  unfold μ
  rw [Measure.restrict_apply (hk.measurableSet.preimage (hf γ))]
  refine (measure_mono ?_).trans_eq (h K hk hK)
  rintro y ⟨hy, hy'⟩
  refine ⟨_, hy, ?_⟩
  change (σ y * γ.val) • x = y
  rw [mul_smul, mem_stabilizer_iff.mp γ.property, he y hy']

variable {u : ℝ → G} {v : R} (hρ : IsClosedEmbedding ρ)
  (hu : IsPolynomialLine ρ u v d) (hc : Continuous u)
  {l : Filter ℝ} [l.NeBot] (hl : l ≤ atTop) {ν : ProbabilityMeasure X}
  (ht : Tendsto (timeAverageProbability (q := fun t ↦ u t • x)
    (hc.smul continuous_const)) l (𝓝 ν))
  (hmin : ∀ J : Subgroup G, HasFiniteVolumeOrbit J x → v ∈ linearTangent ρ J →
    k ≤ Module.finrank ℝ (linearTangent ρ J))

omit [IsPretransitive G X] in
include hl in
private theorem measure_denseLifts_image_eq_zero_of_avoidance
    (hv : HasFiniteVolumeOrbit H x)
    {a : ℝ → G} (ha : Continuous a)
    (ht : Tendsto (timeAverageProbability (q := fun t ↦ a t • x)
      (ha.smul continuous_const)) l (𝓝 ν))
    (hw : ∀ K : Set G, IsCompact K → K ⊆ denseLifts u H x → ∀ ε : ℝ, 0 < ε →
      ∃ U : Set X, IsOpen U ∧ (fun g : G ↦ g • x) '' K ⊆ U ∧
        ∀ᶠ T in atTop, volume {t ∈ Icc 0 T | a t • x ∈ U} ≤ ENNReal.ofReal (ε * T)) :
    (ν : Measure X) ((fun g : G ↦ g • x) '' denseLifts u H x) = 0 := by
  let _ := borel G
  have : BorelSpace G := ⟨rfl⟩
  apply measure_image_smul_eq_zero_of_compact (measurableSet_denseLifts u hv.closed x)
  intro K hk hK
  apply measure_zero_of_tendsto_of_avoidance hl ht
  intro ε hε
  obtain ⟨U, ho, hs, hb⟩ := hw K hk hK ε hε
  refine ⟨U, ho, hs, ?_⟩
  filter_upwards [hb, eventually_gt_atTop (0 : ℝ)] with T hb' hT
  have hp : Continuous (fun t ↦ a t • x) := ha.smul continuous_const
  rw [timeAverageMeasure, Measure.map_apply hp.measurable ho.measurableSet,
    ProbabilityTheory.cond_apply measurableSet_Ioc, Real.volume_Ioc, sub_zero,
    ENNReal.inv_mul_le_iff (ENNReal.ofReal_pos.mpr hT).ne' ENNReal.ofReal_ne_top,
    ← ENNReal.ofReal_mul hT.le, mul_comm T]
  apply (measure_mono _).trans hb'
  exact fun _ h ↦ ⟨Ioc_subset_Icc_self h.1, h.2⟩

omit [SecondCountableTopology X] in
include hρ hu in
private theorem ae_dimension_le_of_null_lifts
    (hz : ∀ H : Subgroup G, HasFiniteVolumeOrbit H x →
      Module.finrank ℝ (linearTangent ρ H) < k →
      (ν : Measure X) ((fun g : G ↦ g • x) '' denseLifts u H x) = 0) :
    ∀ᵐ y ∂(ν : Measure X), ∀ J : Subgroup G, HasFiniteVolumeOrbit J y →
      (∀ t, u t ∈ J) → HasDenseTails u J y →
        k ≤ Module.finrank ℝ (linearTangent ρ J) := by
  let S := {H : Subgroup G | HasFiniteVolumeOrbit H x ∧ HasDensePolynomialLine ρ H x}
  have hs : S.Countable := countable_subgroups_of_dense_polynomial_line hρ
  have h₀ : ∀ᵐ y ∂(ν : Measure X), ∀ H ∈ S,
      Module.finrank ℝ (linearTangent ρ H) < k →
      y ∉ (fun g : G ↦ g • x) '' denseLifts u H x := by
    rw [ae_ball_iff hs]
    intro H hH
    by_cases hd : Module.finrank ℝ (linearTangent ρ H) < k
    · have hz := hz H hH.1 hd
      exact (show ∀ᵐ y ∂(ν : Measure X),
          y ∉ (fun g : G ↦ g • x) '' denseLifts u H x from
        ae_iff.mpr (by simp only [not_not]; exact hz)).mono fun _ hy _ ↦ hy
    exact Eventually.of_forall fun _ hh ↦ (hd hh).elim
  filter_upwards [h₀] with y hy
  intro J hJ hmem htail
  obtain ⟨g, rfl⟩ := exists_smul_eq G x y
  let H := J.map (MulAut.conj g⁻¹).toMonoidHom
  have hH : HasFiniteVolumeOrbit H x := by
    simpa only [inv_smul_smul] using hJ.conjugate g⁻¹
  have hg : g ∈ denseLifts u H x := mem_denseLifts_of_conjugate hmem htail
  have hs' : H ∈ S := ⟨hH, hu.hasDensePolynomialLine hρ hH.closed hg⟩
  by_contra! hd
  exact hy H hs' ((finrank_linearTangent_map_conj hρ hJ.closed g⁻¹).trans_lt hd)
    ⟨g, hg, rfl⟩

include hρ hu hl ht hmin in
/-- A weak limit assigns mass zero to the image of all dense lifts
of one subgroup below the minimal dimension. -/
theorem measure_denseLifts_image_eq_zero (hv : HasFiniteVolumeOrbit H x)
    (hd : Module.finrank ℝ (linearTangent ρ H) < k) :
    (ν : Measure X) ((fun g : G ↦ g • x) '' denseLifts u H x) = 0 := by
  refine measure_denseLifts_image_eq_zero_of_avoidance hl hv hc ht ?_
  intro K hk hK ε hε
  obtain ⟨U, ho, hs, hb⟩ := exists_open_avoidance_of_compact_denseLifts hρ hu hv
    (fun J hJ hv' ↦ hd.trans_le (hmin J hJ hv')) rfl hk hK hε
  exact ⟨U, ho, hs, (eventually_gt_atTop _).mono hb⟩

include hρ hu hl ht hmin in
/-- **Singular avoidance.** At almost every point of a weak limit,
each finite-volume subgroup orbit in which the line has dense forward
tails has dimension at least the minimum at the starting point. -/
theorem ae_dimension_le_of_tendsto_timeAverageProbability :
    ∀ᵐ y ∂(ν : Measure X), ∀ J : Subgroup G, HasFiniteVolumeOrbit J y →
      (∀ t, u t ∈ J) → HasDenseTails u J y →
        k ≤ Module.finrank ℝ (linearTangent ρ J) := by
  exact ae_dimension_le_of_null_lifts hρ hu
    fun _ ↦ measure_denseLifts_image_eq_zero hρ hu hc hl ht hmin

include hρ hu hl in
/-- A polynomial path that spans the adjoint representation avoids all
orbits below the minimum for normalized subgroups. The dense line can
be any polynomial one-parameter subgroup with nonzero generator. -/
theorem ae_dimension_le_of_tendsto_sweep
    (hne : v ≠ 0) {A : Subgroup G} {a : ℝ → G} {e : ℕ}
    (ha : IsAdjointSweep ρ A a e)
    (ht : Tendsto (timeAverageProbability (q := fun t ↦ a t • x)
      (ha.continuous.smul continuous_const)) l (𝓝 ν))
    (hsmin : ∀ J : Subgroup G, HasFiniteVolumeOrbit J x → v ∈ linearTangent ρ J →
      A ≤ Subgroup.normalizer (J : Set G) → k ≤ Module.finrank ℝ (linearTangent ρ J)) :
    ∀ᵐ y ∂(ν : Measure X), ∀ J : Subgroup G, HasFiniteVolumeOrbit J y →
      (∀ t, u t ∈ J) → HasDenseTails u J y →
        k ≤ Module.finrank ℝ (linearTangent ρ J) := by
  refine ae_dimension_le_of_null_lifts hρ hu fun H hv hd ↦
    measure_denseLifts_image_eq_zero_of_avoidance hl hv ha.continuous ht ?_
  intro K hk hK ε hε
  exact exists_open_sweep_avoidance_of_compact_denseLifts hρ hu hv ha
    (fun J hJ hv' hN ↦ hd.trans_le (hsmin J hJ hv' hN)) rfl hk hK hne hε

end Ratner
