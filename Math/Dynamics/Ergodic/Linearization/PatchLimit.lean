module

public import Math.Dynamics.Ergodic.Linearization.Rank
public import Math.Dynamics.Ergodic.Linearization.Vague
public import Math.Dynamics.Ergodic.HomogeneousMeasure
import Math.Dynamics.Ergodic.Action.ConnectedOrbit
import Mathlib.Probability.ConditionalProbability
import Mathlib.Topology.Metrizable.Urysohn

/-!
# Limits of subgroup orbits with bounded chart volume

A lower bound for the mass of each fixed coordinate ball survives
a vague limit. The connected stabilizer of the limit has precisely
the limiting tangent space. Its orbit through the limit point carries
an invariant probability.
-/

public section

open Set Filter Topology Metric MeasureTheory MulAction
open scoped NNReal ENNReal

attribute [local instance] TauCeti.normedAlgebraRatOfReal
attribute [local instance 100] LieRing.ofAssociativeRing

namespace Ratner

variable {k : ℕ} {G R X ι : Type*} [Group G] [NormedRing R] [NormedAlgebra ℝ R]
  [FiniteDimensional ℝ R] {ρ : G →* Rˣ} {H : Subgroup G}
  [TopologicalSpace G] (hρ : IsClosedEmbedding ρ)
  {l : Filter ι} {F : ι → (Fin k → ℝ) →L[ℝ] R} {B : (Fin k → ℝ) →L[ℝ] R}

include hρ in
/-- Exponentiation is continuous along the tangent space of any
closed subgroup. -/
theorem continuous_linearExp_of_mem {Z : Type*} [TopologicalSpace Z]
    {f : Z → R} (hf : Continuous f) (hH : IsClosed (H : Set G))
    (hm : ∀ z, f z ∈ linearTangent ρ H) : Continuous (fun z ↦ linearExp ρ (f z)) := by
  rw [hρ.isEmbedding.continuous_iff]
  simp only [Function.comp_def, fun z ↦ (linearExp_mem hρ hH (hm z)).2]
  exact TauCeti.continuous_expUnit.comp hf

include hρ in
/-- Exponentials of a convergent family of tangent vectors converge
to the exponential of the limiting vector. -/
theorem tendsto_linearExp {f : ι → R} {b : R} (ht : Tendsto f l (𝓝 b))
    (hm : ∀ᶠ i in l, f i ∈ linearTangent ρ ⊤) (hb : b ∈ linearTangent ρ ⊤) :
    Tendsto (fun i ↦ linearExp ρ (f i)) l (𝓝 (linearExp ρ b)) := by
  have ho : IsClosed ((⊤ : Subgroup G) : Set G) := isClosed_univ
  rw [hρ.isInducing.tendsto_nhds_iff, (linearExp_mem hρ ho hb).2]
  refine ((TauCeti.continuous_expUnit.tendsto _).comp ht).congr' ?_
  filter_upwards [hm] with i hi
  exact (linearExp_mem hρ ho hi).2.symm

variable [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X] {y : ι → X} {x : X}

include hρ in
/-- Exponential patches over a compact parameter set eventually lie
in every open neighborhood of the limiting patch. -/
theorem eventually_expPatch_subset (ht : Tendsto F l (𝓝 B)) (hy : Tendsto y l (𝓝 x))
    (hm : ∀ i z, F i z ∈ linearTangent ρ ⊤) (hb : ∀ z, B z ∈ linearTangent ρ ⊤)
    {A : Set (Fin k → ℝ)} (ha : IsCompact A) {U : Set X} (hu : IsOpen U)
    (hs : expPatch ρ B x A ⊆ U) : ∀ᶠ i in l, expPatch ρ (F i) (y i) A ⊆ U := by
  let S := {D : (Fin k → ℝ) →L[ℝ] R | ∀ z, D z ∈ linearTangent ρ ⊤}
  let b : S := ⟨B, hb⟩
  let f : ι → S := fun i ↦ ⟨F i, hm i⟩
  let P (p : (S × X) × (Fin k → ℝ)) := linearExp ρ (p.1.1.val p.2) • p.1.2
  have hp : Continuous P := by
    refine (continuous_linearExp_of_mem hρ
      (f := fun p : (S × X) × (Fin k → ℝ) ↦ p.1.1.val p.2)
      ((continuous_subtypeVal.comp continuous_fst.fst).clm_apply continuous_snd)
      (H := ⊤) isClosed_univ (fun p ↦ p.1.1.property p.2)).smul continuous_fst.snd
  have hsub : {(b, x)} ×ˢ A ⊆ P ⁻¹' U := by
    rintro ⟨p, z⟩ ⟨h, hz⟩
    obtain rfl := mem_singleton_iff.mp h
    exact hs ⟨_, hz, rfl⟩
  obtain ⟨V, W, hv, _, h1, haw, hvw⟩ :=
    generalized_tube_lemma isCompact_singleton ha (hu.preimage hp) hsub
  have hf : Tendsto f l (𝓝 b) := tendsto_subtype_rng.mpr ht
  filter_upwards [(hf.prodMk_nhds hy) (hv.mem_nhds (h1 rfl))] with i hi
  exact image_subset_iff.mpr fun z hz ↦
    hvw (show ((f i, y i), z) ∈ V ×ˢ W from ⟨hi, haw hz⟩)

variable [MeasurableSpace X] [BorelSpace X] [T2Space X] [LocallyCompactSpace X]
  [SecondCountableTopology X] {μ : ι → Measure X} {ν : Measure X} [IsFiniteMeasure ν]
  [l.NeBot] (hv : HasVagueLimit μ l ν) [IsTopologicalGroup G] [SecondCountableTopology G]

include hρ hv in
/-- Each limiting tangent direction lies in the connected stabilizer
of the vague limit. -/
theorem HasVagueLimit.mem_linearTangent (ht : Tendsto F l (𝓝 B))
    (hm : ∀ i z, F i z ∈ linearTangent ρ ⊤)
    (hp : ∀ z, ∀ᶠ i in l, MeasurePreserving (linearExp ρ (F i z) • ·) (μ i) (μ i))
    (z : Fin k → ℝ) : B z ∈ linearTangent ρ (ν.connectedSmulStabilizer G) := by
  have htop : IsClosed ((⊤ : Subgroup G) : Set G) := isClosed_univ
  have ht' (w) : Tendsto (fun i ↦ F i w) l (𝓝 (B w)) :=
    (continuous_id.clm_apply continuous_const).continuousAt.tendsto.comp ht
  have hb (w) : B w ∈ linearTangent ρ ⊤ :=
    (linearTangent ρ ⊤).isClosed_of_finiteDimensional.mem_of_tendsto
      (ht' w) (Eventually.of_forall (fun i ↦ hm i w))
  let f (w) := linearExp ρ (B w)
  have hf : Continuous f := continuous_linearExp_of_mem hρ B.continuous htop hb
  have hc : IsPreconnected (range f) := isPreconnected_range hf
  have h0 : (1 : G) ∈ range f := ⟨0, by simp [f, linearExp_zero hρ]⟩
  have hs : range f ⊆ (ν.connectedSmulStabilizer G : Set G) := by
    rw [Measure.connectedSmulStabilizer, Subgroup.coe_ambientConnectedComponentOfOne]
    apply hc.subset_connectedComponentIn h0
    rintro _ ⟨w, rfl⟩
    exact hv.measurePreserving (tendsto_linearExp hρ (ht' w)
      (Eventually.of_forall (fun i ↦ hm i w)) (hb w)) (hp w)
  have hH : IsClosed (ν.connectedSmulStabilizer G : Set G) :=
    Subgroup.isClosed_ambientConnectedComponentOfOne (ν.isClosed_smulStabilizer G)
  apply (mem_linearTangent_iff hρ hH).mpr
  intro t
  rw [← map_smul]
  exact ⟨_, hs (mem_range_self (t • z)), (linearExp_mem hρ htop (hb (t • z))).2⟩

omit [TopologicalSpace G] [TopologicalSpace X] [T2Space X] [IsTopologicalGroup G]
    [ContinuousSMul G X] [BorelSpace X] [LocallyCompactSpace X] [SecondCountableTopology X]
    [SecondCountableTopology G] in
/-- Restrict an invariant finite measure to a positive orbit and
normalize the result. -/
theorem exists_invariant_probability_on_orbit [MeasurableConstSMul G X]
    [SMulInvariantMeasure G X ν] (ho : MeasurableSet (orbit G x))
    (hp : 0 < ν (orbit G x)) :
    ∃ σ : Measure X, IsProbabilityMeasure σ ∧ SMulInvariantMeasure G X σ ∧
      σ (orbit G x)ᶜ = 0 := by
  refine ⟨ProbabilityTheory.cond ν (orbit G x),
    ProbabilityTheory.cond_isProbabilityMeasure hp.ne', ?_, ?_⟩
  · constructor
    intro g U hu
    have he : (g • ·) ⁻¹' orbit G x = orbit G x := by
      ext y
      constructor
      · rintro ⟨k, hk⟩
        change k • x = g • y at hk
        exact ⟨g⁻¹ * k, by change (g⁻¹ * k) • x = y; rw [mul_smul, hk, inv_smul_smul]⟩
      rintro ⟨k, rfl⟩
      exact ⟨g * k, mul_smul ..⟩
    have hm := (measurePreserving_smul g ν).restrict_preimage ho
    rw [he] at hm
    exact (hm.smul_measure (ν (orbit G x))⁻¹).measure_preimage hu.nullMeasurableSet
  rw [ProbabilityTheory.cond_apply ho, inter_compl_self, measure_empty, mul_zero]

/-- A closed orbit of a connected closed subgroup carrying an
invariant probability. -/
structure HasFiniteVolumeOrbit (H : Subgroup G) (x : X) : Prop where
  closed : IsClosed (H : Set G)
  connected : ConnectedSpace H
  orbit_closed : IsClosed (orbit H x)
  probability : ∃ σ : Measure X, IsProbabilityMeasure σ ∧ SMulInvariantMeasure H X σ ∧
    σ (orbit H x)ᶜ = 0

variable [LocallyCompactSpace G] [T2Space G] [IsPretransitive G X]
  [DiscreteTopology (stabilizer G x)]

include hρ hv in
/-- With lower bounds on the masses of all fixed coordinate balls,
the connected stabilizer has the limiting tangent space and a closed
orbit of finite volume through the limiting point. -/
theorem HasVagueLimit.hasFiniteVolumeOrbit (ht : Tendsto F l (𝓝 B))
    (hy : Tendsto y l (𝓝 x)) (hm : ∀ i z, F i z ∈ linearTangent ρ ⊤)
    (hp : ∀ z, ∀ᶠ i in l, MeasurePreserving (linearExp ρ (F i z) • ·) (μ i) (μ i))
    (hl : ∀ r : ℝ, 0 < r → ∃ c : ℝ≥0∞, 0 < c ∧ ∀ᶠ i in l,
      c ≤ μ i (expPatch ρ (F i) (y i) (closedBall 0 r))) :
    HasFiniteVolumeOrbit (ν.connectedSmulStabilizer G) x ∧
      LinearMap.range B.toLinearMap = linearTangent ρ (ν.connectedSmulStabilizer G) := by
  let H := ν.connectedSmulStabilizer G
  have hH : IsClosed (H : Set G) :=
    Subgroup.isClosed_ambientConnectedComponentOfOne (ν.isClosed_smulStabilizer G)
  have hb (z) : B z ∈ linearTangent ρ H := hv.mem_linearTangent hρ ht hm hp z
  have hpos (r : ℝ) (hr : 0 < r) : 0 < ν (expPatch ρ B x (closedBall 0 r)) := by
    have hc : Continuous (fun z ↦ linearExp ρ (B z) • x) :=
      (continuous_linearExp_of_mem hρ B.continuous hH hb).smul continuous_const
    obtain ⟨c, hc', hc''⟩ := hl r hr
    refine hc'.trans_le (hv.le_measure_of_eventually_subset
      ((isCompact_closedBall _ _).image hc) hc'' ?_)
    exact fun _ ho hs ↦ eventually_expPatch_subset hρ ht hy hm
      (fun z ↦ linearTangent_mono ρ le_top (hb z)) (isCompact_closedBall _ _) ho hs
  have h₁ : 0 < ν (orbit H x) := by
    refine (hpos 1 zero_lt_one).trans_le (measure_mono ?_)
    rintro _ ⟨z, _, rfl⟩
    exact ⟨⟨_, (linearExp_mem hρ hH (hb z)).1⟩, rfl⟩
  obtain ⟨σ, hσ, hi, hσ'⟩ := exists_invariant_probability_on_orbit
    (measurableSet_orbit_of_isClosed hH x) h₁
  exact ⟨⟨hH, inferInstance, isClosed_orbit_of_invariant_probability hH hσ', σ, hσ, hi, hσ'⟩,
    range_eq_linearTangent_of_expPatch_pos hρ hH hb hpos⟩

include hρ in
/-- Limits of tangent frames with uniformly positive chart masses
come from closed orbits of finite volume. -/
theorem exists_finiteVolumeOrbit_of_limit (ht : Tendsto F l (𝓝 B))
    (hy : Tendsto y l (𝓝 x)) (hm : ∀ i z, F i z ∈ linearTangent ρ ⊤)
    (μ : ι → Measure X) [∀ i, IsProbabilityMeasure (μ i)]
    (hp : ∀ z, ∀ᶠ i in l, MeasurePreserving (linearExp ρ (F i z) • ·) (μ i) (μ i))
    (hl : ∀ r : ℝ, 0 < r → ∃ c : ℝ≥0∞, 0 < c ∧ ∀ᶠ i in l,
      c ≤ μ i (expPatch ρ (F i) (y i) (closedBall 0 r))) :
    ∃ H : Subgroup G, HasFiniteVolumeOrbit H x ∧
      LinearMap.range B.toLinearMap = linearTangent ρ H := by
  obtain ⟨l', ν, hn, hle, hf, hv⟩ := exists_vague_limit μ l
  refine ⟨ν.connectedSmulStabilizer G, hv.hasFiniteVolumeOrbit hρ
    (ht.mono_left hle) (hy.mono_left hle) hm (fun z ↦ (hp z).filter_mono hle) ?_⟩
  intro r hr
  obtain ⟨c, hc, hb⟩ := hl r hr
  exact ⟨c, hc, hb.filter_mono hle⟩

include hρ in
/-- A bound for the determinants of conjugation prevents loss of
mass from every fixed chart in a convergent family of frames. -/
theorem exists_finiteVolumeOrbit_of_bounded_frameChange
    {H : Subgroup G} {x₀ : X} [DiscreteTopology (stabilizer G x₀)]
    {D : (Fin k → ℝ) →L[ℝ] R} {P : R →L[ℝ] (Fin k → ℝ)}
    (h : IsTangentFrame ρ H D P) (hH : HasFiniteVolumeOrbit H x₀)
    {g : ι → G} (hy : Tendsto (fun i ↦ g i • x₀) l (𝓝 x))
    (ht : Tendsto F l (𝓝 B)) {Q : ι → R →L[ℝ] (Fin k → ℝ)}
    (hf : ∀ i, IsTangentFrame ρ (H.map (MulAut.conj (g i)).toMonoidHom) (F i) (Q i))
    {N : ℝ≥0} (hN : ∀ᶠ i in l, ‖F i‖ ≤ N ∧ ‖Q i‖ ≤ N ∧
      |(frameChange ρ D (g i) (Q i)).det| ≤ N) :
    ∃ H : Subgroup G, HasFiniteVolumeOrbit H x ∧
      LinearMap.range B.toLinearMap = linearTangent ρ H := by
  obtain ⟨σ, hσ, hi, hσ'⟩ := hH.probability
  let m (i : ι) := σ.map (g i • ·)
  have hprob (i : ι) : IsProbabilityMeasure (m i) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_const_smul _).aemeasurable).mpr hσ
  refine exists_finiteVolumeOrbit_of_limit hρ ht hy
    (fun i z ↦ linearTangent_mono ρ le_top ((hf i).mem z)) m ?_ ?_
  · intro z
    refine Eventually.of_forall fun i ↦ ?_
    have := smulInvariantMeasure_map_conj (μ := σ) (H := H) (g i)
    exact measurePreserving_smul
      (⟨_, (hf i).exp_mem hρ z⟩ : H.map (MulAut.conj (g i)).toMonoidHom) (m i)
  intro r hr
  obtain ⟨c, hc, hbound⟩ := h.exists_local_expPatch_bound hρ hσ' x N hr
  refine ⟨c / (N + 1 : ℝ≥0∞), ENNReal.div_pos hc.ne' (by finiteness), ?_⟩
  filter_upwards [hN, hy.eventually hbound] with i hi hb
  rw [ENNReal.div_le_iff (by positivity) (by finiteness), mul_comm]
  refine (hb (g i) rfl (hf i) hi.1 hi.2.1).trans (mul_le_mul_left ?_ _)
  exact (ENNReal.ofReal_le_coe.mpr hi.2.2).trans le_self_add

end Ratner
