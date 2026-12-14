module

public import Math.Dynamics.Ergodic.Nondivergence.Conjugation
public import Math.Dynamics.Ergodic.Nondivergence.PolynomialConjugation
import Math.Topology.Algebra.Group.DiscreteStabilizer

/-!
# Uniform nondivergence for unipotent flows on linear homogeneous spaces

The time a unipotent trajectory spends outside a compact set can be made
arbitrarily small as a proportion of any interval on which the trajectory
meets a fixed compact set. The result requires finite volume and discrete
stabilizers. The matrix representation must be a closed embedding.
-/

public section

open Set Filter Topology MeasureTheory
open scoped ENNReal Matrix.Norms.Operator

namespace Ratner

variable {ι G X : Type*} [Fintype ι] [DecidableEq ι]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  {ρ : G →* Matrix.GeneralLinearGroup ι ℝ} {ε : ℝ}

/-- For any action with discrete stabilizers, a visit to a given thick part
bounds the time spent in a sufficiently thin part. The bound works for all
unipotent flows in a fixed closed representation. -/
theorem exists_volume_thinPart_bound_of_discrete_stabilizers (hρ : IsClosedEmbedding ρ)
    {V : Set G} (hV : V ∈ 𝓝 1) (hε : 0 < ε) :
    ∃ W : Set G, IsOpen W ∧ 1 ∈ W ∧ ∀ {X : Type*} [MulAction G X],
      (∀ y : X, DiscreteTopology (MulAction.stabilizer G y)) →
      ∀ (y : X) (u : ℝ → G), Continuous u → u 0 = 1 →
      (∀ s t, u (s + t) = u s * u t) →
      (∀ t, IsNilpotent ((ρ (u t) : Matrix ι ι ℝ) - 1)) →
      ∀ {a b : ℝ}, a < b → (∃ s ∈ Icc a b, u s • y ∉ thinPart X V) →
      volume {t ∈ Icc a b | u t • y ∈ thinPart X W} ≤ ENNReal.ofReal (ε * (b - a)) := by
  cases isEmpty_or_nonempty ι with
  | inl hi =>
    refine ⟨univ, isOpen_univ, mem_univ _, ?_⟩
    intro X inst hdis y u hu hu0 hm hn a b hab hh
    have he : thinPart X (univ : Set G) = ∅ := by
      apply eq_empty_of_forall_notMem
      rintro _ ⟨g, _, hne, _⟩
      exact hne (hρ.injective (Subsingleton.elim _ _))
    simp [he]
  | inr hi =>
    obtain ⟨W, ho, h1, h⟩ := exists_volume_thinPart_bound_of_polynomial_conjugation
      hρ (2 * (Fintype.card ι - 1)) hV hε
    refine ⟨W, ho, h1, ?_⟩
    intro X inst hdis y u hu hu0 hm hn
    exact h hdis y u fun z ℓ ↦
      (isPolynomialPath_conjLinear hρ.continuous hu hu0 hm hn z).apply_matrix_linear ℓ

variable [SecondCountableTopology G] [LocallyCompactSpace G]
  [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
  [MulAction G X] [ContinuousSMul G X] [MulAction.IsPretransitive G X]

omit [T2Space G] in
/-- A compact subset of a transitive space with discrete stabilizers
is disjoint from some thin part. -/
theorem exists_thickPart_of_isCompact (x : X)
    [DiscreteTopology (MulAction.stabilizer G x)] {S : Set X} (hS : IsCompact S) :
    ∃ V : Set G, IsOpen V ∧ 1 ∈ V ∧ ∀ y ∈ S, y ∉ thinPart X V := by
  obtain ⟨K, hk, hK⟩ := exists_compact_smul_cover (G := G) x hS
  have hd : IsDiscrete (MulAction.stabilizer G x : Set G) :=
    isDiscrete_iff_discreteTopology.mpr inferInstance
  obtain ⟨U, hu, hU⟩ := isDiscrete_iff_forall_mem_exists_isOpen.mp hd 1
    (MulAction.stabilizer G x).one_mem
  have h1 : (1 : G) ∈ U := (show (1 : G) ∈ U ∩ MulAction.stabilizer G x by simp [hU]).1
  obtain ⟨V, hv, h1v, h⟩ := exists_small_conjugates hk hu h1
  refine ⟨V, hv, h1v, ?_⟩
  intro y hy
  obtain ⟨g, hg, rfl⟩ := hK hy
  rintro ⟨a, ha, hne, hfix⟩
  have hmem : g⁻¹ * a * g ∈ U ∩ (MulAction.stabilizer G x : Set G) := by
    refine ⟨h g hg a ha, ?_⟩
    change (g⁻¹ * a * g) • x = x
    rw [mul_smul, mul_smul, hfix, inv_smul_smul]
  rw [hU, mem_singleton_iff] at hmem
  apply hne
  simpa [mul_assoc] using congrArg (fun z ↦ g * z * g⁻¹) hmem

variable [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  (μ : Measure X) [IsProbabilityMeasure μ] [SMulInvariantMeasure G X μ]
  (hρ : IsClosedEmbedding ρ) (x : X) [DiscreteTopology (MulAction.stabilizer G x)]

include μ hρ x

/-- Uniform nondivergence for all unipotent flows on a transitive space
of finite volume with discrete stabilizers. A single compact set controls
every interval on which a trajectory meets the given compact set. -/
theorem exists_compact_volume_bound_of_discrete_stabilizer
    {S : Set X} (hS : IsCompact S) (hε : 0 < ε) :
    ∃ K : Set X, IsCompact K ∧ ∀ (y : X) (u : ℝ → G),
      Continuous u → u 0 = 1 → (∀ s t, u (s + t) = u s * u t) →
      (∀ t, IsNilpotent ((ρ (u t) : Matrix ι ι ℝ) - 1)) →
      ∀ {a b : ℝ}, a < b → (∃ s ∈ Icc a b, u s • y ∈ S) →
      volume {t ∈ Icc a b | u t • y ∉ K} ≤ ENNReal.ofReal (ε * (b - a)) := by
  obtain ⟨V, hv, h1v, hV⟩ := exists_thickPart_of_isCompact (G := G) x hS
  obtain ⟨W, hw, h1w, h⟩ :=
    exists_volume_thinPart_bound_of_discrete_stabilizers hρ (hv.mem_nhds h1v) hε
  refine ⟨(thinPart X W)ᶜ, isCompact_compl_thinPart_of_discrete_stabilizer μ x hw h1w, ?_⟩
  rintro y u hu h0 hm hn a b hab ⟨s, hs, hmem⟩
  simpa only [mem_compl_iff, not_not] using
    h (discreteTopology_stabilizer_of_isPretransitive (G := G) x) y u hu h0 hm hn hab
      ⟨s, hs, hV _ hmem⟩

/-- The time average measures are uniformly tight for every positive time,
every starting point in a compact set and every unipotent flow. -/
theorem exists_compact_timeAverageMeasure_bound_of_discrete_stabilizer
    {S : Set X} (hS : IsCompact S) (hε : 0 < ε) :
    ∃ K : Set X, IsCompact K ∧ ∀ y ∈ S, ∀ u : ℝ → G, Continuous u → u 0 = 1 →
      (∀ s t, u (s + t) = u s * u t) →
      (∀ t, IsNilpotent ((ρ (u t) : Matrix ι ι ℝ) - 1)) →
      ∀ T : ℝ, 0 < T →
      timeAverageMeasure (fun t ↦ u t • y) T Kᶜ ≤ ENNReal.ofReal ε := by
  obtain ⟨K, hk, hh⟩ :=
    exists_compact_volume_bound_of_discrete_stabilizer μ hρ x hS hε
  refine ⟨K, hk, ?_⟩
  intro y hy u hc h0 hm hn T ht
  have hv := hh y u hc h0 hm hn ht ⟨0, left_mem_Icc.mpr ht.le, by simpa [h0] using hy⟩
  rw [sub_zero] at hv
  have hp : Continuous (fun t ↦ u t • y) := hc.smul continuous_const
  rw [timeAverageMeasure, Measure.map_apply hp.measurable hk.measurableSet.compl,
    ProbabilityTheory.cond_apply measurableSet_Ioc, Real.volume_Ioc, sub_zero,
    ENNReal.inv_mul_le_iff (ENNReal.ofReal_pos.mpr ht).ne' ENNReal.ofReal_ne_top,
    ← ENNReal.ofReal_mul ht.le, mul_comm T]
  apply (measure_mono _).trans hv
  exact fun _ h ↦ ⟨Ioc_subset_Icc_self h.1, h.2⟩

/-- The tightness hypothesis for weak limits of a single unipotent trajectory. -/
theorem eventually_timeAverageMeasure_bound_of_unipotent (u : ℝ → G) (hu : Continuous u)
    (h0 : u 0 = 1) (hm : ∀ s t, u (s + t) = u s * u t)
    (hn : ∀ t, IsNilpotent ((ρ (u t) : Matrix ι ι ℝ) - 1)) (y : X) :
    ∀ ε : ℝ, 0 < ε → ∃ K : Set X, IsCompact K ∧
      ∀ᶠ T in atTop, timeAverageMeasure (fun t ↦ u t • y) T Kᶜ ≤ ENNReal.ofReal ε := by
  intro ε hε
  obtain ⟨K, hk, hh⟩ :=
    exists_compact_timeAverageMeasure_bound_of_discrete_stabilizer μ hρ x
      (isCompact_singleton (x := y)) hε
  exact ⟨K, hk, (eventually_gt_atTop 0).mono (hh y (mem_singleton _) u hu h0 hm hn)⟩

end Ratner
