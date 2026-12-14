module

public import Math.Dynamics.Ergodic.Linearization.Displacement

/-!
# Separation of nearby orbit charts

When two small patches meet, the logarithm of the change of center
belongs to the tangent space. Distinct limiting displacements transverse
to the limiting tangent space therefore give disjoint patches.
-/

@[expose] public section

open Function Set Filter Topology NormedSpace Metric MeasureTheory MulAction
open scoped NNReal ENNReal

attribute [local instance] TauCeti.normedAlgebraRatOfReal
attribute [local instance 100] LieRing.ofAssociativeRing

namespace Ratner

variable {k : ℕ} {G R X ι : Type*} [Group G] [NormedRing R] [NormedAlgebra ℝ R]
  [FiniteDimensional ℝ R] {ρ : G →* Rˣ} {H : Subgroup G}
  {B : (Fin k → ℝ) →L[ℝ] R} {P : R →L[ℝ] (Fin k → ℝ)}
  [TopologicalSpace G] [MulAction G X] {x : X}

/-- A radius at which each frame of norm at most `N` has injective
patches. Intersecting patches have a tangent change of center. -/
def IsSeparationRadius (ρ : G →* Rˣ) (k : ℕ) (x : X) (N : ℝ≥0) (r : ℝ) : Prop :=
  ∃ U ∈ 𝓝 (1 : G), ∀ {H : Subgroup G} {B : (Fin k → ℝ) →L[ℝ] R}
      {P : R →L[ℝ] (Fin k → ℝ)}, IsTangentFrame ρ H B P → ‖B‖ ≤ N →
    (∀ b ∈ U, InjOn (fun g : G ↦ g • (b • x))
      ((fun v ↦ linearExp ρ (B v)) '' closedBall 0 r)) ∧
    (∀ b ∈ U, ∀ c ∈ U, ¬Disjoint (expPatch ρ B (b • x) (closedBall 0 r))
      (expPatch ρ B (c • x) (closedBall 0 r)) →
      log (ρ (b * c⁻¹)).val ∈ linearTangent ρ H)

variable (hρ : IsClosedEmbedding ρ) [IsTopologicalGroup G]

include hρ in
/-- For a fixed bound on the frame norm, the radii for separation
can be chosen independently of the subgroup. -/
theorem exists_separation_radius (k : ℕ) (x : X) [DiscreteTopology (stabilizer G x)]
    (N : ℝ≥0) : ∃ r : ℝ, 0 < r ∧ IsSeparationRadius ρ k x N r := by
  obtain ⟨W, hw, hi⟩ := exists_injOn_orbit (y := x) (1 : G)
  have hw' : {p : G × G | p.1 * p.2 ∈ W} ∈ 𝓝 (1, 1) :=
    continuous_mul.continuousAt (by simpa using hw)
  obtain ⟨V, hv, U, hu, hvu⟩ := mem_nhds_prod_iff.mp hw'
  obtain ⟨s, hs, hs'⟩ := nhds_basis_closedBall.mem_iff.mp (eventually_linearExp_mem hρ hv)
  obtain ⟨t, ht, ht'⟩ := nhds_basis_closedBall.mem_iff.mp
    (eventually_logProduct_mem_linearTangent R)
  let r := min s t / (N + 1 : ℝ)
  have hr : 0 < r := div_pos (lt_min hs ht) (by positivity)
  have hr' : (N : ℝ) * r ≤ min s t :=
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hr.le).trans
      ((le_div_iff₀' (by positivity : 0 < (N + 1 : ℝ))).mp le_rfl)
  refine ⟨r, hr, U, hu, ?_⟩
  intro H B P h hb
  have hb' {z : Fin k → ℝ} (hz : z ∈ closedBall 0 r) : ‖B z‖ ≤ min s t :=
    (B.le_of_opNorm_le hb z).trans
      ((mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hz) N.coe_nonneg).trans hr')
  have hm {z : Fin k → ℝ} (hz : z ∈ closedBall 0 r) {a} (ha : a ∈ U) :
      linearExp ρ (B z) * a ∈ W :=
    hvu (show (linearExp ρ (B z), a) ∈ V ×ˢ U from
      ⟨hs' (mem_closedBall_zero_iff.mpr ((hb' hz).trans (min_le_left ..))) _
        (h.map_exp hρ z), ha⟩)
  constructor
  · rintro b hb _ ⟨z, hz, rfl⟩ _ ⟨w, hw, rfl⟩ he
    exact mul_right_cancel (hi (hm hz hb) (hm hw hb)
      (by simpa only [mul_smul] using he))
  intro b hb c hc hd
  obtain ⟨_, ⟨z, hz, rfl⟩, w, hw, he⟩ := not_disjoint_iff.mp hd
  have he' : linearExp ρ (B w) * c = linearExp ρ (B z) * b :=
    hi (hm hw hc) (hm hz hb) (by simpa only [mul_smul] using he)
  have hbc : b * c⁻¹ = (linearExp ρ (B z))⁻¹ * linearExp ρ (B w) := by
    rw [← mul_inv_eq_iff_eq_mul] at he'
    rw [← he']
    group
  have ht'' : (B (-z), B w) ∈ closedBall (0 : R × R) t := by
    rw [mem_closedBall_zero_iff, Prod.norm_def]
    exact max_le (by simpa using (hb' hz).trans (min_le_right ..))
      ((hb' hw).trans (min_le_right ..))
  rw [hbc, ← h.exp_neg hρ, map_mul, h.map_exp hρ, h.map_exp hρ, Units.val_mul,
    TauCeti.expUnit_coe, TauCeti.expUnit_coe]
  exact ht' ht'' _ (hρ.isClosedMap _ h.closed) (h.mem _) (h.mem _)

/-- Projection along a frame to the kernel of its coordinate map. -/
noncomputable def transverseProjection (B : (Fin k → ℝ) →L[ℝ] R)
    (P : R →L[ℝ] (Fin k → ℝ)) : R →L[ℝ] R := ContinuousLinearMap.id ℝ R - B.comp P

omit [IsTopologicalGroup G] in
theorem IsTangentFrame.transverseProjection_eq_zero_iff (h : IsTangentFrame ρ H B P) (v : R) :
    transverseProjection B P v = 0 ↔ v ∈ linearTangent ρ H := by
  change v - B (P v) = 0 ↔ _
  rw [sub_eq_zero]
  exact ⟨fun hv ↦ hv.symm ▸ h.mem (P v), fun hv ↦ (h.right_inv hv).symm⟩

variable {l : Filter ι} {F : ι → (Fin k → ℝ) →L[ℝ] R} {L : ι → Subgroup G}
  {N : ℝ≥0} {r : ℝ} (hs : IsSeparationRadius ρ k x N r)
  (hf : ∀ i, IsTangentFrame ρ (L i) (F i) P) (hn : ∀ᶠ i in l, ‖F i‖ ≤ N)
  {a : ι → ℝ} {f g : ι → G} {u v : R}

include hρ hs hf hn in
/-- Distinct transverse displacements give disjoint patches for all
sufficiently large indices. -/
theorem IsSeparationRadius.eventually_disjoint (ht : Tendsto F l (𝓝 B))
    (hu : HasDisplacement ρ l a f u) (hv : HasDisplacement ρ l a g v)
    (hne : transverseProjection B P u ≠ transverseProjection B P v) :
    ∀ᶠ i in l, Disjoint (expPatch ρ (F i) (f i • x) (closedBall 0 r))
      (expPatch ρ (F i) (g i • x) (closedBall 0 r)) := by
  obtain ⟨U, hU, h⟩ := hs
  by_contra hh
  have hh' : ∃ᶠ i in l, ¬ Disjoint (expPatch ρ (F i) (f i • x) (closedBall 0 r))
      (expPatch ρ (F i) (g i • x) (closedBall 0 r)) := not_eventually.mp hh
  have hd := (hu.mul hρ (hv.inv hρ)).log hρ.continuous
  have hp := (P.continuous.tendsto _).comp hd
  have ht' := (show Continuous (fun p : ((Fin k → ℝ) →L[ℝ] R) × (Fin k → ℝ) ↦
    p.1 p.2) from continuous_fst.clm_apply continuous_snd).continuousAt.tendsto.comp
      (ht.prodMk_nhds hp)
  have he : B (P (u + -v)) = u + -v := by
    apply tendsto_nhds_unique_of_frequently_eq ht' hd
    refine (hh'.and_eventually ((hn.and (hu.tendsto hU)).and (hv.tendsto hU))).mono ?_
    rintro i ⟨hd', ⟨⟨hn', hf'⟩, hg'⟩⟩
    exact (hf i).right_inv ((linearTangent ρ (L i)).smul_mem (a i)
      ((h (hf i) hn').2 _ hf' _ hg' hd'))
  apply hne
  have hz : transverseProjection B P (u + -v) = 0 :=
    sub_eq_zero.mpr he.symm
  rwa [map_add, map_neg, ← sub_eq_add_neg, sub_eq_zero] at hz

variable [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] [T2Space X]
  [ContinuousSMul G X] [DiscreteTopology (stabilizer G x)]
  {μ : ι → Measure X} [∀ i, IsProbabilityMeasure (μ i)] [∀ i, SMulInvariantMeasure (L i) X (μ i)]
  (hμ : ∀ i, μ i (orbit (L i) x)ᶜ = 0)

include hρ hs hf hn hμ in
/-- For nearby centers in the same subgroup orbit the two patches
eventually have equal mass. -/
theorem IsSeparationRadius.eventually_measure_eq (ht : Tendsto f l (𝓝 1))
    (ho : ∀ᶠ i in l, f i • x ∈ orbit (L i) x) :
    ∀ᶠ i in l, μ i (expPatch ρ (F i) x (closedBall 0 r)) =
      μ i (expPatch ρ (F i) (f i • x) (closedBall 0 r)) := by
  obtain ⟨U, hU, h⟩ := hs
  filter_upwards [hn, ht hU, ho] with i hn' hi ho'
  have : SecondCountableTopology (L i) :=
    inferInstanceAs (SecondCountableTopology (L i : Set G))
  have : LocallyCompactSpace (L i) := (hf i).closed.locallyCompactSpace
  have := discreteTopology_stabilizer_subgroup (y := x) (L i)
  let W := (fun z ↦ (⟨linearExp ρ (F i z), (hf i).exp_mem hρ z⟩ : L i)) '' closedBall 0 r
  have hw : IsCompact W :=
    (isCompact_closedBall _ _).image (((hf i).continuous_exp hρ).subtype_mk _)
  have hj (b : G) (hb : b ∈ U) : InjOn (fun g : L i ↦ g • (b • x)) W := by
    rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩ he
    exact Subtype.ext ((h (hf i) hn').1 b hb ⟨u, hu, rfl⟩ ⟨v, hv, rfl⟩ he)
  have hj' := hj 1 (mem_of_mem_nhds hU)
  rw [one_smul] at hj'
  have he := measure_compact_chart_eq_of_mem_orbit (hμ i) ho' hw hj' (hj _ hi)
  unfold W at he
  rw [image_image, image_image] at he
  exact he

omit [TopologicalSpace X] [BorelSpace X] [T2Space X] in
/-- A probability cannot contain arbitrary finite families of disjoint
sets with a common positive lower mass bound. -/
theorem finite_range_of_eventually_disjoint [l.NeBot] {Z Y : Type*} (D : Z → Y)
    (A : ι → Z → Set X) (ha : ∀ i z, MeasurableSet (A i z)) {c : ℝ≥0∞} (hc : 0 < c)
    (hm : ∀ z, ∀ᶠ i in l, c ≤ μ i (A i z))
    (hd : ∀ z w, D z ≠ D w → ∀ᶠ i in l, Disjoint (A i z) (A i w)) :
    (range D).Finite := by
  by_contra hi
  obtain ⟨n, hn⟩ := ENNReal.exists_nat_gt (ENNReal.div_ne_top ENNReal.one_ne_top hc.ne')
  have hn' := (ENNReal.div_lt_iff (.inl hc.ne') (.inr ENNReal.one_ne_top)).mp hn
  let e := Set.Infinite.natEmbedding _ hi
  choose z hz using fun j : Fin n ↦ (e j.val).property
  have he {j k : Fin n} (hne : j ≠ k) : D (z j) ≠ D (z k) := by
    rw [hz, hz]
    exact fun h ↦ hne (Fin.ext (e.injective (Subtype.ext h)))
  have hm' : ∀ᶠ i in l, ∀ j, c ≤ μ i (A i (z j)) := eventually_all.mpr fun j ↦ hm _
  have hd' : ∀ᶠ i in l, Pairwise (Disjoint on fun j ↦ A i (z j)) := by
    simp only [Pairwise, Function.onFun]
    refine eventually_all.mpr fun j ↦ eventually_all.mpr fun k ↦ ?_
    by_cases h : j = k
    · exact Eventually.of_forall fun _ hne ↦ (hne h).elim
    exact (hd _ _ (he h)).mono fun _ hi _ ↦ hi
  obtain ⟨i, hm'', hd''⟩ := (hm'.and hd').exists
  apply hn'.not_ge
  calc
    (n : ℝ≥0∞) * c = ∑ _ : Fin n, c := by simp
    _ ≤ ∑ j : Fin n, μ i (A i (z j)) := Finset.sum_le_sum (fun j _ ↦ hm'' j)
    _ = μ i (⋃ j : Fin n, A i (z j)) := by
      rw [measure_iUnion hd'' (fun _ ↦ ha _ _), tsum_fintype]
    _ ≤ 1 := prob_le_one

include hρ hs hf hn hμ in
/-- Uniform positive chart mass allows only finitely many distinct
transverse displacements of orbit points converging to the center. -/
theorem IsSeparationRadius.finite_displacements [l.NeBot] (ht : Tendsto F l (𝓝 B))
    {c : ℝ≥0∞} (hc : 0 < c)
    (hp : ∀ᶠ i in l, c ≤ μ i (expPatch ρ (F i) x (closedBall 0 r)))
    {Z : Type*} (D : Z → R) (b : Z → ι → G)
    (hd : ∀ z, HasDisplacement ρ l a (b z) (D z))
    (ho : ∀ z, ∀ᶠ i in l, b z i • x ∈ orbit (L i) x) :
    (range (fun z ↦ transverseProjection B P (D z))).Finite := by
  refine finite_range_of_eventually_disjoint (μ := μ) _
    (fun i z ↦ expPatch ρ (F i) (b z i • x) (closedBall 0 r))
    (fun i _ ↦ ((hf i).isCompact_expPatch hρ (isCompact_closedBall _ _)).measurableSet)
    hc ?_ (fun z w ↦ hs.eventually_disjoint hρ hf hn ht (hd z) (hd w))
  intro z
  filter_upwards [hp, hs.eventually_measure_eq hρ hf hn hμ (hd z).tendsto (ho z)]
    with i hi he
  rwa [← he]

end Ratner
