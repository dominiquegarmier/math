module

public import Math.Dynamics.Ergodic.Linearization.DenseLifts
public import Math.Dynamics.Ergodic.Linearization.Incidence
public import Math.Dynamics.Ergodic.Linearization.Visit
import Mathlib.Topology.Algebra.Group.OpenMapping
import Mathlib.Topology.Baire.LocallyCompactRegular

/-!
# Avoidance of compact sets of singular lifts

No subgroup of the chosen dimension carries a finite-volume orbit
through the starting point and contains the flow. Near a compact set
of regular lifts for that dimension, small determinant coordinates
identify a single translated tangent space. Polynomial estimates
then bound the time spent in the neighborhood.
-/

public section

open Set Filter Topology Metric MeasureTheory MulAction
open scoped NNReal ENNReal

namespace Ratner

private theorem uniform_threshold {Y : Type*} [TopologicalSpace Y] {K : Set Y}
    (hk : IsCompact K) (p : Y → ℝ → Prop)
    (hp : ∀ g ∈ K, ∃ η : ℝ, 0 < η ∧ ∀ᶠ a in 𝓝 g, p a η)
    (hm : ∀ a s t, s ≤ t → p a t → p a s) :
    ∃ η : ℝ, 0 < η ∧ ∀ g ∈ K, ∀ᶠ a in 𝓝 g, p a η := by
  let S := {z : Y × ℝ | p z.1 z.2}
  have he : K ×ˢ {(0 : ℝ)} ⊆ interior S := by
    rintro ⟨g, y⟩ ⟨hg, hy⟩
    obtain rfl := mem_singleton_iff.mp hy
    obtain ⟨η, hη, ht⟩ := hp g hg
    apply mem_interior_iff_mem_nhds.mpr
    filter_upwards [continuous_fst.continuousAt.eventually ht,
      continuous_snd.continuousAt.eventually (gt_mem_nhds hη)] with z hz hz'
    exact hm _ _ _ hz'.le hz
  obtain ⟨V, W, hv, hw, hV, hW, hs⟩ :=
    generalized_tube_lemma hk isCompact_singleton isOpen_interior he
  have hw' : ∀ᶠ η in 𝓝[>] (0 : ℝ), η ∈ W :=
    mem_nhdsWithin_of_mem_nhds (hw.mem_nhds (hW rfl))
  obtain ⟨η, hη, hη'⟩ := (hw'.and self_mem_nhdsWithin).exists
  refine ⟨η, hη', fun g hg ↦ ?_⟩
  filter_upwards [hv.mem_nhds (hV hg)] with a ha
  exact (show (a, η) ∈ S from interior_subset (hs ⟨ha, hη⟩))

variable {k d : ℕ} {G R X : Type*} [Group G] [NormedRing R] [NormedAlgebra ℝ R]
  [FiniteDimensional ℝ R] {ρ : G →* Rˣ} {H : Subgroup G}
  {B : (Fin k → ℝ) →L[ℝ] R} {P : R →L[ℝ] (Fin k → ℝ)}
  [TopologicalSpace G] [IsTopologicalGroup G] [MulAction G X] {x : X}
  [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] [T2Space X]
  [ContinuousSMul G X] [DiscreteTopology (stabilizer G x)] [LocallyCompactSpace X]
  [SecondCountableTopology X] [IsPretransitive G X] {K : Set G} {u : ℝ → G} {v : R}
  (hρ : IsClosedEmbedding ρ) (hu : IsPolynomialLine ρ u v d)
  (h : IsTangentFrame ρ H B P) (hv : HasFiniteVolumeOrbit H x)
  (hmin : ∀ J : Subgroup G, HasFiniteVolumeOrbit J x → v ∈ linearTangent ρ J →
    k < Module.finrank ℝ (linearTangent ρ J))
  {L : R →L[ℝ] R}
  (hL : ∀ B : (Fin k → ℝ) →L[ℝ] R, Function.Injective B →
      (frameMinors (L.comp B) = 0 ↔ v ∈ LinearMap.range B.toLinearMap))
  {C : ℝ} {Q : ℝ → ℝ → Prop}
  (hQ : ∀ C : ℝ, 0 < C → ∃ s : ℝ, 0 < s ∧ ∀ η : ℝ, 0 < η → η ≤ s → Q C η)

include hρ hu h hv hL hQ in
private theorem exists_frameSize_gap (hk : IsCompact K) (hK : K ⊆ denseLifts u H x)
    (hC : 0 < C) :
    ∃ η : ℝ, 0 < η ∧ Q C η ∧
      ∀ g ∈ K, ∀ᶠ a in 𝓝 g, ∀ γ : G, γ • x = x →
        frameSize ρ B L C η (a * γ) ≤ 1 →
          LinearMap.range (translatedFrame ρ γ B).toLinearMap = linearTangent ρ H := by
  have : SecondCountableTopology (stabilizer G x) :=
    inferInstanceAs (SecondCountableTopology (stabilizer G x : Set G))
  have : Countable (stabilizer G x) := countable_of_Lindelof_of_discrete
  obtain ⟨s, hs, hs'⟩ := hQ C hC
  let p (a : G) (η : ℝ) := ∀ γ : G, γ • x = x →
    ‖frameMinors (translatedFrame ρ (a * γ) B)‖ ≤ C →
    ‖frameMinors (L.comp (translatedFrame ρ (a * γ) B))‖ ≤ η →
    LinearMap.range (translatedFrame ρ γ B).toLinearMap = linearTangent ρ H
  have hp (g) (hg : g ∈ K) : ∃ η : ℝ, 0 < η ∧ ∀ᶠ a in 𝓝 g, p a η := by
    refine eventually_stabilizer_range_of_incidence hρ h hv g C hL
      (· = linearTangent ρ H) ?_
    intro J hj he hm
    have he' := hu.eq_of_incidence hρ hv (hK hg) hj (he.le.trans h.finrank.ge) hm
    subst J
    exact ⟨hu.hasDensePolynomialLine hρ hv.closed (hK hg), rfl⟩
  obtain ⟨t, ht, ht'⟩ := uniform_threshold hk p hp
    (fun _ _ _ hle hp γ hg hb hd ↦ hp γ hg hb (hd.trans hle))
  have hη := lt_min hs ht
  refine ⟨min s t, hη, ?_, ?_⟩
  · exact hs' _ hη (min_le_left ..)
  intro g hg
  filter_upwards [ht' g hg] with a ha
  intro γ hγ hsize
  obtain ⟨hb, hd⟩ := (frameSize_le_iff hC hη).mp hsize
  rw [mul_one] at hb hd
  exact ha γ hγ hb (hd.trans (min_le_right ..))

include hρ h hv in
private theorem frameSize_eq {γ : G} (hγ : γ • x = x)
    (he : LinearMap.range (translatedFrame ρ γ B).toLinearMap = linearTangent ρ H)
    (a : G) (L : R →L[ℝ] R) (C η : ℝ) :
    frameSize ρ B L C η (a * γ) = frameSize ρ B L C η a := by
  have hr : LinearMap.range (translatedFrame ρ γ B).toLinearMap =
      LinearMap.range (translatedFrame ρ 1 B).toLinearMap := by
    rw [he, translatedFrame_one, h.range_eq]
  have he' (D : R →L[ℝ] R) :=
    h.norm_frameMinors_eq_of_same_range hρ hv hγ (one_smul G x) hr a D
  have h₁ : ‖frameMinors (translatedFrame ρ (a * γ) B)‖ =
      ‖frameMinors (translatedFrame ρ (a * 1) B)‖ :=
    he' (ContinuousLinearMap.id ℝ R)
  rw [frameSize, frameSize, h₁, he' L, mul_one]

include hρ hu h hv hL hQ in
private theorem exists_open_visit_set (hk : IsCompact K) (hK : K ⊆ denseLifts u H x)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ (U : Set X) (C η : ℝ), IsOpen U ∧ (fun g : G ↦ g • x) '' K ⊆ U ∧
      0 < C ∧ 0 < η ∧ Q C η ∧
      (∀ b : G, b • x ∈ U → ∃ γ : stabilizer G x, frameSize ρ B L C η (b * γ.val) < δ) ∧
      ∀ b : G, b • x ∈ U → frameSize ρ B L C η b ≤ 1 → frameSize ρ B L C η b < δ := by
  have hc : Continuous (fun g ↦ frameMinors (translatedFrame ρ g B)) :=
    continuous_frameMinors.comp ((continuous_translatedFrame hρ).comp
      (continuous_id.prodMk continuous_const))
  obtain ⟨M, hm⟩ := hk.exists_bound_of_continuousOn hc.continuousOn
  let C := (max 0 M + 1) / δ
  have hC : 0 < C := by unfold C; positivity
  obtain ⟨η, hη, h₀, hgap⟩ := exists_frameSize_gap hρ hu h hv hL hQ hk hK hC
  let S := {a : G | frameSize ρ B L C η a < δ ∧ ∀ γ : G, γ • x = x →
    frameSize ρ B L C η (a * γ) ≤ 1 →
      LinearMap.range (translatedFrame ρ γ B).toLinearMap = linearTangent ρ H}
  have hks : K ⊆ interior S := by
    intro g hg
    have hsmall : frameSize ρ B L C η g < δ := by
      rw [frameSize_lt_iff hC hη]
      constructor
      · unfold C
        rw [div_mul_cancel₀ _ hδ.ne']
        exact (hm _ hg).trans_lt ((le_max_right 0 M).trans_lt (lt_add_one _))
      have hm := hu.conj_mem_linearTangent hρ hv.closed (hK hg)
      have hv' : v ∈ LinearMap.range (translatedFrame ρ g B).toLinearMap := by
        rw [h.range_translatedFrame hρ, linearTangent_map_conj hρ h.closed]
        refine ⟨_, hm, ?_⟩
        rw [← mul_apply_eq_comp, ← map_mul, ← map_mul, mul_inv_cancel, map_one, map_one]
        rfl
      rw [(hL _ (h.translatedFrame_injective g)).mpr hv', norm_zero]
      exact mul_pos hη hδ
    exact mem_interior_iff_mem_nhds.mpr
      (((continuous_frameSize hρ B L C η).continuousAt.eventually (gt_mem_nhds hsmall)).and
        (hgap g hg))
  refine ⟨(fun a : G ↦ a • x) '' interior S, C, η,
    isOpenMap_smul_of_sigmaCompact x _ isOpen_interior, image_mono hks, hC, hη, h₀, ?_, ?_⟩
  · rintro b ⟨a, ha, he⟩
    change a • x = b • x at he
    have hg : b⁻¹ * a ∈ stabilizer G x := by
      rw [mem_stabilizer_iff, mul_smul, he, inv_smul_smul]
    refine ⟨⟨_, hg⟩, ?_⟩
    change frameSize ρ B L C η (b * (b⁻¹ * a)) < δ
    rw [mul_inv_cancel_left]
    exact (show a ∈ S from interior_subset ha).1
  rintro b ⟨a, ha, he⟩ hb
  change a • x = b • x at he
  have hg : (a⁻¹ * b) • x = x := by rw [mul_smul, ← he, inv_smul_smul]
  obtain ⟨hs, hs'⟩ := (show a ∈ S from interior_subset ha)
  have ht := frameSize_eq hρ h hv hg (hs' _ hg (by rwa [mul_inv_cancel_left])) a L C η
  rw [mul_inv_cancel_left] at ht
  exact ht.trans_lt hs

include hρ h hv hmin hL in
private theorem initial_frameSize_bound (C : ℝ) (hC : 0 < C) :
    ∃ s : ℝ, 0 < s ∧ ∀ η : ℝ, 0 < η → η ≤ s →
      ∀ γ : G, γ • x = x → 1 ≤ frameSize ρ B L C η γ := by
  obtain ⟨s, hs, hs'⟩ := eventually_stabilizer_range_of_incidence hρ h hv 1 C hL
    (fun _ ↦ False) (by
      intro J hj he hm
      rw [inv_one, map_one, map_one] at hm
      exact ((hmin J hj hm).ne he.symm).elim)
  refine ⟨s, hs, fun η hη hηs γ hg ↦ ?_⟩
  by_contra! he
  obtain ⟨hb, hd⟩ := (frameSize_le_iff hC hη).mp he.le
  simp only [mul_one] at hb hd
  exact hs'.self_of_nhds γ hg (by rwa [one_mul])
    (by rw [one_mul]; exact hd.trans hηs)

include hρ hu hv hmin in
/-- For a subgroup of dimension below the minimum at the starting
point, the flow spends at most a prescribed fraction of every positive
interval starting at zero in a neighborhood of the compact set of lifts. -/
theorem exists_open_avoidance_of_compact_denseLifts
    (hd : Module.finrank ℝ (linearTangent ρ H) = k)
    (hk : IsCompact K) (hK : K ⊆ denseLifts u H x)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ U : Set X, IsOpen U ∧ (fun g : G ↦ g • x) '' K ⊆ U ∧
      ∀ T : ℝ, 0 < T → volume {t ∈ Icc 0 T | u t • x ∈ U} ≤ ENNReal.ofReal (ε * T) := by
  have hne : v ≠ 0 := by
    rintro rfl
    exact (hmin H hv (Submodule.zero_mem _)).ne hd.symm
  obtain ⟨B, P, h⟩ := exists_tangentFrame hv.closed hd
  obtain ⟨L, hL⟩ := exists_line_projection hne
  obtain ⟨δ, hδ, hb⟩ := exists_polynomial_visit_bound (k * d) hε
  obtain ⟨U, C, η, ho, hs, hC, hη, h₀, hw, hi⟩ :=
    exists_open_visit_set hρ hu h hv (hL (k := k))
      (initial_frameSize_bound hρ h hv hmin (hL (k := k))) hk hK hδ.1
  let F (γ : stabilizer G x) (t : ℝ) := frameSize ρ B L C η (u t * γ.val)
  have hzero : u 0 = 1 := hρ.injective (by rw [hu.map_eq, zero_smul]; simp)
  refine ⟨U, ho, hs, hb F (fun γ ↦ isPolynomialNorm_frameSize hu.polynomial B L hC hη γ.val)
    ?_ {t | u t • x ∈ U} (fun t ht ↦ hw _ ht) ?_⟩
  · intro γ
    unfold F
    rw [hzero, one_mul]
    exact h₀ _ (mem_stabilizer_iff.mp γ.property)
  intro t ht γ
  exact hi _ (by rw [mul_smul, mem_stabilizer_iff.mp γ.property]; exact ht)


variable {A : Subgroup G} {a : ℝ → G} {e : ℕ} (ha : IsAdjointSweep ρ A a e)
  (hsmin : ∀ J : Subgroup G, HasFiniteVolumeOrbit J x → v ∈ linearTangent ρ J →
    A ≤ Subgroup.normalizer (J : Set G) → k < Module.finrank ℝ (linearTangent ρ J))

include hρ h hv hL ha hsmin in
private theorem eventual_frameSize_bound (C : ℝ) (hC : 0 < C) :
    ∃ s : ℝ, 0 < s ∧ ∀ η : ℝ, 0 < η → η ≤ s →
      ∀ᶠ T in atTop, ∀ γ : G, γ • x = x →
        ∃ t ∈ Icc 0 T, 1 ≤ frameSize ρ B L C η (a t * γ) := by
  by_contra hh
  have hbad (r : ℝ) : ∃ γ : G, γ • x = x ∧
      (∀ t ∈ Icc 0 |r|, ‖frameMinors (translatedFrame ρ (a t * γ) B)‖ ≤ C) ∧
      ‖frameMinors (L.comp (translatedFrame ρ (1 * γ) B))‖ ≤ (|r| + 1)⁻¹ := by
    simp only [not_exists, not_and, not_forall, not_eventually] at hh
    obtain ⟨η, hη, hηr, hf⟩ := hh (|r| + 1)⁻¹ (by positivity)
    obtain ⟨T, ⟨γ, hg, h⟩, ht⟩ := (hf.and_eventually (eventually_ge_atTop |r|)).exists
    have hb (t) (hT : t ∈ Icc 0 |r|) : frameSize ρ B L C η (a t * γ) ≤ 1 :=
      (lt_of_not_ge (h t ⟨hT.1, hT.2.trans ht⟩)).le
    refine ⟨γ, hg, fun t ht ↦ ?_, ?_⟩
    · simpa only [mul_one] using ((frameSize_le_iff hC hη).mp (hb t ht)).1
    have hm := ((frameSize_le_iff hC hη).mp (hb 0 (left_mem_Icc.mpr (abs_nonneg r)))).2
    rw [ha.zero, mul_one] at hm
    exact hm.trans hηr
  choose γ hγ hb hd using hbad
  have ht : Tendsto (fun r : ℝ ↦ (|r| + 1)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_mono (fun r ↦ (le_abs_self r).trans
      (le_add_of_nonneg_right zero_le_one)) tendsto_id)
  have hp : Tendsto (fun r ↦ ‖frameMinors (L.comp (translatedFrame ρ (1 * γ r) B))‖)
      atTop (𝓝 0) := tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun _ ↦ norm_nonneg _) hd
  have hb₀ : ∀ᶠ r in atTop, ‖frameMinors (translatedFrame ρ (1 * γ r) B)‖ ≤ C := by
    rw [← ha.zero]
    exact Eventually.of_forall fun r ↦ hb r 0 (left_mem_Icc.mpr (abs_nonneg _))
  obtain ⟨J, hJ, he, hm, hs, _⟩ := exists_incident_subgroup_of_limit_sweep hρ h hv hγ
    (a := fun _ ↦ 1) tendsto_const_nhds hb₀ hL hp
  rw [inv_one, map_one, map_one] at hm
  apply (hsmin J hJ hm (hs ha ⟨C, fun t ht ↦ ?_⟩)).ne he.symm
  filter_upwards [eventually_ge_atTop t] with r hr
  exact hb r t ⟨ht, hr.trans (le_abs_self r)⟩

include hρ hu hv ha hsmin in
/-- A polynomial sweep avoids lower-dimensional homogeneous strata.
It suffices to compare with subgroups normalized by the source group. -/
theorem exists_open_sweep_avoidance_of_compact_denseLifts
    (hd : Module.finrank ℝ (linearTangent ρ H) = k)
    (hk : IsCompact K) (hK : K ⊆ denseLifts u H x)
    (hne : v ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ U : Set X, IsOpen U ∧ (fun g : G ↦ g • x) '' K ⊆ U ∧
      ∀ᶠ T in atTop, volume {t ∈ Icc 0 T | a t • x ∈ U} ≤ ENNReal.ofReal (ε * T) := by
  obtain ⟨B, P, h⟩ := exists_tangentFrame hv.closed hd
  obtain ⟨L, hL⟩ := exists_line_projection hne
  obtain ⟨δ, hδ, hb⟩ := exists_polynomial_visit_bound_of_witness (k * e) hε
  obtain ⟨U, C, η, ho, hs, hC, hη, h₀, hw, hi⟩ :=
    exists_open_visit_set hρ hu h hv (hL (k := k))
      (eventual_frameSize_bound hρ h hv (hL (k := k)) ha hsmin) hk hK hδ.1
  let F (γ : stabilizer G x) (t : ℝ) := frameSize ρ B L C η (a t * γ.val)
  refine ⟨U, ho, hs, ?_⟩
  filter_upwards [h₀, eventually_gt_atTop 0] with T hT ht
  refine hb F (fun γ ↦ isPolynomialNorm_frameSize ha.polynomial B L hC hη γ.val)
    {t | a t • x ∈ U} (fun t ht ↦ hw _ ht) ?_ T ht (fun γ ↦ hT _ γ.property)
  intro t ht γ
  exact hi _ (by rw [mul_smul, mem_stabilizer_iff.mp γ.property]; exact ht)

end Ratner
