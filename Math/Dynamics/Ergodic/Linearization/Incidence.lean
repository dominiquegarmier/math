module

public import Math.Dynamics.Ergodic.Linearization.BoundedSweep
public import Math.Dynamics.Ergodic.Linearization.Isolation

/-!
# Limits of approximate incidences

An incidence means that a fixed vector belongs to a translated tangent
space. When the determinant coordinates stay bounded and the projected
coordinates tend to zero, a limiting finite-volume subgroup realizes
the incidence. A dense polynomial line makes this limit isolated.
-/

public section

open Set Filter Topology Metric MeasureTheory MulAction
open scoped NNReal ENNReal

namespace Ratner

variable {k : ℕ} {G R X ι : Type*} [Group G] [NormedRing R] [NormedAlgebra ℝ R]
  [FiniteDimensional ℝ R] {ρ : G →* Rˣ} {H : Subgroup G}
  {B : (Fin k → ℝ) →L[ℝ] R} {P : R →L[ℝ] (Fin k → ℝ)}
  [TopologicalSpace G] [IsTopologicalGroup G] [MulAction G X] {x : X}
  [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] [T2Space X]
  [ContinuousSMul G X] [DiscreteTopology (stabilizer G x)] [LocallyCompactSpace X]
  [SecondCountableTopology X] [IsPretransitive G X]
  (hρ : IsClosedEmbedding ρ) (h : IsTangentFrame ρ H B P) (hv : HasFiniteVolumeOrbit H x)
  {l : Filter ι} [l.NeBot] {a γ : ι → G} {g : G}
  {M : ℝ} {L : R →L[ℝ] R} {v : R}

omit [l.NeBot] in
theorem neBot_comap_subtype_of_frequently {p : ι → Prop}
    (hp : ∃ᶠ i in l, p i) : (comap (Subtype.val : Subtype p → ι) l).NeBot := by
  rw [neBot_iff]
  intro he
  have h : ∀ᶠ i in comap (Subtype.val : Subtype p → ι) l, False := by simp [he]
  obtain ⟨i, hi, hh⟩ := (hp.and_eventually (eventually_comap.mp h)).exists
  exact hh ⟨i, hi⟩ rfl

omit [T2Space G] [SecondCountableTopology G] [l.NeBot] in
include hρ in
private theorem bounded_stabilizer_minors (ha : Tendsto a l (𝓝 g))
    (hi : Function.Injective B)
    (hb : ∀ᶠ i in l, ‖frameMinors (translatedFrame ρ (a i * γ i) B)‖ ≤ M) :
    ∃ M' : ℝ, ∀ᶠ i in l, ‖frameMinors (translatedFrame ρ (γ i) B)‖ ≤ M' := by
  obtain ⟨C, hc, hc'⟩ := exists_local_frameMinors_bound hρ k g⁻¹
  refine ⟨C * M, ?_⟩
  filter_upwards [hb, ha.inv.eventually hc'] with i hi' ht
  have hh := ht (translatedFrame ρ (a i * γ i) B) ((conjLinear_injective _).comp hi)
  rw [← translatedFrame_mul, inv_mul_cancel_left] at hh
  exact hh.trans (mul_le_mul_of_nonneg_left hi' hc.le)

include hρ h hv in
private theorem incident_limit_of_normalized_frame {F : ι → (Fin k → ℝ) →L[ℝ] R}
    {D : (Fin k → ℝ) →L[ℝ] R} {Q : R →L[ℝ] (Fin k → ℝ)}
    (hγ : ∀ i, γ i • x = x) (ha : Tendsto a l (𝓝 g)) (ht : Tendsto F l (𝓝 D))
    (hf : ∀ i, IsTangentFrame ρ (H.map (MulAut.conj (γ i)).toMonoidHom) (F i) Q)
    (he : ∀ i, translatedFrame ρ (γ i) B = (F i).comp (Q.comp (translatedFrame ρ (γ i) B)))
    (hn : ∀ i, |(frameChange ρ B (γ i) Q).det| = ‖frameMinors (translatedFrame ρ (γ i) B)‖)
    {N : ℝ≥0} (hN : ∀ᶠ i in l, ‖F i‖ ≤ N ∧ ‖Q‖ ≤ N ∧ |(frameChange ρ B (γ i) Q).det| ≤ N)
    (hL : ∀ B : (Fin k → ℝ) →L[ℝ] R, Function.Injective B →
      (frameMinors (L.comp B) = 0 ↔ v ∈ LinearMap.range B.toLinearMap))
    (hd : Tendsto (fun i ↦ ‖frameMinors (L.comp (translatedFrame ρ (a i * γ i) B))‖)
      l (𝓝 0)) :
    ∃ K : Subgroup G, HasFiniteVolumeOrbit K x ∧
      Module.finrank ℝ (linearTangent ρ K) = k ∧
      conjLinear (ρ g⁻¹) v ∈ linearTangent ρ K ∧
      (∀ {U : Subgroup G} {b : ℝ → G} {d : ℕ}, IsAdjointSweep ρ U b d →
        (∃ M : ℝ, ∀ t ≥ 0, ∀ᶠ i in l,
          ‖frameMinors (translatedFrame ρ (b t * γ i) B)‖ ≤ M) →
        U ≤ Subgroup.normalizer (K : Set G)) ∧
      (HasDensePolynomialLine ρ K x → ∃ᶠ i in l,
        LinearMap.range (translatedFrame ρ (γ i) B).toLinearMap = linearTangent ρ K) := by
  have hx : Tendsto (fun i ↦ γ i • x) l (𝓝 x) := by simpa only [hγ] using
    (tendsto_const_nhds (x := x) (f := l))
  obtain ⟨K, hk, hD⟩ := exists_finiteVolumeOrbit_of_bounded_frameChange
    hρ h hv hx ht hf hN
  have hl : Function.LeftInverse Q D := by
    intro z
    have hc : Continuous (fun F : (Fin k → ℝ) →L[ℝ] R ↦ Q (F z)) :=
      Q.continuous.comp (continuous_id.clm_apply continuous_const)
    exact tendsto_nhds_unique_of_frequently_eq ((hc.tendsto _).comp ht) tendsto_const_nhds
      (Eventually.of_forall (fun i ↦ (hf i).left_inv z)).frequently
  have hK : IsTangentFrame ρ K D Q := ⟨hk.closed, hD, hl⟩
  refine ⟨K, hk, hK.finrank, ?_, ?_, ?_⟩
  · obtain ⟨δ, hδ, hb⟩ := h.exists_frameMinors_lower_bound hρ hv
    have hc : Continuous (fun p : G × ((Fin k → ℝ) →L[ℝ] R) ↦
        δ * ‖frameMinors (L.comp (translatedFrame ρ p.1 p.2))‖) :=
      continuous_const.mul (continuous_frameMinors.comp
        ((continuous_const (y := L)).clm_comp (continuous_translatedFrame hρ))).norm
    have hz : δ * ‖frameMinors (L.comp (translatedFrame ρ g D))‖ ≤ 0 := by
      refine le_of_tendsto_of_tendsto ((hc.tendsto (g, D)).comp (ha.prodMk_nhds ht)) hd
        (Eventually.of_forall fun i ↦ ?_)
      change δ * ‖frameMinors (L.comp (translatedFrame ρ (a i) (F i)))‖ ≤
        ‖frameMinors (L.comp (translatedFrame ρ (a i * γ i) B))‖
      rw [translatedFrame_mul, he i, translatedFrame_comp,
        ← ContinuousLinearMap.comp_assoc, frameMinors_comp, norm_smul]
      exact mul_le_mul_of_nonneg_right ((hb _ (hγ i)).trans_eq (hn i).symm) (norm_nonneg _)
    have hz' := norm_eq_zero.mp (le_antisymm (nonpos_of_mul_nonpos_right hz hδ) (norm_nonneg _))
    obtain ⟨w, hw⟩ := (hL _ (hK.translatedFrame_injective g)).mp hz'
    change conjLinear (ρ g) (D w) = v at hw
    rw [← hw, ← mul_apply_eq_comp, ← map_mul, ← map_mul, inv_mul_cancel, map_one, map_one]
    exact hK.mem _
  · rintro U b d hs ⟨M, hM⟩
    have : ConnectedSpace K := hk.connected
    obtain ⟨δ, hδ, hb⟩ := h.exists_frameMinors_lower_bound hρ hv
    refine le_normalizer_of_bounded_minors hρ hK hs (C := M / δ) ?_
    intro t ht'
    have hc : Continuous (fun F : (Fin k → ℝ) →L[ℝ] R ↦
        δ * ‖frameMinors (translatedFrame ρ (b t) F)‖) :=
      continuous_const.mul (continuous_frameMinors.comp
        ((continuous_translatedFrame hρ).comp (continuous_const.prodMk continuous_id))).norm
    rw [le_div_iff₀ hδ, mul_comm]
    refine le_of_tendsto ((hc.tendsto _).comp ht) ?_
    filter_upwards [hM t ht'] with i hi
    apply le_trans _ hi
    rw [translatedFrame_mul, he i, translatedFrame_comp, frameMinors_comp, norm_smul]
    exact mul_le_mul_of_nonneg_right ((hb _ (hγ i)).trans_eq (hn i).symm) (norm_nonneg _)
  intro hdense
  have hh := eventually_eq_frame_of_bounded_frameChange hρ hK h hv hγ hf ht hk.orbit_closed
    hdense hN
  exact (hh.mono fun i hi ↦ by
    rw [h.range_translatedFrame hρ, ← (hf i).range_eq, hi, hD]).frequently

include hρ h hv in
/-- A bounded polynomial sweep normalizes the limiting subgroup. -/
theorem exists_incident_subgroup_of_limit_sweep
    (hγ : ∀ i, γ i • x = x) (ha : Tendsto a l (𝓝 g))
    (hb : ∀ᶠ i in l, ‖frameMinors (translatedFrame ρ (a i * γ i) B)‖ ≤ M)
    (hL : ∀ B : (Fin k → ℝ) →L[ℝ] R, Function.Injective B →
      (frameMinors (L.comp B) = 0 ↔ v ∈ LinearMap.range B.toLinearMap))
    (hd : Tendsto (fun i ↦ ‖frameMinors (L.comp (translatedFrame ρ (a i * γ i) B))‖)
      l (𝓝 0)) :
    ∃ K : Subgroup G, HasFiniteVolumeOrbit K x ∧
      Module.finrank ℝ (linearTangent ρ K) = k ∧
      conjLinear (ρ g⁻¹) v ∈ linearTangent ρ K ∧
      (∀ {U : Subgroup G} {b : ℝ → G} {d : ℕ}, IsAdjointSweep ρ U b d →
        (∃ M : ℝ, ∀ t ≥ 0, ∀ᶠ i in l,
          ‖frameMinors (translatedFrame ρ (b t * γ i) B)‖ ≤ M) →
        U ≤ Subgroup.normalizer (K : Set G)) ∧
      (HasDensePolynomialLine ρ K x → ∃ᶠ i in l,
        LinearMap.range (translatedFrame ρ (γ i) B).toLinearMap = linearTangent ρ K) := by
  obtain ⟨M', hm⟩ := bounded_stabilizer_minors hρ ha h.left_inv.injective hb
  choose p F hf he hn hd' using fun i ↦ h.exists_normalized_translatedFrame hρ (γ i)
  have hp : ∃ᶠ i in l, ∃ q, p i = q := (Eventually.of_forall fun _ ↦ ⟨_, rfl⟩).frequently
  obtain ⟨q, hq⟩ := frequently_exists.mp hp
  let I := {i // p i = q}
  let j : I → ι := Subtype.val
  let Q := selectedRows q
  let l₀ := comap j l
  have h₀ : l₀.NeBot := neBot_comap_subtype_of_frequently hq
  let R₀ := (k : ℝ≥0) * ‖(ambientCoordinates R).symm.toContinuousLinearMap‖₊
  have hF (i : ι) : ‖F i‖ ≤ (R₀ : ℝ) := by
    simpa [R₀] using norm_le_of_normalized_frame (hf i).left_inv (hd' i)
  have hb' : closedBall (0 : (Fin k → ℝ) →L[ℝ] R) R₀ ∈ l₀.map (F ∘ j) := by
    rw [mem_map]
    exact Eventually.of_forall fun i ↦ mem_closedBall_zero_iff.mpr (hF (j i))
  obtain ⟨D, _, hc⟩ := isCompact_closedBall _ _ (le_principal_iff.mpr hb')
  let l' := comap (F ∘ j) (𝓝 D) ⊓ l₀
  have : l'.NeBot := neBot_inf_comap_iff_map'.mpr hc
  have ht : Tendsto (F ∘ j) l' (𝓝 D) := tendsto_comap.mono_left inf_le_left
  have hj : Tendsto j l' l := tendsto_comap.mono_left inf_le_right
  let N := max R₀ (max ‖Q‖₊ (Real.toNNReal M'))
  have hN : ∀ᶠ i in l', ‖F (j i)‖ ≤ (N : ℝ) ∧ ‖Q‖ ≤ N ∧
      |(frameChange ρ B (γ (j i)) Q).det| ≤ N := by
    filter_upwards [hj.eventually hm] with i hi
    have hq' : Q = selectedRows (p (j i)) := congrArg selectedRows i.property.symm
    refine ⟨(hF _).trans (by simp [N]), by simp [N], ?_⟩
    rw [hq', hn]
    exact hi.trans (by simp [N])
  have hf' (i : I) : IsTangentFrame ρ
      (H.map (MulAut.conj (γ (j i))).toMonoidHom) (F (j i)) Q := by
    rw [show Q = selectedRows (p (j i)) from congrArg selectedRows i.property.symm]
    exact hf _
  obtain ⟨K, hk, hdim, hv', hs, hfreq⟩ :=
    incident_limit_of_normalized_frame hρ h hv (fun i : I ↦ hγ (j i))
      (ha.comp hj) ht hf'
      (fun i ↦ by rw [show Q = selectedRows (p (j i)) from congrArg selectedRows i.property.symm]
                  exact he _)
      (fun i ↦ by rw [show Q = selectedRows (p (j i)) from congrArg selectedRows i.property.symm]
                  exact hn _) hN hL (hd.comp hj)
  refine ⟨K, hk, hdim, hv', ?_, fun hline ↦ hj.frequently (hfreq hline)⟩
  rintro U b d hU ⟨C, hC⟩
  exact hs hU ⟨C, fun t ht ↦ hj.eventually (hC t ht)⟩

include hρ h hv in
/-- Bounded translated minors and a vanishing projected minor norm
give a limiting subgroup containing the conjugated vector. At a dense
line this subgroup occurs frequently in the original family. -/
theorem exists_incident_subgroup_of_limit
    (hγ : ∀ i, γ i • x = x) (ha : Tendsto a l (𝓝 g))
    (hb : ∀ᶠ i in l, ‖frameMinors (translatedFrame ρ (a i * γ i) B)‖ ≤ M)
    (hL : ∀ B : (Fin k → ℝ) →L[ℝ] R, Function.Injective B →
      (frameMinors (L.comp B) = 0 ↔ v ∈ LinearMap.range B.toLinearMap))
    (hd : Tendsto (fun i ↦ ‖frameMinors (L.comp (translatedFrame ρ (a i * γ i) B))‖)
      l (𝓝 0)) :
    ∃ K : Subgroup G, HasFiniteVolumeOrbit K x ∧
      Module.finrank ℝ (linearTangent ρ K) = k ∧
      conjLinear (ρ g⁻¹) v ∈ linearTangent ρ K ∧
      (HasDensePolynomialLine ρ K x → ∃ᶠ i in l,
        LinearMap.range (translatedFrame ρ (γ i) B).toLinearMap = linearTangent ρ K) := by
  obtain ⟨K, hk, hdim, hv', _, hf⟩ := exists_incident_subgroup_of_limit_sweep
    hρ h hv hγ ha hb hL hd
  exact ⟨K, hk, hdim, hv', hf⟩

private theorem exists_pos_of_prod_nhds {Y : Type*} [TopologicalSpace Y] {y : Y}
    (p : Y × ℝ → Prop) (h : ∀ᶠ z in 𝓝 (y, (0 : ℝ)), p z) :
    ∃ η > 0, ∀ᶠ a in 𝓝 y, p (a, η) := by
  obtain ⟨U, hu, V, hv, huv⟩ := mem_nhds_prod_iff.mp h
  have hv' : ∀ᶠ η in 𝓝[>] (0 : ℝ), η ∈ V := mem_nhdsWithin_of_mem_nhds hv
  obtain ⟨η, hη, hη'⟩ := (hv'.and self_mem_nhdsWithin).exists
  refine ⟨η, hη', ?_⟩
  filter_upwards [hu] with a ha
  exact huv (show (a, η) ∈ U ×ˢ V from ⟨ha, hη⟩)

include hρ h hv in
/-- Any condition on tangent spaces of the limiting subgroups holds
for all stabilizer representatives with sufficiently small incidence error.
Every possible limiting subgroup must have a dense polynomial line. -/
theorem eventually_stabilizer_range_of_incidence (g : G) (M : ℝ)
    (hL : ∀ B : (Fin k → ℝ) →L[ℝ] R, Function.Injective B →
      (frameMinors (L.comp B) = 0 ↔ v ∈ LinearMap.range B.toLinearMap))
    (p : Submodule ℝ R → Prop)
    (hp : ∀ K : Subgroup G, HasFiniteVolumeOrbit K x →
      Module.finrank ℝ (linearTangent ρ K) = k → conjLinear (ρ g⁻¹) v ∈ linearTangent ρ K →
      HasDensePolynomialLine ρ K x ∧ p (linearTangent ρ K)) :
    ∃ η : ℝ, 0 < η ∧ ∀ᶠ a in 𝓝 g, ∀ γ : G, γ • x = x →
      ‖frameMinors (translatedFrame ρ (a * γ) B)‖ ≤ M →
      ‖frameMinors (L.comp (translatedFrame ρ (a * γ) B))‖ ≤ η →
      p (LinearMap.range (translatedFrame ρ γ B).toLinearMap) := by
  let Good (z : G × ℝ) := ∀ γ : G, γ • x = x →
    ‖frameMinors (translatedFrame ρ (z.1 * γ) B)‖ ≤ M →
    ‖frameMinors (L.comp (translatedFrame ρ (z.1 * γ) B))‖ ≤ z.2 →
    p (LinearMap.range (translatedFrame ρ γ B).toLinearMap)
  refine exists_pos_of_prod_nhds (y := g) Good ?_
  by_contra hh
  let I := {z : G × ℝ // ¬ Good z}
  let j : I → G × ℝ := Subtype.val
  let l := comap j (𝓝 (g, (0 : ℝ)))
  have : l.NeBot := neBot_comap_subtype_of_frequently (not_eventually.mp hh)
  have ht : Tendsto j l (𝓝 (g, (0 : ℝ))) := tendsto_comap
  have he (i : I) : ∃ γ : G, γ • x = x ∧
      ‖frameMinors (translatedFrame ρ ((j i).1 * γ) B)‖ ≤ M ∧
      ‖frameMinors (L.comp (translatedFrame ρ ((j i).1 * γ) B))‖ ≤ (j i).2 ∧
      ¬ p (LinearMap.range (translatedFrame ρ γ B).toLinearMap) := by
    simpa only [Good, not_forall, exists_prop, j] using i.property
  choose γ hγ hb hd hn using he
  have hd' : Tendsto (fun i : I ↦
      ‖frameMinors (L.comp (translatedFrame ρ ((j i).1 * γ i) B))‖) l (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht.snd_nhds
      (Eventually.of_forall fun _ ↦ norm_nonneg _) (Eventually.of_forall hd)
  obtain ⟨K, hk, hdim, hv', hfreq⟩ := exists_incident_subgroup_of_limit hρ h hv
    hγ ht.fst_nhds (Eventually.of_forall hb) hL hd'
  obtain ⟨hl, hp'⟩ := hp K hk hdim hv'
  obtain ⟨i, hi⟩ := (hfreq hl).exists
  exact hn i (hi.symm ▸ hp')

end Ratner
