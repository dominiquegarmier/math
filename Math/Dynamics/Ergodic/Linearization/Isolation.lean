module

public import Math.Dynamics.Ergodic.Linearization.Rigidity

/-!
# Isolation of a tangent frame with a dense polynomial line

A sequence of different frames would give a nonzero first variation.
Uniform positive mass and disjointness give finitely many transverse
return displacements. This forces the variation to be zero.
-/

public section

open Set Filter Topology NormedSpace Metric MeasureTheory MulAction
open scoped NNReal ENNReal

attribute [local instance] TauCeti.normedAlgebraRatOfReal

namespace Ratner

variable {k : ℕ} {G R X ι : Type*} [Group G] [NormedRing R] [NormedAlgebra ℝ R]
  [FiniteDimensional ℝ R] {ρ : G →* Rˣ} {H : Subgroup G}
  {B A : (Fin k → ℝ) →L[ℝ] R} {P : R →L[ℝ] (Fin k → ℝ)}
  [TopologicalSpace G] [IsTopologicalGroup G] [MulAction G X] {x : X}
  {l : Filter ι} {F : ι → (Fin k → ℝ) →L[ℝ] R} {L : ι → Subgroup G}
  {a : ι → ℝ} (hρ : IsClosedEmbedding ρ) (h : IsTangentFrame ρ H B P)
  (hf : ∀ i, IsTangentFrame ρ (L i) (F i) P)

private noncomputable def returnChange (ρ : G →* Rˣ) (B D : (Fin k → ℝ) →L[ℝ] R)
    (c : Fin k → ℝ) (t : ℝ) (z : Fin k → ℝ) : G :=
  (linearExp ρ (D z))⁻¹ * linearExp ρ (D (t • c)) *
    (linearExp ρ (B (t • c)))⁻¹ * linearExp ρ (B z)

include hρ h hf in
private theorem hasDisplacement_chart (ht : Tendsto F l (𝓝 B))
    (ha : Tendsto (fun i ↦ a i • (F i - B)) l (𝓝 A)) (z : Fin k → ℝ) :
    HasDisplacement ρ l a (fun i ↦ linearExp ρ (F i z) * (linearExp ρ (B z))⁻¹)
      (expDiff (B z) (A z)) := by
  have hc : Continuous (fun D : (Fin k → ℝ) →L[ℝ] R ↦ D z) :=
    continuous_id.clm_apply continuous_const
  exact hasDisplacement_linearExp hρ ((hc.tendsto _).comp ht) ((hc.tendsto _).comp ha)
    (Eventually.of_forall (fun i ↦ linearTangent_mono ρ le_top ((hf i).mem z)))
    (linearTangent_mono ρ le_top (h.mem z))

include hρ h hf in
private theorem hasDisplacement_returnChange (ht : Tendsto F l (𝓝 B))
    (ha : Tendsto (fun i ↦ a i • (F i - B)) l (𝓝 A))
    (c : Fin k → ℝ) (t : ℝ) (z : Fin k → ℝ) :
    HasDisplacement ρ l a (fun i ↦ returnChange ρ B (F i) c t z)
      (returnDisplacement B A c t z) := by
  have hd := (((hasDisplacement_chart hρ h hf ht ha z).inv hρ).mul hρ
    (hasDisplacement_chart hρ h hf ht ha (t • c))).conj (linearExp ρ (B z))⁻¹
  simpa only [returnChange, returnDisplacement, mul_inv_rev, inv_inv, map_inv, h.map_exp hρ,
    mul_assoc, inv_mul_cancel_left, neg_add_eq_sub, map_smul] using hd

omit [IsTopologicalGroup G] in
include hρ hf in
private theorem returnChange_mem_orbit (c : Fin k → ℝ) (t : ℝ) (z : Fin k → ℝ)
    (he : linearExp ρ (B z) • x = linearExp ρ (t • B c) • x) (i : ι) :
    returnChange ρ B (F i) c t z • x ∈ orbit (L i) x := by
  refine ⟨⟨_, (L i).mul_mem ((L i).inv_mem ((hf i).exp_mem hρ z))
    ((hf i).exp_mem hρ (t • c))⟩, ?_⟩
  change _ • x = _ • x
  rw [returnChange, mul_smul, he, map_smul B, mul_smul, inv_smul_smul]
  rfl

/-- A family that frequently differs from zero admits a nonzero
limit after scaling along a finer filter. -/
theorem exists_nonzero_scaled_limit {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {f : ι → E}
    (hf : ∃ᶠ i in l, f i ≠ 0) :
    ∃ (l' : Filter ι) (a : ι → ℝ) (v : E), l'.NeBot ∧ l' ≤ l ∧ v ≠ 0 ∧
      Tendsto (fun i ↦ a i • f i) l' (𝓝 v) := by
  let l₀ := l ⊓ 𝓟 {i | f i ≠ 0}
  have hn : l₀.NeBot := frequently_iff_neBot.mp hf
  let g (i : ι) := ‖f i‖⁻¹ • f i
  have hs : sphere (0 : E) 1 ∈ l₀.map g := by
    rw [mem_map, show l₀ = l ⊓ _ from rfl, mem_inf_principal]
    filter_upwards with i hi
    unfold g
    rw [mem_preimage, mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hi)]
  obtain ⟨v, hv, hc⟩ := isCompact_sphere (0 : E) 1 (le_principal_iff.mpr hs)
  refine ⟨comap g (𝓝 v) ⊓ l₀, fun i ↦ ‖f i‖⁻¹, v, neBot_inf_comap_iff_map'.mpr hc,
    inf_le_right.trans inf_le_left, ?_, tendsto_comap.mono_left inf_le_left⟩
  rintro rfl
  simp at hv

variable [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] [T2Space X]
  [ContinuousSMul G X] [DiscreteTopology (stabilizer G x)] [LocallyCompactSpace X]
  {μ : ι → Measure X} [∀ i, IsProbabilityMeasure (μ i)] [∀ i, SMulInvariantMeasure (L i) X (μ i)]
  (hμ : ∀ i, μ i (orbit (L i) x)ᶜ = 0)
  {N : ℝ≥0} {r : ℝ} (hs : IsSeparationRadius ρ k x N r)
  (hn : ∀ᶠ i in l, ‖F i‖ ≤ N) {m : ℝ≥0∞} (hm : 0 < m)
  (hb : ∀ᶠ i in l, m ≤ μ i (expPatch ρ (F i) x (closedBall 0 r)))

include hρ h hf hμ hs hn hm hb in
private theorem variation_eq_zero [l.NeBot] (ht : Tendsto F l (𝓝 B))
    (ha : Tendsto (fun i ↦ a i • (F i - B)) l (𝓝 A))
    (ho : IsClosed (orbit H x)) (hd : HasDensePolynomialLine ρ H x) : A = 0 := by
  obtain ⟨v, hv, hp, hd⟩ := hd
  let c := P v
  rw [← h.right_inv hv] at hp hd
  let Z := {p : ℝ × (Fin k → ℝ) | linearExp ρ (B p.2) • x =
    linearExp ρ (p.1 • B c) • x}
  let D (p : Z) := returnDisplacement B A c p.val.1 p.val.2
  let b (p : Z) (i : ι) := returnChange ρ B (F i) c p.val.1 p.val.2
  have hfin := hs.finite_displacements hρ hf hn hμ ht hm hb D b
    (fun p ↦ hasDisplacement_returnChange hρ h hf ht ha c p.val.1 p.val.2)
    (fun p ↦ Eventually.of_forall
      (returnChange_mem_orbit hρ hf c p.val.1 p.val.2 p.property))
  refine eq_zero_of_finite_return_displacements hρ h c hp ?_ hfin ?_
  · intro z
    have hc : Continuous (fun E : (Fin k → ℝ) →L[ℝ] R ↦ P (E z)) :=
      P.continuous.comp (continuous_id.clm_apply continuous_const)
    apply tendsto_nhds_unique_of_frequently_eq ((hc.tendsto _).comp ha) tendsto_const_nhds
    apply Eventually.frequently
    filter_upwards with i
    change P (a i • (F i z - B z)) = 0
    rw [map_smul, map_sub, (hf i).left_inv z, h.left_inv z, sub_self, smul_zero]
  have hu (t : ℝ) : linearExp ρ (t • B c) ∈ H :=
    (linearExp_mem hρ h.closed ((linearTangent ρ H).smul_mem t (h.mem c))).1
  filter_upwards [hd.eventually_mem_closure_returns hρ h ho hu] with z hz
  intro T
  refine closure_mono ?_ (hz T)
  rintro w ⟨t, ht, he⟩
  exact ⟨t, ht, ⟨(t, w), he⟩, rfl⟩

include hρ h hf hμ hs hn hm hb in
/-- Frames with a fixed left inverse, a uniform norm bound and a
positive lower chart mass eventually coincide with their limit when
its subgroup orbit contains a dense polynomial line through the center. -/
theorem eventually_eq_tangentFrame (ht : Tendsto F l (𝓝 B))
    (ho : IsClosed (orbit H x)) (hd : HasDensePolynomialLine ρ H x) :
    ∀ᶠ i in l, F i = B := by
  by_contra hh
  have hh' : ∃ᶠ i in l, F i - B ≠ 0 :=
    (not_eventually.mp hh).mono fun _ hi ↦ sub_ne_zero.mpr hi
  obtain ⟨l', a, A, hl', hle, ha, ht'⟩ := exists_nonzero_scaled_limit hh'
  exact ha (variation_eq_zero hρ h hf hμ hs (hn.filter_mono hle) hm (hb.filter_mono hle)
    (ht.mono_left hle) ht' ho hd)

include hρ h in
/-- Bounded determinants give the mass bound for conjugates by
stabilizer elements. At a dense line this gives local isolation. -/
theorem eventually_eq_frame_of_bounded_frameChange
    {H₀ : Subgroup G} {B₀ : (Fin k → ℝ) →L[ℝ] R} {P₀ : R →L[ℝ] (Fin k → ℝ)}
    [SecondCountableTopology X] [IsPretransitive G X]
    (h₀ : IsTangentFrame ρ H₀ B₀ P₀) (hv : HasFiniteVolumeOrbit H₀ x)
    {g : ι → G} (hg : ∀ i, g i • x = x)
    (hf : ∀ i, IsTangentFrame ρ (H₀.map (MulAut.conj (g i)).toMonoidHom) (F i) P)
    (ht : Tendsto F l (𝓝 B)) (ho : IsClosed (orbit H x)) (hd : HasDensePolynomialLine ρ H x)
    (hN : ∀ᶠ i in l, ‖F i‖ ≤ N ∧ ‖P‖ ≤ N ∧ |(frameChange ρ B₀ (g i) P).det| ≤ N) :
    ∀ᶠ i in l, F i = B := by
  obtain ⟨r, hr, hs⟩ := exists_separation_radius hρ k x N
  obtain ⟨σ, hσ, hi, hσ'⟩ := hv.probability
  let μ (i : ι) := σ.map (g i • ·)
  have hprob (i : ι) : IsProbabilityMeasure (μ i) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_const_smul _).aemeasurable).mpr hσ
  have hinv (i : ι) : SMulInvariantMeasure (H₀.map (MulAut.conj (g i)).toMonoidHom) X (μ i) :=
    smulInvariantMeasure_map_conj _
  have hμ (i : ι) : μ i (orbit (H₀.map (MulAut.conj (g i)).toMonoidHom) x)ᶜ = 0 := by
    simpa only [hg] using map_smul_orbit_compl (g i) hσ'
  obtain ⟨c, hc, hbound⟩ := h₀.exists_local_expPatch_bound hρ hσ' x N hr
  have hm : 0 < c / (N + 1 : ℝ≥0∞) := ENNReal.div_pos hc.ne' (by finiteness)
  refine eventually_eq_tangentFrame hρ h hf hμ hs (hN.mono fun _ hi ↦ hi.1)
    hm ?_ ht ho hd
  filter_upwards [hN] with i hi
  rw [ENNReal.div_le_iff (by positivity) (by finiteness), mul_comm]
  refine (hbound.self_of_nhds (g i) (hg i) (hf i) hi.1 hi.2.1).trans (mul_le_mul_left ?_ _)
  exact (ENNReal.ofReal_le_coe.mpr hi.2.2).trans le_self_add

end Ratner
