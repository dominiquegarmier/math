module

public import Math.Dynamics.Ergodic.Shearing.CosetSamples
public import Math.Dynamics.Ergodic.Shearing.Basic

/-!
# Shearing on expanding neighborhoods

The scaled corrections give representatives on the same averaging set
as the left translates, after a fixed enlargement. A fixed translation
acts trivially on each limit coset because its scaled parameter tends to one.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped Pointwise Topology ENNReal

namespace Ratner.Shearing

variable {G J : Type*} [Group G] [TopologicalSpace G] {P : Subgroup G}
  {B : Set P} {W : Set G} {D : P ≃ₜ* P} {g : ℕ → G} {T : ℕ → ℕ}
  {q : G → J → ℝ} {L : P → J → ℝ} {H : Subgroup G}

/-- After scaling, every convergent sequence of displacements has
matching left and right parameters. Its limit lies in `H`. -/
def ScaledLifts (D : P ≃ₜ* P) (T : ℕ → ℕ) (g : ℕ → G) (H : Subgroup G) : Prop :=
  ∀ (φ : ℕ → ℕ), StrictMono φ → ∀ (z v : ℕ → P) (u : P) (b : G),
    Tendsto z atTop (𝓝 u) →
    Tendsto (fun i ↦ (D^[T (φ i)] (z i)).val * g (φ i) * (v i).val⁻¹) atTop (𝓝 b) →
      b ∈ H ∧ Tendsto (fun i ↦ D.symm^[T (φ i)] (v i)) atTop (𝓝 u)

/-- Convergence for varying group parameters. -/
def DilationLimit (D : P ≃ₜ* P) (T : ℕ → ℕ) (g : ℕ → G)
    (q : G → J → ℝ) (L : P → J → ℝ) : Prop :=
  ∀ z, Tendsto (fun p : ℕ × P ↦ q ((D^[T p.1] p.2).val * g p.1))
    (atTop ×ˢ 𝓝 z) (𝓝 (L z))

variable [IsTopologicalGroup G] [FirstCountableTopology P]

/-- Every subsequential limit of corrected displacements normalizes the
expanding group. -/
theorem DilationLimit.normalizes (hl : DilationLimit D T g q L)
    (hb : DilationBase D B) (ht : Tendsto T atTop atTop)
    (hq : Continuous q) (hs : ∀ x y : G, q x = q y ↔ x⁻¹ * y ∈ P)
    (hfix : ∀ b : G, (∀ u : P, q (u.val * b) = q b) → b ∈ Subgroup.normalizer (P : Set G))
    {φ : ℕ → ℕ} (hφ : StrictMono φ) {f : ℕ → G} {b : G}
    (hf : ∀ᶠ i in atTop, f i ∈ displacements (D^[T (φ i)] '' B) (g (φ i)))
    (hlim : Tendsto f atTop (𝓝 b)) : b ∈ Subgroup.normalizer (P : Set G) := by
  have he : ∀ᶠ i in atTop, ∃ z ∈ B, ∃ v : P,
      f i = (D^[T (φ i)] z).val * g (φ i) * v.val⁻¹ := by
    filter_upwards [hf] with i hi
    obtain ⟨_, ⟨z, hz, rfl⟩, hv⟩ := hi
    exact ⟨z, hz, hv⟩
  obtain ⟨N, hn⟩ := eventually_atTop.mp he
  choose! z hz v hv using hn
  obtain ⟨x, -, ψ, hψ, hx⟩ := hb.compact.tendsto_subseq' (x := z)
    ((eventually_ge_atTop N).mono hz).frequently
  have hψ' := hψ.tendsto_atTop
  have hφ' := hφ.tendsto_atTop.comp hψ'
  have hN := hψ'.eventually (eventually_ge_atTop N)
  have hq' : q b = L x := by
    apply tendsto_nhds_unique (hq.continuousAt.tendsto.comp (hlim.comp hψ'))
    apply ((hl x).comp (hφ'.prodMk hx)).congr'
    filter_upwards [hN] with i hi
    simp only [Function.comp_apply, hv _ hi, right_invariant hs]
  apply hfix
  intro u
  rw [hq']
  have hu : Tendsto (fun i ↦ D.symm^[T (φ (ψ i))] u * z (ψ i)) atTop (𝓝 x) := by
    simpa only [one_mul, Function.comp_apply] using (((hb.tends u).comp (ht.comp hφ')).mul hx)
  apply tendsto_nhds_unique (hq.continuousAt.tendsto.comp
    (tendsto_const_nhds.mul (hlim.comp hψ')))
  apply ((hl x).comp (hφ'.prodMk hu)).congr'
  filter_upwards [hN] with i hi
  have hi' := Function.LeftInverse.iterate (g := D) (f := D.symm) D.apply_symm_apply
    (T (φ (ψ i))) u
  simp only [Function.comp_apply, hv _ hi, DilationBase.iterate_mul, hi', Subgroup.coe_mul,
    ← mul_assoc, right_invariant hs]

variable [FirstCountableTopology G]

omit [IsTopologicalGroup G] in
/-- Compact families of representatives have corrections in the corresponding
dilate when the parameters range over a compact subset of the interior. -/
theorem ScaledLifts.controls (hc : ScaledLifts D T g H) (hw : IsCompact W)
    {K : Set P} (hk : IsCompact K) (hs : K ⊆ interior B) :
    ∀ᶠ i in atTop, ∀ z ∈ K, ∀ v : P,
      (D^[T i] z).val * g i * v.val⁻¹ ∈ W → v ∈ D^[T i] '' B := by
  by_contra! hh
  obtain ⟨φ, hφ, hbad⟩ := extraction_of_frequently_atTop hh
  choose z hz v hv hnot using hbad
  let d := fun i ↦ (D^[T (φ i)] (z i)).val * g (φ i) * (v i).val⁻¹
  obtain ⟨u, hu, ψ, hψ, hzu⟩ := hk.tendsto_subseq hz
  obtain ⟨b, -, ξ, hξ, hdb⟩ := hw.tendsto_subseq (x := d ∘ ψ) (fun i ↦ hv _)
  have ht := (hc _ (hφ.comp (hψ.comp hξ)) (z ∘ ψ ∘ ξ) (v ∘ ψ ∘ ξ) u b
    (hzu.comp hξ.tendsto_atTop) hdb).2
  obtain ⟨i, hi⟩ := (ht.eventually (eventually_mem_set.mpr
    (mem_interior_iff_mem_nhds.mp (hs hu)))).exists
  exact hnot (ψ (ξ i)) (by rw [DilationBase.image_iterate]; exact hi)

omit [FirstCountableTopology P] [IsTopologicalGroup G] in
/-- The value of the limiting coset has a representative in the target subgroup. -/
theorem ScaledLifts.represents (hc : ScaledLifts D T g H) (hw : IsCompact W)
    (hsmall : ∀ᶠ i in atTop, ∀ u ∈ D^[T i] '' B, u.val * g i ∈ W * (P : Set G))
    (hq : Continuous q) (hs : ∀ x y : G, q x = q y ↔ x⁻¹ * y ∈ P)
    (hl : DilationLimit D T g q L) {z : P} (hz : z ∈ B) :
    ∃ b ∈ H, q b = L z := by
  obtain ⟨N, hn⟩ := eventually_atTop.mp hsmall
  have he (i) (hi : N ≤ i) : ∃ v : P, (D^[T i] z).val * g i * v.val⁻¹ ∈ W := by
    obtain ⟨w, hw, v, hv, hh⟩ := hn i hi _ (mem_image_of_mem _ hz)
    exact ⟨⟨v, hv⟩, by rw [← hh, mul_inv_cancel_right]; exact hw⟩
  choose! v hv using he
  let d (i : ℕ) := (D^[T i] z).val * g i * (v i).val⁻¹
  obtain ⟨b, -, φ, hφ, ht⟩ := hw.tendsto_subseq' (x := d)
    ((eventually_ge_atTop N).mono hv).frequently
  refine ⟨b, (hc φ hφ (fun _ ↦ z) (v ∘ φ) z b tendsto_const_nhds ht).1, ?_⟩
  apply tendsto_nhds_unique (hq.continuousAt.tendsto.comp ht)
  simpa only [Function.comp_def, d, right_invariant hs] using
    (hl z).comp (hφ.tendsto_atTop.prodMk tendsto_const_nhds)

variable [Fintype J] [T2Space G] [LocallyCompactSpace P] [MeasurableSpace P]
  [BorelSpace P] {m : Measure P} [m.IsHaarMeasure] [m.Regular]

/-- Each interior parameter gives a shearing limit for the dilated
neighborhoods. The volume ratio is constant at all scales. -/
theorem DilationLimit.shearingLimit (hl : DilationLimit D T g q L)
    (hb : DilationBase D B) (ht : Tendsto T atTop atTop)
    (hq : Continuous q) (hs : ∀ x y : G, q x = q y ↔ x⁻¹ * y ∈ P)
    (hfix : ∀ b : G, (∀ u : P, q (u.val * b) = q b) → b ∈ Subgroup.normalizer (P : Set G))
    (hc : ScaledLifts D T g H) (hw : IsCompact W)
    (hsmall : ∀ᶠ i in atTop, ∀ u ∈ D^[T i] '' B, u.val * g i ∈ W * (P : Set G))
    {z : P} (hz : z ∈ interior B) :
    ShearingLimit P m (fun n ↦ D^[n] '' B) g q (L z) := by
  refine ⟨B, W, fun i ↦ displacements (D^[T i] '' B) (g i), hb.compact, hb.nhds, hw,
    fun _ hφ _ _ hf hlim ↦ hl.normalizes hb ht hq hs hfix hφ hf hlim, ?_⟩
  intro ε hε
  obtain ⟨I, hi, V, hv, hnear⟩ := tendsto_prod_iff.mp (hl z) _ (Metric.ball_mem_nhds _ hε)
  obtain ⟨K, ⟨hk1, hk⟩, hk'⟩ := (compact_basis_nhds z).mem_iff.mp
    (inter_mem hv (isOpen_interior.mem_nhds hz))
  have hKB : K ⊆ B := (hk'.trans inter_subset_right).trans interior_subset
  obtain ⟨a, ha⟩ := hb.absorbs (hb.compact.mul hb.compact)
  have hca : IsCompact (D^[a] '' B) := hb.compact.image (D.continuous.iterate a)
  refine ⟨m (D^[a] '' B) / m K, ENNReal.div_ne_top hca.measure_lt_top.ne
    (m.measure_pos_of_mem_nhds hk1).ne', ?_⟩
  filter_upwards [ht.eventually (eventually_gt_atTop 0), eventually_mem_set.mpr hi, hsmall,
    hc.controls hw hk (hk'.trans inter_subset_right)] with i hti hi' hsi hci
  let S := D^[T i] '' K
  have hcS : IsCompact S := hk.image (D.continuous.iterate _)
  have hsub : S ⊆ D^[T i] '' B := image_mono hKB
  refine ⟨T i + a, by omega, S, hsub.trans (hb.monotone (Nat.le_add_right _ _)),
    hcS.measurableSet, (m.measure_pos_of_mem_nhds
      ((DilationBase.image_open D _).image_mem_nhds hk1)).ne', hcS.measure_lt_top.ne,
    ?_, ?_, ?_⟩
  · rw [Function.iterate_add, Set.image_comp]
    exact (DilationBase.volume_ratio m hk hk1 _).le
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨w, hw', v, hv', he⟩ := hsi _ (mem_image_of_mem _ (hKB hx))
    let v' : P := ⟨v, hv'⟩
    have hrep : (D^[T i] x).val * g i * v'.val⁻¹ ∈ W := by
      rw [← he, mul_inv_cancel_right]
      exact hw'
    refine ⟨v', hrep, fun u hu ↦ ?_⟩
    have hu' : u ∈ D^[T i] '' B := hb.monotone (Nat.zero_le _) (by simpa using hu)
    obtain ⟨r, hr, rfl⟩ := hu'
    obtain ⟨t, ht', he'⟩ := hci x hx v' hrep
    rw [← he', ← DilationBase.iterate_mul, Function.iterate_add, Set.image_comp]
    exact mem_image_of_mem _ (ha (mul_mem_mul hr ht'))
  · intro u hu v
    refine ⟨⟨u, hsub hu, v, rfl⟩, ?_⟩
    rw [right_invariant hs, dist_comm]
    obtain ⟨x, hx, rfl⟩ := hu
    exact (Metric.mem_ball.mp (hnear i x hi' (hk' hx).1)).le

end Ratner.Shearing
