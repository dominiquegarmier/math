module

public import Math.Dynamics.Ergodic.Shearing.DilationLimit
public import Math.Dynamics.Ergodic.Shearing.Scaled
public import Math.Dynamics.Ergodic.Opposite.Escape

/-!
# Escape before the final dilation

If the limiting contraction is outside the opposite group, it remains
outside after any fixed number of conjugations. Thus the first exit is
far below the final scale. At the intermediate scale the limit lies in
the expanding group and gives a nontrivial coset.
-/

public section

open Filter MeasureTheory Set Ratner.LeafEntropy Ratner.Opposite
open scoped Pointwise Topology

namespace Ratner.Shearing

variable {G E ι : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [NormedRing E] [NormedAlgebra ℝ E] [FiniteDimensional ℝ E] [Fintype ι]
  {ρ : G →* Eˣ} {s w : G} {P : Subgroup G} {g : ℕ → G} {j T : ℕ → ℕ}
  {B : Set P} {W : Set G}
  (C : DiagonalAction (conjLinear (ρ s)) ι) (hρ : Topology.IsClosedEmbedding ρ)
  (hc : IsClosed (P : Set G)) (hn : s ∈ Subgroup.normalizer (P : Set G))
  (hp : P ≤ contractingSubgroup s⁻¹)

local notation "D" => (P.normalizerConj (Subtype.mk s hn))

private theorem symm_eq_conj_inv :
    (D).symm = P.normalizerConj (⟨s, hn⟩ : Subgroup.normalizer (P : Set G))⁻¹ := by
  ext x
  simp

include hp in
/-- The inverse dilations contract every element of `P`. -/
theorem tends_of_expanding (v : P) : Tendsto (fun n ↦ (D).symm^[n] v) atTop (𝓝 1) := by
  rw [Topology.IsEmbedding.subtypeVal.tendsto_nhds_iff, symm_eq_conj_inv]
  change Tendsto (fun n ↦ ((P.normalizerConj (⟨s, hn⟩ : Subgroup.normalizer
    (P : Set G))⁻¹)^[n] v).val) atTop (𝓝 (1 : G))
  simpa only [iterate_normalizerConj, iterate_conj, Subgroup.coe_inv] using
    (mem_contractingSubgroup_iff _ _).mp (hp v.property)

include C hρ hp

/-- The matrix estimate gives the subgroup parameters of all corrections. -/
theorem scaledLifts_of_gap (hg : Tendsto g atTop (𝓝 1))
    (hj : Tendsto (fun i ↦ j i - T i) atTop atTop) (hT : Tendsto T atTop atTop)
    (hw : Tendsto (fun i ↦ (s ^ j i)⁻¹ * g i * s ^ j i) atTop (𝓝 w)) :
    ScaledLifts D T g (contractingSubgroup s⁻¹) := by
  intro φ hφ z v u b hz hd
  have h := hφ.tendsto_atTop
  obtain ⟨hb, ht⟩ := scaled_corrections C hρ hp (hg.comp h) (j := j ∘ φ)
    (hj.comp h) (hT.comp h) (hw.comp h) hz (v := v) (b := b) (by
      simpa only [Function.comp_def, iterate_normalizerConj, iterate_conj] using hd)
  refine ⟨hb, ?_⟩
  rw [Topology.IsEmbedding.subtypeVal.tendsto_nhds_iff, symm_eq_conj_inv]
  change Tendsto (fun i ↦ ((P.normalizerConj (⟨s, hn⟩ : Subgroup.normalizer
    (P : Set G))⁻¹)^[T (φ i)] (v i)).val) atTop (𝓝 u.val)
  simpa only [iterate_normalizerConj, iterate_conj, Subgroup.coe_inv, inv_pow, inv_inv] using ht

include hc

/-- Escape occurs before any fixed distance from the final scale. -/
theorem early_escape (hb : B ∈ 𝓝 1) (hw : IsCompact W) (hj : Tendsto j atTop atTop)
    (hg : Tendsto (fun i ↦ (s ^ j i)⁻¹ * g i * s ^ j i) atTop (𝓝 w))
    (hw' : w ∈ contractingSubgroup s) (hout : w ∉ restrictedGroup C P) (m : ℕ) :
    ∀ᶠ i in atTop, ∃ u ∈ D^[j i - m] '' B, u.val * g i ∉ W * (P : Set G) := by
  have ht : Tendsto (fun i ↦ (s ^ (j i - m))⁻¹ * g i * s ^ (j i - m)) atTop
      (𝓝 (s ^ m * w * (s ^ m)⁻¹)) := by
    apply ((hg.const_mul (s ^ m)).mul_const (s ^ m)⁻¹).congr'
    filter_upwards [hj.eventually (eventually_ge_atTop m)] with i hi
    have he : s ^ j i = s ^ (j i - m) * s ^ m := by rw [← pow_add, Nat.sub_add_cancel hi]
    rw [he]
    group
  have hw'' := (Subgroup.mem_normalizer_iff.mp
    (pow_mem (mem_normalizer_contractingSubgroup s) m) w).mp hw'
  have hnot : s ^ m * w * (s ^ m)⁻¹ ∉ restrictedGroup C P :=
    fun h ↦ hout ((Subgroup.mem_normalizer_iff.mp
      (pow_mem (mem_normalizer_restrictedGroup C hn) m) w).mpr h)
  obtain ⟨V, hv, hs⟩ := (mem_nhds_induced Subtype.val (1 : P) B).mp hb
  obtain ⟨p, hpv, hpp, hesc⟩ := exists_escape_mem C hρ hc hn hp
    ((tendsto_sub_atTop_nat m).comp hj) ht hw'' hnot hv
  filter_upwards [hesc _ hw] with i hi
  refine ⟨_, mem_image_of_mem _ (hs (show (⟨p, hpp⟩ : P) ∈ _ from hpv)), ?_⟩
  rintro ⟨a, ha, q, hq, he⟩
  rw [iterate_normalizerConj, iterate_conj] at he
  apply hi _ (P.inv_mem hq)
  change (s ^ (j i - m) * p * (s ^ (j i - m))⁻¹) * g i * q⁻¹ ∈ W
  rw [← he, mul_inv_cancel_right]
  exact ha

variable {J : Type*} [Fintype J] [FirstCountableTopology G] [T2Space G]
  [FirstCountableTopology P] [LocallyCompactSpace P] [MeasurableSpace P]
  [BorelSpace P] (m : Measure P) [m.IsHaarMeasure] [m.Regular]
  {k : ℕ} {q : G → J → ℝ}

/-- An exceptional contracting limit gives a nontrivial shearing limit
in the expanding group. -/
theorem exists_expanding_limit (A : CosetSamples P q k)
    (hb : DilationBase D B) (hx : range A.x ⊆ interior B)
    (hq : Continuous q) (hs : ∀ x y : G, q x = q y ↔ x⁻¹ * y ∈ P)
    (hfix : ∀ b : G, (∀ u : P, q (u.val * b) = q b) → b ∈ Subgroup.normalizer (P : Set G))
    (hw : IsCompact W) (hw1 : W ∈ 𝓝 1)
    (hg : Tendsto g atTop (𝓝 1)) (hj : Tendsto j atTop atTop)
    (hgj : Tendsto (fun i ↦ (s ^ j i)⁻¹ * g i * s ^ j i) atTop (𝓝 w))
    (hw' : w ∈ contractingSubgroup s) (hout : w ∉ restrictedGroup C P) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ b ∈ contractingSubgroup s⁻¹,
      q b ≠ q 1 ∧ ShearingLimit P m (fun n ↦ D^[n] '' B) (g ∘ φ) q (q b) := by
  obtain ⟨R, δ, hr, hgap, hd, he⟩ := exists_dilation_exit hc hq hs hb hw hw1 hg
    (early_escape C hρ hc hn hp hb.nhds hw hj hgj hw' hout)
  have hD (n : ℕ) : ∃ a : G, ∀ z : P, (D^[n] z).val = a * z.val * a⁻¹ :=
    ⟨s ^ n, fun z ↦ by rw [iterate_normalizerConj, iterate_conj]⟩
  obtain ⟨φ, L, hφ, ⟨z, hz, hne⟩, hl⟩ :=
    A.exists_limit hb.compact hx hw hD hq hs hd he
  have hφ' := hφ.tendsto_atTop
  have hr' := hr.comp hφ'
  have hl' : DilationLimit D (R ∘ φ) (g ∘ φ) q L := hl
  have hlift := scaledLifts_of_gap C hρ hn hp (hg.comp hφ') (j := j ∘ φ)
    (hgap.comp hφ') hr' (hgj.comp hφ')
  have hsmall : ∀ᶠ i in atTop, ∀ u ∈ D^[R (φ i)] '' B,
      u.val * g (φ i) ∈ W * (P : Set G) := (hφ'.eventually he).mono fun _ h ↦ h.1
  obtain ⟨b, hbp, heq⟩ := hlift.represents hw hsmall hq hs hl' (interior_subset hz)
  refine ⟨φ, hφ, b, hbp, heq ▸ ?_, ?_⟩
  · exact hne
  · rw [heq]
    exact hl'.shearingLimit hb hr' hq hs hfix hlift hw hsmall hz

end Ratner.Shearing
