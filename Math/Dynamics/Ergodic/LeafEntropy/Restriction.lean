module

public import Math.Dynamics.Ergodic.LeafEntropy.OrbitLabel
public import Math.Dynamics.Ergodic.LeafEntropy.Expansion
public import Math.Dynamics.Ergodic.LeafEntropy.Monotonicity

/-!
# Restricting an increasing partition to a smaller leaf group

For a closed subgroup, each restricted atom is the intersection of an
original atom and a subgroup orbit. On a free full leaf, compactness of
the original set of representatives gives the required compactness for
the smaller leaf. An orbit support restriction then preserves entropy.
-/

public section

open MeasureTheory MeasurableSpace Set MulAction
open scoped ENNReal Topology

namespace Ratner.LeafEntropy

section Restrict

variable {X V W Y : Type*} [MeasurableSpace X] [CountablyGenerated X]
  [TopologicalSpace X] [T2Space X] [OpensMeasurableSpace X]
  [Group W] [TopologicalSpace W] [MulAction W X]
  [Group V] [TopologicalSpace V] [IsTopologicalGroup V] [MeasurableSpace V]
  [BorelSpace V] [SigmaCompactSpace V] [MulAction V X] [ContinuousSMul V X]
  [MeasurableSMul₂ V X] [MeasurableSpace Y] [MeasurableEq Y] {μ : Measure X}
  (ι : V →* W) (hi : Topology.IsClosedEmbedding ι)
  (ha : ∀ (v : V) (x : X), ι v • x = v • x)
  (m : Measure V) [m.IsHaarMeasure] [m.IsMulRightInvariant]
  (η : SubordinatePartition μ W Y)

include m in
/-- Cut measurable atoms down to single orbits when the corresponding
group subsets are bounded and contain identity neighborhoods. -/
theorem exists_subordinate_orbitLabel {a : X → Y} (ha : Measurable a)
    (hb : ∀ᵐ x ∂μ, ∃ K : Set V, IsCompact K ∧ leafSet V a x ⊆ K)
    (hopen : ∀ᵐ x ∂μ, leafSet V a x ∈ 𝓝 1) :
    ∃ ξ : SubordinatePartition μ V (Y × (Finset ℕ → ℝ≥0∞)),
      ∀ᵐ x ∂μ, atom ξ.label x = atom a x ∩ orbit V x := by
  have heq : ∀ᵐ x ∂μ, atom (orbitLabel m a) x = atom a x ∩ orbit V x := by
    filter_upwards [hb, hopen] with x h hx
    obtain ⟨K, hk, hsub⟩ := h
    exact atom_orbitLabel m (m.measure_pos_of_mem_nhds hx).ne'
      ((measure_mono hsub).trans_lt hk.measure_lt_top).ne
  refine ⟨⟨orbitLabel m a, measurable_orbitLabel m ha, ?_, ?_⟩, heq⟩
  · filter_upwards [hb, heq] with x h hx
    obtain ⟨K, hk, hsub⟩ := h
    refine ⟨K, hk, ?_⟩
    rw [hx]
    rintro _ ⟨hy, v, rfl⟩
    exact ⟨v, hsub hy, rfl⟩
  · filter_upwards [hopen, heq] with x h hx
    apply Filter.mem_of_superset h
    intro v hv
    change v • x ∈ atom (orbitLabel m a) x
    rw [hx]
    exact ⟨hv, v, rfl⟩

include hi ha m in
/-- A subordinate partition restricts to every closed subgroup on almost
surely free leaves. The new label space is standard Borel if `Y` is. -/
theorem exists_subordinate_inter_orbit
    (hf : ∀ᵐ x ∂μ, Function.Injective (fun w : W ↦ w • x)) :
    ∃ ξ : SubordinatePartition μ V (Y × (Finset ℕ → ℝ≥0∞)),
      ∀ᵐ x ∂μ, atom ξ.label x = atom η.label x ∩ orbit V x := by
  have hb : ∀ᵐ x ∂μ, ∃ K : Set V, IsCompact K ∧ leafSet V η.label x ⊆ K := by
    filter_upwards [η.bounded, hf] with x hx hinj
    obtain ⟨K, hk, hsub⟩ := hx
    refine ⟨ι ⁻¹' K, hi.isCompact_preimage hk, ?_⟩
    intro v hv
    obtain ⟨w, hw, he⟩ := hsub hv
    have he' : w = ι v := hinj (he.trans (ha v x).symm)
    exact Set.mem_preimage.mpr (he' ▸ hw)
  have hopen : ∀ᵐ x ∂μ, leafSet V η.label x ∈ 𝓝 1 := by
    filter_upwards [η.interior] with x hx
    have h : ι ⁻¹' leafSet W η.label x ∈ 𝓝 1 :=
      hi.continuous.continuousAt.preimage_mem_nhds (by rw [map_one]; exact hx)
    simpa only [leafSet, preimage_ofPred_eq, ha] using h
  exact exists_subordinate_orbitLabel m η.measurable hb hopen

end Restrict

variable {X V W Y R : Type*} [MeasurableSpace X]
  [Group W] [TopologicalSpace W] [MulAction W X]
  [Group V] [TopologicalSpace V] [MulAction V X]
  [MeasurableSpace Y] [MeasurableSpace R] {μ : Measure X}
  (A : ExpandingAction μ V)
  {η : SubordinatePartition μ W Y} {ξ : SubordinatePartition μ V R}

/-- Intersecting each atom with the smaller orbit preserves refinement. -/
theorem increasing_inter_orbit (hη : η.Increasing A.T)
    (he : ∀ᵐ x ∂μ, atom ξ.label x = atom η.label x ∩ orbit V x) :
    ξ.Increasing A.T := by
  filter_upwards [hη, he, A.preserving.quasiMeasurePreserving.ae he] with x h hx ht
  rw [hx]
  intro y hy
  change A.T y ∈ atom ξ.label (A.T x) at hy
  rw [ht] at hy
  obtain ⟨hy, v, hv⟩ := hy
  refine ⟨h hy, A.D.symm v, A.T.injective ?_⟩
  rw [A.equivariant, A.D.apply_symm_apply]
  exact hv

variable [StandardBorelSpace X] [Nonempty X] [IsProbabilityMeasure μ]
  [MeasurableEq Y] [MeasurableEq R]

/-- When points of the support in a full orbit all lie on a single
smaller orbit, restriction preserves the conditional entropy. -/
theorem conditionalLabelEntropy_eq_of_support
    (he : ∀ᵐ x ∂μ, atom ξ.label x = atom η.label x ∩ orbit V x)
    {s : Set X} (hs : ∀ᵐ x ∂μ, x ∈ s)
    (h : ∀ x ∈ s, ∀ y ∈ s, y ∈ orbit W x → y ∈ orbit V x) :
    conditionalLabelEntropy μ (η.label ∘ A.T) η.label =
      conditionalLabelEntropy μ (ξ.label ∘ A.T) ξ.label := by
  let u := {x | x ∈ s ∧ atom ξ.label x = atom η.label x ∩ orbit V x ∧
    atom η.label x ⊆ orbit W x}
  have hu : ∀ᵐ x ∂μ, x ∈ u := hs.and (he.and η.ae_atom_subset_orbit)
  have heq : ∀ x ∈ u, ∀ y ∈ u, η.label y = η.label x ↔ ξ.label y = ξ.label x := by
    intro x hx y hy
    change y ∈ atom η.label x ↔ y ∈ atom ξ.label x
    rw [hx.2.1]
    exact ⟨fun hm ↦ ⟨hm, h x hx.1 y hy.1 (hx.2.2 hm)⟩, And.left⟩
  exact conditionalLabelEntropy_congr_of_atoms (s := u ∩ A.T ⁻¹' u) η.measurable
    (η.measurable.comp A.T.measurable) ξ.measurable
    (hu.and (A.preserving.quasiMeasurePreserving.ae hu))
    (fun x hx y hy ↦ heq x hx.1 y hy.1)
    (fun x hx y hy ↦ heq (A.T x) hx.2 (A.T y) hy.2)

/-- On a restricted atom the translated labels have the same fibers.
The conditioning partition is finer, so its conditional entropy is smaller. -/
theorem conditionalLabelEntropy_le_inter_orbit
    (he : ∀ᵐ x ∂μ, atom ξ.label x = atom η.label x ∩ orbit V x) :
    conditionalLabelEntropy μ (ξ.label ∘ A.T) ξ.label ≤
      conditionalLabelEntropy μ (η.label ∘ A.T) η.label := by
  have h : conditionalLabelEntropy μ (ξ.label ∘ A.T) ξ.label =
      conditionalLabelEntropy μ (η.label ∘ A.T) ξ.label := by
    apply lintegral_congr_ae
    filter_upwards [he, A.preserving.quasiMeasurePreserving.ae he, ae_mem_atom ξ.measurable μ]
      with x hx htx hm
    apply congrArg atomInformation
    apply measure_congr
    filter_upwards [hm] with y hy
    change A.T y ∈ atom ξ.label (A.T x) ↔ A.T y ∈ atom η.label (A.T x)
    rw [htx, mem_inter_iff]
    rw [hx] at hy
    obtain ⟨-, v, rfl⟩ := hy
    exact and_iff_left_of_imp fun _ ↦ ⟨A.D v, (A.equivariant v x).symm⟩
  rw [h]
  apply conditionalLabelEntropy_mono_of_ae ξ.measurable (η.measurable.comp A.T.measurable)
    η.measurable
  filter_upwards [he, ae_mem_atom ξ.measurable μ] with x hx hm
  filter_upwards [hm] with y hy
  rw [hx] at hy
  exact hy.1

end Ratner.LeafEntropy
