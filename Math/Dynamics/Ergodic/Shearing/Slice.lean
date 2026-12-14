module

public import Math.Dynamics.Ergodic.Shearing.Enlargement
public import Math.LinearAlgebra.Radical.Product
import Math.Dynamics.Ergodic.Shearing.Affine
import Mathlib.Analysis.Matrix.Normed

/-!
# Transverse returns in the radical slice

Factor each small displacement through a normal subgroup of measure
symmetries and its transverse subgroup. Move the endpoints inside
the normal subgroup to realize the transverse factor as an actual
return. A positive normalizer orbit is the other possibility.
-/

public section

open Set Filter MeasureTheory Matrix Topology MulAction
open scoped ENNReal Matrix.Norms.Operator

namespace Ratner

variable {G X ι : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [Fintype ι] [DecidableEq ι] {ρ : G →* GeneralLinearGroup ι ℝ} {N U : Subgroup G}
  [N.Normal] (hρ : IsClosedEmbedding ρ) (hn : IsClosed (N : Set G))

omit [IsTopologicalGroup G] in
include hρ hn in
/-- Correct each element near the identity by a member of the normal
subgroup so that the image belongs to the radical slice. -/
theorem exists_slice_factor :
    ∃ f : G → G, Tendsto f (𝓝 1) (𝓝 1) ∧
      (∀ g, ρ (f g) ∈ radicalSlice ρ.range (N.map ρ)) ∧
      ∀ᶠ g in 𝓝 1, f g * g⁻¹ ∈ N := by
  have hn' : ρ.range ≤ Subgroup.normalizer (N.map ρ : Set (GeneralLinearGroup ι ℝ)) := by
    rw [ρ.range_eq_map]
    exact (Subgroup.map_mono Subgroup.le_normalizer_of_normal).trans (Subgroup.le_normalizer_map ρ)
  obtain ⟨a, ha, ha1, hs, he⟩ := exists_local_radicalSlice_factor hρ.isClosed_range
    (hρ.isClosedMap _ hn) (Subgroup.map_le_range ρ N) hn'
  choose f hf using fun g : G ↦ MonoidHom.mem_range.mp (radicalSlice_le _ _ (hs (ρ g)))
  have ht : Tendsto ρ (𝓝 1) (𝓝 1) := (map_one ρ) ▸ hρ.continuous.continuousAt
  refine ⟨f, ?_, fun g ↦ (hf g).symm ▸ hs (ρ g), ?_⟩
  · rw [hρ.isEmbedding.tendsto_nhds_iff, map_one]
    have ht' := ha.tendsto.comp ht
    rw [ha1] at ht'
    exact ht'.congr (fun g ↦ (hf _).symm)
  · filter_upwards [ht.eventually (eventually_nhdsWithin_iff.mp he)] with g hg
    rw [← Subgroup.mem_map_iff_mem hρ.injective, map_mul, map_inv, hf]
    simpa only [_root_.mul_inv_rev, inv_inv] using (N.map ρ).inv_mem (hg ⟨g, rfl⟩)

variable [T2Space G] [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X] [MulAction G X] [ContinuousSMul G X] {μ : Measure X}
  [IsProbabilityMeasure μ] [SMulInvariantMeasure N X μ]

include hρ hn

/-- Return pairs in the slice, with both endpoints in any prescribed
measurable set of sufficiently large measure. -/
theorem exists_slice_returns {x : X} (hfull : μ (orbit G x)ᶜ = 0)
    (hz : ∀ y, μ (orbit (Subgroup.normalizer (↑(N ⊔ U) : Set G)) y) = 0) :
    ∃ ε : ℝ≥0∞, 0 < ε ∧ ∀ Q : Set X, MeasurableSet Q → μ Qᶜ < ε →
      ∃ (c : ℕ → G) (a : ℕ → X), Tendsto c atTop (𝓝 1) ∧
        ∀ i, ρ (c i) ∈ radicalSlice ρ.range (N.map ρ) ∧
          c i ∉ Subgroup.normalizer (U : Set G) ∧ a i ∈ Q ∧ c i • a i ∈ Q := by
  have := secondCountableTopology_of_closed_linear hρ
  have := locallyCompactSpace_of_closed_linear hρ
  have : SecondCountableTopology N := Topology.IsEmbedding.subtypeVal.secondCountableTopology
  have : LocallyCompactSpace N := hn.locallyCompactSpace
  let : MeasurableSpace N := borel N
  have : BorelSpace N := ⟨rfl⟩
  obtain ⟨ε, he, V, hv, hQ⟩ := exists_affine_pair (μ := μ) hn Measure.haar
  refine ⟨ε, he, fun Q hq hqe ↦ ?_⟩
  obtain ⟨A, ha, ha'⟩ := hQ Q hq hqe
  have hp : μ (A ∩ orbit G x) ≠ 0 := by
    rwa [measure_congr (show A ∩ orbit G x =ᵐ[μ] A from
      (show ∀ᵐ y ∂μ, y ∈ orbit G x from hfull).mono fun y hy ↦ and_iff_left hy)]
  obtain ⟨y, hy, g, hg, hr⟩ := exists_transverse_returns x hp hz
  obtain ⟨f, hf, hs, hm⟩ := exists_slice_factor hρ hn
  have h : ∀ᶠ i in atTop, f (g i) ∉ Subgroup.normalizer (U : Set G) ∧
      ∃ a ∈ Q, f (g i) • a ∈ Q := by
    filter_upwards [hg hv, (hf.comp hg) hv, hg.eventually hm] with i hi hi' hm'
    refine ⟨fun h ↦ (hr i).1 ?_, ha' _ hy _ hi (hr i).2 _ hi' hm'⟩
    have h' := Subgroup.inf_normalizer_le_normalizer_sup N U
      (show f (g i) ∈ _ ⊓ _ from ⟨Subgroup.le_normalizer_of_normal (Subgroup.mem_top _), h⟩)
    have hh : f (g i) * (g i)⁻¹ ∈ N ⊔ U := (le_sup_left : N ≤ N ⊔ U) hm'
    simpa using Subgroup.mul_mem _ (Subgroup.inv_mem _ (Subgroup.le_normalizer hh)) h'
  obtain ⟨j, hj⟩ := eventually_atTop.mp h
  choose a ha hq' using fun i ↦ (hj (i + j) (Nat.le_add_left _ _)).2
  exact ⟨fun i ↦ f (g (i + j)), a, (hf.comp hg).comp (tendsto_add_atTop_nat j), fun i ↦
    ⟨hs _, (hj _ (Nat.le_add_left j i)).1, ha i, hq' i⟩⟩

end Ratner
