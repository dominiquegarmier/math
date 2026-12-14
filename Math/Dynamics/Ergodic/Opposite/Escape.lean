module

public import Math.Dynamics.Ergodic.Opposite.CompactFactors
public import Math.Dynamics.Ergodic.Opposite.RestrictionGL

/-!
# Escape modulo the expanding subgroup

Suppose the backward conjugates of a sequence converge to a contracting
element. Compact returns for every expanding translate would put the
limit in the opposite subgroup. Thus a limit outside that subgroup
gives one fixed expanding translate that escapes every compact set
modulo the expanding subgroup.
-/

public section

open Set Filter Ratner.LeafEntropy
open scoped Topology

namespace Ratner.Opposite

variable {E : Type*} [NormedRing E] [NormedAlgebra ℝ E] [FiniteDimensional ℝ E]
  {ι : Type*} [Fintype ι] {j : ℕ → ℕ}

/-- Compact returns force the limiting contracting element into the opposite group. -/
theorem mem_negativeGroup_of_small_tests {s w : Eˣ} {P : Subgroup Eˣ} {g : ℕ → Eˣ}
    (C : DiagonalAction (conjLinear s) ι) (hc : IsClosed (P : Set Eˣ))
    (hn : s ∈ Subgroup.normalizer (P : Set Eˣ)) (hp : P ≤ contractingSubgroup s⁻¹)
    (hj : Tendsto j atTop atTop)
    (hg : Tendsto (fun n ↦ (s ^ j n)⁻¹ * g n * s ^ j n) atTop (𝓝 w))
    (hw : w ∈ contractingSubgroup s)
    (h : ∀ᶠ p in 𝓝 (1 : Eˣ), p ∈ P → CompactTest P s j g p) : w ∈ negativeGroup C P := by
  have hm : ∀ᶠ m : ℕ in atTop, s ^ m * w * (s ^ m)⁻¹ ∈ spaceStabilizer (coreSpace C P) :=
    eventually_mem_spaceStabilizer_core C hc hp
      (eventually_factor_of_small_tests C hc hn hp hj hg h hw)
  obtain ⟨m, hm⟩ := hm.exists
  exact ⟨hw, (Subgroup.mem_normalizer_iff.mp (Subgroup.le_normalizer
    (pow_mem (mem_spaceStabilizer_coreSpace C hn) m)) w).mpr hm⟩

theorem CompactTests.mem_negativeGroup {s w : Eˣ} {P : Subgroup Eˣ} {g : ℕ → Eˣ}
    (C : DiagonalAction (conjLinear s) ι) (hc : IsClosed (P : Set Eˣ))
    (hn : s ∈ Subgroup.normalizer (P : Set Eˣ)) (hp : P ≤ contractingSubgroup s⁻¹)
    (hj : Tendsto j atTop atTop)
    (hg : Tendsto (fun n ↦ (s ^ j n)⁻¹ * g n * s ^ j n) atTop (𝓝 w))
    (hw : w ∈ contractingSubgroup s) (h : CompactTests P s j g) : w ∈ negativeGroup C P :=
  mem_negativeGroup_of_small_tests C hc hn hp hj hg hw (Eventually.of_forall h)

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {ρ : G →* Eˣ} {s w : G} {P : Subgroup G} {g : ℕ → G}
  (C : DiagonalAction (conjLinear (ρ s)) ι) (hρ : Topology.IsClosedEmbedding ρ)
  (hc : IsClosed (P : Set G)) (hn : s ∈ Subgroup.normalizer (P : Set G))
  (hp : P ≤ contractingSubgroup s⁻¹) (hj : Tendsto j atTop atTop)
  (hg : Tendsto (fun n ↦ (s ^ j n)⁻¹ * g n * s ^ j n) atTop (𝓝 w))
  (hw : w ∈ contractingSubgroup s)

include C hρ hc hn hp hj hg hw

/-- The compact return criterion in a closed linear group. -/
theorem mem_restrictedGroup_of_small_tests
    (h : ∀ᶠ p in 𝓝 (1 : G), p ∈ P → CompactTest P s j g p) :
    w ∈ restrictedGroup C P := by
  have hp' : P.map ρ ≤ contractingSubgroup (ρ s)⁻¹ := by
    rw [← map_inv]
    rintro _ ⟨p, hpp, rfl⟩
    exact (map_mem_contracting_iff hρ s⁻¹ p).mpr (hp hpp)
  have hg' : Tendsto (fun n ↦ (ρ s ^ j n)⁻¹ * (ρ ∘ g) n * ρ s ^ j n) atTop (𝓝 (ρ w)) := by
    simpa only [Function.comp_def, map_mul, map_inv, map_pow] using
      hρ.continuous.continuousAt.tendsto.comp hg
  refine mem_negativeGroup_of_small_tests C (hρ.isClosedMap _ hc) (map_mem_normalizer ρ hn)
    hp' hj hg' ((map_mem_contracting_iff hρ s w).mpr hw) ?_
  rw [hρ.isEmbedding.isInducing.nhds_eq_comap, map_one] at h
  obtain ⟨U, hu, hu'⟩ := mem_comap.mp h
  filter_upwards [hu] with p hp' hpm
  obtain ⟨a, ha, rfl⟩ := hpm
  exact (show CompactTest P s j g a from hu' (show a ∈ ρ ⁻¹' U from hp') ha).map hρ.continuous

theorem CompactTests.mem_restrictedGroup (h : CompactTests P s j g) :
    w ∈ restrictedGroup C P :=
  mem_restrictedGroup_of_small_tests C hρ hc hn hp hj hg hw (Eventually.of_forall h)

/-- Escape already occurs for a translate in any neighborhood of the identity. -/
theorem exists_escape_mem (hout : w ∉ restrictedGroup C P) {B : Set G} (hB : B ∈ 𝓝 1) :
    ∃ p ∈ B, p ∈ P ∧ ∀ K : Set G, IsCompact K →
      ∀ᶠ n in atTop, ∀ q ∈ P, (s ^ j n * p * (s ^ j n)⁻¹) * g n * q ∉ K := by
  by_contra h
  apply hout
  refine mem_restrictedGroup_of_small_tests C hρ hc hn hp hj hg hw ?_
  filter_upwards [hB] with p hpb hpp
  exact of_not_not fun hn' ↦ h ⟨p, hpb, hpp, not_compactTest.mp hn'⟩

/-- A limit outside the opposite subgroup forces escape modulo the expanding subgroup. -/
theorem exists_escape (hout : w ∉ restrictedGroup C P) :
    ∃ p ∈ P, ∀ K : Set G, IsCompact K →
      ∀ᶠ n in atTop, ∀ q ∈ P, (s ^ j n * p * (s ^ j n)⁻¹) * g n * q ∉ K :=
  not_compactTests.mp fun h ↦ hout (CompactTests.mem_restrictedGroup C hρ hc hn hp hj hg hw h)

end Ratner.Opposite
