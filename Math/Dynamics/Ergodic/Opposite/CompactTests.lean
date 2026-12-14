module

public import Math.Dynamics.Ergodic.Opposite.CoreTests

/-!
# Compact returns modulo the expanding subgroup

Test each fixed element of the expanding subgroup at the conjugated
scales. A compact return means that a subsequence of the corresponding
products stays bounded after multiplication on the right by subgroup
elements. The tests are preserved by a continuous representation
and by conjugation with a fixed power of the split element.
-/

@[expose] public section

open Set Filter
open scoped Topology

namespace Ratner.Opposite

variable {G H : Type*} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]
  {s : G} {P : Subgroup G} {j : ℕ → ℕ} {g : ℕ → G}

/-- One fixed translate has a compact return modulo the subgroup. -/
def CompactTest (P : Subgroup G) (s : G) (j : ℕ → ℕ) (g : ℕ → G) (p : G) : Prop :=
  ∃ K : Set G, IsCompact K ∧
    ∃ᶠ n in atTop, ∃ q ∈ P, (s ^ j n * p * (s ^ j n)⁻¹) * g n * q ∈ K

/-- Each fixed translate has a compact return modulo the subgroup. -/
def CompactTests (P : Subgroup G) (s : G) (j : ℕ → ℕ) (g : ℕ → G) : Prop :=
  ∀ p ∈ P, CompactTest P s j g p

theorem not_compactTest {p : G} :
    ¬ CompactTest P s j g p ↔ ∀ K : Set G, IsCompact K →
      ∀ᶠ n in atTop, ∀ q ∈ P, (s ^ j n * p * (s ^ j n)⁻¹) * g n * q ∉ K := by
  simp only [CompactTest, not_exists, not_and, not_frequently]

theorem not_compactTests :
    ¬ CompactTests P s j g ↔ ∃ p ∈ P, ∀ K : Set G, IsCompact K →
      ∀ᶠ n in atTop, ∀ q ∈ P, (s ^ j n * p * (s ^ j n)⁻¹) * g n * q ∉ K := by
  simp only [CompactTests, not_forall, exists_prop, not_compactTest]

theorem CompactTest.map {p : G} (h : CompactTest P s j g p) {ρ : G →* H} (hc : Continuous ρ) :
    CompactTest (P.map ρ) (ρ s) j (ρ ∘ g) (ρ p) := by
  obtain ⟨K, hk, hr⟩ := h
  refine ⟨ρ '' K, hk.image hc, hr.mono fun n hn ↦ ?_⟩
  obtain ⟨q, hq, hmem⟩ := hn
  refine ⟨ρ q, Subgroup.mem_map_of_mem ρ hq, _, hmem, ?_⟩
  simp only [map_mul, map_pow, map_inv, Function.comp_apply]

theorem CompactTests.map (h : CompactTests P s j g) {ρ : G →* H} (hc : Continuous ρ) :
    CompactTests (P.map ρ) (ρ s) j (ρ ∘ g) := by
  rintro _ ⟨p, hp, rfl⟩
  exact (h p hp).map hc

theorem CompactTest.conj [IsTopologicalGroup G] {p : G} {m : ℕ}
    (h : CompactTest P s j g ((s ^ m)⁻¹ * p * s ^ m))
    (hn : s ∈ Subgroup.normalizer (P : Set G)) :
    CompactTest P s j (fun n ↦ s ^ m * g n * (s ^ m)⁻¹) p := by
  obtain ⟨K, hk, hr⟩ := h
  let f (x : G) := s ^ m * x * (s ^ m)⁻¹
  have hf : Continuous f := by unfold f; fun_prop
  refine ⟨f '' K, hk.image hf, hr.mono fun n hn' ↦ ?_⟩
  obtain ⟨q, hq, hmem⟩ := hn'
  refine ⟨_, (Subgroup.mem_normalizer_iff.mp (pow_mem hn m) q).mp hq, _, hmem, ?_⟩
  unfold f
  group

theorem CompactTests.conj [IsTopologicalGroup G] (h : CompactTests P s j g)
    (hn : s ∈ Subgroup.normalizer (P : Set G)) (m : ℕ) :
    CompactTests P s j (fun n ↦ s ^ m * g n * (s ^ m)⁻¹) := by
  intro p hp
  exact (h _ ((Subgroup.mem_normalizer_iff''.mp (pow_mem hn m) p).mp hp)).conj hn

theorem CompactTest.subseq [FirstCountableTopology G] {p : G} (h : CompactTest P s j g p) :
    ∃ (φ : ℕ → ℕ) (q : ℕ → G) (a : G), StrictMono φ ∧ (∀ n, q n ∈ P) ∧
      Tendsto (fun n ↦ (s ^ j (φ n) * p * (s ^ j (φ n))⁻¹) * g (φ n) * q n)
        atTop (𝓝 a) := by
  obtain ⟨K, hk, hr⟩ := h
  obtain ⟨u, hu, h⟩ := extraction_of_frequently_atTop hr
  choose v hv hv' using h
  obtain ⟨a, _, r, hr, ht⟩ := hk.tendsto_subseq hv'
  exact ⟨u ∘ r, v ∘ r, a, hu.comp hr, fun n ↦ hv (r n), ht⟩

theorem CompactTests.subseq [FirstCountableTopology G] (h : CompactTests P s j g)
    {p : G} (hp : p ∈ P) :
    ∃ (φ : ℕ → ℕ) (q : ℕ → G) (a : G), StrictMono φ ∧ (∀ n, q n ∈ P) ∧
      Tendsto (fun n ↦ (s ^ j (φ n) * p * (s ^ j (φ n))⁻¹) * g (φ n) * q n)
        atTop (𝓝 a) :=
  (h p hp).subseq

end Ratner.Opposite
