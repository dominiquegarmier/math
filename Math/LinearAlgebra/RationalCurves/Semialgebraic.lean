module

public import Math.LinearAlgebra.RationalCurves.Interior

/-!
# Semialgebraic subsets of a subgroup

Suppose products of semialgebraic sets are semialgebraic. In a subgroup
`F`, take the common algebraic hull `H` of its irreducible semialgebraic
subsets through the identity. Each semialgebraic subset of `F` lies in
finitely many left cosets of `H`. Hence, near the identity, it lies in
`H`. Conversely, the identity component of `H` lies in `F`.
-/

public section

open Set MvPolynomial Topology Filter TauCeti
open scoped Pointwise

namespace Ratner

variable {G ι : Type*} [Group G] [Finite ι] {c : G → ι → ℝ}
  (ha : AlgebraicTranslations c)
  (hm : ∀ S T : Set G, IsSemialgebraic (c '' S) → IsSemialgebraic (c '' T) →
    IsSemialgebraic (c '' (S * T))) {F H : Subgroup G}

omit [Group G] in
private theorem isSemialgebraic_image_singleton (c : G → ι → ℝ) (x : G) :
    IsSemialgebraic (c '' {x}) := by
  rw [image_singleton]
  exact isSemialgebraic_singleton _

include ha hm in
/-- If `H` contains the irreducible pieces through the identity, then
finitely many left cosets of `H` cover each semialgebraic subset. -/
theorem exists_finite_cosets_of_semialgebraic
    (hH : ∀ T : Set G, T ⊆ F → IsSemialgebraic (c '' T) → 1 ∈ T →
      AlgebraicallyIrreducible c T → T ⊆ H) {S : Set G}
    (hS : S ⊆ F) (hs : IsSemialgebraic (c '' S)) :
    ∃ s : Finset G, ∀ y ∈ S, ∃ x ∈ s, x⁻¹ * y ∈ H := by
  classical
  refine algebraic_induction (c := c) (D := fun T ↦ T ⊆ F ∧ IsSemialgebraic (c '' T))
    (P := fun T ↦ ∃ s : Finset G, ∀ y ∈ T, ∃ x ∈ s, x⁻¹ * y ∈ H) ⟨hS, hs⟩ ?_
    ⟨∅, fun y hy ↦ hy.elim⟩ ?_ ?_
  · intro T ht p
    refine ⟨inter_subset_left.trans ht.1, ?_⟩
    change IsSemialgebraic (c '' (T ∩ c ⁻¹' {v | eval v p = 0}))
    rw [image_inter_preimage]
    exact ht.2.inter (isSemialgebraic_eval_eq_zero p)
  · rintro A B ⟨s, hs⟩ ⟨t, ht⟩
    refine ⟨s ∪ t, fun y hy ↦ ?_⟩
    rcases hy with hy | hy
    · obtain ⟨x, hx, he⟩ := hs y hy
      exact ⟨x, Finset.mem_union_left _ hx, he⟩
    · obtain ⟨x, hx, he⟩ := ht y hy
      exact ⟨x, Finset.mem_union_right _ hx, he⟩
  · intro T ht hi
    obtain ⟨x, hx⟩ := hi.nonempty
    have h1 : (1 : G) ∈ ({x⁻¹} : Set G) * T :=
      ⟨_, rfl, _, hx, inv_mul_cancel x⟩
    have hf : ({x⁻¹} : Set G) * T ⊆ F := by
      rintro _ ⟨a, rfl : a = x⁻¹, b, hb, rfl⟩
      exact F.mul_mem (F.inv_mem (ht.1 hx)) (ht.1 hb)
    have ht' := hH _ hf (hm _ _ (isSemialgebraic_image_singleton _ _) ht.2) h1
      ((AlgebraicallyIrreducible.singleton _ _).mul ha hi)
    exact ⟨{x}, fun _ hy ↦ ⟨_, Finset.mem_singleton_self x,
      ht' (mul_mem_mul (mem_singleton _) hy)⟩⟩

variable [TopologicalSpace G] [IsTopologicalGroup G]

/-- A set covered by finitely many cosets of a closed subgroup lies in
that subgroup near the identity. -/
theorem eventually_mem_of_finite_cosets (hH : IsClosed (H : Set G)) {S : Set G}
    {s : Finset G} (hs : ∀ y ∈ S, ∃ x ∈ s, x⁻¹ * y ∈ H) :
    ∀ᶠ y in 𝓝 (1 : G), y ∈ S → y ∈ H := by
  have ht (x : G) : ∀ᶠ y in 𝓝 (1 : G), x⁻¹ * y ∈ H → y ∈ H := by
    by_cases hx : x ∈ H
    · exact Eventually.of_forall fun y hy ↦ by simpa using H.mul_mem hx hy
    have hg : x⁻¹ * 1 ∈ (H : Set G)ᶜ := by simpa using hx
    filter_upwards [(hH.isOpen_compl.preimage (continuous_const_mul x⁻¹)).mem_nhds hg]
      with y hy hm
    exact (hy hm).elim
  filter_upwards [(eventually_all_finset s).mpr (fun x _ ↦ ht x)] with y hy hy'
  obtain ⟨x, hx, he⟩ := hs y hy'
  exact hy x hx he

include ha hm in
/-- A subgroup determines a single algebraic subgroup `H` whose
identity component it contains. All its semialgebraic subsets lie
in finite unions of left cosets of `H`. -/
theorem exists_subgroup_of_semialgebraic (hc : Continuous c) (hi : Function.Injective c)
    (F : Subgroup G) :
    ∃ H : Subgroup G, AlgebraicSet c (H : Set G) ∧
      (∀ x : H, x ∈ connectedComponent 1 → x.val ∈ F) ∧
      (∀ T : Set G, AlgebraicSet c T → (F : Set G) ⊆ T → (H : Set G) ⊆ T) ∧
      ∀ S : Set G, S ⊆ F → IsSemialgebraic (c '' S) →
        ∃ s : Finset G, ∀ y ∈ S, ∃ x ∈ s, x⁻¹ * y ∈ H := by
  let D := fun T : Set G ↦ T ⊆ F ∧ IsSemialgebraic (c '' T)
  have he : D {1} := ⟨singleton_subset_iff.mpr F.one_mem, isSemialgebraic_image_singleton _ _⟩
  have hd (S T : Set G) (hs : D S) (ht : D T) : D (S * T) := by
    refine ⟨?_, hm _ _ hs.2 ht.2⟩
    exact mul_subset_iff.mpr fun _ hx _ hy ↦ F.mul_mem (hs.1 hx) (ht.1 hy)
  obtain ⟨S, H, hs, -, hir, heq, hH⟩ := exists_subgroup_algebraicHull ha he hd
  refine ⟨H, ?_, hir.connectedComponent_subset hc hi hs.2 hs.1 heq,
    fun T ht hf ↦ ?_, fun S' hs' hi' ↦ ?_⟩
  · rw [heq]
    exact algebraicSet_algebraicHull _ _
  · rw [heq]
    exact algebraicHull_minimal (hs.1.trans hf) ht
  · exact exists_finite_cosets_of_semialgebraic ha hm
      (fun T hs ht ↦ hH T ⟨hs, ht⟩) hs' hi'

end Ratner
