module

public import Math.LinearAlgebra.Unipotent.AlgebraicSet

/-!
# Irreducible sets in polynomial coordinates

A nonempty set has prime vanishing ideal if and only if every cover
by two algebraic sets has a member that contains it. When translations
preserve algebraic sets, a product of two irreducible sets is irreducible.
-/

@[expose] public section

open Set MvPolynomial
open scoped Pointwise

namespace Ratner

variable {G ι : Type*} {c : G → ι → ℝ} {S T : Set G}

/-- Irreducibility of a set for the topology of polynomial zero loci in
the coordinates `c`. The set itself can be nonalgebraic. -/
structure AlgebraicallyIrreducible (c : G → ι → ℝ) (S : Set G) : Prop where
  /-- The set contains at least one point. -/
  nonempty : S.Nonempty
  /-- In a cover by two algebraic sets, one member contains all points. -/
  subset_or_subset : ∀ A B, AlgebraicSet c A → AlgebraicSet c B →
    S ⊆ A ∪ B → S ⊆ A ∨ S ⊆ B

/-- A polynomial zero locus in a coordinate system is algebraic. -/
theorem AlgebraicSet.zeroLocus (c : G → ι → ℝ) (p : MvPolynomial ι ℝ) :
    AlgebraicSet c {x | eval (c x) p = 0} := fun _ h ↦ h p fun _ hx ↦ hx

namespace AlgebraicallyIrreducible

open AlgebraicSet

theorem singleton (c : G → ι → ℝ) (x : G) : AlgebraicallyIrreducible c {x} := by
  refine ⟨singleton_nonempty _, fun _ _ _ _ h ↦ ?_⟩
  simpa only [singleton_subset_iff, mem_union] using h

theorem isPrime (h : AlgebraicallyIrreducible c S) : (equations c S).IsPrime := by
  rw [Ideal.isPrime_iff, Ideal.ne_top_iff_one]
  refine ⟨?_, fun {p q} hpq ↦ ?_⟩
  · obtain ⟨x, hx⟩ := h.nonempty
    exact fun he ↦ one_ne_zero ((map_one _).symm.trans (mem_equations.mp he x hx))
  · rw [mem_equations, mem_equations]
    apply h.subset_or_subset _ _ (zeroLocus c p) (zeroLocus c q)
    intro x hx
    simpa only [mem_union, mem_ofPred_eq, map_mul, mul_eq_zero] using
      mem_equations.mp hpq x hx

private theorem exists_separator {A : Set G} (hA : AlgebraicSet c A) (h : ¬S ⊆ A) :
    ∃ p, p ∈ equations c A ∧ p ∉ equations c S := by
  by_contra! hc
  exact h (hA.subset_of_equations fun p hp ↦ hc p hp)

theorem of_isPrime (hp : (equations c S).IsPrime) : AlgebraicallyIrreducible c S := by
  refine ⟨?_, fun A B ha hb h ↦ ?_⟩
  · by_contra hs
    exact (Ideal.ne_top_iff_one _).mp hp.ne_top
      (mem_equations.mpr fun x hx ↦ (hs ⟨x, hx⟩).elim)
  · by_contra! hn
    obtain ⟨p, hpa, hps⟩ := exists_separator ha hn.1
    obtain ⟨q, hqb, hqs⟩ := exists_separator hb hn.2
    refine hqs ((hp.mem_or_mem (x := p) ?_).resolve_left hps)
    refine mem_equations.mpr fun x hx ↦ ?_
    rw [map_mul, mul_eq_zero]
    exact (h hx).imp (mem_equations.mp hpa x) (mem_equations.mp hqb x)

variable [Group G] (ha : AlgebraicTranslations c)

include ha

private theorem algebraic_fiber {A : Set G} (hA : AlgebraicSet c A) (T : Set G) :
    AlgebraicSet c {x | ∀ y ∈ T, x * y ∈ A} := by
  have he : {x | ∀ y ∈ T, x * y ∈ A} = ⋂ y ∈ T, (fun x ↦ 1 * x * y) ⁻¹' A := by
    ext x
    simp
  rw [he]
  exact AlgebraicSet.iInter fun y ↦ AlgebraicSet.iInter fun _ ↦ ha _ hA _ _

/-- The product of two irreducible sets is irreducible. -/
theorem mul (hS : AlgebraicallyIrreducible c S) (hT : AlgebraicallyIrreducible c T) :
    AlgebraicallyIrreducible c (S * T) := by
  refine ⟨hS.nonempty.mul hT.nonempty, fun A B hA hB h ↦ ?_⟩
  have hs : S ⊆ {x | ∀ y ∈ T, x * y ∈ A} ∪ {x | ∀ y ∈ T, x * y ∈ B} := by
    intro x hx
    have ht : T ⊆ (fun y ↦ x * y * 1) ⁻¹' A ∪ (fun y ↦ x * y * 1) ⁻¹' B := by
      intro y hy
      simpa using h (mul_mem_mul hx hy)
    simpa only [mem_union, mem_ofPred_eq, subset_def, mem_preimage, mul_one] using
      hT.subset_or_subset _ _ (ha _ hA _ _) (ha _ hB _ _) ht
  rcases hS.subset_or_subset _ _ (algebraic_fiber ha hA T) (algebraic_fiber ha hB T) hs
      with h' | h'
  · exact Or.inl (mul_subset_iff.mpr fun x hx ↦ h' hx)
  · exact Or.inr (mul_subset_iff.mpr fun x hx ↦ h' hx)

end AlgebraicallyIrreducible

/-- To prove a property preserved by finite unions, it suffices to prove
it for irreducible subsets. The class of admissible sets must be stable
under intersection with polynomial zero loci. -/
theorem algebraic_induction [Finite ι] {D P : Set G → Prop}
    (hD : D S) (hz : ∀ T, D T → ∀ p : MvPolynomial ι ℝ, D (T ∩ {x | eval (c x) p = 0}))
    (he : P ∅) (hu : ∀ A B, P A → P B → P (A ∪ B))
    (hp : ∀ T, D T → AlgebraicallyIrreducible c T → P T) : P S := by
  by_contra h
  obtain ⟨M, -, hm, ⟨T, hT, ht, hh⟩, hmin⟩ := (AlgebraicSet.univ c).exists_minimal
    (P := fun M ↦ ∃ T ⊆ M, D T ∧ ¬P T) ⟨S, subset_univ _, hD, h⟩
  have slice (p : MvPolynomial ι ℝ) (hp : p ∉ AlgebraicSet.equations c T) :
      P (T ∩ {x | eval (c x) p = 0}) := by
    by_contra h'
    have hme := hmin _ inter_subset_left (hm.inter (AlgebraicSet.zeroLocus c p))
      ⟨_, inter_subset_inter hT Subset.rfl, hz T ht p, h'⟩
    exact hp (AlgebraicSet.mem_equations.mpr fun x hx ↦
      (show x ∈ M ∩ {x | eval (c x) p = 0} by rw [hme]; exact hT hx).2)
  apply hh
  apply hp T ht
  apply AlgebraicallyIrreducible.of_isPrime
  rw [Ideal.isPrime_iff, Ideal.ne_top_iff_one]
  refine ⟨?_, fun {p q} hpq ↦ ?_⟩
  · obtain ⟨x, hx⟩ := (Set.ne_empty_iff_nonempty (s := T)).mp (fun h ↦ hh (h.symm ▸ he))
    exact fun h ↦ one_ne_zero ((map_one _).symm.trans (AlgebraicSet.mem_equations.mp h x hx))
  · by_contra! hn
    apply hh
    have heq : T = (T ∩ {x | eval (c x) p = 0}) ∪ (T ∩ {x | eval (c x) q = 0}) := by
      rw [← inter_union_distrib_left, left_eq_inter]
      exact fun x hx ↦ by
        simpa only [mem_union, mem_ofPred_eq, map_mul, mul_eq_zero] using
          AlgebraicSet.mem_equations.mp hpq x hx
    rw [heq]
    exact hu _ _ (slice p hn.1) (slice q hn.2)

end Ratner
