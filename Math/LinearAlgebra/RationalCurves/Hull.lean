module

public import Math.LinearAlgebra.RationalCurves.Irreducible
import Math.Dynamics.Ergodic.AlgebraicSupport.Coset
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem

/-!
# The algebraic hull of a family of irreducible sets

In a family of irreducible sets closed under products, choose a set
through the identity whose prime vanishing ideal has minimal height.
Its algebraic hull contains all the other sets through the identity.
This hull is a subgroup.
-/

@[expose] public section

open Set MvPolynomial
open scoped Pointwise

namespace Ratner

variable {G ι : Type*} {c : G → ι → ℝ} {S T : Set G}

/-- The common zero locus of all polynomials that vanish on `S`. -/
def algebraicHull (c : G → ι → ℝ) (S : Set G) : Set G :=
  {x | ∀ p : MvPolynomial ι ℝ, (∀ y ∈ S, eval (c y) p = 0) → eval (c x) p = 0}

theorem subset_algebraicHull (c : G → ι → ℝ) (S : Set G) : S ⊆ algebraicHull c S :=
  fun x hx _ hp ↦ hp x hx

theorem algebraicHull_minimal (hST : S ⊆ T) (hT : AlgebraicSet c T) :
    algebraicHull c S ⊆ T :=
  fun x hx ↦ hT x fun p hp ↦ hx p fun _ hy ↦ hp _ (hST hy)

theorem algebraicSet_algebraicHull (c : G → ι → ℝ) (S : Set G) :
    AlgebraicSet c (algebraicHull c S) :=
  fun _ h p hp ↦ h p fun _ hx ↦ hx p hp

variable [Group G] (ha : AlgebraicTranslations c)

include ha

theorem algebraicHull_mul_subset {M : Set G} (hM : AlgebraicSet c M) (h : S * T ⊆ M) :
    algebraicHull c S * algebraicHull c T ⊆ M := by
  have hr (a : G) : AlgebraicSet c ((a * ·) ⁻¹' M) := by simpa using ha _ hM a 1
  have hl (a : G) : AlgebraicSet c ((· * a) ⁻¹' M) := by simpa using ha _ hM 1 a
  rintro _ ⟨a, ha', b, hb', rfl⟩
  apply algebraicHull_minimal (S := S) _ (hl b) ha'
  intro x hx
  refine algebraicHull_minimal (S := T) ?_ (hr x) hb'
  exact fun _ hy ↦ h (mul_mem_mul hx hy)

open AlgebraicSet

/-- The algebraic hull of a single admissible irreducible set is an
algebraic subgroup containing all admissible irreducible sets through
the identity. Admissibility must be preserved by products. -/
theorem exists_subgroup_algebraicHull [Finite ι] {D : Set G → Prop} (he : D {1})
    (hm : ∀ S T, D S → D T → D (S * T)) :
    ∃ (S : Set G) (H : Subgroup G), D S ∧ 1 ∈ S ∧ AlgebraicallyIrreducible c S ∧
      (H : Set G) = algebraicHull c S ∧
      ∀ T, D T → 1 ∈ T → AlgebraicallyIrreducible c T → T ⊆ H := by
  let A := {S : Set G | D S ∧ 1 ∈ S ∧ AlgebraicallyIrreducible c S}
  let f := fun S ↦ (equations c S).height
  have hne : (f '' A).Nonempty :=
    ⟨_, {1}, ⟨he, rfl, AlgebraicallyIrreducible.singleton _ _⟩, rfl⟩
  obtain ⟨_, ⟨S, hs, rfl⟩, hmin⟩ := wellFounded_lt.has_min _ hne
  have hmul (T : Set G) (ht : T ∈ A) : S * T ⊆ algebraicHull c S := by
    have hi := hs.2.2.mul ha ht.2.2
    have hst : S * T ∈ A :=
      ⟨hm _ _ hs.1 ht.1, by simpa using mul_mem_mul hs.2.1 ht.2.1, hi⟩
    have heq : equations c (S * T) ≤ equations c S := by
      intro p hp
      exact mem_equations.mpr fun x hx ↦ mem_equations.mp hp x (Set.subset_mul_left _ ht.2.1 hx)
    have := hi.isPrime
    have hEq := (equations c (S * T)).eq_of_le_of_height_le heq
      (le_of_not_gt (hmin _ ⟨_, hst, rfl⟩))
    intro x hx p hp
    exact mem_equations.mp (hEq.symm ▸ mem_equations.mpr hp : p ∈ equations c (S * T)) x hx
  have h1 := subset_algebraicHull c S hs.2.1
  have halg := algebraicSet_algebraicHull c S
  have hprod := mul_subset_iff.mp (algebraicHull_mul_subset ha halg (hmul S hs))
  let H : Subgroup G := {
    carrier := algebraicHull c S
    one_mem' := h1
    mul_mem' := fun ha hb ↦ hprod _ ha _ hb
    inv_mem' := halg.inv_mem ha h1 hprod }
  exact ⟨S, H, hs.1, hs.2.1, hs.2.2, rfl, fun T ht h1 hi ↦
    (Set.subset_mul_right T hs.2.1).trans (hmul T ⟨ht, h1, hi⟩)⟩

end Ratner
