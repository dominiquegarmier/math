module

public import Math.Algebra.AlgebraicSet
import Mathlib.Data.Fintype.Sum
import Mathlib.RingTheory.PrincipalIdealDomain

/-!
# A finite family of polynomial equations

Over finitely many coordinates, any family of polynomial equations has
a finite subfamily with the same zero set. Apply this to the differences
of two evaluations to keep all the distinctions made by a family of
polynomials.
-/

public section

open Set MvPolynomial

namespace Ratner

variable {ι κ : Type*} [Finite ι]

/-- In finitely many variables, a finite subfamily suffices to impose
all the equations in a given family. -/
theorem exists_finite_equations (f : κ → MvPolynomial ι ℝ) :
    ∃ s : Finset κ, ∀ x : ι → ℝ, (∀ k ∈ s, eval x (f k) = 0) ↔ ∀ k, eval x (f k) = 0 := by
  classical
  have hfg := (isNoetherianRing_iff_ideal_fg _).mp inferInstance (Ideal.span (range f))
  obtain ⟨t, ht, he⟩ := (Submodule.fg_span_iff_fg_span_finset_subset (range f)).mp hfg
  have h : ∀ p : t, ∃ k, f k = p.val := fun p ↦ ht p.property
  choose k hk using h
  refine ⟨Finset.univ.image k, fun x ↦ ⟨fun hx i ↦ ?_, fun hx i _ ↦ hx i⟩⟩
  have hs : Ideal.span (range f) ≤ RingHom.ker (eval x) := by
    rw [show Ideal.span (range f) = Ideal.span (t : Set (MvPolynomial ι ℝ)) from he]
    apply Ideal.span_le.mpr
    intro p hp
    apply RingHom.mem_ker.mpr
    have hh : f (k ⟨p, hp⟩) = p := hk ⟨p, hp⟩
    rw [← hh]
    exact hx _ (Finset.mem_image_of_mem k (Finset.mem_univ _))
  exact RingHom.mem_ker.mp (hs (Ideal.subset_span (mem_range_self i)))

/-- A finite subfamily distinguishes the same pairs of points. -/
theorem exists_finite_separating_subfamily (f : κ → MvPolynomial ι ℝ) :
    ∃ s : Finset κ, ∀ x y : ι → ℝ,
      (∀ k ∈ s, eval x (f k) = eval y (f k)) ↔ ∀ k, eval x (f k) = eval y (f k) := by
  let _ := Fintype.ofFinite ι
  let q : κ → MvPolynomial (ι ⊕ ι) ℝ := fun k ↦
    rename Sum.inl (f k) - rename Sum.inr (f k)
  obtain ⟨s, hs⟩ := exists_finite_equations q
  refine ⟨s, fun x y ↦ ?_⟩
  simpa only [q, map_sub, eval_rename, Function.comp_def, Sum.elim_inl, Sum.elim_inr,
    sub_eq_zero] using hs (Sum.elim x y)

end Ratner
