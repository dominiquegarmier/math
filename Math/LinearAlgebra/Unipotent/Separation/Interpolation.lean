module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Interpolation in a finite-dimensional space of functions

Point evaluations span the dual of a function space. Extend a specified
nonzero evaluation to a basis of evaluations and take the dual basis.
-/

public section

open Set Module

namespace Ratner

variable {G : Type*} {V : Submodule ℝ (G → ℝ)} [Module.Finite ℝ V]

private theorem exists_basis_containing {E : Type*} [AddCommGroup E] [Module ℝ E]
    [Module.Finite ℝ E] {s : Set E} (hs : Submodule.span ℝ s = ⊤) {v : E}
    (hv : v ∈ s) (hne : v ≠ 0) :
    ∃ d : ℕ, ∃ b : Basis (Fin d) ℝ E, v ∈ range b ∧ range b ⊆ s := by
  have hi : LinearIndepOn ℝ id {v} := (linearIndepOn_singleton_iff ℝ).mpr hne
  have hsub : {v} ⊆ s := singleton_subset_iff.mpr hv
  let b := Basis.extendLe hi hsub hs.ge
  have := b.linearIndependent.finite
  let _ := Fintype.ofFinite (hi.extend hsub)
  refine ⟨_, b.reindex (Fintype.equivFin _), ?_⟩
  rw [Basis.range_reindex]
  exact ⟨Basis.subset_extendLe hi hsub hs.ge (mem_singleton v), Basis.extendLe_subset hi hsub hs.ge⟩

/-- Choose interpolation points including a prescribed point of nonzero
evaluation. The interpolation functions have the identity value matrix. -/
theorem exists_interpolation_at {y : G} (hy : ∃ f : V, f.val y ≠ 0) :
    ∃ (d : ℕ) (x : Fin d → G) (b : Fin d → V), y ∈ range x ∧
      (∀ i j, (b j).val (x i) = if i = j then 1 else 0) ∧
      ∀ (f : V) (z : G), f.val z = ∑ i, (b i).val z * f.val (x i) := by
  classical
  let ev : G → Dual ℝ V := fun z ↦ (LinearMap.proj z).comp V.subtype
  have hs : Submodule.span ℝ (range ev) = ⊤ := by
    apply Submodule.span_eq_top_of_ne_zero
    intro f hf
    obtain ⟨z, hz⟩ : ∃ z, f.val z ≠ 0 := by
      by_contra! h
      exact hf (Subtype.ext (funext h))
    exact ⟨ev z, mem_range_self _, hz⟩
  have hne : ev y ≠ 0 := by
    obtain ⟨f, hf⟩ := hy
    intro he
    apply hf
    change ev y f = 0
    rw [he, LinearMap.zero_apply]
  obtain ⟨d, e, hye, he⟩ := exists_basis_containing hs (mem_range_self y) hne
  have h (i : Fin d) : ∃ z, ev z = e i ∧ (e i = ev y → z = y) := by
    by_cases h : e i = ev y
    · exact ⟨y, h.symm, fun _ ↦ rfl⟩
    obtain ⟨z, hz⟩ := he (mem_range_self i)
    exact ⟨z, hz, fun h' ↦ (h h').elim⟩
  choose x hx hxy using h
  let b : Fin d → V := fun i ↦ (evalEquiv ℝ V).symm (e.dualBasis i)
  obtain ⟨i, hi⟩ := hye
  refine ⟨d, x, b, ⟨i, hxy i hi⟩, ?_, ?_⟩
  · intro j k
    change ev (x j) ((evalEquiv ℝ V).symm (e.dualBasis k)) = _
    rw [hx, apply_evalEquiv_symm_apply, Basis.dualBasis_apply, Basis.repr_self_apply]
  · intro f z
    have hsum := congrArg (fun l : Dual ℝ V ↦ l f) (e.sum_repr (ev z))
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul] at hsum
    change ev z f = ∑ j, ev z ((evalEquiv ℝ V).symm (e.dualBasis j)) * ev (x j) f
    simpa only [apply_evalEquiv_symm_apply, Basis.dualBasis_apply, hx] using hsum.symm

end Ratner
