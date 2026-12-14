module

public import Math.LinearAlgebra.InvariantTests.Interpolation
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Algebraicity of convergence for polynomial tests

For a sequence of polynomials of uniformly bounded degree in finitely
many coordinates, the set of points where the values converge is
algebraic. Convergence cuts out a linear subspace in the dual of the
finite-dimensional polynomial space. Each separating linear functional
on the dual is itself a polynomial.
-/

@[expose] public section

open Set Filter Module
open scoped Topology

namespace Ratner.Opposite

variable {X I : Type*} {c : X → I → ℝ} {d : ℕ}

/-- Polynomial functions in fixed coordinates with total degree at most `d`. -/
def polynomialSpace (c : X → I → ℝ) (d : ℕ) : Submodule ℝ (X → ℝ) where
  carrier := {f | BoundedPolynomial c d f}
  zero_mem' := (BoundedPolynomial.const 0).mono (Nat.zero_le _)
  add_mem' := fun hf hg ↦ BoundedPolynomial.add hf hg
  smul_mem' := fun r _ hf ↦ BoundedPolynomial.const_mul hf r

theorem finite_polynomialSpace [Finite I] :
    Module.Finite ℝ (polynomialSpace c d) :=
  BoundedPolynomial.finite (c := c) (d := d) fun _ h ↦ h

/-- The linear forms that converge on a sequence of vectors. -/
def convergingForms {V : Type*} [AddCommGroup V] [Module ℝ V]
    (v : ℕ → V) : Submodule ℝ (Dual ℝ V) where
  carrier := {l | ∃ a, Tendsto (fun n ↦ l (v n)) atTop (𝓝 a)}
  zero_mem' := ⟨0, tendsto_const_nhds⟩
  add_mem' := by
    rintro f g ⟨a, ha⟩ ⟨b, hb⟩
    exact ⟨a + b, ha.add hb⟩
  smul_mem' := by
    rintro r f ⟨a, ha⟩
    exact ⟨r * a, ha.const_mul r⟩

/-- The set where a sequence of bounded-degree polynomials converges is algebraic. -/
theorem algebraicSet_of_convergence [Finite I] {f : ℕ → X → ℝ}
    (h : ∀ n, BoundedPolynomial c d (f n)) :
    AlgebraicSet c {x | ∃ a, Tendsto (fun n ↦ f n x) atTop (𝓝 a)} := by
  let V := polynomialSpace c d
  have : Module.Finite ℝ V := finite_polynomialSpace
  let F (n : ℕ) : V := ⟨f n, h n⟩
  let ev (x : X) : Dual ℝ V := (LinearMap.proj x).comp V.subtype
  intro x hx
  change ev x ∈ convergingForms F
  by_contra hn
  obtain ⟨L, hne, hker⟩ := Submodule.exists_le_ker_of_notMem hn
  obtain ⟨p, rfl⟩ := (Module.evalEquiv ℝ V).surjective L
  obtain ⟨q, _, hq⟩ := (show BoundedPolynomial c d p.val from p.property).exists_polynomial
  apply hne
  change p.val x = 0
  rw [hq]
  apply hx
  intro y hy
  rw [← hq]
  exact hker (show ev y ∈ convergingForms F from hy)

end Ratner.Opposite
