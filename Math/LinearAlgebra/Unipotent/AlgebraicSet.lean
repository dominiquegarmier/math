module

public import Math.Algebra.AlgebraicSet
public import Math.LinearAlgebra.Unipotent.Matrix

/-!
# Translates and polynomial paths in matrix coordinates

Left and right translations preserve algebraic sets. Every polynomial
in the matrix entries restricts to a polynomial of bounded degree
on translates of a given one-parameter unipotent group.
-/

@[expose] public section

open MvPolynomial Set
open scoped Polynomial

namespace Ratner

variable {G ι : Type*}

/-- Composition with a polynomial preserves a uniform degree bound.
The new bound depends only on the polynomial and the old bound. -/
theorem exists_degree_bound_eval (d : ℕ) (p : MvPolynomial ι ℝ) :
    ∃ k : ℕ, ∀ f : ℝ → ι → ℝ, IsPolynomialPath d f →
      ∃ q : ℝ[X], q.natDegree ≤ k ∧ ∀ t, q.eval t = eval (f t) p := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    exact ⟨0, fun _ _ ↦ ⟨Polynomial.C a, by simp, fun _ ↦ by simp⟩⟩
  | add p q hp hq =>
    obtain ⟨m, hm⟩ := hp
    obtain ⟨n, hn⟩ := hq
    refine ⟨max m n, fun f hf ↦ ?_⟩
    obtain ⟨a, ha, he⟩ := hm f hf
    obtain ⟨b, hb, he'⟩ := hn f hf
    exact ⟨a + b, Polynomial.natDegree_add_le _ _ |>.trans (max_le_max ha hb),
      fun t ↦ by simp [he, he']⟩
  | mul_X p i hp =>
    obtain ⟨m, hm⟩ := hp
    refine ⟨m + d, fun f hf ↦ ?_⟩
    obtain ⟨a, ha, he⟩ := hm f hf
    obtain ⟨b, hb, he'⟩ := hf i
    exact ⟨a * b, Polynomial.natDegree_mul_le.trans (Nat.add_le_add ha hb),
      fun t ↦ by simp [he, he']⟩

variable [Group G]

/-- Both translations preserve the class of algebraic sets. -/
def AlgebraicTranslations (c : G → ι → ℝ) : Prop :=
  ∀ (S : Set G), AlgebraicSet c S → ∀ (a b : G),
    AlgebraicSet c ((fun x ↦ a * x * b) ⁻¹' S)

/-- All translates of the path have the same coordinate degree bound. -/
def PolynomialTranslates (c : G → ι → ℝ) (u : ℝ → G) : Prop :=
  ∃ d, ∀ a b : G, IsPolynomialPath d (fun t ↦ c (a * u t * b))

variable [Fintype ι] [DecidableEq ι] (ρ : G →* Matrix.GeneralLinearGroup ι ℝ)

/-- The entries of the representing matrix as real coordinates on the group. -/
def matrixCoordinates (g : G) : ι × ι → ℝ :=
  Function.uncurry (ρ g : Matrix ι ι ℝ)

theorem algebraicTranslations_matrixCoordinates :
    AlgebraicTranslations (matrixCoordinates ρ) := by
  intro S hS a b
  apply hS.preimage
  rintro ⟨i, j⟩
  refine ⟨∑ k, (∑ l, C ((ρ a).val i l) * X (l, k)) * C ((ρ b).val k j), fun y ↦ ?_⟩
  simp [matrixCoordinates, Function.uncurry, Matrix.mul_apply]

variable [TopologicalSpace G] {ρ} (hρ : Continuous ρ)

include hρ

theorem continuous_matrixCoordinates : Continuous (matrixCoordinates ρ) :=
  continuous_pi fun i ↦ (Units.continuous_val.comp hρ).matrix_elem i.1 i.2

theorem polynomialTranslates_of_unipotent {u : ℝ → G} (hc : Continuous u)
    (h0 : u 0 = 1) (hm : ∀ s t, u (s + t) = u s * u t)
    (hn : ∀ t, IsNilpotent ((ρ (u t)).val - 1)) :
    PolynomialTranslates (matrixCoordinates ρ) u := by
  have hp := isPolynomialPath_unipotent hρ hc h0 hm hn
  refine ⟨0 + (Fintype.card ι - 1) + 0, fun a b ↦ ?_⟩
  have ha := isPolynomialPath_const (matrixCoordinates ρ a)
  have hb := isPolynomialPath_const (matrixCoordinates ρ b)
  simp only [matrixCoordinates, map_mul, Matrix.GeneralLinearGroup.coe_mul]
  exact (IsPolynomialPath.matrix_mul (M := fun _ ↦ (ρ a).val) ha hp).matrix_mul
    (N := fun _ ↦ (ρ b).val) hb

end Ratner
