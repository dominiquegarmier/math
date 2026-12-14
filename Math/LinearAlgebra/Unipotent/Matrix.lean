module

public import Math.Analysis.Polynomial.Separated
public import Math.LinearAlgebra.Unipotent.Polynomial
public import Mathlib.Topology.Algebra.Group.Matrix

/-!
# Matrix coordinates on real unipotent flows

In a real representation of dimension `d`, the matrix entries and the
coordinates of an orbit have degree at most `d - 1`. A conjugation involves
two such matrices, so the bound doubles.
-/

public section

open Polynomial

namespace Ratner

variable {ι κ σ : Type*} {d e : ℕ}

/-- Constant coordinates have degree zero. -/
theorem isPolynomialPath_const (v : ι → ℝ) : IsPolynomialPath 0 (fun _ ↦ v) :=
  fun i ↦ ⟨C (v i), (natDegree_C _).le, fun _ ↦ eval_C⟩

/-- The degree bound for the scalar product is the sum of the two bounds. -/
theorem IsPolynomialPath.dotProduct [Fintype ι] {v w : ℝ → ι → ℝ}
    (hv : IsPolynomialPath d v) (hw : IsPolynomialPath e w) :
    ∃ p : ℝ[X], p.natDegree ≤ d + e ∧ ∀ t, p.eval t = _root_.dotProduct (v t) (w t) := by
  choose p hp hv' using hv
  choose q hq hw' using hw
  refine ⟨∑ i, p i * q i, ?_, fun t ↦ ?_⟩
  · apply natDegree_sum_le_of_forall_le
    exact fun i _ ↦ natDegree_mul_le.trans (Nat.add_le_add (hp i) (hq i))
  · simp [eval_finsetSum, hv', hw', _root_.dotProduct]

/-- Multiplication by a polynomial matrix path sends a fixed vector to a
polynomial path of the same degree bound. -/
theorem IsPolynomialPath.mulVec [Fintype κ] {M : ℝ → Matrix ι κ ℝ}
    (hM : IsPolynomialPath d (fun t ↦ Function.uncurry (M t))) (v : κ → ℝ) :
    IsPolynomialPath d (fun t ↦ (M t).mulVec v) := by
  intro i
  have hrow : IsPolynomialPath d (fun t ↦ M t i) := fun j ↦ hM (i, j)
  exact hrow.dotProduct (isPolynomialPath_const v)

/-- The degree bound for matrix products is the sum of the two bounds. -/
theorem IsPolynomialPath.matrix_mul [Fintype κ] {M : ℝ → Matrix ι κ ℝ}
    {N : ℝ → Matrix κ σ ℝ}
    (hM : IsPolynomialPath d (fun t ↦ Function.uncurry (M t)))
    (hN : IsPolynomialPath e (fun t ↦ Function.uncurry (N t))) :
    IsPolynomialPath (d + e) (fun t ↦ Function.uncurry (M t * N t)) := by
  rintro ⟨i, j⟩
  have hrow : IsPolynomialPath d (fun t ↦ M t i) := fun k ↦ hM (i, k)
  have hcol : IsPolynomialPath e (fun t k ↦ N t k j) := fun k ↦ hN (k, j)
  exact hrow.dotProduct hcol

variable [Fintype ι] [DecidableEq ι]

/-- The coordinates of a continuous one-parameter matrix group satisfying a
uniform nilpotence bound have polynomial degree at most one less than that bound. -/
theorem isPolynomialPath_matrix_of_pow_sub_one {u : ℝ → Matrix ι ι ℝ} (hc : Continuous u)
    (h0 : u 0 = 1) (hm : ∀ s t, u (s + t) = u s * u t) (hn : ∀ s, (u s - 1) ^ d = 0) :
    IsPolynomialPath (d - 1) (fun t ↦ Function.uncurry (u t)) := by
  rintro ⟨i, j⟩
  let f := Matrix.entryAddMonoidHom ℝ i j
  exact ⟨_, natDegree_powerPolynomial_le d (u 1) f,
    eval_powerPolynomial_flow h0 hm hn f (hc.matrix_elem i j)⟩

/-- The dimension of the representation alone controls all entry degrees. -/
theorem isPolynomialPath_unipotent_matrix {u : ℝ → Matrix ι ι ℝ} (hc : Continuous u)
    (h0 : u 0 = 1) (hm : ∀ s t, u (s + t) = u s * u t)
    (hn : ∀ s, IsNilpotent (u s - 1)) :
    IsPolynomialPath (Fintype.card ι - 1) (fun t ↦ Function.uncurry (u t)) :=
  isPolynomialPath_matrix_of_pow_sub_one hc h0 hm (fun t ↦ pow_card_eq_zero_of_isNilpotent (hn t))

variable {G : Type*} [Group G] [TopologicalSpace G]
  {ρ : G →* Matrix.GeneralLinearGroup ι ℝ} (hρ : Continuous ρ)
  {u : ℝ → G} (hc : Continuous u) (h0 : u 0 = 1) (hm : ∀ s t, u (s + t) = u s * u t)
  (hn : ∀ s, IsNilpotent ((ρ (u s) : Matrix ι ι ℝ) - 1))

include hρ hc h0 hm hn

/-- Polynomial coordinates of a one-parameter subgroup in the given representation. -/
theorem isPolynomialPath_unipotent :
    IsPolynomialPath (Fintype.card ι - 1)
      (fun t ↦ Function.uncurry (ρ (u t) : Matrix ι ι ℝ)) := by
  apply isPolynomialPath_unipotent_matrix _ _ _ hn
  · exact Units.continuous_val.comp (hρ.comp hc)
  · rw [h0, map_one]; rfl
  · intro s t
    rw [hm, map_mul]; rfl

/-- Polynomial motion of any vector in the representation space. -/
theorem isPolynomialPath_unipotent_mulVec (v : ι → ℝ) :
    IsPolynomialPath (Fintype.card ι - 1)
      (fun t ↦ (ρ (u t) : Matrix ι ι ℝ).mulVec v) :=
  (isPolynomialPath_unipotent hρ hc h0 hm hn).mulVec v

/-- A conjugation path of any fixed matrix has at most twice the degree
bound for the original flow. -/
theorem isPolynomialPath_unipotent_conj_matrix (B : Matrix ι ι ℝ) :
    IsPolynomialPath (2 * (Fintype.card ι - 1))
      (fun t ↦ Function.uncurry ((ρ (u t) : Matrix ι ι ℝ) * B * (ρ (u (-t)) : Matrix ι ι ℝ))) := by
  have hp := isPolynomialPath_unipotent hρ hc h0 hm hn
  have hq := isPolynomialPath_unipotent (u := fun t ↦ u (-t)) hρ
    (hc.comp continuous_neg) (by simpa using h0) (fun s t ↦ by rw [neg_add, hm])
    (fun t ↦ hn (-t))
  have hB := isPolynomialPath_const (Function.uncurry B)
  rw [two_mul]
  exact (hp.matrix_mul (N := fun _ ↦ B) hB).matrix_mul hq

/-- Each conjugate of a fixed group element gives a polynomial path in
the representation. The bound is uniform in the element. -/
theorem isPolynomialPath_unipotent_conj (g : G) :
    IsPolynomialPath (2 * (Fintype.card ι - 1))
      (fun t ↦ Function.uncurry (ρ (u t * g * (u t)⁻¹) : Matrix ι ι ℝ)) := by
  have hinv (t : ℝ) : (u t)⁻¹ = u (-t) :=
    (eq_inv_of_mul_eq_one_left (by rw [← hm, neg_add_cancel, h0])).symm
  simp only [hinv, map_mul, Matrix.GeneralLinearGroup.coe_mul]
  exact isPolynomialPath_unipotent_conj_matrix hρ hc h0 hm hn (ρ g)

end Ratner
