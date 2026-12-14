module

public import Math.MeasureTheory.Nondivergence.Polynomial
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Determinant minors of polynomial families

The coordinates are all maximal minors of the matrix whose columns
are the given vectors. We allow repeated row indices. Those minors
are zero and do not affect the norm.
-/

@[expose] public section

open Set Polynomial Module

namespace Ratner.Lattice

variable {ι : Type*} {k d : ℕ}

/-- All determinants formed by selecting `k` rows of a list of `k` columns. -/
noncomputable def minors (v : Fin k → ι → ℝ) (r : Fin k → ι) : ℝ :=
  (Matrix.of (fun i j ↦ v j (r i))).det

/-- The determinant of a matrix of polynomials has degree at most the
size of the matrix times the largest degree of an entry. -/
theorem natDegree_det_le (p : Matrix (Fin k) (Fin k) ℝ[X])
    (h : ∀ i j, (p i j).natDegree ≤ d) : p.det.natDegree ≤ k * d := by
  rw [Matrix.det_apply]
  apply natDegree_sum_le_of_forall_le
  intro σ _
  apply (natDegree_smul_le _ _).trans
  apply (natDegree_prod_le _ _).trans
  simpa using Finset.sum_le_sum (s := Finset.univ) fun i _ ↦ h (σ i) i

/-- Taking minors multiplies the degree bound by the number of columns. -/
theorem isPolynomialPath_minors {v : ℝ → Fin k → ι → ℝ}
    (hv : ∀ j, IsPolynomialPath d (fun t ↦ v t j)) :
    IsPolynomialPath (k * d) (fun t ↦ minors (v t)) := by
  intro r
  choose p hd he using fun (i j : Fin k) ↦ hv j (r i)
  let M := Matrix.of p
  refine ⟨M.det, natDegree_det_le M hd, fun t ↦ ?_⟩
  change evalRingHom t M.det = _
  rw [RingHom.map_det]
  unfold minors
  congr 1
  ext i j
  exact he i j t

/-- A linearly independent family has a nonzero minor. -/
theorem minors_ne_zero [Finite ι] {v : Fin k → ι → ℝ} (hv : LinearIndependent ℝ v) :
    minors v ≠ 0 := by
  classical
  let M := Matrix.of fun i j ↦ v j i
  have htop : Submodule.span ℝ (range M.row) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [M.finrank_span_range_row, ← M.finrank_span_range_col, finrank_pi]
    exact finrank_span_eq_card hv
  obtain ⟨s, hs, he, hi⟩ := exists_linearIndependent ℝ (range M.row)
  let b : Basis s ℝ (Fin k → ℝ) := Basis.mk hi (by simp [he, htop])
  have : Fintype s := (finite_range M.row |>.subset hs).fintype
  have hc : Fintype.card s = k := by
    rw [← finrank_eq_card_basis b, finrank_pi, Fintype.card_fin]
  let e := (Fintype.equivFinOfCardEq hc).symm
  choose r hr using fun i : Fin k ↦ hs (e i).property
  let A := Matrix.of (fun i j ↦ v j (r i))
  have hrow : A.row = Subtype.val ∘ e := by
    funext i
    exact hr i
  have hA : LinearIndependent ℝ A.row := hrow.symm ▸ hi.comp _ e.injective
  have hunit := (Matrix.isUnit_iff_isUnit_det A).mp
    (Matrix.linearIndependent_row_iff_isUnit.mp hA)
  exact fun heq ↦ hunit.ne_zero (congrFun heq r)

/-- A vector with integer coordinates. -/
def IsIntegralVector (v : ι → ℝ) : Prop := ∀ i, ∃ z : ℤ, (z : ℝ) = v i

theorem isIntegralVector_minors {v : Fin k → ι → ℝ} (h : ∀ i, IsIntegralVector (v i)) :
    IsIntegralVector (minors v) := by
  intro r
  choose p hp using fun i j ↦ h j (r i)
  let M := Matrix.of p
  refine ⟨M.det, ?_⟩
  change Int.castRingHom ℝ M.det = _
  rw [RingHom.map_det]
  unfold minors
  congr 1
  ext i j
  exact hp i j

variable [Fintype ι]

theorem IsIntegralVector.exists_nat_norm {v : ι → ℝ} (h : IsIntegralVector v) :
    ∃ n : ℕ, ‖v‖ = n := by
  by_cases hz : v = 0
  · exact ⟨0, by simp [hz]⟩
  have hex : ∃ i, ‖v‖ ≤ ‖v i‖ := by
    by_contra! hsmall
    exact lt_irrefl _ ((pi_norm_lt_iff (norm_pos_iff.mpr hz)).mpr hsmall)
  obtain ⟨i, hi⟩ := hex
  obtain ⟨z, hz⟩ := h i
  exact ⟨z.natAbs, by rw [le_antisymm hi (norm_le_pi_norm _ _), ← hz]; simp⟩

/-- Every integral basis has some minor of absolute value at least one. -/
theorem one_le_norm_minors {v : Fin k → ι → ℝ} (h : ∀ i, IsIntegralVector (v i))
    (hv : LinearIndependent ℝ v) : 1 ≤ ‖minors v‖ := by
  obtain ⟨n, hn⟩ := (isIntegralVector_minors h).exists_nat_norm
  have hn' := norm_pos_iff.mpr (minors_ne_zero hv)
  rw [hn] at hn' ⊢
  exact_mod_cast Nat.succ_le_of_lt (show 0 < n by exact_mod_cast hn')

/-- A one-column minor is a coordinate of the vector. -/
theorem norm_minors_singleton_le (x : ι → ℝ) :
    ‖minors (fun _ : Fin 1 ↦ x)‖ ≤ ‖x‖ := by
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
  intro r
  rw [minors, Matrix.det_fin_one]
  exact norm_le_pi_norm x (r 0)

/-- Expansion along a new column bounds the increase in the norm of minors. -/
theorem norm_minors_cons_le (x : ι → ℝ) (v : Fin k → ι → ℝ) :
    ‖minors (Fin.cons x v)‖ ≤ (k + 1 : ℝ) * (‖x‖ * ‖minors v‖) := by
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro r
  rw [minors, Matrix.det_succ_column_zero]
  apply (norm_sum_le _ _).trans
  rw [show (k + 1 : ℝ) * (‖x‖ * ‖minors v‖) =
      ∑ _ : Fin (k + 1), ‖x‖ * ‖minors v‖ by simp]
  apply Finset.sum_le_sum
  intro i _
  simp only [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, Matrix.of_apply,
    Fin.cons_zero]
  apply mul_le_mul (norm_le_pi_norm x _) _ (norm_nonneg _) (norm_nonneg _)
  exact norm_le_pi_norm (minors v) (r ∘ i.succAbove)

omit [Fintype ι] in
/-- The determinant of a change of basis relates the minors after every
linear transformation, including singular transformations. -/
theorem exists_minors_eq_smul {v w : Fin k → ι → ℝ}
    (h : range w ⊆ Submodule.span ℝ (range v)) :
    ∃ c : ℝ, ∀ T : (ι → ℝ) →ₗ[ℝ] (ι → ℝ), minors (T ∘ w) = c • minors (T ∘ v) := by
  choose p hp using fun i ↦ (Submodule.mem_span_range_iff_exists_fun ℝ).mp
    (h (mem_range_self i))
  let B := Matrix.of fun i j ↦ p j i
  refine ⟨B.det, fun T ↦ ?_⟩
  ext r
  have he : Matrix.of (fun i j ↦ T (w j) (r i)) =
      Matrix.of (fun i j ↦ T (v j) (r i)) * B := by
    ext i j
    simp [← hp j, Matrix.mul_apply, B, map_sum, map_smul, Finset.sum_apply, mul_comm]
  simp only [minors, Function.comp_apply, Pi.smul_apply, smul_eq_mul]
  rw [he, Matrix.det_mul, mul_comm]

/-- A linear transformation preserves the comparison between the norms
of minors of two bases of the same subspace. -/
theorem norm_minors_le_of_le {v w : Fin k → ι → ℝ} (hv : LinearIndependent ℝ v)
    (h : range w ⊆ Submodule.span ℝ (range v)) (hle : ‖minors v‖ ≤ ‖minors w‖)
    (T : (ι → ℝ) →ₗ[ℝ] (ι → ℝ)) :
    ‖minors (T ∘ v)‖ ≤ ‖minors (T ∘ w)‖ := by
  obtain ⟨c, hc⟩ := exists_minors_eq_smul h
  have he : minors w = c • minors v := hc LinearMap.id
  rw [he, norm_smul] at hle
  have h1 := one_le_of_le_mul_right₀ (norm_pos_iff.mpr (minors_ne_zero hv)) hle
  rw [hc, norm_smul]
  exact le_mul_of_one_le_left (norm_nonneg _) h1

end Ratner.Lattice
