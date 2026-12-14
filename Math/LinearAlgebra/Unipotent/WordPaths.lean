module

public import Math.LinearAlgebra.Unipotent.AlgebraicSet
public import Math.LinearAlgebra.Unipotent.Separation

/-!
# Polynomial coordinates along words of powers

For a fixed number of factors, the coordinates of a product of equal
natural powers are polynomials in the exponent. The degree bound is
uniform over all factors and all right translates.
-/

@[expose] public section

open Set Polynomial

namespace Ratner

variable {G ι J : Type*} [Group G]

/-- A uniform degree bound along products of `k` powers, for each `k`. -/
def PolynomialWordPaths (U : Subgroup G) (q : G → J → ℝ) : Prop :=
  ∀ k : ℕ, ∃ d : ℕ, ∀ (x : Fin k → U) (g : G),
    ∃ P : ℝ → J → ℝ, IsPolynomialPath d P ∧ ∀ n : ℕ,
      P n = q ((List.ofFn fun i ↦ x i ^ n).prod.val * g)

variable [Fintype ι] [DecidableEq ι]
  {ρ : G →* Matrix.GeneralLinearGroup ι ℝ} {U : Subgroup G}
  (hn : ∀ u ∈ U, IsNilpotent ((ρ u).val - 1))

include hn

private theorem exists_power_matrix_path (u : U) :
    ∃ M : ℝ → Matrix ι ι ℝ,
      IsPolynomialPath (Fintype.card ι - 1) (fun t ↦ Function.uncurry (M t)) ∧
      ∀ n : ℕ, M n = (ρ (u ^ n).val).val := by
  let P (i j : ι) := powerPolynomial (Fintype.card ι) (ρ u.val).val
    (Matrix.entryAddMonoidHom ℝ i j)
  refine ⟨fun t ↦ Matrix.of fun i j ↦ (P i j).eval t, fun ij ↦
    ⟨P ij.1 ij.2, natDegree_powerPolynomial_le _ _ _, fun _ ↦ rfl⟩, fun n ↦ ?_⟩
  ext i j
  simp only [Matrix.of_apply, Subgroup.coe_pow, map_pow, Units.val_pow_eq_pow_val]
  exact eval_powerPolynomial_nat (pow_card_eq_zero_of_isNilpotent (hn _ u.property))
    (Matrix.entryAddMonoidHom ℝ i j) n

private theorem exists_word_matrix_path (l : List U) (g : G) :
    ∃ M : ℝ → Matrix ι ι ℝ,
      IsPolynomialPath (l.length * (Fintype.card ι - 1)) (fun t ↦ Function.uncurry (M t)) ∧
      ∀ n : ℕ, M n = (ρ ((l.map (· ^ n)).prod.val * g)).val := by
  induction l with
  | nil =>
    simp only [List.length_nil, zero_mul]
    exact ⟨fun _ ↦ (ρ g).val, isPolynomialPath_const _, fun _ ↦ by simp⟩
  | cons u l ih =>
    obtain ⟨M, hm, he⟩ := ih
    obtain ⟨A, ha, ha'⟩ := exists_power_matrix_path hn u
    rw [List.length_cons, Nat.succ_mul, add_comm]
    refine ⟨fun t ↦ A t * M t, ha.matrix_mul hm, fun n ↦ ?_⟩
    simp only [List.map_cons, List.prod_cons, Subgroup.coe_mul, mul_assoc, map_mul,
      Units.val_mul, ha', he]

theorem polynomialWordPaths_matrixCoordinates : PolynomialWordPaths U (matrixCoordinates ρ) := by
  intro k
  refine ⟨k * (Fintype.card ι - 1), fun x g ↦ ?_⟩
  obtain ⟨M, hm, he⟩ := exists_word_matrix_path hn (List.ofFn x) g
  rw [List.length_ofFn] at hm
  refine ⟨fun t ↦ Function.uncurry (M t), hm, fun n ↦ ?_⟩
  simp only [he, List.map_ofFn, Function.comp_def, matrixCoordinates]

omit hn in
/-- Composition with finitely many polynomials preserves the bound. -/
theorem PolynomialWordPaths.eval {q : G → J → ℝ} (h : PolynomialWordPaths U q)
    {κ : Type*} [Finite κ] (p : κ → MvPolynomial J ℝ) :
    PolynomialWordPaths U (fun g i ↦ MvPolynomial.eval (q g) (p i)) := by
  intro k
  obtain ⟨d, hd⟩ := h k
  choose e he using fun i ↦ exists_degree_bound_eval d (p i)
  let := Fintype.ofFinite κ
  refine ⟨Finset.univ.sup e, fun x g ↦ ?_⟩
  obtain ⟨P, hp, hs⟩ := hd x g
  refine ⟨fun t i ↦ MvPolynomial.eval (P t) (p i), fun i ↦ ?_, fun n ↦ by simp only [hs]⟩
  obtain ⟨p', hdeg, hval⟩ := he i P hp
  exact ⟨p', hdeg.trans (Finset.le_sup (f := e) (Finset.mem_univ i)), hval⟩

open MvPolynomial in
/-- Invariant polynomial tests separate all cosets. They have
bounded degree on products of powers. -/
theorem exists_coset_coordinates [TopologicalSpace G] (hρ : Continuous ρ)
    (hU : AlgebraicSet (matrixCoordinates ρ) (U : Set G)) :
    ∃ (s : Finset (MvPolynomial (ι × ι) ℝ)) (q : G → s → ℝ), Continuous q ∧
      PolynomialWordPaths U q ∧ (∀ x y : G, q x = q y ↔ x⁻¹ * y ∈ U) ∧
      ∀ g i, q g i = MvPolynomial.eval (matrixCoordinates ρ g) i.val := by
  obtain ⟨s, _, hs⟩ := exists_finite_separating_invariant_polynomials hU hn
  refine ⟨s, _, ?_, (polynomialWordPaths_matrixCoordinates hn).eval (Subtype.val : s → _),
    fun x y ↦ ?_, fun _ _ ↦ rfl⟩
  · exact continuous_pi fun i ↦ (i.val.continuous_eval).comp (continuous_matrixCoordinates hρ)
  · rw [← hs]
    exact ⟨fun h p hp ↦ congrFun h ⟨p, hp⟩, fun h ↦ funext fun i ↦ h i i.property⟩

end Ratner
