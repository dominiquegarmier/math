module

public import Math.LinearAlgebra.InvariantTests.Continuation
public import Math.LinearAlgebra.InvariantTests.Factors
import Math.LinearAlgebra.SplitSelection
import Mathlib.Analysis.Matrix.Normed

/-!
# A split symmetry from an arc of invariant tests

Normalize the polynomial arc on a final half-line. Its lifts have
commuting split factors in the representation. Choose one whose
eigenvalues in this representation are all at least one.
-/

public section

open Matrix Set
open scoped Matrix.Norms.Operator

namespace Ratner.InvariantTests

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {H U K : Subgroup (GeneralLinearGroup ι ℝ)} {d k n : ℕ}
  (T : InvariantTests (MonoidHom.id (GeneralLinearGroup ι ℝ)) U d k)
  {P : ℝ → Matrix (Fin k) (Fin k) ℝ} {δ : ℝ}

private theorem exists_lift_of_tail
    (hk : K ≤ Subgroup.normalizer (U : Set (GeneralLinearGroup ι ℝ)))
    (hp : IsPolynomialPath n (fun t ↦ Function.uncurry (P t))) (h0 : P 0 = 1)
    (hd : 0 < δ) (hf : ∀ t ∈ Icc 0 δ, ∃ g ∈ K, T.mat g = P t) :
    ∃ (a : ℝ) (B : GeneralLinearGroup (Fin k) ℝ) (f : ℝ → K),
      B.val = P a ∧ ∀ t ≥ a, B.val * (T.rep hk (f t)).val = P t := by
  have h (t : ℝ) (ht : t ∈ Icc 0 δ) : ∃ g ∈ (T.rep hk).range, g.val = P t := by
    obtain ⟨g, hg, he⟩ := hf _ ht
    exact ⟨_, ⟨⟨g, hg⟩, rfl⟩, he⟩
  obtain ⟨a, B, hb, he⟩ := exists_tail_ratios hp h0 hd h
  have h' (t : ℝ) (ht : a ≤ t) : ∃ x : K, B.val * (T.rep hk x).val = P t := by
    obtain ⟨_, ⟨x, rfl⟩, hx⟩ := he _ ht
    exact ⟨x, hx⟩
  choose! f hf' using h'
  exact ⟨a, B, f, hb, hf'⟩

private theorem tail_properties
    (hp : IsPolynomialPath n (fun t ↦ Function.uncurry (P t)))
    (hne : ∃ t, P t ≠ P 0) {a : ℝ} {B : GeneralLinearGroup (Fin k) ℝ}
    {R : ℝ → GeneralLinearGroup (Fin k) ℝ} (hb : B.val = P a)
    (he : ∀ t ≥ a, B.val * (R t).val = P t) :
    (∀ i j, ∃ p : Polynomial ℝ, ∀ t ≥ a, (R t).val i j = p.eval t) ∧ R a = 1 ∧
      ∃ t ≥ a, R t ≠ 1 := by
  have hh (t : ℝ) (ht : a ≤ t) : (R t).val = (B⁻¹).val * P t := by
    rw [← he _ ht, ← Units.val_mul, ← Units.val_mul, inv_mul_cancel_left]
  refine ⟨?_, ?_, ?_⟩
  · intro i j
    obtain ⟨p, -, h⟩ := IsPolynomialPath.matrix_mul
      (isPolynomialPath_const (Function.uncurry (B⁻¹).val)) hp (i, j)
    exact ⟨p, fun t ht ↦ (hh t ht ▸ (h t).symm)⟩
  · apply Units.ext
    rw [hh _ le_rfl, ← hb, ← Units.val_mul, inv_mul_cancel]
  by_contra! h
  have hc (t : ℝ) : P t = P a := by
    ext i j
    obtain ⟨p, -, h'⟩ := hp (i, j)
    have hc : p = Polynomial.C (P a i j) := by
      apply Polynomial.eq_of_infinite_eval_eq
      refine (Ici_infinite a).mono fun u hu ↦ ?_
      change p.eval u = Polynomial.eval u _
      rw [h', Polynomial.eval_C]
      change P u i j = _
      rw [← he _ hu, h _ hu, Units.val_one, Matrix.mul_one, hb]
    simpa only [Function.uncurry, hc, Polynomial.eval_C] using (h' t).symm
  obtain ⟨t, ht⟩ := hne
  exact ht ((hc t).trans (hc 0).symm)

/-- Choose a nontrivial split action with no contracting eigenvalue
on the test space. Keep the ratio formula for the original matrix. -/
theorem exists_split_of_arc
    (hH : AlgebraicSet (matrixCoordinates (MonoidHom.id _)) (H : Set (GeneralLinearGroup ι ℝ)))
    (hu : IsClosed (U : Set (GeneralLinearGroup ι ℝ)))
    (hk : H.ambientConnectedComponentOfOne ≤
      Subgroup.normalizer (U : Set (GeneralLinearGroup ι ℝ)))
    (hn : ∀ g ∈ H.ambientConnectedComponentOfOne, IsNilpotent (g.val - 1) → g ∈ U)
    (hp : IsPolynomialPath n (fun t ↦ Function.uncurry (P t))) (h0 : P 0 = 1)
    (hne : ∃ t, P t ≠ P 0) (hd : 0 < δ)
    (hf : ∀ t ∈ Icc 0 δ, ∃ g ∈ H.ambientConnectedComponentOfOne, T.mat g = P t) :
    ∃ (g : H.ambientConnectedComponentOfOne) (D : RealJordanDecomposition g.val),
      (∃ a t, P a * T.mat g.val = P t) ∧ D.hyperbolic 1 ∉ U ∧
      ∀ (r : ℝ) (v : Fin k → ℝ), v ≠ 0 → T.mat (D.hyperbolic 1) *ᵥ v = r • v → 1 ≤ r := by
  obtain ⟨a, B, g, hb, he⟩ := T.exists_lift_of_tail hk hp h0 hd hf
  let R := fun t ↦ T.rep hk (g t)
  obtain ⟨hpoly, hr, hr'⟩ := tail_properties (R := R) hp hne hb he
  let D := fun t ↦ Classical.choice (nonempty_realJordanDecomposition (g t).val)
  let s := fun t ↦ T.rep hk ((D t).splitPart hH)
  have hc := Subgroup.isClosed_ambientConnectedComponentOfOne
    (hH.isClosed (continuous_matrixCoordinates continuous_id))
  have hc' (t : ℝ) (x : H.ambientConnectedComponentOfOne) :
      Commute (s t) (T.rep hk x) :=
    T.central_rep hk hc hu hn (D t).basis (D t).eigenvalue_pos
      ((D t).splitPart_mulVec hH) H.isPreconnected_ambientConnectedComponentOfOne x
  obtain ⟨t, ht, hs, h⟩ := exists_noncontracting_split a R (fun t ↦ R t * (s t)⁻¹) s
    hpoly hr hr' (fun _ _ ↦ (inv_mul_cancel_right _ _).symm)
    (fun t _ ↦ (D t).compact_quotient hH T hk hn)
    (fun t _ ↦ T.positive_rep hk (D t).basis (D t).eigenvalue_pos ((D t).splitPart_mulVec hH))
    (fun t _ u _ ↦ hc' t ((D u).splitPart hH)) (fun t _ u _ ↦ hc' t (g u))
  exact ⟨g t, D t, ⟨a, t, hb ▸ he t ht⟩,
    fun hmem ↦ hs ((T.rep_eq_one_iff hk ((D t).splitPart hH)).mpr hmem), h⟩

end Ratner.InvariantTests
