module

public import Math.LinearAlgebra.InvariantTests.Selection
import Mathlib.Analysis.Matrix.Normed

/-!
# Bounds for invariant polynomial tests

A split factor acts without contraction on the test space. If a test
equals one along the original arc, each ratio that acts by a scalar on
that test fixes it. The same polynomial identity holds on the split
factor of the ratio.
-/

@[expose] public section

open Matrix Set Module
open scoped Matrix.Norms.Operator

namespace Ratner

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Consequences of the polynomial arc for its selected ratio `g` and
the split factor `s`. The set `S` contains the original representatives. -/
structure SplitTests (U F : Subgroup (GeneralLinearGroup ι ℝ))
    (S : Set (GeneralLinearGroup ι ℝ)) (d : ℕ) (g s : GeneralLinearGroup ι ℝ) : Prop where
  ratio_mem : g ∈ F
  mem : s ∈ F
  nontrivial : s ∉ U
  commute : Commute g s
  split : ∃ (b : Basis ι ℝ (ι → ℝ)) (r : ι → ℝ),
    (∀ i, 0 < r i) ∧ ∀ i, s.val *ᵥ b i = r i • b i
  noncontracting : ∀ {f : GeneralLinearGroup ι ℝ → ℝ},
    BoundedPolynomial (matrixCoordinates (MonoidHom.id _)) d f →
    (∀ x, ∀ u ∈ U, f (x * u) = f x) → f 1 = 1 → ∀ r : ℝ, (∀ x, f (x * s) = r * f x) → 1 ≤ r
  fixed : ∀ {f : GeneralLinearGroup ι ℝ → ℝ},
    BoundedPolynomial (matrixCoordinates (MonoidHom.id _)) d f →
    (∀ x, ∀ u ∈ U, f (x * u) = f x) → f 1 = 1 → (∀ b ∈ S, f b = 1) →
    (∃ r : ℝ, ∀ x, f (x * g) = r * f x) → f s = 1

variable {U F : Subgroup (GeneralLinearGroup ι ℝ)} {d k n : ℕ}
  {g : GeneralLinearGroup ι ℝ} {f : GeneralLinearGroup ι ℝ → ℝ}

private theorem fixed_split_of_fixed (D : RealJordanDecomposition g)
    (hp : BoundedPolynomial (matrixCoordinates (MonoidHom.id _)) d f)
    (h1 : f 1 = 1) (hf : ∀ x, f (x * g) = f x) : f (D.hyperbolic 1) = 1 := by
  have ha : AlgebraicSet (matrixCoordinates (MonoidHom.id _)) {x | f x = 1} := by
    obtain ⟨p, -, he⟩ := hp.exists_polynomial
    intro x hx
    have hz := hx (p - 1) (by
      intro y hy
      rw [map_sub, map_one, ← he, sub_eq_zero]
      exact hy)
    rw [map_sub, map_one, ← he, sub_eq_zero] at hz
    exact hz
  refine ((D.algebraic _ ha ?_).2 1).1
  intro m
  change f (g ^ m) = 1
  induction m with
  | zero => rwa [pow_zero]
  | succ m ih => rw [pow_succ, hf, ih]

namespace InvariantTests

variable (T : InvariantTests (MonoidHom.id (GeneralLinearGroup ι ℝ)) U d k)
  {P : ℝ → Matrix (Fin k) (Fin k) ℝ}

private theorem fixed_of_arc
    (hp : IsPolynomialPath n (fun t ↦ Function.uncurry (P t)))
    (ha : ∃ a t, P a * T.mat g = P t)
    (hf : BoundedPolynomial (matrixCoordinates (MonoidHom.id _)) d f)
    (hi : ∀ x, ∀ u ∈ U, f (x * u) = f x)
    (h : ∀ t ∈ Icc (0 : ℝ) 1, ∃ b, T.mat b = P t ∧ f b = 1)
    {r : ℝ} (hr : ∀ x, f (x * g) = r * f x) : ∀ x, f (x * g) = f x := by
  obtain ⟨i, hi'⟩ := T.one_mem
  obtain ⟨p, -, he⟩ := hp.mulVec (T.vector f) i
  have h1 : p = 1 := by
    apply Polynomial.eq_of_infinite_eval_eq
    refine (Icc_infinite zero_lt_one).mono ?_
    intro t ht
    obtain ⟨b, hb, hb'⟩ := h t ht
    change p.eval t = Polynomial.eval t 1
    rw [Polynomial.eval_one, he]
    change (P t *ᵥ T.vector f) i = 1
    rw [← hb, T.mulVec_vector hf hi, hi', one_mul, hb']
  have he' (t : ℝ) : (P t *ᵥ T.vector f) i = 1 := by
    exact (he t).symm.trans (by rw [h1, Polynomial.eval_one])
  obtain ⟨a, t, ht⟩ := ha
  have hrt := he' t
  rw [← ht, ← Matrix.mulVec_mulVec, T.eigenvector hf hi hr, Matrix.mulVec_smul,
    Pi.smul_apply, smul_eq_mul, he', mul_one] at hrt
  intro x
  rw [hr, hrt, one_mul]

variable {S W : Set (GeneralLinearGroup ι ℝ)}

/-- Select a split factor when the unipotent elements of the algebraic
subgroups under consideration are already in the kernel. -/
theorem exists_splitTests {p : ℝ → Fin k × Fin k → ℝ}
    (hu : IsClosed (U : Set (GeneralLinearGroup ι ℝ))) (huf : U ≤ F)
    (hn : F ≤ Subgroup.normalizer (U : Set (GeneralLinearGroup ι ℝ)))
    (hm : ∀ H : Subgroup (GeneralLinearGroup ι ℝ),
      AlgebraicSet (matrixCoordinates (MonoidHom.id _)) (H : Set (GeneralLinearGroup ι ℝ)) →
      H.ambientConnectedComponentOfOne ≤ F →
      ∀ x ∈ H.ambientConnectedComponentOfOne, IsNilpotent (x.val - 1) → x ∈ U)
    (hp : IsPolynomialPath n p) (hw : IsCompact W) (h0 : p 0 = T.q 1) (hne : ∃ t, p t ≠ T.q 1)
    (h : ∀ t ∈ Icc (0 : ℝ) 1, ∃ b ∈ W, b ∈ F ∧ T.q b = p t ∧ b ∈ S) :
    ∃ g s, SplitTests U F S d g s := by
  let P := fun t ↦ Matrix.of fun i j ↦ p t (i, j)
  have hmat (t : ℝ) (g) (he : T.q g = p t) : T.mat g = P t :=
    Matrix.ext fun i j ↦ congrFun he (i, j)
  have hp0 : P 0 = 1 := (hmat 0 _ h0.symm).symm.trans T.mat_one
  have hpne : ∃ t, P t ≠ P 0 := by
    obtain ⟨t, ht⟩ := hne
    exact ⟨t, fun he ↦ ht ((congrArg (fun M : Matrix (Fin k) (Fin k) ℝ ↦
      Function.uncurry M) he).trans h0)⟩
  obtain ⟨H, hH, hh, δ, hd, he⟩ := T.exists_algebraic_lift huf hw hp h0 fun t ht ↦ by
    obtain ⟨b, hb, hb', hb'', -⟩ := h _ ht
    exact ⟨b, hb, hb', hb''⟩
  obtain ⟨g, D, ha, hs, hv⟩ := T.exists_split_of_arc (P := P) hH hu (hh.trans hn)
    (hm H hH hh) hp hp0 hpne hd fun t ht ↦ by
      obtain ⟨b, hb, hb'⟩ := he t ht
      exact ⟨b, hb, hmat _ _ hb'⟩
  refine ⟨g.val, D.hyperbolic 1, hh g.property, hh (D.splitPart hH).property, hs,
    D.commute_hyperbolic, ⟨D.basis, D.eigenvalue, D.eigenvalue_pos, D.splitPart_mulVec hH⟩, ?_, ?_⟩
  · intro f hf hi h1 r hr
    exact hv r _ (T.vector_ne_zero (h1 ▸ one_ne_zero)) (T.eigenvector hf hi hr)
  · rintro f hf hi h1 hb ⟨r, hr⟩
    apply fixed_split_of_fixed D hf h1
    apply T.fixed_of_arc (P := P) hp ha hf hi _ hr
    intro t ht
    obtain ⟨b, -, -, hb', hb''⟩ := h t ht
    exact ⟨b, hmat _ _ hb', hb b hb''⟩

end InvariantTests

end Ratner
