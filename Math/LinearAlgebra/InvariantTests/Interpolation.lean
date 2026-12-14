module

public import Math.LinearAlgebra.InvariantTests.Degree
public import Math.LinearAlgebra.Unipotent.AlgebraicSet
import Math.LinearAlgebra.Unipotent.Separation
import Math.LinearAlgebra.Unipotent.Separation.Interpolation

/-!
# Interpolation for invariant polynomial tests

Right multiplication by the normalizer preserves the space of invariant
polynomial tests. Use a basis of point evaluations that includes the identity.
The degree bound can be as large as needed to include determinant tests.
-/

@[expose] public section

open Matrix Set MvPolynomial

namespace Ratner

variable {G ι : Type*} [Group G] [Fintype ι] [DecidableEq ι]
  {ρ : G →* GeneralLinearGroup ι ℝ} {U : Subgroup G} {d : ℕ} {f : G → ℝ}

theorem BoundedPolynomial.leftTranslate (hf : BoundedPolynomial (matrixCoordinates ρ) d f)
    (a : G) : BoundedPolynomial (matrixCoordinates ρ) d (fun g ↦ f (a * g)) := by
  apply hf.comp (a * ·)
  rintro ⟨i, j⟩
  simp only [matrixCoordinates, Function.uncurry, map_mul, Units.val_mul, Matrix.mul_apply]
  exact sum _ fun k _ ↦ (coord (c := matrixCoordinates ρ) (k, j)).const_mul _

theorem BoundedPolynomial.rightTranslate (hf : BoundedPolynomial (matrixCoordinates ρ) d f)
    (a : G) : BoundedPolynomial (matrixCoordinates ρ) d (fun g ↦ f (g * a)) := by
  apply hf.comp (· * a)
  rintro ⟨i, j⟩
  simp only [matrixCoordinates, Function.uncurry, map_mul, Units.val_mul, Matrix.mul_apply]
  exact sum _ fun k _ ↦ (coord (c := matrixCoordinates ρ) (i, k)).mul_const _

/-- Point evaluations and the associated interpolation functions. The matrix
of values is the identity. The functions distinguish right translates by `U`. -/
structure InvariantTests (ρ : G →* GeneralLinearGroup ι ℝ) (U : Subgroup G) (d k : ℕ) where
  /-- Interpolation points. -/
  x : Fin k → G
  /-- Polynomial basis dual to the point evaluations. -/
  b : Fin k → G → ℝ
  one_mem : 1 ∈ range x
  values : ∀ i j, b j (x i) = if i = j then 1 else 0
  poly : ∀ j, ∃ p : MvPolynomial (ι × ι) ℝ, ∀ g, b j g = eval (matrixCoordinates ρ g) p
  invariant : ∀ j g, ∀ u ∈ U, b j (g * u) = b j g
  separates : ∀ g h, (∀ j, b j g = b j h) → g⁻¹ * h ∈ U
  recover : ∀ {f}, BoundedPolynomial (matrixCoordinates ρ) d f →
    (∀ g, ∀ u ∈ U, f (g * u) = f g) → ∀ z, f z = ∑ i, b i z * f (x i)
  translate : ∀ j, ∀ h ∈ Subgroup.normalizer (U : Set G), ∀ z,
    b j (z * h) = ∑ i, b i z * b j (x i * h)

private def testSpace (ρ : G →* GeneralLinearGroup ι ℝ) (U : Subgroup G) (d : ℕ) :
    Submodule ℝ (G → ℝ) where
  carrier := {f | BoundedPolynomial (matrixCoordinates ρ) d f ∧
    ∀ g, ∀ u ∈ U, f (g * u) = f g}
  zero_mem' := ⟨(BoundedPolynomial.const 0).mono (Nat.zero_le _), fun _ _ _ ↦ rfl⟩
  add_mem' := fun {f h} hf hh ↦ ⟨hf.1.add hh.1, fun g u hu ↦
    by simp only [Pi.add_apply, hf.2 g u hu, hh.2 g u hu]⟩
  smul_mem' := fun r f hf ↦ ⟨hf.1.const_mul r, fun g u hu ↦
    by simp only [Pi.smul_apply, hf.2 g u hu]⟩

/-- Interpolate all tests up to a prescribed degree and enough tests to
separate the cosets of the algebraic unipotent subgroup. -/
theorem exists_invariantTests (hU : AlgebraicSet (matrixCoordinates ρ) (U : Set G))
    (hn : ∀ u ∈ U, IsNilpotent ((ρ u).val - 1)) (d : ℕ) :
    ∃ k : ℕ, Nonempty (InvariantTests ρ U d k) := by
  classical
  obtain ⟨s, hi, hs⟩ := exists_finite_separating_invariant_polynomials hU hn
  choose D hD using BoundedPolynomial.exists_bound (matrixCoordinates ρ)
  let e := max d (s.sup D)
  let V := testSpace ρ U e
  have : Module.Finite ℝ V := BoundedPolynomial.finite (c := matrixCoordinates ρ)
    (d := e) fun _ h ↦ h.1
  have h1 : (fun _ ↦ (1 : ℝ)) ∈ V :=
    ⟨(BoundedPolynomial.const _).mono (Nat.zero_le _), fun _ _ _ ↦ rfl⟩
  obtain ⟨k, x, b, hx, hb, he⟩ :=
    exists_interpolation_at (V := V) (y := 1) ⟨⟨_, h1⟩, one_ne_zero⟩
  refine ⟨k, ⟨x, fun j ↦ (b j).val, hx, hb, ?_, fun j ↦ (b j).property.2, ?_, ?_, ?_⟩⟩
  · intro j
    obtain ⟨p, -, hp⟩ := (b j).property.1.exists_polynomial
    exact ⟨p, hp⟩
  · intro g h hgh
    apply (hs g h).mp
    intro p hp
    have hmem : (fun x ↦ eval (matrixCoordinates ρ x) p) ∈ V :=
      ⟨(hD p).mono ((Finset.le_sup hp).trans (le_max_right _ _)), hi p hp⟩
    exact (he ⟨_, hmem⟩ g).trans ((Finset.sum_congr rfl fun i _ ↦
      congrArg (· * _) (hgh i)).trans (he ⟨_, hmem⟩ h).symm)
  · intro f hf hfi
    exact he ⟨f, hf.mono (le_max_left _ _), hfi⟩
  · intro j h hh
    have hf : (fun g ↦ (b j).val (g * h)) ∈ V := by
      refine ⟨(b j).property.1.rightTranslate h, fun g u hu ↦ ?_⟩
      have hu' := (Subgroup.mem_normalizer_iff.mp (Subgroup.inv_mem _ hh) u).mp hu
      simpa only [inv_inv, ← mul_assoc, mul_inv_cancel_right] using
        (b j).property.2 (g * h) _ hu'
    exact he ⟨_, hf⟩

end Ratner
