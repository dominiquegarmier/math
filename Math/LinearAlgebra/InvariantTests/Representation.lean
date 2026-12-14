module

public import Math.LinearAlgebra.InvariantTests.Interpolation
public import Math.LinearAlgebra.Unipotent.WordPaths

/-!
# Matrices of right translation

The evaluation matrix is polynomial on the ambient group. On the
normalizer of `U` it gives a representation with kernel `U`. Each test
that transforms by a character gives an eigenvector.
-/

@[expose] public section

open Matrix Set MvPolynomial

namespace Ratner.InvariantTests

variable {G ι : Type*} [Group G] [Fintype ι] [DecidableEq ι]
  {ρ : G →* GeneralLinearGroup ι ℝ} {U K : Subgroup G} {d k : ℕ}
  (T : InvariantTests ρ U d k)

/-- Values of the translated tests at the interpolation points. -/
noncomputable def mat (g : G) : Matrix (Fin k) (Fin k) ℝ :=
  Matrix.of fun i j ↦ T.b j (T.x i * g)

/-- The coordinates for shearing are all the entries of the matrix. -/
noncomputable def q (g : G) := Function.uncurry (T.mat g)

theorem polynomial (ij : Fin k × Fin k) :
    ∃ p : MvPolynomial (ι × ι) ℝ, ∀ g, T.q g ij = eval (matrixCoordinates ρ g) p := by
  obtain ⟨p, hp⟩ := T.poly ij.2
  obtain ⟨p', hp'⟩ := exists_polynomial_translate ρ p (T.x ij.1) 1
  exact ⟨p', fun g ↦ by simp only [q, Function.uncurry, mat, Matrix.of_apply, hp', mul_one, hp]⟩

theorem continuous [TopologicalSpace G] (hρ : Continuous ρ) : Continuous T.q := by
  refine continuous_pi fun i ↦ ?_
  obtain ⟨p, hp⟩ := T.polynomial i
  exact (p.continuous_eval.comp (continuous_matrixCoordinates hρ)).congr fun g ↦ (hp g).symm

theorem paths (hn : ∀ u ∈ U, IsNilpotent ((ρ u).val - 1)) :
    PolynomialWordPaths U T.q := by
  choose p hp using T.polynomial
  have he : T.q = fun g i ↦ eval (matrixCoordinates ρ g) (p i) :=
    funext fun g ↦ funext fun i ↦ hp i g
  rw [he]
  exact (polynomialWordPaths_matrixCoordinates hn).eval p

theorem eq_iff (g h : G) : T.q g = T.q h ↔ g⁻¹ * h ∈ U := by
  constructor
  · intro he
    obtain ⟨i, hi⟩ := T.one_mem
    apply T.separates
    intro j
    simpa only [q, Function.uncurry, mat, Matrix.of_apply, hi, one_mul] using congrFun he (i, j)
  · intro hgh
    ext ⟨i, j⟩
    simpa only [q, Function.uncurry, mat, Matrix.of_apply, mul_assoc, mul_inv_cancel_left] using
      (T.invariant j (T.x i * g) _ hgh).symm

theorem mat_one : T.mat 1 = 1 := by
  ext i j
  simp only [mat, Matrix.of_apply, mul_one, T.values, Matrix.one_apply]

theorem mat_mul (g : G) {h : G} (hh : h ∈ Subgroup.normalizer (U : Set G)) :
    T.mat (g * h) = T.mat g * T.mat h := by
  ext i j
  simp only [mat, Matrix.of_apply, Matrix.mul_apply, ← mul_assoc]
  exact T.translate j h hh (T.x i * g)

theorem mat_eq_one_iff (g : G) : T.mat g = 1 ↔ g ∈ U := by
  have hq := T.eq_iff 1 g
  rw [inv_one, one_mul] at hq
  rw [← hq]
  constructor
  · intro h
    rw [q, q, h, T.mat_one]
  · intro h
    exact (Matrix.ext fun i j ↦ (congrFun h (i, j)).symm).trans T.mat_one

/-- Right translation on a subgroup of the normalizer. -/
noncomputable def rep (hk : K ≤ Subgroup.normalizer (U : Set G)) :
    K →* GeneralLinearGroup (Fin k) ℝ :=
  MonoidHom.toHomUnits {
    toFun := fun g : K ↦ T.mat g.val
    map_one' := T.mat_one
    map_mul' := fun g h ↦ T.mat_mul g.val (hk h.property) }

theorem rep_val (hk : K ≤ Subgroup.normalizer (U : Set G)) (g : K) :
    (T.rep hk g).val = T.mat g.val := rfl

theorem rep_continuous [TopologicalSpace G] [IsTopologicalGroup G] (hρ : Continuous ρ)
    (hk : K ≤ Subgroup.normalizer (U : Set G)) : Continuous (T.rep hk) := by
  have hc : Continuous (fun g : K ↦ (T.rep hk g).val) :=
    continuous_matrix fun i j ↦ (continuous_apply (i, j)).comp
      ((T.continuous hρ).comp continuous_subtypeVal)
  refine Units.continuous_iff.mpr ⟨hc, ?_⟩
  simpa only [Function.comp_def, map_inv] using hc.comp (continuous_inv (G := K))

/-- Evaluation of a test at all interpolation points. -/
def vector (f : G → ℝ) := fun i ↦ f (T.x i)

variable {f : G → ℝ} (hf : BoundedPolynomial (matrixCoordinates ρ) d f)
  (hi : ∀ g, ∀ u ∈ U, f (g * u) = f g)

include hf hi

theorem mulVec_vector (g : G) (i : Fin k) :
    (T.mat g *ᵥ T.vector f) i = f (T.x i * g) :=
  (T.recover hf hi _).symm

omit hf hi in
theorem vector_ne_zero (h : f 1 ≠ 0) : T.vector f ≠ 0 := by
  intro hv
  obtain ⟨i, he⟩ := T.one_mem
  exact h (by rw [← he]; exact congrFun hv i)

theorem eigenvector {g : G} {r : ℝ} (h : ∀ x, f (x * g) = r * f x) :
    T.mat g *ᵥ T.vector f = r • T.vector f := by
  ext i
  exact (T.mulVec_vector hf hi g i).trans (h _)

end Ratner.InvariantTests
