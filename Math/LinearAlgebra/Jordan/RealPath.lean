module

public import Math.LinearAlgebra.Jordan.Characters
public import Math.LinearAlgebra.Jordan.MatrixFamily
public import Math.LinearAlgebra.Unipotent.AlgebraicSet

/-!
# Real paths in algebraic matrix groups

Real character paths give real matrices. A polynomial relation on all
natural powers extends to the entire family, so each such path stays
in every algebraic subgroup containing the matrix.
-/

public section

open Matrix Set
open scoped ComplexConjugate

namespace Ratner.Jordan

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {g : GeneralLinearGroup ι ℝ} {F : Point →* Matrix ι ι ℂ}
  (hf : RegularMatrix F) (hg : F generator = complexify g.val)

include hf hg in
/-- A real one-parameter family of characters with continuous regular
coordinates gives a continuous one-parameter family of real units. -/
theorem exists_real_path {p : ℝ → Point} (hp : ∀ t, RealPoint (p t))
    (h0 : p 0 = 1) (hm : ∀ s t, p (s + t) = p s * p t)
    (hc : ∀ f, Regular f → Continuous fun t ↦ f (p t)) :
    ∃ u : ℝ → GeneralLinearGroup ι ℝ, Continuous u ∧ u 0 = 1 ∧
      (∀ s t, u (s + t) = u s * u t) ∧ ∀ t, complexify (u t).val = F (p t) := by
  let A := fun t ↦ (F (p t)).map Complex.re
  have he (t : ℝ) : complexify (A t) = F (p t) := by
    refine Matrix.ext fun i j ↦ (hf i j).real ?_ (hp t)
    intro n
    rw [map_pow F generator, hg, ← map_pow complexify, complexify_apply, Complex.conj_ofReal]
  have hA0 : A 0 = 1 := by
    apply complexify_injective
    rw [he, h0, map_one, map_one]
  have hAm (s t : ℝ) : A (s + t) = A s * A t := by
    apply complexify_injective
    rw [he, hm, map_mul, map_mul, he, he]
  have hAc : Continuous A := continuous_matrix fun i j ↦
    Complex.continuous_re.comp (hc _ (hf i j))
  let u : ℝ → GeneralLinearGroup ι ℝ := fun t ↦
    ⟨A t, A (-t), by rw [← hAm, add_neg_cancel, hA0], by rw [← hAm, neg_add_cancel, hA0]⟩
  exact ⟨u, Units.continuous_iff.mpr ⟨hAc, hAc.comp continuous_neg⟩, Units.ext hA0,
    fun s t ↦ Units.ext (hAm s t), he⟩

open MvPolynomial

private theorem eval_complexify (A : GeneralLinearGroup ι ℝ) :
    eval₂Hom Complex.ofRealHom (Function.uncurry (complexify A.val)) =
      Complex.ofRealHom.comp (eval (matrixCoordinates (MonoidHom.id _) A)) := by
  refine MvPolynomial.ringHom_ext (fun r ↦ ?_) (fun i ↦ ?_)
  · rw [eval₂Hom_C, RingHom.comp_apply, eval_C]
  · rw [eval₂Hom_X', RingHom.comp_apply, eval_X]
    rfl

include hf in
private theorem regular_eval (p : MvPolynomial (ι × ι) ℝ) :
    Regular (fun z ↦ eval₂Hom Complex.ofRealHom (Function.uncurry (F z)) p) := by
  induction p using MvPolynomial.induction_on with
  | C r => simp only [eval₂Hom_C]; exact Regular.const _
  | add p q hp hq => simp only [map_add]; exact hp.add hq
  | mul_X p i hp =>
    simp only [map_mul, eval₂Hom_X']
    exact hp.mul (hf i.1 i.2)

include hf hg in
/-- Any real member of the family belongs to each algebraic set
containing the natural powers of the original matrix. -/
theorem mem_algebraicSet_of_complexify_eq {T : Set (GeneralLinearGroup ι ℝ)}
    (ht : AlgebraicSet (matrixCoordinates (MonoidHom.id _)) T)
    (hp : ∀ n : ℕ, g ^ n ∈ T) {x : GeneralLinearGroup ι ℝ} {z : Point}
    (hx : complexify x.val = F z) : x ∈ T := by
  apply ht
  intro p he
  have h := regular_eval hf p
  have hz : eval₂Hom Complex.ofRealHom (Function.uncurry (F z)) p = 0 := by
    apply h.eq_zero _ z
    intro n
    have heq : F (generator ^ n) = complexify (g ^ n).val := by
      rw [map_pow F generator, hg, Units.val_pow_eq_pow_val, map_pow]
    rw [heq, eval_complexify, RingHom.comp_apply, he _ (hp n), map_zero]
  rw [← hx, eval_complexify, RingHom.comp_apply] at hz
  exact Complex.ofReal_eq_zero.mp hz

end Ratner.Jordan
