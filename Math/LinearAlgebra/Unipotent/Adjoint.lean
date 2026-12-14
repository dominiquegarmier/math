module

public import Math.LinearAlgebra.Unipotent.Proper
public import Math.Topology.Algebra.Group.Unipotent
public import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Conjugation on invariant subspaces

A unipotent flow acts on the matrix algebra by conjugation. This action
has polynomial matrix entries on each invariant subspace. The degree
bound is independent of the subspace and its basis.
-/

public section

open Filter Polynomial Matrix

namespace Ratner

variable {ι κ σ : Type*} {d : ℕ}

/-- A linear measurement of a matrix path has the same degree bound. -/
theorem IsPolynomialPath.apply_matrix_linear [Finite ι] [Finite κ]
    {M : ℝ → Matrix ι κ ℝ} (hM : IsPolynomialPath d (fun t ↦ Function.uncurry (M t)))
    (f : Matrix ι κ ℝ →ₗ[ℝ] ℝ) :
    ∃ p : ℝ[X], p.natDegree ≤ d ∧ ∀ t, p.eval t = f (M t) := by
  classical
  let _ := Fintype.ofFinite ι
  let _ := Fintype.ofFinite κ
  let w : ι × κ → ℝ := fun ij ↦ f (single ij.1 ij.2 1)
  obtain ⟨p, hp, he⟩ := hM.dotProduct (isPolynomialPath_const w)
  refine ⟨p, hp, fun t ↦ ?_⟩
  rw [he, _root_.dotProduct, Fintype.sum_prod_type]
  conv_rhs => rw [matrix_eq_sum_single (M t), map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro j _
  change M t i j * f (single i j 1) = _
  rw [← smul_eq_mul, ← map_smul, smul_single, smul_eq_mul, mul_one]

/-- A matrix path lying in a subspace has the same degree bound in every
linear coordinate system on the subspace. -/
theorem IsPolynomialPath.submodule_coordinates [Finite ι] [Finite κ]
    {W : Submodule ℝ (Matrix ι κ ℝ)} {v : ℝ → W}
    (hv : IsPolynomialPath d (fun t ↦ Function.uncurry (v t).val))
    (b : Module.Basis σ ℝ W) :
    IsPolynomialPath d (fun t i ↦ b.repr (v t) i) := by
  intro i
  obtain ⟨f, hf⟩ := (b.coord i).exists_extend
  obtain ⟨p, hp, he⟩ := hv.apply_matrix_linear f
  refine ⟨p, hp, fun t ↦ ?_⟩
  exact (he t).trans (congrArg (fun g : W →ₗ[ℝ] ℝ ↦ g (v t)) hf)

/-- The restriction of a unipotent conjugation to any invariant subspace
is still unipotent. -/
theorem isNilpotent_conjLinear_restrict {A : Type*} [Ring A] [Algebra ℝ A]
    {a : Aˣ} (ha : IsNilpotent (a.val - 1)) {W : Submodule ℝ A}
    (hW : ∀ v ∈ W, conjLinear a v ∈ W) :
    IsNilpotent ((conjLinear a).restrict hW - 1) := by
  have hi : ∀ v ∈ W, (1 : Module.End ℝ A) v ∈ W := fun _ hv ↦ hv
  change IsNilpotent ((conjLinear a).restrict hW - (1 : Module.End ℝ A).restrict hi)
  rw [LinearMap.restrict_sub hW hi]
  exact Module.End.isNilpotent.restrict _ (isNilpotent_conjLinear ha)

/-- A finite-dimensional unipotent map preserves volume and orientation. -/
theorem det_eq_one_of_unipotent {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] {T : Module.End ℝ V} (h : IsNilpotent (T - 1)) :
    LinearMap.det T = 1 := by
  let e := Module.finBasis ℝ V
  have hm := (LinearMap.isNilpotent_toMatrix_iff e _).mpr h.neg
  rw [neg_sub, map_sub, LinearMap.toMatrix_one] at hm
  have hp := sub_eq_zero.mp (Matrix.isNilpotent_charpoly_sub_pow_of_isNilpotent hm).eq_zero
  have he := congrArg (Polynomial.eval 1) hp
  rwa [eval_charpoly, map_one, sub_sub_cancel, LinearMap.det_toMatrix,
    eval_pow, eval_X, one_pow] at he

/-- Conjugation by a unipotent unit acts with determinant one on every
finite-dimensional invariant subspace. -/
theorem det_conjLinear_restrict_eq_one {A : Type*} [Ring A] [Algebra ℝ A]
    {a : Aˣ} (ha : IsNilpotent (a.val - 1)) {W : Submodule ℝ A} [FiniteDimensional ℝ W]
    (hW : ∀ v ∈ W, conjLinear a v ∈ W) :
    LinearMap.det ((conjLinear a).restrict hW) = 1 :=
  det_eq_one_of_unipotent (isNilpotent_conjLinear_restrict ha hW)

variable [Fintype ι] [DecidableEq ι] {G : Type*} [Group G] [TopologicalSpace G]
  {ρ : G →* Matrix.GeneralLinearGroup ι ℝ} (hρ : Continuous ρ)
  {u : ℝ → G} (hc : Continuous u) (h0 : u 0 = 1) (hm : ∀ s t, u (s + t) = u s * u t)
  (hn : ∀ s, IsNilpotent ((ρ (u s) : Matrix ι ι ℝ) - 1))

include hρ hc h0 hm hn

/-- The adjoint orbit of any matrix has polynomial entries. -/
theorem isPolynomialPath_conjLinear (B : Matrix ι ι ℝ) :
    IsPolynomialPath (2 * (Fintype.card ι - 1))
      (fun t ↦ Function.uncurry (conjLinear (ρ (u t)) B)) := by
  have hi (t : ℝ) : ρ (u (-t)) = (ρ (u t))⁻¹ :=
    eq_inv_of_mul_eq_one_left (by rw [← map_mul, ← hm, neg_add_cancel, h0, map_one])
  have h := isPolynomialPath_unipotent_conj_matrix hρ hc h0 hm hn B
  simp only [hi] at h
  exact h

variable {W : Submodule ℝ (Matrix ι ι ℝ)}
  (hW : ∀ t, ∀ v ∈ W, conjLinear (ρ (u t)) v ∈ W)
  (b : Module.Basis κ ℝ W)

/-- The adjoint orbit of a vector in an invariant subspace is polynomial
in each basis of that subspace. -/
theorem isPolynomialPath_conjLinear_restrict (v : W) :
    IsPolynomialPath (2 * (Fintype.card ι - 1))
      (fun t i ↦ b.repr ((conjLinear (ρ (u t))).restrict (hW t) v) i) :=
  IsPolynomialPath.submodule_coordinates (v := fun t ↦
    (conjLinear (ρ (u t))).restrict (hW t) v)
    (isPolynomialPath_conjLinear hρ hc h0 hm hn v.val) b

/-- The matrices of the restricted adjoint representation satisfy the same
degree bound as the unrestricted adjoint action. -/
theorem isPolynomialPath_toMatrix_conjLinear_restrict [Fintype κ] [DecidableEq κ] :
    IsPolynomialPath (2 * (Fintype.card ι - 1))
      (fun t ↦ Function.uncurry
        (LinearMap.toMatrix b b ((conjLinear (ρ (u t))).restrict (hW t)))) := by
  rintro ⟨i, j⟩
  obtain ⟨p, hp, he⟩ := isPolynomialPath_conjLinear_restrict hρ hc h0 hm hn hW b (b j) i
  exact ⟨p, hp, fun t ↦ (he t).trans (LinearMap.toMatrix_apply b b _ i j).symm⟩

/-- Bounded returns in subspace coordinates force the adjoint orbit
to be a fixed point. -/
theorem fixed_of_frequently_bounded_conjLinear_restrict [Fintype κ] {v : W} {R : ℝ}
    (hb : ∃ᶠ t in atTop,
      ‖fun i ↦ b.repr ((conjLinear (ρ (u t))).restrict (hW t) v) i‖ ≤ R) (s : ℝ) :
    (conjLinear (ρ (u s))).restrict (hW s) v = v := by
  have he := (isPolynomialPath_conjLinear_restrict hρ hc h0 hm hn hW b v).eq_of_frequently_bounded
    hb s 0
  have h : (conjLinear (ρ (u s))).restrict (hW s) v =
      (conjLinear (ρ (u 0))).restrict (hW 0) v :=
    b.repr.injective (Finsupp.ext fun i ↦ congrFun he i)
  rw [h]
  apply Subtype.ext
  change conjLinear (ρ (u 0)) v.val = v.val
  rw [h0, map_one, map_one, one_apply_eq_self]

end Ratner
