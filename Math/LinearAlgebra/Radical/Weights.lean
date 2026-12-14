module

public import Math.LinearAlgebra.Radical.Powers
public import Math.LinearAlgebra.InvariantTests.Weights

/-!
# Nonneutral weights in a normal subgroup

If a symmetry is central modulo the normal subgroup, its adjoint
eigenvectors of nonunit weight belong to the normal Lie algebra.
For a split symmetry in the product closure, this forces the full
adjoint action to be trivial modulo the derived radical.
-/

public section

open Ratner.LeafEntropy

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] TauCeti.normedAlgebraRatOfReal

namespace Ratner

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A]
  {H N : Subgroup Aˣ} {x : A} {s : Aˣ}

/-- A commutator condition forces each direction of nonunit weight
into the normal Lie algebra. -/
theorem mem_linearLieSubalgebra_of_weight_of_commutator_mem
    (hH : IsClosed (H : Set Aˣ)) (hN : IsClosed (N : Set Aˣ))
    (hc : ∀ a ∈ H, a * s * a⁻¹ * s⁻¹ ∈ N)
    (hx : x ∈ H.linearLieSubalgebra) {r : ℝ} (hr : r ≠ 1) (hw : conjLinear s x = r • x) :
    x ∈ N.linearLieSubalgebra := by
  have := FiniteDimensional.completeSpace ℝ A
  rw [Subgroup.mem_linearLieSubalgebra_iff hN, Subgroup.mem_linearLieAlgebra_iff]
  intro t
  let a := t / (1 - r)
  have he : s * (TauCeti.expUnit (a • x))⁻¹ * s⁻¹ = TauCeti.expUnit ((-a * r) • x) := by
    apply Units.ext
    rw [Units.val_mul, Units.val_mul, ← TauCeti.expUnit_neg, TauCeti.expUnit_coe,
      TauCeti.expUnit_coe, ← NormedSpace.exp_units_conj, ← neg_smul]
    change NormedSpace.exp (conjLinear s (-a • x)) = _
    rw [map_smul, hw, smul_smul]
  have hm := hc _ (Subgroup.mem_linearLieAlgebra_iff.mp
    ((Subgroup.mem_linearLieSubalgebra_iff hH).mp hx) a)
  rw [mul_assoc, mul_assoc, ← mul_assoc s, he,
    ← TauCeti.expUnit_add_of_commute (((Commute.refl x).smul_left a).smul_right (-a * r)),
    ← add_smul, neg_mul, ← sub_eq_add_neg, ← mul_one_sub,
    div_mul_cancel₀ t (sub_ne_zero.mpr hr.symm)] at hm
  exact hm


/-- If every nonneutral weight lies in the Lie algebra of `N`, the
adjoint action of the split element is trivial modulo the derived radical. -/
theorem conj_sub_mem_matrixDerivedRadical_of_weights
    {ι : Type*} [Fintype ι] {U : Subgroup Aˣ} (D : DiagonalAction (conjLinear s) ι)
    (hH : IsClosed (H : Set Aˣ)) (hn : H ≤ Subgroup.normalizer (N : Set Aˣ)) (hu : U ≤ H)
    (hp : ∀ u ∈ U, IsNilpotent (u.val - 1))
    (hs : s ∈ (U ⊔ radicalSlice H N).topologicalClosure)
    (hs' : s ∈ H.ambientConnectedComponentOfOne)
    (hw : ∀ r : ℝ, r ≠ 1 → ∀ x ∈ H.linearLieSubalgebra,
      conjLinear s x = r • x → x ∈ N.linearLieSubalgebra)
    (hx : x ∈ H.linearLieSubalgebra) :
    s.val * x * s.inv - x ∈ matrixDerivedRadical H := by
  have hm := H.ambientConnectedComponentOfOne_le hs'
  suffices H.linearLieSubalgebra.toSubmodule ≤
      (matrixDerivedRadical H).comap (conjLinear s - 1) from this hx
  apply D.le_of_weight_vectors (fun _ hy ↦ Subgroup.conj_mem_linearLieSubalgebra hm hy)
  intro r y hy he
  have he' := D.eq_smul_of_coordinates he
  rw [Submodule.mem_comap, LinearMap.sub_apply, one_apply_eq_self, he']
  by_cases hr : r = 1
  · simp [hr]
  have hm' := mem_matrixDerivedRadical_of_weight_of_mem_topologicalClosure_sup
    hH hn hu hp hs hs' (hw r hr y hy he') hr he'
  exact (matrixDerivedRadical H).sub_mem ((matrixDerivedRadical H).smul_mem _ hm') hm'

end Ratner
