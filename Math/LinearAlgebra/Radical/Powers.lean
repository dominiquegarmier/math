module

public import Math.LinearAlgebra.Radical.Slice
public import Math.Topology.Algebra.Group.Unipotent
import Mathlib.LinearAlgebra.Eigenspace.Zero

/-!
# Unipotent action modulo the radical

In the product of a unipotent subgroup with the slice, each element acts
as the corresponding unipotent factor on the normal Lie algebra modulo
the radical. A common dimension bound passes this property to the closure.
-/

public section

open Set Module

attribute [local instance 100] LieRing.ofAssociativeRing

namespace Ratner

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A]
  {H N U : Subgroup Aˣ} {u c g : Aˣ} {x : A}

private theorem pow_conjLinear_mul_sub_mem_matrixRadical
    (hn : H ≤ Subgroup.normalizer (N : Set Aˣ)) (hu : u ∈ H) (hc : c ∈ radicalSlice H N)
    (hx : x ∈ N.linearLieSubalgebra) (n : ℕ) :
    ((conjLinear (u * c) - 1) ^ n) x - ((conjLinear u - 1) ^ n) x ∈ matrixRadical H := by
  have hs (m : ℕ) : ((conjLinear u - 1) ^ m) x ∈ N.linearLieSubalgebra := by
    induction m with
    | zero => simpa
    | succ m ih =>
      rw [pow_succ', mul_apply_eq_comp, LinearMap.sub_apply, one_apply_eq_self]
      exact N.linearLieSubalgebra.sub_mem
        (Subgroup.conj_mem_linearLieSubalgebra_of_mem_normalizer (hn hu) ih) ih
  induction n with
  | zero => simp
  | succ n ih =>
    let a := ((conjLinear (u * c) - 1) ^ n) x
    let b := ((conjLinear u - 1) ^ n) x
    have h1 : conjLinear (u * c) (a - b) ∈ matrixRadical H :=
      conj_mem_matrixRadical (H.mul_mem hu (radicalSlice_le H N hc)) ih
    have h2 : conjLinear u (conjLinear c b - b) ∈ matrixRadical H :=
      conj_mem_matrixRadical hu ((mem_radicalSlice_iff.mp hc).2 _ (hs n))
    rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, LinearMap.sub_apply,
      LinearMap.sub_apply, one_apply_eq_self, one_apply_eq_self]
    have he : conjLinear (u * c) a - a - (conjLinear u b - b) =
        conjLinear (u * c) (a - b) + conjLinear u (conjLinear c b - b) - (a - b) := by
      simp only [map_mul, mul_apply_eq_comp, map_sub]
      abel
    rw [he]
    exact (matrixRadical H).sub_mem ((matrixRadical H).add_mem h1 h2) ih

omit [FiniteDimensional ℝ A] in
private theorem continuous_pow_conjLinear_sub_one (x : A) (n : ℕ) :
    Continuous (fun g : Aˣ ↦ ((conjLinear g - 1) ^ n) x) := by
  induction n with
  | zero => simpa using (continuous_const (y := x) : Continuous (fun _ : Aˣ ↦ x))
  | succ n ih =>
    simp only [pow_succ', mul_apply_eq_comp, LinearMap.sub_apply, one_apply_eq_self]
    exact ((Units.continuous_val.mul ih).mul (Units.continuous_val.comp continuous_inv)).sub ih

/-- The adjoint action of any element of the closure of the product
with the slice acts unipotently on the normal Lie algebra modulo the radical. -/
theorem pow_conjLinear_sub_one_mem_matrixRadical_of_mem_topologicalClosure_sup
    (hn : H ≤ Subgroup.normalizer (N : Set Aˣ)) (hu : U ≤ H)
    (hp : ∀ u ∈ U, IsNilpotent (u.val - 1))
    (hg : g ∈ (U ⊔ radicalSlice H N).topologicalClosure)
    (hx : x ∈ N.linearLieSubalgebra) :
    ((conjLinear g - 1) ^ finrank ℝ A) x ∈ matrixRadical H := by
  let f (a : Aˣ) := ((conjLinear a - 1) ^ finrank ℝ A) x
  have hc : IsClosed (f ⁻¹' (matrixRadical H : Set A)) :=
    (matrixRadical H).isClosed_of_finiteDimensional.preimage
      (continuous_pow_conjLinear_sub_one x _)
  refine closure_minimal (s := (↑(U ⊔ radicalSlice H N) : Set Aˣ)) ?_ hc hg
  rw [Subgroup.coe_mul_of_left_le_normalizer_right _ _ (hu.trans (le_normalizer_radicalSlice hn))]
  rintro _ ⟨u, hum, c, hcm, rfl⟩
  have he := (conjLinear u - 1).aeval_self_charpoly
  rw [(isNilpotent_conjLinear (hp u hum)).charpoly_eq_X_pow_finrank, map_pow,
    Polynomial.aeval_X] at he
  have hr := pow_conjLinear_mul_sub_mem_matrixRadical hn (hu hum) hcm hx (finrank ℝ A)
  rwa [he, LinearMap.zero_apply, sub_zero] at hr

/-- A vector of nonunit weight in the normal Lie algebra lies in the
derived radical for a symmetry selected in the product closure. -/
theorem mem_matrixDerivedRadical_of_weight_of_mem_topologicalClosure_sup
    (hH : IsClosed (H : Set Aˣ)) (hn : H ≤ Subgroup.normalizer (N : Set Aˣ)) (hu : U ≤ H)
    (hp : ∀ u ∈ U, IsNilpotent (u.val - 1))
    (hg : g ∈ (U ⊔ radicalSlice H N).topologicalClosure)
    (hg' : g ∈ H.ambientConnectedComponentOfOne) (hx : x ∈ N.linearLieSubalgebra)
    {r : ℝ} (hr : r ≠ 1) (hw : conjLinear g x = r • x) :
    x ∈ matrixDerivedRadical H := by
  have hd : r • x - x = (r - 1) • x := by rw [sub_smul, one_smul]
  have he (n : ℕ) : ((conjLinear g - 1) ^ n) x = (r - 1) ^ n • x := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, mul_apply_eq_comp, LinearMap.sub_apply, one_apply_eq_self, hw,
        hd, map_smul, ih, smul_smul, pow_succ']
  have hh : r - 1 ≠ 0 := sub_ne_zero.mpr hr
  have h := pow_conjLinear_sub_one_mem_matrixRadical_of_mem_topologicalClosure_sup hn hu hp hg hx
  rw [he] at h
  have hx' := ((matrixRadical H).smul_mem_iff (pow_ne_zero _ hh)).mp h
  have h' := conj_sub_mem_matrixDerivedRadical hH hg' hx'
  rw [← conjLinear_apply, hw, hd] at h'
  exact ((matrixDerivedRadical H).smul_mem_iff hh).mp h'

end Ratner
