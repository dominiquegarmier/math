module

public import Mathlib.Topology.Algebra.Group.Matrix
public import TauCeti.Topology.Algebra.Group.Connected
import Math.Dynamics.Ergodic.LeafEntropy.MatrixDiagonal
import TauCeti.Analysis.Normed.Algebra.NilpotentExponential

/-!
# Centrality of positive split elements modulo unipotents

The adjoint action splits the Lie algebra of a closed matrix group into
weight spaces. A nonneutral weight vector is nilpotent, because its
powers have distinct weights. A neutral weight vector commutes with the
split element. The exponential lines in these spaces therefore generate
a subgroup that is dense in the identity component.
-/

public section

open Matrix Module Set Ratner.LeafEntropy
open scoped Matrix.Norms.Operator

namespace Ratner

attribute [local instance] TauCeti.normedAlgebraRatOfReal
attribute [local instance 100] LieRing.ofAssociativeRing

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {H U L : Subgroup (GeneralLinearGroup ι ℝ)} {s g : GeneralLinearGroup ι ℝ}

private theorem pow_weight_conj {X : Matrix ι ι ℝ} {r : ℝ}
    (hx : conjLinear s X = r • X) (n : ℕ) :
    conjLinear s (X ^ n) = r ^ n • X ^ n := by
  have hm (A B : Matrix ι ι ℝ) :
      conjLinear s (A * B) = conjLinear s A * conjLinear s B := by
    simp only [conjLinear_apply, mul_assoc, ← mul_assoc s.inv s.val, Units.inv_val, one_mul]
  induction n with
  | zero => simp [conjLinear_apply]
  | succ n ih => rw [pow_succ, hm, ih, hx, smul_mul_assoc, mul_smul_comm, smul_smul, pow_succ]

private theorem nilpotent_of_weight {X : Matrix ι ι ℝ} {r : ℝ}
    (C : DiagonalAction (conjLinear s) (ι × ι))
    (hx : conjLinear s X = r • X) (hr : r ≠ 1) : IsNilpotent X := by
  by_contra hn
  have hw (n : ℕ) : r ^ n ∈ range C.scale := by
    by_contra h
    apply hn
    refine ⟨n, C.e.injective ?_⟩
    ext i
    have hi := C.diagonal (X ^ n) i
    rw [pow_weight_conj hx, map_smul, Pi.smul_apply, smul_eq_mul] at hi
    rw [map_zero, Pi.zero_apply]
    exact (mul_eq_mul_right_iff.mp hi).resolve_left fun he ↦ h ⟨i, he.symm⟩
  obtain ⟨i, hi⟩ := hw 1
  rw [pow_one] at hi
  have hpos : 0 < r := hi ▸ C.positive i
  exact (infinite_range_of_injective (pow_right_injective₀ hpos hr))
    ((finite_range C.scale).subset (range_subset_iff.mpr hw))

private theorem commute_exp_of_fixed {X : Matrix ι ι ℝ} (hx : conjLinear s X = X) (t : ℝ) :
    Commute s (TauCeti.expUnit (t • X)) := by
  have ht : s.val * (t • X) * (s⁻¹).val = t • X := by
    change conjLinear s (t • X) = _
    rw [map_smul, hx]
  have he : s * TauCeti.expUnit (t • X) * s⁻¹ = TauCeti.expUnit (t • X) := by
    apply Units.ext
    rw [Units.val_mul, Units.val_mul, TauCeti.expUnit_coe, ← NormedSpace.exp_units_conj, ht]
  exact mul_inv_eq_iff_eq_mul.mp he

private theorem unipotent_expUnit {E : Type*} [NormedRing E] [NormedAlgebra ℝ E] [CompleteSpace E]
    {X : E} (h : IsNilpotent X) : IsNilpotent ((TauCeti.expUnit X).val - 1) := by
  rw [TauCeti.expUnit_coe, h.normedSpace_exp_eq_exp]
  exact h.isNilpotent_exp_sub_one

/-- Each closed subgroup containing the unipotent elements of `H` and
the centralizer of the split element in `H` contains the identity
component of `H`. -/
theorem ambientConnectedComponentOfOne_le_of_positive_split
    (hH : IsClosed (H : Set (GeneralLinearGroup ι ℝ)))
    (hL : IsClosed (L : Set (GeneralLinearGroup ι ℝ)))
    (hs : s ∈ H) (b : Basis ι ℝ (ι → ℝ)) {d : ι → ℝ}
    (hd : ∀ i, 0 < d i) (he : ∀ i, s.val *ᵥ b i = d i • b i)
    (hu : ∀ x ∈ H, IsNilpotent (x.val - 1) → x ∈ L)
    (hz : ∀ x ∈ H, Commute s x → x ∈ L) :
    H.ambientConnectedComponentOfOne ≤ L := by
  let C := DiagonalAction.ofMatrix (s := s) b hd he
  apply Subgroup.le_of_linearLieSubalgebra_le (Subgroup.isClosed_ambientConnectedComponentOfOne hH)
    H.isPreconnected_ambientConnectedComponentOfOne hL
  apply le_trans (Subgroup.linearLieSubalgebra_mono H.ambientConnectedComponentOfOne_le)
  change H.linearLieSubalgebra.toSubmodule ≤ L.linearLieSubalgebra.toSubmodule
  apply C.le_of_weight_vectors (fun _ hx ↦ Subgroup.conj_mem_linearLieSubalgebra hs hx)
  intro r X hX hweight
  have hx : conjLinear s X = r • X := by
    apply C.e.injective
    ext i
    rw [C.diagonal, map_smul, Pi.smul_apply, smul_eq_mul]
    by_cases hr : C.scale i = r
    · rw [hr]
    · rw [hweight i hr, mul_zero, mul_zero]
  have hm := Subgroup.mem_linearLieAlgebra_iff.mp
    ((Subgroup.mem_linearLieSubalgebra_iff hH).mp hX)
  refine (Subgroup.mem_linearLieSubalgebra_iff hL).mpr
    (Subgroup.mem_linearLieAlgebra_iff.mpr fun t ↦ ?_)
  by_cases hr : r = 1
  · rw [hr, one_smul] at hx
    exact hz _ (hm t) (commute_exp_of_fixed hx t)
  · have hn := (nilpotent_of_weight C hx hr).smul t
    exact hu _ (hm t) (unipotent_expUnit hn)

private def centralizerModulo {G : Type*} [Group G] {H U : Subgroup G}
    (hn : H ≤ Subgroup.normalizer (U : Set G)) (s : G) : Subgroup G where
  carrier := {x | x ∈ H ∧ s * x * s⁻¹ * x⁻¹ ∈ U}
  one_mem' := ⟨H.one_mem, by simp⟩
  mul_mem' := by
    intro x y hx hy
    refine ⟨H.mul_mem hx.1 hy.1, ?_⟩
    have h := U.mul_mem hx.2 ((Subgroup.mem_normalizer_iff.mp (hn hx.1) _).mp hy.2)
    convert h using 1
    group
  inv_mem' := by
    intro x hx
    refine ⟨H.inv_mem hx.1, ?_⟩
    have h := (Subgroup.mem_normalizer_iff.mp (hn (H.inv_mem hx.1)) _).mp (U.inv_mem hx.2)
    convert h using 1
    group

/-- If `U` contains all unipotent elements of `H`, a positive split
element of `H` centralizes the identity component modulo `U`. -/
theorem commute_modulo_of_positive_split
    (hH : IsClosed (H : Set (GeneralLinearGroup ι ℝ)))
    (hU : IsClosed (U : Set (GeneralLinearGroup ι ℝ)))
    (hn : H ≤ Subgroup.normalizer (U : Set (GeneralLinearGroup ι ℝ)))
    (hm : ∀ x ∈ H, IsNilpotent (x.val - 1) → x ∈ U)
    (hs : s ∈ H) (b : Basis ι ℝ (ι → ℝ)) {d : ι → ℝ}
    (hd : ∀ i, 0 < d i) (he : ∀ i, s.val *ᵥ b i = d i • b i)
    (hg : g ∈ H.ambientConnectedComponentOfOne) : s * g * s⁻¹ * g⁻¹ ∈ U := by
  have hL : IsClosed (centralizerModulo hn s : Set (GeneralLinearGroup ι ℝ)) :=
    hH.inter (hU.preimage (show Continuous fun x ↦ s * x * s⁻¹ * x⁻¹ by fun_prop))
  refine (ambientConnectedComponentOfOne_le_of_positive_split hH hL hs b hd he ?_ ?_ hg).2
  · intro x hx hu
    have h := hm x hx hu
    exact ⟨hx, U.mul_mem ((Subgroup.mem_normalizer_iff.mp (hn hs) _).mp h) (U.inv_mem h)⟩
  · intro x hx h
    exact ⟨hx, by rw [h.eq, mul_inv_cancel_right, mul_inv_cancel]; exact U.one_mem⟩

/-- If the split element centralizes the unipotent elements, it
centralizes the whole identity component. -/
theorem commute_of_positive_split (hH : IsClosed (H : Set (GeneralLinearGroup ι ℝ)))
    (hm : ∀ x ∈ H, IsNilpotent (x.val - 1) → x ∈ U)
    (hs : s ∈ H) (b : Basis ι ℝ (ι → ℝ)) {d : ι → ℝ}
    (hd : ∀ i, 0 < d i) (he : ∀ i, s.val *ᵥ b i = d i • b i)
    (hsu : ∀ u ∈ U, Commute s u)
    (hg : g ∈ H.ambientConnectedComponentOfOne) : Commute s g := by
  have hL : IsClosed (Subgroup.centralizer {s} : Set (GeneralLinearGroup ι ℝ)) := by
    have heq : (Subgroup.centralizer {s} : Set (GeneralLinearGroup ι ℝ)) =
        {x | x * s = s * x} := Set.ext fun _ ↦ Subgroup.mem_centralizer_singleton_iff
    rw [heq]
    exact isClosed_eq (continuous_mul_const s) (continuous_const_mul s)
  have hh := ambientConnectedComponentOfOne_le_of_positive_split hH hL hs b hd he
    (fun x hx hu ↦ Subgroup.mem_centralizer_singleton_iff.mpr (hsu x (hm _ hx hu)).symm)
    (fun _ _ h ↦ Subgroup.mem_centralizer_singleton_iff.mpr h.symm) hg
  exact (Subgroup.mem_centralizer_singleton_iff.mp hh).symm

end Ratner
