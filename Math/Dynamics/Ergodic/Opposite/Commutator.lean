module

public import Math.Dynamics.Ergodic.LeafEntropy.MatrixChart
public import TauCeti.Geometry.Lie.Adjoint.OperatorExponential
import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# Commutators and infinitesimal conjugation

If commutation by an element preserves a subspace, its exponential
preserves the same subspace. It also preserves each coset on which
the induced commutator vanishes. For the converse, differentiate the
curve of conjugates at zero.
-/

public section

open Set Filter NormedSpace TauCeti.Lie
open scoped Topology

namespace Ratner.Opposite

attribute [local instance] TauCeti.normedAlgebraRatOfReal
attribute [local instance 100] LieRing.ofAssociativeRing

section Derivative

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- Differentiate a curve whose displacement lies in a subspace. -/
theorem deriv_mem_of_sub_mem {D : Submodule ℝ V} {f : ℝ → V} {x : V}
    (hf : HasDerivAt f x 0) (h : ∀ t, f t - f 0 ∈ D) : x ∈ D := by
  apply D.isClosed_of_finiteDimensional.mem_of_tendsto (hasDerivAt_iff_tendsto_slope_zero.mp hf)
  exact Eventually.of_forall fun t ↦ D.smul_mem _ (h _)

private theorem exp_apply_sub_mem {D : Submodule ℝ V} {T : V →L[ℝ] V} {x : V}
    (hd : ∀ y ∈ D, T y ∈ D) (hx : T x ∈ D) : exp T x - x ∈ D := by
  have := FiniteDimensional.completeSpace ℝ V
  have h := (hasSum_nat_add_iff' 1).mpr
    ((exp_series_hasSum_exp' (𝕂 := ℝ) T).mapL (ContinuousLinearMap.apply ℝ V x))
  simp only [Finset.range_one, Finset.sum_singleton, Nat.factorial_zero, Nat.cast_one, inv_one,
    pow_zero, one_smul, ContinuousLinearMap.apply_apply, one_apply_eq_self, smul_apply] at h
  apply D.isClosed_of_finiteDimensional.mem_of_tendsto h
  have hp (n : ℕ) : (T ^ (n + 1)) x ∈ D := by
    induction n with
    | zero => simpa using hx
    | succ n ih => rw [pow_succ']; exact hd _ ih
  exact Eventually.of_forall fun S ↦ D.sum_mem fun n _ ↦ D.smul_mem _ (hp n)

end Derivative

variable {E : Type*} [NormedRing E] [NormedAlgebra ℝ E] [FiniteDimensional ℝ E]
  {x y : E} {D : Submodule ℝ E}

local instance completeCommutatorAlgebra : CompleteSpace E :=
  FiniteDimensional.completeSpace ℝ E

/-- An exponential acts by the exponential of the commutator map. -/
theorem conjLinear_expUnit (x y : E) :
    conjLinear (TauCeti.expUnit x) y = exp (continuousCommutator ℝ x) y := by
  rw [conjLinear_apply, exp_continuousCommutator_apply, TauCeti.expUnit_coe]
  change exp x * y * ((TauCeti.expUnit x)⁻¹ : Eˣ).val = _
  rw [← TauCeti.expUnit_neg, TauCeti.expUnit_coe]

/-- Exponentiation preserves a coset if the commutator sends that coset into the subspace. -/
theorem conj_exp_sub_mem (hd : ∀ z ∈ D, x * z - z * x ∈ D)
    (hy : x * y - y * x ∈ D) :
    conjLinear (TauCeti.expUnit x) y - y ∈ D := by
  rw [conjLinear_expUnit]
  apply exp_apply_sub_mem
  · intro z hz
    rw [continuousCommutator_apply]
    exact hd _ hz
  · rwa [continuousCommutator_apply]

/-- The derivative of the conjugation curve at zero is the commutator. -/
theorem hasDerivAt_conj_exp (x y : E) :
    HasDerivAt (fun t : ℝ ↦ conjLinear (TauCeti.expUnit (t • x)) y) (x * y - y * x) 0 := by
  have h := (hasDerivAt_exp_smul_const (continuousCommutator ℝ x) (0 : ℝ)).clm_apply
    (hasDerivAt_const (0 : ℝ) y)
  simp only [zero_smul, exp_zero, one_mul, map_zero, add_zero, continuousCommutator_apply] at h
  simp only [conjLinear_expUnit, map_smul]
  exact h

/-- Preservation of a coset by a one-parameter subgroup implies the commutator condition. -/
theorem commutator_mem_of_conj_exp (h : ∀ t : ℝ, conjLinear (TauCeti.expUnit (t • x)) y - y ∈ D) :
    x * y - y * x ∈ D := by
  refine deriv_mem_of_sub_mem (hasDerivAt_conj_exp x y) fun t ↦ ?_
  simpa only [zero_smul, TauCeti.expUnit_zero, map_one, one_apply_eq_self] using h t

end Ratner.Opposite
