module

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import TauCeti.Analysis.Normed.Algebra.NilpotentExponential

/-!
# Polynomials for paths in a nilpotent algebra

The coefficients need not commute. The indeterminate commutes with all
coefficients, as does each real scalar. Thus evaluation at a real number
and rescaling the parameter are algebra homomorphisms.
-/

public section

open Polynomial

namespace Ratner.Growth

variable {R : Type*} [Ring R] [Algebra ℝ R]

/-- Evaluation at a real scalar in a possibly noncommutative algebra. -/
noncomputable def atTime (t : ℝ) : R[X] →ₐ[ℝ] R :=
  eval₂AlgHom (AlgHom.id ℝ R) (algebraMap ℝ R t)
    (fun x ↦ Algebra.commute_algebraMap_right t ((AlgHom.id ℝ R) x))

/-- Replace the time variable by a scalar multiple of itself. -/
noncomputable def scale (t : ℝ) : R[X] →ₐ[ℝ] R[X] :=
  eval₂AlgHom CAlgHom (t • X) (fun _ ↦ (commute_X _).symm.smul_right t)

@[simp] theorem atTime_C (t : ℝ) (x : R) : atTime t (C x) = x := by
  rw [atTime, Polynomial.eval₂AlgHom_apply, eval₂_C]
  rfl

@[simp] theorem atTime_X (t : ℝ) : atTime t (X : R[X]) = algebraMap ℝ R t := by
  rw [atTime, Polynomial.eval₂AlgHom_apply, eval₂_X]

@[simp] theorem scale_C (t : ℝ) (x : R) : scale t (C x) = C x := by
  simp [scale]

@[simp] theorem scale_X (t : ℝ) : scale t (X : R[X]) = t • X := by
  simp [scale]

theorem atTime_scale (s t : ℝ) (p : R[X]) : atTime t (scale s p) = atTime (s * t) p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
  | monomial i a =>
    rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, scale_C, scale_X,
      map_mul, map_pow, map_smul, atTime_X, atTime_C, map_mul, atTime_C, map_pow,
      atTime_X, Algebra.smul_def, map_mul]

@[simp] theorem coeff_scale (s : ℝ) (p : R[X]) (i : ℕ) :
    (scale s p).coeff i = s ^ i • p.coeff i := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, coeff_add, coeff_add, hp, hq, smul_add]
  | monomial j a =>
    rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, scale_C, scale_X, _root_.smul_pow,
      mul_smul_comm, AddMonoidAlgebra.coeff_smul_apply, C_mul_X_pow_eq_monomial,
      coeff_monomial, Finsupp.single_apply]
    split
    · subst j; rfl
    · rw [smul_zero, smul_zero]

theorem scale_inv_scale (s : ℝ) (hs : s ≠ 0) (p : R[X]) :
    scale s⁻¹ (scale s p) = p := by
  ext i
  rw [coeff_scale, coeff_scale, inv_pow, inv_smul_smul₀ (pow_ne_zero i hs)]

variable [Algebra ℚ R]

/-- The exponential of the formal parameter times a nilpotent element. -/
noncomputable def expPath (x : R) : R[X] := IsNilpotent.exp (C x * X)

omit [Algebra ℝ R] [Algebra ℚ R] in
theorem nilpotent_C_mul_X {x : R} (hx : IsNilpotent x) : IsNilpotent (C x * X) := by
  obtain ⟨n, hn⟩ := hx
  exact ⟨n, by rw [(commute_X _).symm.mul_pow, ← map_pow, hn, map_zero, zero_mul]⟩

omit [Algebra ℝ R] in
@[simp] theorem expPath_zero : expPath (0 : R) = 1 := by
  simp [expPath]

omit [Algebra ℝ R] in
theorem expPath_mul_neg {x : R} (hx : IsNilpotent x) : expPath x * expPath (-x) = 1 := by
  rw [expPath, expPath, map_neg, neg_mul]
  exact IsNilpotent.exp_mul_exp_neg_self (nilpotent_C_mul_X hx)

theorem scale_expPath {x : R} (hx : IsNilpotent x) (s : ℝ) :
    scale s (expPath x) = expPath (s • x) := by
  rw [expPath, expPath, IsNilpotent.map_exp (nilpotent_C_mul_X hx),
    map_mul, scale_C, scale_X, mul_smul_comm, ← smul_mul_assoc, ← CAlgHom_apply (R := ℝ),
    ← map_smul, CAlgHom_apply]

theorem atTime_expPath {x : R} (hx : IsNilpotent x) (s : ℝ) :
    atTime s (expPath x) = IsNilpotent.exp (s • x) := by
  rw [expPath, IsNilpotent.map_exp (nilpotent_C_mul_X hx), map_mul,
    atTime_C, atTime_X, Algebra.smul_def, Algebra.commutes]

/-- The coefficient of order `i` is the divided power of the generator. -/
theorem coeff_expPath {x : R} (hx : IsNilpotent x) (i : ℕ) :
    (expPath x).coeff i = (i.factorial : ℝ)⁻¹ • x ^ i := by
  obtain ⟨d, hd⟩ := nilpotent_C_mul_X hx
  have he := pow_eq_zero_of_le (show d ≤ d + i + 1 by omega) hd
  rw [expPath, IsNilpotent.exp_eq_sum he, Polynomial.finsetSum_coeff,
    Finset.sum_eq_single_of_mem i (Finset.mem_range.mpr (by omega))]
  · rw [(commute_X _).symm.mul_pow, ← map_pow, C_mul_X_pow_eq_monomial,
      AddMonoidAlgebra.coeff_smul_apply, coeff_monomial, Finsupp.single_eq_same,
      ← Rat.cast_smul_eq_qsmul ℝ, Rat.cast_inv, Rat.cast_natCast]
  · intro j _ hj
    rw [(commute_X _).symm.mul_pow, ← map_pow, C_mul_X_pow_eq_monomial,
      AddMonoidAlgebra.coeff_smul_apply, coeff_monomial, Finsupp.single_eq_of_ne hj.symm,
      smul_zero]

end Ratner.Growth
