module

public import Math.Dynamics.Ergodic.Linearization.Displacement
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Exponential
import Math.LinearAlgebra.Unipotent.Proper

/-!
# Derivatives of perturbed exponential lines

The derivative, translated back to one, satisfies a cocycle identity.
Its time derivative is the conjugate of the perturbation. Thus all
coordinates are polynomial when conjugation has polynomial coordinates.
-/

public section

open Set Filter Topology NormedSpace Polynomial

attribute [local instance] TauCeti.normedAlgebraRatOfReal

namespace Ratner

variable {R : Type*} [NormedRing R] [NormedAlgebra ℝ R] [FiniteDimensional ℝ R]

private theorem exp_add_smul (x : R) (s t : ℝ) :
    exp ((s + t) • x) = exp (s • x) * exp (t • x) := by
  rw [add_smul, exp_add_of_commute (((Commute.refl x).smul_left s).smul_right t)]

private theorem hasDerivAt_perturbed_exp (x y : R) (t : ℝ) :
    HasDerivAt (fun a : ℝ ↦ exp (t • (x + a • y)))
      (fderiv ℝ exp (t • x) (t • y)) 0 := by
  have h : HasDerivAt (fun a : ℝ ↦ t • (x + a • y)) (t • y) 0 := by
    have h := ((((hasDerivAt_id (0 : ℝ)).smul_const y).const_add x).const_smul t)
    rw [one_smul] at h
    exact h
  have hd := (exp_analytic (t • (x + (0 : ℝ) • y)) (𝕂 := ℝ)).differentiableAt.hasFDerivAt
  simpa [Function.comp_def] using hd.comp_hasDerivAt _ h

/-- The first-order displacement of a one-parameter group satisfies
the additive cocycle identity for conjugation. -/
theorem expDiff_add_smul (x y : R) (s t : ℝ) :
    expDiff ((s + t) • x) ((s + t) • y) =
      expDiff (s • x) (s • y) +
        conjLinear (TauCeti.expUnit (s • x)) (expDiff (t • x) (t • y)) := by
  have h := (hasDerivAt_perturbed_exp x y s).mul (hasDerivAt_perturbed_exp x y t)
  have hc := (hasDerivAt_perturbed_exp x y (s + t)).unique
    (h.congr_of_eventuallyEq (Eventually.of_forall fun a ↦ exp_add_smul (x + a • y) s t))
  simp only [zero_smul, add_zero] at hc
  have he (z : R) : exp z * exp (-z) = 1 := by
    rw [← exp_add_of_commute (Commute.refl z).neg_right, add_neg_cancel, exp_zero]
  have he' (v : R) : conjLinear (TauCeti.expUnit (s • x)) v =
      exp (s • x) * v * exp (-(s • x)) := by
    change (TauCeti.expUnit _).val * v * (TauCeti.expUnit _)⁻¹.val = _
    rw [← TauCeti.expUnit_neg, TauCeti.expUnit_coe, TauCeti.expUnit_coe]
  have hn : exp (-((s + t) • x)) = exp (-(t • x)) * exp (-(s • x)) := by
    rw [add_comm s t, add_smul, neg_add,
      exp_add_of_commute ((((Commute.refl x).smul_left t).smul_right s).neg_left.neg_right)]
  rw [he']
  simp only [expDiff, hc, hn, add_mul, mul_assoc]
  rw [← mul_assoc (exp (t • x)), he, one_mul]

/-- The radial derivative of the displacement at time zero is the
perturbation itself. -/
theorem hasDerivAt_expDiff_zero (x y : R) :
    HasDerivAt (fun t : ℝ ↦ expDiff (t • x) (t • y)) y 0 := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  have ht : Tendsto (fun t : ℝ ↦ expDiff (t • x) y) (𝓝[≠] 0) (𝓝 y) := by
    have hc : Continuous (fun t : ℝ ↦ expDiff (t • x) y) := continuous_expDiff (R := R)
      |>.comp (((continuous_id (X := ℝ)).smul (continuous_const (y := x))).prodMk
        (continuous_const (y := y)))
    have h := hc.tendsto 0
    rw [zero_smul, expDiff_zero_left] at h
    exact h.mono_left nhdsWithin_le_nhds
  refine ht.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  simp only [zero_add, zero_smul, expDiff_zero, sub_zero]
  simp only [expDiff, map_smul,
    smul_mul_assoc, inv_smul_smul₀ (show t ≠ 0 from ht)]

/-- The time derivative of the displacement along an exponential
line is the conjugate of the perturbation. -/
theorem hasDerivAt_expDiff_smul (x y : R) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ expDiff (s • x) (s • y))
      (conjLinear (TauCeti.expUnit (t • x)) y) t := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  let A := conjLinear (TauCeti.expUnit (t • x))
  have hd := hasDerivAt_iff_tendsto_slope_zero.mp (hasDerivAt_expDiff_zero x y)
  simpa only [expDiff_add_smul, add_sub_cancel_left, zero_add, zero_smul, expDiff_zero,
    sub_zero, Function.comp_def, A, map_smul] using
    (A.continuous_of_finiteDimensional.tendsto _).comp hd

private theorem exists_polynomial_primitive (p : ℝ[X]) : ∃ q, derivative q = p := by
  induction p using Polynomial.induction_on' with
  | add p q ihp ihq =>
    obtain ⟨a, ha⟩ := ihp
    obtain ⟨b, hb⟩ := ihq
    exact ⟨a + b, by rw [map_add, ha, hb]⟩
  | monomial n a =>
    refine ⟨monomial (n + 1) (a / ↑(n + 1)), ?_⟩
    rw [derivative_monomial, Nat.add_sub_cancel, div_mul_cancel₀ _ (by positivity)]

/-- A polynomial derivative gives a polynomial function. -/
theorem exists_polynomial_of_hasDerivAt {p : ℝ[X]} {f : ℝ → ℝ}
    (hd : ∀ t, HasDerivAt f (p.eval t) t) : ∃ q : ℝ[X], ∀ t, q.eval t = f t := by
  obtain ⟨q, hq⟩ := exists_polynomial_primitive p
  have h (t : ℝ) : HasDerivAt (fun u ↦ f u - q.eval u) 0 t := by
    have h := (hd t).sub (q.hasDerivAt t)
    rw [hq, sub_self] at h
    exact h
  refine ⟨q + C (f 0 - q.eval 0), fun t ↦ ?_⟩
  have he := is_const_of_deriv_eq_zero (fun u ↦ (h u).differentiableAt)
    (fun u ↦ (h u).deriv) t 0
  rw [eval_add, eval_C, ← he]
  exact add_sub_cancel ..

/-- Each linear coordinate of the exponential displacement is a
polynomial if its derivative is a polynomial. -/
theorem exists_polynomial_expDiff (x y : R) (A : R →L[ℝ] ℝ)
    {p : ℝ[X]} (hp : ∀ t, p.eval t = A (conjLinear (TauCeti.expUnit (t • x)) y)) :
    ∃ q : ℝ[X], ∀ t, q.eval t = A (expDiff (t • x) (t • y)) := by
  apply exists_polynomial_of_hasDerivAt (p := p)
  intro t
  rw [hp]
  exact A.hasFDerivAt.comp_hasDerivAt _ (hasDerivAt_expDiff_smul x y t)

/-- A polynomial displacement which is frequently bounded after
projection vanishes after that projection. -/
theorem expDiff_eq_zero_of_frequently_bounded (x y : R) (J : R →L[ℝ] R)
    (hp : ∀ A : R →ₗ[ℝ] ℝ, ∃ p : ℝ[X],
      ∀ t, p.eval t = A (conjLinear (TauCeti.expUnit (t • x)) y))
    {r : ℝ} (hb : ∃ᶠ t : ℝ in atTop, ‖J (expDiff (t • x) (t • y))‖ ≤ r) (t : ℝ) :
    J (expDiff (t • x) (t • y)) = 0 := by
  let b := (Module.finBasis ℝ R).equivFun
  apply b.injective
  funext i
  let L := (LinearMap.proj i ∘ₗ b.toLinearMap).toContinuousLinearMap
  obtain ⟨p, hp⟩ := hp (L.comp J).toLinearMap
  obtain ⟨q, hq⟩ := exists_polynomial_expDiff x y (L.comp J) hp
  have hn : q.degree ≤ 0 := by
    by_contra! h
    have hd := q.tendsto_norm_atTop h (z := id) tendsto_norm_atTop_atTop
    obtain ⟨u, hu, hu'⟩ := (hb.and_eventually (hd.eventually_gt_atTop (‖L‖ * r))).exists
    rw [id_eq, hq, ContinuousLinearMap.comp_apply] at hu'
    exact hu'.not_ge ((L.le_opNorm _).trans (mul_le_mul_of_nonneg_left hu (norm_nonneg _)))
  change L (J (expDiff (t • x) (t • y))) = L 0
  change (L.comp J) (expDiff (t • x) (t • y)) = L 0
  have hc : q.eval t = q.eval 0 := by rw [eq_C_of_degree_le_zero hn, eval_C, eval_C]
  rw [← hq, hc, hq, zero_smul, zero_smul, expDiff_zero, map_zero, map_zero]

end Ratner
