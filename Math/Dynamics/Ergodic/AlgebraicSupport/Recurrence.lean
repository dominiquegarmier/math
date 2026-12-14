module

public import Math.LinearAlgebra.Unipotent.AlgebraicSet
import Math.Analysis.Polynomial.Recurrence

/-!
# Polynomial recurrence gives algebraic symmetries

Suppose `u(tᵢ) m γᵢ → m` and the right translations by `γᵢ⁻¹` preserve
an algebraic set `M`. For every equation of `M`, evaluate it at
`y m⁻¹ u(s) m` for `y ∈ M`. Changing `y` to `y γᵢ⁻¹` and `s` to `s - tᵢ`
recovers the original polynomial in the limit. Thus it vanishes identically.
-/

public section

open Filter Set MvPolynomial
open scoped Topology Polynomial

namespace Ratner

variable {G ι J : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {c : G → ι → ℝ} {u : ℝ → G} {M : Set G} {m : G} {l : Filter J} [l.NeBot]

/-- The conjugate flow through a recurrent point preserves every point of
the algebraic set under right translation. -/
theorem AlgebraicSet.mul_mem_of_return (hM : AlgebraicSet c M) (hc : Continuous c)
    (hu : PolynomialTranslates c u) (h0 : u 0 = 1) (hm : ∀ r s, u (r + s) = u r * u s)
    {t : J → ℝ} {γ : J → G} (ht : Tendsto t l atTop)
    (hγ : ∀ i y, y ∈ M → y * (γ i)⁻¹ ∈ M)
    (hr : Tendsto (fun i ↦ u (t i) * m * γ i) l (𝓝 m))
    {y : G} (hy : y ∈ M) (s : ℝ) : y * m⁻¹ * u s * m ∈ M := by
  apply hM
  intro p hp
  obtain ⟨d, hd⟩ := hu
  obtain ⟨k, hk⟩ := exists_degree_bound_eval d p
  choose q hq hval using fun a : M ↦ hk _ (hd (a.val * m⁻¹) m)
  have hz (a : M) : (q a).eval 0 = 0 := by
    rw [hval, h0, mul_one, inv_mul_cancel_right]
    exact hp a a.property
  have hlim (a : M) : ∃ σ : J → M, ∀ r,
      Tendsto (fun i ↦ (q (σ i)).eval (r - t i)) l (𝓝 ((q a).eval r)) := by
    refine ⟨fun i ↦ ⟨a.val * (γ i)⁻¹, hγ i _ a.property⟩, fun r ↦ ?_⟩
    have f : Continuous (fun z : G ↦ eval (c (a.val * z⁻¹ * u r * m)) p) := by
      exact (continuous_eval p).comp (hc.comp (by fun_prop))
    have he (i : J) : u (r - t i) = (u (t i))⁻¹ * u r := by
      rw [← neg_add_eq_sub, hm]
      exact congrArg (· * u r) (eq_inv_of_mul_eq_one_left (by rw [← hm, neg_add_cancel, h0]))
    simpa only [hval, he, Function.comp_def, mul_inv_rev, mul_assoc] using
      (f.tendsto m).comp hr
  rw [← hval ⟨y, hy⟩, eq_zero_of_recurrent_polynomials ht hz hq hlim, Polynomial.eval_zero]

end Ratner
