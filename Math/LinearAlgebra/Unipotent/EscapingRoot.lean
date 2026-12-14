module

public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.Topology.Algebra.Polynomial
public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.FieldSimp

/-!
# Degree loss when a root tends to infinity

Pointwise convergence in a fixed degree bound gives coefficient convergence
by interpolation. If each polynomial has a root tending to infinity, dividing
the root equation by the highest allowed power shows that the limit loses
at least one degree.
-/

public section

open Filter Polynomial
open scoped Topology

namespace Ratner

variable {ι : Type*} {l : Filter ι} {d : ℕ} {p : ι → ℝ[X]} {q : ℝ[X]} {t : ι → ℝ}

private theorem coeff_interpolate_nat (hq : q.natDegree ≤ d) (k : ℕ) :
    q.coeff k = ∑ n ∈ Finset.range (d + 1), q.eval (n : ℝ) *
      (Lagrange.basis (Finset.range (d + 1)) (Nat.cast : ℕ → ℝ) n).coeff k := by
  have hd : q.degree < ↑(Finset.range (d + 1)).card := by
    rw [Finset.card_range]
    exact degree_le_natDegree.trans_lt (by exact_mod_cast Nat.lt_succ_of_le hq)
  conv_lhs => rw [Lagrange.eq_interpolate (Nat.cast_injective (R := ℝ)).injOn hd,
    Lagrange.interpolate_apply, finsetSum_coeff]
  simp only [coeff_C_mul]

/-- A common degree bound turns pointwise convergence into convergence
of every coefficient. -/
theorem tendsto_coeff_of_tendsto_eval (hp : ∀ i, (p i).natDegree ≤ d) (hq : q.natDegree ≤ d)
    (hc : ∀ s, Tendsto (fun i ↦ (p i).eval s) l (𝓝 (q.eval s))) (k : ℕ) :
    Tendsto (fun i ↦ (p i).coeff k) l (𝓝 (q.coeff k)) := by
  simp only [coeff_interpolate_nat hq, fun i ↦ coeff_interpolate_nat (hp i)]
  apply tendsto_finsetSum
  exact fun n _ ↦ (hc n).mul_const _

/-- At times tending to infinity the normalized samples approach the
coefficient of the highest allowed power. -/
theorem tendsto_eval_div_pow_of_tendsto_eval (hp : ∀ i, (p i).natDegree ≤ d)
    (hq : q.natDegree ≤ d)
    (hc : ∀ s, Tendsto (fun i ↦ (p i).eval s) l (𝓝 (q.eval s)))
    (ht : Tendsto t l atTop) :
    Tendsto (fun i ↦ (p i).eval (t i) / t i ^ d) l (𝓝 (q.coeff d)) := by
  have hc' := tendsto_coeff_of_tendsto_eval hp hq hc
  have hs : Tendsto (fun i ↦ ∑ k ∈ Finset.range d,
      (p i).coeff k / t i ^ (d - k)) l (𝓝 (∑ _ ∈ Finset.range d, (0 : ℝ))) := by
    apply tendsto_finsetSum
    intro k hk
    have hkd : k < d := Finset.mem_range.mp hk
    exact (hc' k).div_atTop ((tendsto_pow_atTop (Nat.sub_ne_zero_of_lt hkd)).comp ht)
  simp only [Finset.sum_const_zero] at hs
  have h := hs.add (hc' d)
  rw [zero_add] at h
  apply h.congr'
  filter_upwards [ht.eventually_gt_atTop 0] with i hi
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le (hp i)), Finset.sum_range_succ,
    add_div, mul_div_cancel_right₀ _ (pow_ne_zero d hi.ne'), div_eq_mul_inv, Finset.sum_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro k hk
  rw [pow_sub₀ _ hi.ne' (Finset.mem_range.mp hk).le]
  field_simp

/-- If a root escapes to infinity, the limit has strictly smaller degree
than the common bound. This includes bound zero and the zero polynomial. -/
theorem degree_lt_of_tendsto_of_escaping_root [l.NeBot]
    (hp : ∀ i, (p i).natDegree ≤ d) (hq : q.natDegree ≤ d)
    (hc : ∀ s, Tendsto (fun i ↦ (p i).eval s) l (𝓝 (q.eval s)))
    (ht : Tendsto t l atTop) (hz : ∀ i, (p i).eval (t i) = 0) :
    q.degree < (d : WithBot ℕ) := by
  apply (degree_lt_iff_coeff_zero q d).mpr
  intro k hk
  rcases hk.eq_or_lt with rfl | h
  · have h := tendsto_eval_div_pow_of_tendsto_eval hp hq hc ht
    simp only [hz, zero_div] at h
    exact tendsto_nhds_unique h tendsto_const_nhds
  exact coeff_eq_zero_of_natDegree_lt (hq.trans_lt h)

end Ratner
