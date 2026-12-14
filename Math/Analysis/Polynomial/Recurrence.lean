module

public import Math.LinearAlgebra.Unipotent.EscapingRoot

/-!
# Recurrence of families of polynomials

Suppose a bounded-degree family vanishes at the origin. If translating
members by arbitrarily large times recovers every member in the limit,
the degree of every member must drop. Iteration shows they all vanish.
-/

public section

open Filter Polynomial
open scoped Topology

namespace Ratner

variable {ι κ : Type*} {l : Filter ι} [l.NeBot] {t : ι → ℝ} {p : κ → ℝ[X]}

/-- A recurrent family of bounded degree with a common zero at time zero
consists entirely of zero polynomials. -/
theorem eq_zero_of_recurrent_polynomials (ht : Tendsto t l atTop)
    (hz : ∀ a, (p a).eval 0 = 0) {d : ℕ} (hd : ∀ a, (p a).natDegree ≤ d)
    (hr : ∀ a, ∃ σ : ι → κ, ∀ s, Tendsto (fun i ↦ (p (σ i)).eval (s - t i)) l
      (𝓝 ((p a).eval s))) : ∀ a, p a = 0 := by
  induction d with
  | zero =>
    intro a
    have ha := hz a
    rw [eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero (hd a))] at ha ⊢
    rw [eval_C] at ha
    rw [ha, map_zero]
  | succ d ih =>
    apply ih
    intro a
    obtain ⟨σ, hσ⟩ := hr a
    let q (i : ι) := (p (σ i)).comp (X - C (t i))
    have hq (i : ι) : (q i).natDegree ≤ d + 1 := by
      simpa [q, natDegree_comp] using hd (σ i)
    have hc (s : ℝ) : Tendsto (fun i ↦ (q i).eval s) l (𝓝 ((p a).eval s)) := by
      simpa [q, eval_comp] using hσ s
    have he (i : ι) : (q i).eval (t i) = 0 := by simp [q, eval_comp, hz]
    have hh := degree_lt_of_tendsto_of_escaping_root hq (hd a) hc ht he
    by_cases ha : p a = 0
    · simp [ha]
    rw [degree_eq_natDegree ha, Nat.cast_lt] at hh
    exact Nat.le_of_lt_succ hh

end Ratner
