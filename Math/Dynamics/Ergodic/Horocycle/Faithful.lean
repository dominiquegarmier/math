module

public import Math.Dynamics.Ergodic.Horocycle.Hyperbolic
import Math.Topology.Algebra.Group.Unipotent

/-!
# Unipotence in a faithful representation of real SL₂

A flow whose image is unipotent cannot contain the negative identity.
Its trace therefore stays positive by continuity. The doubling formula
then implies that the trace is at least two. The contraction argument
gives the reverse inequality.
-/

public section

open Set Matrix.SpecialLinearGroup
open scoped MatrixGroups

namespace Ratner.Horocycle

theorem trace_mul_self (g : SL(2, ℝ)) :
    (g * g).val.trace = g.val.trace ^ 2 - 2 := by
  have hd := g.property
  rw [Matrix.det_fin_two] at hd
  simp [Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
  nlinarith

theorem mul_self_eq_neg_one_of_trace_zero {g : SL(2, ℝ)} (ht : g.val.trace = 0) :
    g * g = -1 := by
  have hd := g.property
  rw [Matrix.det_fin_two] at hd
  rw [Matrix.trace_fin_two, add_eq_zero_iff_eq_neg] at ht
  rw [ht] at hd
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, ht] <;> nlinarith

variable {u : ℝ → SL(2, ℝ)} {A : Type*} [Ring A] [Algebra ℝ A]

private theorem trace_pos_of_unipotent {ρ : SL(2, ℝ) →* Aˣ} (hi : Function.Injective ρ)
    (hc : Continuous u) (h0 : u 0 = 1) (hm : ∀ s t, u (s + t) = u s * u t)
    (hu : ∀ s, IsNilpotent ((ρ (u s)).val - 1)) (t : ℝ) : 0 < (u t).val.trace := by
  by_contra! ht
  have hf : Continuous (fun r ↦ (u r).val.trace) := by
    simp only [Matrix.trace_fin_two]
    fun_prop
  have hz : 0 ≤ (u 0).val.trace := by simp [h0]
  obtain ⟨s, hs⟩ := intermediate_value_univ t 0 hf ⟨ht, hz⟩
  have he : u (s + s) = -1 := (hm _ _).trans (mul_self_eq_neg_one_of_trace_zero hs)
  have hn := eq_one_of_unipotent_of_sq (hu (s + s)) (by rw [← map_mul, he]; simp)
  have hm1 : (-1 : SL(2, ℝ)) = 1 := hi (by rw [← he, hn, map_one])
  have hfalse := congrArg (fun a : SL(2, ℝ) ↦ a 0 0) hm1
  norm_num at hfalse

/-- A flow whose trace stays positive has trace at least two. -/
theorem two_le_trace_of_trace_pos (hm : ∀ s t, u (s + t) = u s * u t)
    (h : ∀ t : ℝ, 0 < (u t).val.trace) (t : ℝ) : 2 ≤ (u t).val.trace := by
  by_contra! ht
  have hlt : 0 < 2 - (u t).val.trace := sub_pos.mpr ht
  have he (n : ℕ) : ∃ s, 2 ^ n * (2 - (u t).val.trace) ≤ 2 - (u s).val.trace := by
    induction n with
    | zero => exact ⟨t, by simp⟩
    | succ n ih =>
      obtain ⟨s, hs⟩ := ih
      refine ⟨s + s, ?_⟩
      have hlt' : (u s).val.trace < 2 := sub_pos.mp (lt_of_lt_of_le (by positivity) hs)
      rw [hm, trace_mul_self, pow_succ']
      nlinarith [mul_nonneg (h s).le (sub_nonneg.mpr hlt'.le)]
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (2 / (2 - (u t).val.trace)) one_lt_two
  obtain ⟨s, hs⟩ := he n
  linarith [(div_lt_iff₀ hlt).mp hn, h s]

/-- Every continuous one-parameter group with unipotent image in a faithful
continuous representation consists of matrices of trace two. -/
theorem trace_two_of_unipotent_image [TopologicalSpace A] [T2Space A] [IsTopologicalRing A]
    {ρ : SL(2, ℝ) →* Aˣ} (hρ : Continuous ρ) (hi : Function.Injective ρ)
    (hc : Continuous u) (h0 : u 0 = 1) (hm : ∀ s t, u (s + t) = u s * u t)
    (hu : ∀ t, IsNilpotent ((ρ (u t)).val - 1)) (t : ℝ) : (u t).val.trace = 2 :=
  le_antisymm (trace_le_two_of_unipotent hρ hi (hu t))
    (two_le_trace_of_trace_pos hm (trace_pos_of_unipotent hi hc h0 hm hu) t)

end Ratner.Horocycle
