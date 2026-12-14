module

public import Math.Dynamics.Ergodic.LeafEntropy.DiagonalGrowth
public import Math.Dynamics.Ergodic.Opposite.Stabilizer

/-!
# The nonpositive weights of a split element

The sum of the nonpositive weight spaces consists of the matrices
that converge under forward conjugation. It is a subalgebra and has
zero intersection with the strictly expanding space.
-/

@[expose] public section

open Set Filter Ratner.LeafEntropy
open scoped Topology

namespace Ratner.Opposite

variable {E : Type*} [NormedRing E] [NormedAlgebra ℝ E]
  {ι : Type*} [Fintype ι] {s : Eˣ} {P : Subgroup Eˣ}
  (C : DiagonalAction (conjLinear s) ι)

/-- The nonpositive log weights, including the fixed space. -/
noncomputable def nonpositive : Submodule ℝ E := C.part ⊤ (· ≤ 1)

theorem mem_nonpositive {x : E} :
    x ∈ nonpositive C ↔ ∀ i, 1 < C.scale i → C.e x i = 0 := by
  simp [nonpositive, C.mem_part]

/-- Forward iterates of a vector converge precisely on the nonpositive part. -/
theorem mem_nonpositive_iff_tendsto {x : E} :
    x ∈ nonpositive C ↔ ∃ z : E, Tendsto (fun n ↦ (conjLinear s)^[n] x) atTop (𝓝 z) := by
  rw [mem_nonpositive]
  constructor
  · intro h
    let v := fun i ↦ if C.scale i = 1 then C.e x i else 0
    refine ⟨C.e.symm v, C.e.toHomeomorph.isEmbedding.tendsto_nhds_iff.mpr ?_⟩
    change Tendsto (fun n ↦ C.e ((conjLinear s)^[n] x)) atTop (𝓝 (C.e (C.e.symm v)))
    rw [C.e.apply_symm_apply, tendsto_pi_nhds]
    intro i
    simp_rw [C.iterate]
    rcases lt_trichotomy (C.scale i) 1 with hi | hi | hi
    · simpa [v, hi.ne] using
        (tendsto_pow_atTop_nhds_zero_of_lt_one (C.positive i).le hi).mul_const (C.e x i)
    · simp [v, hi]
    · simp [v, h i hi]
  · rintro ⟨z, hz⟩ i hi
    by_contra hn
    have h := ((continuous_apply i).comp C.e.continuous).continuousAt.tendsto.comp hz
    obtain ⟨b, hb⟩ := h.norm.bddAbove_range
    obtain ⟨n, hm⟩ := pow_unbounded_of_one_lt (b / ‖C.e x i‖) hi
    have ht : ‖C.e ((conjLinear s)^[n] x) i‖ ≤ b := hb (mem_range_self n)
    rw [C.iterate, norm_mul, Real.norm_of_nonneg (pow_nonneg (C.positive i).le _)] at ht
    exact hm.not_ge ((le_div_iff₀ (norm_pos_iff.mpr hn)).mpr ht)

theorem conjLinear_mul (g : Eˣ) (x y : E) :
    conjLinear g (x * y) = conjLinear g x * conjLinear g y := by
  simp [conjLinear_apply, mul_assoc]

theorem mul_mem_nonpositive {x y : E} (hx : x ∈ nonpositive C) (hy : y ∈ nonpositive C) :
    x * y ∈ nonpositive C := by
  rw [mem_nonpositive_iff_tendsto] at hx hy ⊢
  obtain ⟨z, hz⟩ := hx
  obtain ⟨w, hw⟩ := hy
  refine ⟨z * w, ?_⟩
  have he (n : ℕ) : (conjLinear s)^[n] (x * y) =
      (conjLinear s)^[n] x * (conjLinear s)^[n] y := by
    simp_rw [← FunLike.coe_pow_eq_iterate, ← map_pow, conjLinear_mul]
  simp_rw [he]
  exact hz.mul hw

theorem nonpositive_disjoint : Disjoint (nonpositive C) (C.part ⊤ (1 < ·)) :=
  C.part_disjoint ⊤ (fun _ h ↦ h.not_gt)

theorem nonpositive_stable : s ∈ spaceStabilizer (nonpositive C) := by
  refine ⟨C.part_invariant (D := ⊤) (fun _ _ ↦ trivial) _, fun x hx ↦ ?_⟩
  rw [mem_nonpositive] at hx ⊢
  intro i hi
  have h := C.diagonal (conjLinear s⁻¹ x) i
  rw [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one, one_apply_eq_self, hx i hi] at h
  exact (mul_eq_zero.mp h.symm).resolve_left (C.positive i).ne'

end Ratner.Opposite
