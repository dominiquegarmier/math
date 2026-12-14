module

public import Math.Dynamics.Ergodic.Opposite.ReturnSpace
import Math.LinearAlgebra.Unipotent.Polynomial
import Mathlib.Analysis.SpecialFunctions.Choose
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics

/-!
# Recurrence of subspaces under a unipotent action

The powers of a unipotent map are polynomial in the iterate number.
At each degree remove the higher coefficients, which already lie in
all iterated subspaces. Divide by the leading binomial coefficient and
pass to the limit. This recovers each coefficient in the initial space.
-/

public section

open Set Filter Asymptotics
open scoped Topology

namespace Ratner.Opposite

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {D : Submodule ℝ E} {F : Module.End ℝ E}

private theorem choose_ratio_tendsto {j k : ℕ} (h : j < k) :
    Tendsto (fun n : ℕ ↦ (n.choose j : ℝ) / n.choose k) atTop (𝓝 0) := by
  have ht := (isLittleO_pow_pow_atTop_of_lt (𝕜 := ℝ) h).comp_tendsto
    (tendsto_natCast_atTop_atTop (R := ℝ))
  exact (((isTheta_choose j).isBigO.trans_isLittleO ht).trans_isBigO
    (isTheta_choose k).isBigO_symm).tendsto_div_nhds_zero

private theorem leading_choose_limit (v : ℕ → E) (k : ℕ) :
    Tendsto (fun n : ℕ ↦ ∑ j ∈ Finset.range (k + 1),
      ((n.choose j : ℝ) / n.choose k) • v j) atTop (𝓝 (v k)) := by
  have ht : Tendsto (fun n : ℕ ↦ ∑ j ∈ Finset.range k,
      ((n.choose j : ℝ) / n.choose k) • v j) atTop (𝓝 0) := by
    have h := tendsto_finsetSum (Finset.range k) fun j hj ↦
      (choose_ratio_tendsto (Finset.mem_range.mp hj)).smul_const (v j)
    simpa using h
  have hh := ht.add (tendsto_const_nhds (x := v k))
  rw [zero_add] at hh
  refine hh.congr' ((eventually_ge_atTop k).mono fun n hn ↦ ?_)
  dsimp only
  rw [Finset.sum_range_succ, div_self (by exact_mod_cast (Nat.choose_pos hn).ne'), one_smul]

variable [FiniteDimensional ℝ E]

private theorem mem_map_pow_of_invariant (hi : Function.Injective F) (hd : ∀ x ∈ D, F x ∈ D)
    {x : E} (hx : x ∈ D) (n : ℕ) : x ∈ D.map (F ^ n) := by
  induction n generalizing x with
  | zero => exact ⟨x, hx, by simp⟩
  | succ n ih =>
    have hfi : Function.Injective (F.restrict hd) :=
      fun _ _ he ↦ Subtype.ext (hi (congrArg Subtype.val he))
    obtain ⟨y, hy⟩ := LinearMap.surjective_of_injective hfi ⟨x, hx⟩
    obtain ⟨z, hz, he⟩ := ih y.property
    exact ⟨z, hz, by rw [pow_succ', mul_apply_eq_comp, he]; exact congrArg Subtype.val hy⟩

private theorem mem_map_of_all_powers (hi : Function.Injective F) {x : E}
    (hx : ∀ j : ℕ, ((F - 1) ^ j) x ∈ D) (n : ℕ) : x ∈ D.map (F ^ n) := by
  let U := ⨅ j : ℕ, D.comap ((F - 1) ^ j)
  have hU (v : E) : v ∈ U ↔ ∀ j : ℕ, ((F - 1) ^ j) v ∈ D := by
    simp only [U, Submodule.mem_iInf, Submodule.mem_comap]
  have hle : U ≤ D := fun v hv ↦ by simpa using (hU v).mp hv 0
  have hu (v : E) (hv : v ∈ U) : F v ∈ U := by
    apply (hU _).mpr
    intro j
    have h := D.add_mem ((hU v).mp hv (j + 1)) ((hU v).mp hv j)
    rw [pow_succ, mul_apply_eq_comp, ← map_add, LinearMap.sub_apply, one_apply_eq_self,
      sub_add_cancel] at h
    exact h
  exact Submodule.map_mono hle (mem_map_pow_of_invariant hi hu ((hU x).mpr hx) n)

private theorem coeff_mem_of_higher (h : ReturnsToSpace F D) (hi : Function.Injective F)
    {x : E} (hx : x ∈ D) {d k : ℕ} (hd : (F - 1) ^ d = 0) (hk : k < d)
    (hh : ∀ j : ℕ, k < j → ((F - 1) ^ j) x ∈ D) : ((F - 1) ^ k) x ∈ D := by
  let v (j : ℕ) := ((F - 1) ^ j) x
  apply h _ _ _ (leading_choose_limit v k)
  intro n
  have he : (F ^ n) x = ∑ j ∈ Finset.range d, (n.choose j : ℝ) • v j := by
    rw [pow_eq_sum_of_unipotent hd, LinearMap.sum_apply]
    simp only [v, ← Nat.cast_smul_eq_nsmul ℝ]
    rfl
  have hm : (F ^ n) x ∈ D.map (F ^ n) := ⟨x, hx, rfl⟩
  have ht : (∑ j ∈ Finset.range d \ Finset.range (k + 1), (n.choose j : ℝ) • v j) ∈
      D.map (F ^ n) := by
    refine Submodule.sum_mem _ fun j hj ↦ Submodule.smul_mem _ _ (mem_map_of_all_powers hi ?_ n)
    intro a
    have hkj : k < j := le_of_not_gt (fun hj' ↦
      (Finset.mem_sdiff.mp hj).2 (Finset.mem_range.mpr hj'))
    rw [show v j = ((F - 1) ^ j) x from rfl, ← mul_apply_eq_comp, ← pow_add]
    exact hh _ (hkj.trans_le (Nat.le_add_left j a))
  rw [Finset.sum_sdiff_eq_sub (Finset.range_mono hk), ← he] at ht
  have hl := (D.map (F ^ n)).sub_mem hm ht
  rw [sub_sub_cancel] at hl
  have ha := (D.map (F ^ n)).smul_mem (n.choose k : ℝ)⁻¹ hl
  simpa only [Finset.smul_sum, smul_smul, div_eq_inv_mul] using ha

/-- A recurrent subspace of a unipotent linear map is invariant. -/
theorem ReturnsToSpace.invariant_unipotent (h : ReturnsToSpace F D)
    (hi : Function.Injective F) (hu : IsNilpotent (F - 1)) : ∀ x ∈ D, F x ∈ D := by
  intro x hx
  obtain ⟨d, hd⟩ := hu
  have he (n : ℕ) : ∀ j : ℕ, d ≤ j + n → ((F - 1) ^ j) x ∈ D := by
    induction n with
    | zero =>
      intro j hj
      rw [pow_eq_zero_of_le (by omega : d ≤ j) hd]
      exact D.zero_mem
    | succ n ih =>
      intro j hj
      rcases lt_or_ge j d with hjd | hjd
      · exact coeff_mem_of_higher h hi hx hd hjd (fun l hl ↦ ih l (by omega))
      · exact ih j (by omega)
  have hm := he d 1 (by omega)
  rw [pow_one, LinearMap.sub_apply, one_apply_eq_self] at hm
  simpa only [sub_add_cancel] using D.add_mem hm hx

end Ratner.Opposite
