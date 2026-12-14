module

public import Math.Dynamics.Ergodic.Opposite.ContractionExp
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# Initial velocities in a closed linear subgroup

A curve in a closed linear subgroup through the identity has velocity
in the Lie algebra. Use a local inverse of the exponential and take
powers at times `r / n`. This proof needs a derivative only at zero.
-/

public section

open Set Filter NormedSpace
open scoped Topology

namespace Ratner.Opposite

attribute [local instance] TauCeti.normedAlgebraRatOfReal
attribute [local instance 100] LieRing.ofAssociativeRing

variable {E : Type*} [NormedRing E] [NormedAlgebra ℝ E] [FiniteDimensional ℝ E]
  {H : Subgroup Eˣ} {x : E}

local instance completeDerivativeAlgebra : CompleteSpace E :=
  FiniteDimensional.completeSpace ℝ E

omit [FiniteDimensional ℝ E] in
private theorem tendsto_nsmul_div_of_hasDerivAt {f : ℝ → E}
    (hf : HasDerivAt f x 0) (h0 : f 0 = 0) (r : ℝ) :
    Tendsto (fun n : ℕ ↦ n • f (r / n)) atTop (𝓝 (r • x)) := by
  by_cases hr : r = 0
  · simp [hr, h0]
  have hh : ∀ᶠ n : ℕ in atTop, (n : ℝ) ≠ 0 :=
    (eventually_gt_atTop 0).mono fun n hn ↦ (Nat.cast_pos.mpr hn).ne'
  have ht : Tendsto (fun n : ℕ ↦ r / n) atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_const_div_atTop_nhds_zero_nat r,
      hh.mono fun _ hn ↦ div_ne_zero hr hn⟩
  have h := (hasDerivAt_iff_tendsto_slope_zero.mp hf).comp ht
  refine (h.const_smul r).congr' ?_
  filter_upwards [hh] with n hn
  rw [Function.comp_apply, zero_add, h0, sub_zero, smul_smul, ← Nat.cast_smul_eq_nsmul ℝ]
  congr 1
  field_simp

/-- The initial velocity of a curve through the identity is in the Lie algebra. -/
theorem mem_lie_of_hasDerivAt (hc : IsClosed (H : Set Eˣ)) {f : ℝ → E}
    (hf : HasDerivAt f x 0) (h0 : f 0 = 1)
    (hm : ∀ᶠ t in 𝓝 (0 : ℝ), ∃ u ∈ H, (u : E) = f t) : x ∈ H.linearLieSubalgebra := by
  have he : HasStrictFDerivAt exp (ContinuousLinearEquiv.refl ℝ E : E →L[ℝ] E) 0 :=
    hasStrictFDerivAt_exp_zero
  let L := he.localInverse exp (ContinuousLinearEquiv.refl ℝ E) 0
  have hl : HasFDerivAt L (1 : E →L[ℝ] E) (f 0) := by
    rw [h0, ← exp_zero (𝔸 := E)]
    exact he.to_localInverse.hasFDerivAt
  have hz : (L ∘ f) 0 = 0 := by
    rw [Function.comp_apply, h0, ← exp_zero]
    exact he.localInverse_apply_image
  have hi : ∀ᶠ t in 𝓝 (0 : ℝ), exp ((L ∘ f) t) = f t := by
    have hh : Tendsto f (𝓝 0) (𝓝 (exp 0)) := by
      rw [exp_zero, ← h0]
      exact hf.continuousAt
    exact hh.eventually he.eventually_right_inverse
  rw [Subgroup.mem_linearLieSubalgebra_iff hc, Subgroup.mem_linearLieAlgebra_iff]
  intro r
  have hd : HasDerivAt (L ∘ f) x 0 := hl.comp_hasDerivAt 0 hf
  have ht := tendsto_nsmul_div_of_hasDerivAt hd hz r
  refine hc.mem_of_tendsto (TauCeti.continuous_expUnit.continuousAt.tendsto.comp ht) ?_
  filter_upwards [(tendsto_const_div_atTop_nhds_zero_nat r).eventually (hm.and hi)]
    with n hn
  obtain ⟨⟨u, hu, heq⟩, hinv⟩ := hn
  have heq' : TauCeti.expUnit (n • (L ∘ f) (r / n)) = u ^ n := by
    apply Units.ext
    rw [TauCeti.expUnit_coe, exp_nsmul, Units.val_pow_eq_pow_val, hinv, heq]
  rw [Function.comp_apply, heq']
  exact H.pow_mem hu n

end Ratner.Opposite
