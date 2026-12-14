module

public import Math.Dynamics.Ergodic.Opposite.PositiveElimination
public import Math.Dynamics.Ergodic.Opposite.DerivativeLie

/-!
# Tangents to the nonpositive subgroup times the expanding subgroup

Near one, the expanding factor is uniquely determined by the positive
coordinates. Differentiating the elimination equation at one shows
that the positive part of the tangent vector lies in the Lie algebra
of the expanding subgroup.
-/

public section

open Set Filter NormedSpace Ratner.LeafEntropy
open scoped Topology

namespace Ratner.Opposite

attribute [local instance] TauCeti.normedAlgebraRatOfReal
attribute [local instance 100] LieRing.ofAssociativeRing

variable {E : Type*} [NormedRing E] [NormedAlgebra ℝ E] [FiniteDimensional ℝ E]
  {ι : Type*} [Fintype ι] {s : Eˣ} {P : Subgroup Eˣ}
  (C : DiagonalAction (conjLinear s) ι)

variable {f : ℝ → E} {x : E} (hp : P ≤ contractingSubgroup s⁻¹)
  (h0 : f 0 = 1) (hd : HasDerivAt f x 0) (hf : ∀ᶠ t in 𝓝 0, HasNonpositiveFactor C P (f t))

theorem mem_spaceStabilizer_of_mapsTo {D : Submodule ℝ E} {g : Eˣ}
    (h : ∀ x ∈ D, conjLinear g x ∈ D) : g ∈ spaceStabilizer D := by
  refine ⟨h, fun x hx ↦ ?_⟩
  have he (z : E) : conjLinear g⁻¹ (conjLinear g z) = z := by
    rw [← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one, one_apply_eq_self]
  let a := (conjLinear g).restrict h
  have ha : Function.Injective a := by
    intro y z hyz
    have h' : conjLinear g y.val = conjLinear g z.val := congrArg Subtype.val hyz
    exact Subtype.ext ((show Function.LeftInverse (conjLinear g⁻¹) (conjLinear g) from
      he).injective h')
  obtain ⟨y, hy⟩ := LinearMap.surjective_of_injective ha ⟨x, hx⟩
  have hy' : conjLinear g y.val = x := congrArg Subtype.val hy
  rw [← hy', he]
  exact y.property

include hp h0 hd hf

private theorem eventually_positiveFactor_mem :
    ∀ᶠ t in 𝓝 0, ∃ u ∈ P, (u : E) = positiveFactor C (f t) ∧
      f t * (u : E) ∈ nonpositive C := by
  have ht : Tendsto f (𝓝 0) (𝓝 1) := h0 ▸ hd.continuousAt.tendsto
  filter_upwards [hf, ht.eventually (eventually_unit_elimination C)] with t ht he
  obtain ⟨u, hu, hn⟩ := ht
  exact ⟨u, hu, (positiveFactor_eq_of_mem C he.1 (hp hu) hn).symm, hn⟩

/-- The compensating factor cancels the positive part of the derivative. -/
theorem hasDerivAt_positiveFactor :
    HasDerivAt (fun t ↦ positiveFactor C (f t)) (-positiveProjection C x) 0 := by
  have h1 : IsUnit (elimination C 1) := by rw [elimination_one]; exact isUnit_one
  have ht : Tendsto f (𝓝 0) (𝓝 1) := h0 ▸ hd.continuousAt.tendsto
  have hq := (continuousAt_positiveFactor C h1).tendsto.comp ht
  rw [positiveFactor_one] at hq
  have hh := (hasDerivAt_iff_tendsto_slope_zero.mp hd).mul (hq.mono_left nhdsWithin_le_nhds)
  rw [mul_one] at hh
  rw [hasDerivAt_iff_tendsto_slope_zero]
  refine (((positiveProjection C).continuous.continuousAt.tendsto.comp hh).neg).congr' ?_
  filter_upwards [(eventually_positiveFactor_mem C hp h0 hd hf).filter_mono nhdsWithin_le_nhds]
    with t hm
  obtain ⟨q, hq', he, hn⟩ := hm
  simp only [Function.comp_apply, zero_add, h0, positiveFactor_one, ← he]
  rw [smul_mul_assoc, map_smul, sub_mul, one_mul, map_sub, (positiveProjection_eq_zero C).mpr hn,
    positiveProjection_of_expanding C (hp hq'), zero_sub, smul_neg, neg_neg]

/-- A tangent to the product is a sum of a nonpositive vector and a Lie vector. -/
theorem mem_sum_of_factor_curve (hc : IsClosed (P : Set Eˣ)) :
    x ∈ nonpositive C ⊔ P.linearLieSubalgebra.toSubmodule := by
  have hp' := eventually_positiveFactor_mem C hp h0 hd hf
  have hm := mem_lie_of_hasDerivAt hc (hasDerivAt_positiveFactor C hp h0 hd hf)
    (by rw [h0, positiveFactor_one]) (hp'.mono fun _ ⟨q, hq, he, _⟩ ↦ ⟨q, hq, he⟩)
  have he : positiveProjection C x ∈ P.linearLieSubalgebra := neg_mem_iff.mp hm
  refine Submodule.mem_sup.mpr ⟨x - positiveProjection C x, ?_, _, he, sub_add_cancel _ _⟩
  rw [mem_nonpositive]
  intro i hi
  rw [map_sub, Pi.sub_apply, positiveProjection_apply, ite_eq_left hi, sub_self]

end Ratner.Opposite
