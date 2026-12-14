module

public import Math.Dynamics.Ergodic.Opposite.Weights

/-!
# Projection to the expanding weights

Positive coordinates vanish on the nonpositive subalgebra. On the
expanding subgroup, the positive coordinates recover the displacement
from the identity. Negative powers of the split element send these
coordinates of every convergent sequence to zero.
-/

@[expose] public section

open Set Filter Ratner.LeafEntropy
open scoped Topology

namespace Ratner.Opposite

variable {E : Type*} [NormedRing E] [NormedAlgebra ℝ E] [FiniteDimensional ℝ E]
  {ι : Type*} [Fintype ι] {s : Eˣ} {P : Subgroup Eˣ}
  (C : DiagonalAction (conjLinear s) ι)

/-- Projection to the sum of weights strictly larger than one. -/
noncomputable def positiveProjection : E →L[ℝ] E :=
  (C.e.symm.toLinearEquiv.toLinearMap.comp (LinearMap.pi fun i ↦
    if 1 < C.scale i then (LinearMap.proj i).comp C.e.toLinearEquiv.toLinearMap
    else 0)).toContinuousLinearMap

theorem positiveProjection_apply (x : E) (i : ι) :
    C.e (positiveProjection C x) i = if 1 < C.scale i then C.e x i else 0 := by
  simp [positiveProjection]
  split <;> simp

theorem positiveProjection_eq_zero {x : E} :
    positiveProjection C x = 0 ↔ x ∈ nonpositive C := by
  rw [mem_nonpositive, ← C.e.injective.eq_iff, funext_iff]
  simp [positiveProjection_apply]

omit [FiniteDimensional ℝ E] in
theorem one_mem_nonpositive : (1 : E) ∈ nonpositive C := by
  rw [mem_nonpositive_iff_tendsto]
  refine ⟨1, ?_⟩
  simpa only [← FunLike.coe_pow_eq_iterate, ← map_pow, conjLinear_apply,
    mul_one, Units.val_inv] using
    (tendsto_const_nhds (x := (1 : E)) (f := (atTop : Filter ℕ)))

/-- The displacement of an expanding element has only positive weights. -/
theorem positiveProjection_of_expanding {q : Eˣ} (hq : q ∈ contractingSubgroup s⁻¹) :
    positiveProjection C (q : E) = (q : E) - 1 := by
  have hi : conjLinear s * conjLinear s⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
  have h := ((C.reversed hi).mem_contracting_iff (ρ := MonoidHom.id Eˣ)
    Topology.IsClosedEmbedding.id q).mp hq
  have he : positiveProjection C ((q : E) - 1) = (q : E) - 1 := by
    apply C.e.injective
    ext i
    rw [positiveProjection_apply]
    split
    · rfl
    · next hn =>
      exact (h i (le_of_not_gt ((inv_lt_one₀ (C.positive i)).not.mpr hn))).symm
  rwa [map_sub, (positiveProjection_eq_zero C).mpr (one_mem_nonpositive C), sub_zero] at he

/-- Backward conjugation makes the positive coordinates tend to zero. -/
theorem tendsto_positiveProjection_conj {j : ℕ → ℕ} (hj : Tendsto j atTop atTop)
    {c : ℕ → Eˣ} {a : Eˣ} (hc : Tendsto c atTop (𝓝 a)) :
    Tendsto (fun n ↦ positiveProjection C
      (((s ^ j n)⁻¹ * c n * s ^ j n : Eˣ) : E)) atTop (𝓝 0) := by
  have hi : conjLinear s * conjLinear s⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
  rw [C.e.toHomeomorph.isEmbedding.tendsto_nhds_iff]
  simp only [Function.comp_def, ContinuousLinearEquiv.coe_toHomeomorph, map_zero,
    tendsto_pi_nhds, Pi.zero_apply, positiveProjection_apply]
  intro i
  by_cases h : 1 < C.scale i
  · have he (n : ℕ) : (((s ^ j n)⁻¹ * c n * s ^ j n : Eˣ) : E) =
        (conjLinear s⁻¹)^[j n] (c n : E) := by
      rw [← FunLike.coe_pow_eq_iterate, ← map_pow, inv_pow, conjLinear_apply]
      rfl
    have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one (inv_pos.mpr (C.positive i)).le
      ((inv_lt_one₀ (C.positive i)).mpr h)).comp hj
    have hv := ((continuous_apply i).comp (C.e.continuous.comp
      Units.continuous_val)).continuousAt.tendsto.comp hc
    simp_rw [ite_eq_left h, he]
    simpa only [Function.comp_def, DiagonalAction.reversed, zero_mul] using
      (ht.mul hv).congr' (Eventually.of_forall fun n ↦ ((C.reversed hi).iterate _ i (j n)).symm)
  · simp [h]

/-- Inversion preserves the nonpositive subalgebra on units. -/
theorem inv_mem_nonpositive {g : Eˣ} (hg : (g : E) ∈ nonpositive C) :
    (g⁻¹ : Eˣ).val ∈ nonpositive C := by
  let f := (LinearMap.mul ℝ E (g : E)).restrict (p := nonpositive C)
    (fun x hx ↦ mul_mem_nonpositive C hg hx)
  have hi : Function.Injective f := by
    intro x y h
    have he : (g : E) * x.val = (g : E) * y.val := congrArg Subtype.val h
    exact Subtype.ext (g.isUnit.mul_right_inj.mp he)
  obtain ⟨x, hx⟩ := LinearMap.surjective_of_injective hi ⟨1, one_mem_nonpositive C⟩
  have he : (g : E) * x.val = 1 := congrArg Subtype.val hx
  have h := congrArg (fun z ↦ (g⁻¹ : Eˣ).val * z) he
  rw [Units.inv_mul_cancel_left, mul_one] at h
  exact h ▸ x.property

end Ratner.Opposite
