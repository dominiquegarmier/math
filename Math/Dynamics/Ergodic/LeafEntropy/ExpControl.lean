module

public import Math.Dynamics.Ergodic.LeafEntropy.ChartComparison
public import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv

/-!
# Right translations in exponential coordinates

The derivative of the exponential map at zero is the identity.
This gives both Lipschitz bounds on one neighborhood of zero.
Compactness gives a uniform norm bound for the translation matrices.
-/

public section

open Set Filter TopologicalSpace NormedSpace
open scoped Topology NNReal

namespace Ratner.LeafEntropy

variable {E : Type*} [NormedRing E] [NormedAlgebra ℝ E] [CompleteSpace E]

private theorem exp_bounds :
    ∃ U ∈ 𝓝 (0 : E), ∀ x ∈ U, ∀ y ∈ U, ‖exp x - exp y‖ ≤ 2 * ‖x - y‖ ∧
      ‖x - y‖ ≤ 2 * ‖exp x - exp y‖ := by
  obtain ⟨U, hu, ht⟩ := (hasStrictFDerivAt_exp_zero (𝕂 := ℝ) (𝔸 := E)).approximates_deriv_on_nhds
    (c := 1 / 2) (Or.inr (by norm_num))
  refine ⟨U, hu, fun x hx y hy ↦ ?_⟩
  have hl := (abs_norm_sub_norm_le _ _).trans (ht x hx y hy)
  norm_num at hl
  obtain ⟨h₁, h₂⟩ := abs_le.mp hl
  constructor <;> linarith [norm_nonneg (x - y)]

/-- Exponential coordinates on a linear group satisfy a uniform translation bound. -/
theorem exists_controlsTranslations_exp [FiniteDimensional ℝ E]
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {V : Submodule ℝ E} {φ : V → G} {ρ : G →* E}
    (hφ : Continuous φ) (hρ : Continuous ρ) (he : ∀ x, ρ (φ x) = exp (x : E)) :
    ∃ U ∈ 𝓝 (0 : V), ∃ K : ℝ≥0, ControlsTranslations φ U K := by
  obtain ⟨W, hw, hW⟩ := exp_bounds (E := E)
  have h₁ : (Subtype.val : V → E) ⁻¹' W ∈ 𝓝 (0 : V) :=
    continuous_subtypeVal.continuousAt.preimage_mem_nhds hw
  obtain ⟨U, hu, hn, hs⟩ := exists_compact_subset isOpen_interior
    (mem_interior_iff_mem_nhds.mpr h₁)
  replace hs := hs.trans interior_subset
  let f : V × V → E := fun p ↦ ρ ((φ p.1)⁻¹ * φ p.2)
  have hf : Continuous f := hρ.comp ((hφ.comp continuous_fst).inv.mul (hφ.comp continuous_snd))
  obtain ⟨C, hC⟩ := (hu.prod hu).exists_bound_of_continuousOn hf.continuousOn
  refine ⟨U, mem_interior_iff_mem_nhds.mp hn, 4 * C.toNNReal, ?_⟩
  intro g x hx y hy z hz w hw' hzx hwy
  have hg : ‖ρ g‖ ≤ (C.toNNReal : ℝ) := by
    have hb : ‖f (x, z)‖ ≤ C := hC _ (mk_mem_prod hx hz)
    simpa only [f, hzx, inv_mul_cancel_left] using hb.trans (Real.le_coe_toNNReal _)
  have hm : exp (z : E) - exp (w : E) = (exp (x : E) - exp (y : E)) * ρ g := by
    rw [← he, ← he, ← he, ← he, hzx, hwy, map_mul, map_mul, sub_mul]
  rw [dist_eq_norm, dist_eq_norm]
  change ‖(z : E) - (w : E)‖ ≤ _ * ‖(x : E) - (y : E)‖
  calc
    _ ≤ 2 * ‖exp (z : E) - exp (w : E)‖ := (hW _ (hs hz) _ (hs hw')).2
    _ ≤ 2 * (‖exp (x : E) - exp (y : E)‖ * ‖ρ g‖) := by rw [hm]; gcongr; exact norm_mul_le _ _
    _ ≤ 2 * (2 * ‖(x : E) - (y : E)‖ * (C.toNNReal : ℝ)) := by
      gcongr
      exact (hW _ (hs hx) _ (hs hy)).1
    _ = _ := by push_cast; ring

end Ratner.LeafEntropy
