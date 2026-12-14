module

public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv

/-!
# Exponentials and centralizers in real Banach algebras

Near zero, an element has the same centralizer as its exponential.
Conjugate by units close to one and use local injectivity of the exponential.
-/

public section

open Set Filter Topology NormedSpace

namespace Ratner

variable {R : Type*} [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R]

private theorem exp_strict_derivative :
    HasStrictFDerivAt exp (ContinuousLinearEquiv.refl ℝ R : R →L[ℝ] R) 0 :=
  hasStrictFDerivAt_exp_zero

/-- The exponential sends every neighborhood of zero to a neighborhood of one. -/
theorem exp_image_mem_nhds {U : Set R} (hu : U ∈ 𝓝 0) : exp '' U ∈ 𝓝 1 := by
  have he := exp_strict_derivative (R := R) |>.map_nhds_eq_of_equiv
  rw [exp_zero] at he
  rw [← he]
  exact image_mem_map hu

private theorem commute_of_exp_on {U : Set R} (hu : IsOpen U) (hi : InjOn exp U)
    {x y : R} (hx : x ∈ U) (hc : Commute (exp x) y) : Commute x y := by
  let _ := NormedAlgebra.restrictScalars ℚ ℝ R
  have ht : Tendsto (fun t : ℝ ↦ 1 + t • y) (𝓝 0) (𝓝 1) := by
    simpa using (show Continuous (fun t : ℝ ↦ 1 + t • y) by fun_prop).tendsto 0
  have hi' : Tendsto Ring.inverse (𝓝 (1 : R)) (𝓝 1) := by
    simpa using (NormedRing.inverse_continuousAt (1 : Rˣ)).tendsto
  have hconj : Tendsto (fun t : ℝ ↦ (1 + t • y) * x * Ring.inverse (1 + t • y))
      (𝓝 0) (𝓝 x) := by
    simpa using (ht.mul_const x).mul (hi'.comp ht)
  have he : ∀ᶠ t : ℝ in 𝓝 0, IsUnit (1 + t • y) ∧
      (1 + t • y) * x * Ring.inverse (1 + t • y) ∈ U :=
    (ht.eventually (Units.nhds (1 : Rˣ))).and (hconj.eventually (hu.mem_nhds hx))
  have hne : ∀ᶠ t : ℝ in 𝓝[≠] 0, t ≠ 0 := self_mem_nhdsWithin
  obtain ⟨t, ht0, hunit, hmem⟩ := (hne.and (he.filter_mono nhdsWithin_le_nhds)).exists
  let u := hunit.unit
  have hx' : (u : R) * x * ↑u⁻¹ ∈ U := by
    rwa [← Ring.inverse_unit u]
  have hcomm : Commute (u : R) (exp x) := (Commute.one_left _).add_left (hc.symm.smul_left t)
  have hxeq : (u : R) * x * ↑u⁻¹ = x := by
    apply hi hx' hx
    rw [exp_units_conj, hcomm.eq, Units.mul_inv_cancel_right]
  have heq : (1 + t • y) * x = x * (1 + t • y) := by
    change (u : R) * x = x * (u : R)
    have hh := congrArg (fun z ↦ z * (u : R)) hxeq
    simpa only [Units.inv_mul_cancel_right] using hh
  rw [add_mul, one_mul, mul_add, mul_one, add_right_inj, smul_mul_assoc, mul_smul_comm] at heq
  exact (smul_right_injective R (show t ≠ 0 from ht0) heq).symm

/-- Near zero the exponential is injective and preserves centralizers. -/
theorem exists_exp_neighborhood (R : Type*) [NormedRing R] [NormedAlgebra ℝ R]
    [CompleteSpace R] :
    ∃ U ∈ 𝓝 (0 : R), InjOn exp U ∧ ∀ x ∈ U, ∀ y : R, Commute (exp x) y → Commute x y := by
  let e := (exp_strict_derivative (R := R)).toOpenPartialHomeomorph exp
  have h0 : (0 : R) ∈ e.source := HasStrictFDerivAt.mem_toOpenPartialHomeomorph_source _
  exact ⟨e.source, e.open_source.mem_nhds h0, e.injOn, fun _ hx _ ↦
    commute_of_exp_on e.open_source e.injOn hx⟩

variable {G : Type*} [Group G] [TopologicalSpace G] {ρ : G →* Rˣ}

/-- A small logarithm puts the corresponding element in a prescribed neighborhood. -/
theorem exists_exp_preimage_nhds (hρ : IsEmbedding ρ) {V : Set G} (hV : V ∈ 𝓝 1) :
    ∃ U ∈ 𝓝 (0 : R), ∀ x ∈ U, ∀ g : G, (ρ g : R) = exp x → g ∈ V := by
  have h := Units.isOpenEmbedding_val.isEmbedding.comp hρ
  rw [h.isInducing.nhds_eq_comap, Function.comp_apply, map_one, Units.val_one] at hV
  obtain ⟨W, hw, hs⟩ := mem_comap.mp hV
  have ht := exp_strict_derivative (R := R) |>.continuousAt.tendsto
  rw [exp_zero] at ht
  exact ⟨exp ⁻¹' W, ht hw, fun _ hx g hg ↦ hs (show (ρ g : R) ∈ W by rw [hg]; exact hx)⟩

/-- Elements sufficiently near the identity have arbitrarily small logarithms. -/
theorem exp_lift_mem_nhds (hρ : Continuous ρ) {U : Set R} (hu : U ∈ 𝓝 0) :
    {g : G | (ρ g : R) ∈ exp '' U} ∈ 𝓝 1 := by
  have ht := (Units.continuous_val.comp hρ).tendsto 1
  rw [Function.comp_apply, map_one, Units.val_one] at ht
  exact ht (exp_image_mem_nhds hu)

end Ratner
