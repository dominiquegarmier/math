module

public import Math.Dynamics.Ergodic.Horocycle.Basic
public import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.UnipotentCharts

/-!
# Shearing of two nearby horocycles

Write `a,c,d` for entries `00,10,11` of a return matrix. When `c ≠ 0`, use
the new upper left entry `r` as the parameter on both trajectories.
The two times are `(r - a) / c` and `(d - 1 / r) / c`. The remaining
matrix has first column `(r,c)` and zero upper right entry. As `c` tends
to zero it approaches a diagonal matrix that normalizes the horocycle group.

This is the rank-one calculation for the rescaling in Margulis and Tomanov (1994), §5.
-/

public section

open Filter Matrix.SpecialLinearGroup
open scoped MatrixGroups Topology

namespace Ratner.Horocycle

/-- The exact change of time for a return outside the upper triangular subgroup. -/
theorem upper_mul_eq_section_mul_upper (g : SL(2, ℝ)) (hc : g 1 0 ≠ 0) (r : ℝˣ) :
    upper (((r : ℝ) - g 0 0) / g 1 0) * g =
      upperLeftSection r (g 1 0) * upper ((g 1 1 - (r⁻¹ : ℝˣ)) / g 1 0) := by
  have hdet := g.property
  rw [Matrix.det_fin_two] at hdet
  apply Subtype.ext
  unfold upper
  rw [coe_upperLeftSection_mul_transvection]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [transvection_coe, Matrix.mul_apply, Fin.sum_univ_two, div_mul_cancel₀ _ hc]
  field_simp
  linarith

/-- The two off-diagonal corrections cancel the upper entry of a small lower
return. The parameter `r` corresponds to `1 + a` in the rescaling formula. -/
theorem upper_lower_shear (r : ℝˣ) {c : ℝ} (hc : c ≠ 0) :
    upper (((r : ℝ) - 1) / c) * lower c * upper (-((r : ℝ) - 1) / (c * r)) =
      upperLeftSection r c := by
  have h := upper_mul_eq_section_mul_upper (lower c)
    (by simpa [lower, transvection_coe]) r
  simp only [lower, transvection_coe] at h
  have he : -((r : ℝ) - 1) / (c * r) = -((1 - (r⁻¹ : ℝˣ)) / c) := by
    rw [Units.val_inv_eq_inv_val]
    field_simp
  rw [he, show ∀ t, upper (-t) = (upper t)⁻¹ from fun t ↦ (transvection_inv _ _).symm]
  apply mul_inv_eq_iff_eq_mul.mpr
  simpa [lower, transvection_coe] using h

/-- The limiting section has no off-diagonal entries. -/
theorem tendsto_upperLeftSection_zero (r : ℝˣ) :
    Tendsto (upperLeftSection r) (𝓝 0) (𝓝 (diag2nUnit zero_ne_one r)) := by
  apply tendsto_iff_tendsto_apply.mpr
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [show Tendsto (fun x : ℝ ↦ x) (𝓝 0) (𝓝 0) from tendsto_id]

/-- For a positive first coordinate the section is a small lower translation
followed by a dilation. -/
theorem upperLeftSection_eq_lower_mul_dilation {r c : ℝ} (hr : 0 < r) :
    upperLeftSection (Units.mk0 r hr.ne') c =
      lower (c / r) * dilation (2 * Real.log r) := by
  have hd : upperLeftSection (Units.mk0 r hr.ne') 0 = dilation (2 * Real.log r) := by
    simpa using eq_dilation_two_mul_log (A := upperLeftSection (Units.mk0 r hr.ne') 0)
      (by simp) (by simp) (by simpa using hr)
  rw [← hd]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [lower, transvection_coe, Matrix.mul_apply, Fin.sum_univ_two, div_mul_cancel₀ _ hr.ne']

/-- The diagonal subgroup varies continuously with its logarithmic parameter. -/
@[fun_prop] theorem continuous_dilation : Continuous dilation := by
  apply continuous_induced_rng.mpr
  apply continuous_matrix
  intro i j
  change Continuous fun s ↦ (dilation s).val i j
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one, coe_dilation, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_fin_one, Matrix.cons_val_one] <;>
    fun_prop

/-- The remaining factor tends to the dilation with coordinate `r` as the
return tends to the identity and the new coordinate tends to `r > 0`. -/
theorem tendsto_lower_mul_dilation {r : ℝ} (hr : 0 < r) :
    Tendsto (fun p : ℝ × ℝ ↦ lower (p.2 / p.1) * dilation (2 * Real.log p.1))
      (𝓝 (r, 0)) (𝓝 (dilation (2 * Real.log r))) := by
  have H : ContinuousAt (fun p : ℝ × ℝ ↦ lower (p.2 / p.1) * dilation (2 * Real.log p.1))
      (r, 0) := by
    have h1 : ContinuousAt (fun p : ℝ × ℝ ↦ p.2 / p.1) (r, 0) :=
      continuous_snd.continuousAt.div continuous_fst.continuousAt hr.ne'
    have h2 : ContinuousAt (fun p : ℝ × ℝ ↦ 2 * Real.log p.1) (r, 0) := by
      fun_prop (disch := exact hr.ne')
    exact (continuous_lower.continuousAt.comp h1).mul (continuous_dilation.continuousAt.comp h2)
  simpa [lower] using H.tendsto

/-- The diagonal limit for returns outside the upper triangular subgroup.
Only the lower left entry has to converge to zero for this limit. -/
theorem tendsto_shear_of_tendsto_entry {ι : Type*} {l : Filter ι} {g : ι → SL(2, ℝ)}
    (hc : Tendsto (fun i ↦ g i 1 0) l (𝓝 0)) (hne : ∀ᶠ i in l, g i 1 0 ≠ 0)
    (r : ℝˣ) :
    Tendsto (fun i ↦ upper (((r : ℝ) - g i 0 0) / g i 1 0) * g i *
      (upper ((g i 1 1 - (r⁻¹ : ℝˣ)) / g i 1 0))⁻¹)
      l (𝓝 (diag2nUnit zero_ne_one r)) := by
  refine ((tendsto_upperLeftSection_zero r).comp hc).congr' ?_
  filter_upwards [hne] with i hi
  simp only [Function.comp_apply, upper_mul_eq_section_mul_upper _ hi, mul_inv_cancel_right]

/-- Comparison of the two trajectories at a positive first coordinate. -/
theorem upper_smul_eq_of_pos {X : Type*} [MulAction SL(2, ℝ) X]
    (g : SL(2, ℝ)) (hc : g 1 0 ≠ 0) {r : ℝ} (hr : 0 < r) (x : X) :
    upper ((r - g 0 0) / g 1 0) • g • x =
      (lower (g 1 0 / r) * dilation (2 * Real.log r)) •
        upper ((g 1 1 - r⁻¹) / g 1 0) • x := by
  have h := upper_mul_eq_section_mul_upper g hc (Units.mk0 r hr.ne')
  rw [upperLeftSection_eq_lower_mul_dilation hr, Units.val_mk0,
    Units.val_inv_eq_inv_val, Units.val_mk0] at h
  rw [← mul_smul, h, mul_smul]

/-- Conjugation by the limiting diagonal acts on the upper group by a square. -/
theorem diag_conj_upper (r : ℝˣ) (t : ℝ) :
    (diag2nUnit zero_ne_one r : SL(2, ℝ)) * upper t * (diag2nUnit zero_ne_one r)⁻¹ =
      upper ((r : ℝ) ^ 2 * t) := by
  rw [mul_inv_eq_iff_eq_mul]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [upper, transvection_coe, Matrix.mul_apply, Fin.sum_univ_two]
  field_simp

/-- Every diagonal limit normalizes the upper horocycle subgroup. -/
theorem diag_mem_normalizer (r : ℝˣ) :
    (diag2nUnit zero_ne_one r : SL(2, ℝ)) ∈ Subgroup.normalizer (upperSubgroup : Set _) := by
  apply Subgroup.mem_normalizer_iff.mpr
  intro g
  constructor
  · rintro ⟨t, rfl⟩
    exact ⟨_, (diag_conj_upper r t).symm⟩
  · rintro ⟨t, ht⟩
    let D : SL(2, ℝ) := diag2nUnit zero_ne_one r
    have h : D⁻¹ * upper t * (D⁻¹)⁻¹ = g := by
      rw [ht, inv_inv, ← mul_assoc, inv_mul_cancel_left, inv_mul_cancel_right]
    rw [show D⁻¹ = _ from diag2nUnit_inv zero_ne_one r, diag_conj_upper] at h
    exact ⟨_, h⟩

/-- The diagonal limits escape every compact set even after arbitrary
right translations in the upper subgroup. -/
theorem exists_diag_outside_compact_mul_upper {K : Set SL(2, ℝ)} (hK : IsCompact K) :
    ∃ r : ℝˣ, ∀ g ∈ upperSubgroup, diag2nUnit zero_ne_one r * g ∉ K := by
  have hc : Continuous (fun g : SL(2, ℝ) ↦ g 0 0) := continuous_subtypeVal.matrix_elem 0 0
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hc.continuousOn
  obtain ⟨r, hr⟩ := exists_gt (max C 0)
  have hr0 : 0 < r := (le_max_right _ _).trans_lt hr
  refine ⟨Units.mk0 r hr0.ne', ?_⟩
  rintro _ ⟨t, rfl⟩ h
  apply not_le_of_gt ((le_max_left _ _).trans_lt hr)
  simpa [upper, transvection_coe, Matrix.mul_apply, Fin.sum_univ_two,
    diag2n_coe, abs_of_pos hr0] using hC _ h

end Ratner.Horocycle
