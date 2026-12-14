module

public import Math.Dynamics.Ergodic.Horocycle.DiagonalInvariance
public import Math.Dynamics.Ergodic.PeriodicOrbit
import Math.Dynamics.Ergodic.Action.Recurrence
import Mathlib.Topology.Metrizable.Urysohn

/-!
# Transverse returns for the horocycle flow

If a point has no period, the upper triangular part of its stabilizer
commutes and lies in a conjugate of the diagonal group. Thus large positive
times cannot give small upper triangular returns. Poincaré recurrence gives
the transverse returns needed for diagonal invariance.
-/

public section

open Filter MeasureTheory Set Matrix.SpecialLinearGroup TopologicalSpace
open scoped Topology MatrixGroups

namespace Ratner.Horocycle

variable {X : Type*} [MulAction SL(2, ℝ) X] {x : X}

/-- No positive period implies that only the identity of the upper subgroup
fixes the point. -/
theorem eq_zero_of_upper_smul_eq (hx : ¬ ∃ t : ℝ, 0 < t ∧ upper t • x = x)
    {t : ℝ} (ht : upper t • x = x) : t = 0 := by
  rcases lt_trichotomy t 0 with h | h | h
  · apply False.elim
    refine hx ⟨-t, neg_pos.mpr h, ?_⟩
    rw [show upper (-t) = (upper t)⁻¹ from (transvection_inv _ _).symm]
    exact inv_smul_eq_iff.mpr ht.symm
  · exact h
  · exact (hx ⟨t, h, ht⟩).elim

private theorem eq_one_of_upper_stabilizer (hx : ¬ ∃ t : ℝ, 0 < t ∧ upper t • x = x)
    (g : SL(2, ℝ)) (hg : g • x = x) (hc : g 1 0 = 0)
    (ha : g 0 0 = 1) (hd : g 1 1 = 1) : g = 1 := by
  have he : upper (g 0 1) = g := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [upper, transvection_coe, hc, ha, hd]
  have h0 := eq_zero_of_upper_smul_eq hx (t := g 0 1) (by rw [he, hg])
  rw [← he, h0]
  exact transvection_coeff_zero _

/-- Two elements in the upper triangular stabilizer of a nonperiodic point
commute. Their products in both orders have the same diagonal. -/
theorem commute_of_upper_triangular_stabilizer (hx : ¬ ∃ t : ℝ, 0 < t ∧ upper t • x = x)
    {g h : SL(2, ℝ)} (hg : g • x = x) (hh : h • x = x)
    (hg' : g 1 0 = 0) (hh' : h 1 0 = 0) : Commute g h := by
  have hdet := (h * g).property
  rw [Matrix.det_fin_two] at hdet
  simp only [coe_mul, Matrix.mul_apply, Fin.sum_univ_two, hg', mul_zero, add_zero, hh', zero_mul,
    zero_add, sub_zero] at hdet
  change g * h = h * g
  apply mul_inv_eq_one.mp
  refine eq_one_of_upper_stabilizer hx _ ?_ ?_ ?_ ?_
  · have he : (h * g)⁻¹ • x = x := inv_smul_eq_iff.mpr (by rw [mul_smul, hg, hh])
    rw [mul_smul, he, mul_smul, hh, hg]
  all_goals simp [Matrix.mul_apply, Fin.sum_univ_two, hg', hh', coe_inv,
    Matrix.adjugate_fin_two]
  all_goals linarith

/-- A single conjugation makes every upper triangular stabilizer element
diagonal if the point has no positive period. -/
theorem exists_slope_of_no_period (hx : ¬ ∃ t : ℝ, 0 < t ∧ upper t • x = x) :
    ∃ k : ℝ, ∀ g : SL(2, ℝ), g • x = x → g 1 0 = 0 → g 0 1 = k * (g 0 0 - g 1 1) := by
  by_cases he : ∃ h : SL(2, ℝ), h • x = x ∧ h 1 0 = 0 ∧ h 0 0 ≠ h 1 1
  · obtain ⟨h, hh, hc, hd⟩ := he
    refine ⟨h 0 1 / (h 0 0 - h 1 1), fun g hg hg' ↦ ?_⟩
    have hm := congrArg (fun a : SL(2, ℝ) ↦ a 0 1)
      (commute_of_upper_triangular_stabilizer hx hg hh hg' hc).eq
    simp [Matrix.mul_apply, Fin.sum_univ_two] at hm
    have hne := sub_ne_zero.mpr hd
    field_simp
    linarith
  refine ⟨0, fun g hg hc ↦ ?_⟩
  have hd : g 0 0 = g 1 1 := by_contra fun h ↦ he ⟨g, hg, hc, h⟩
  have hdet := g.property
  rw [Matrix.det_fin_two, hc, hd, mul_zero, sub_zero] at hdet
  have h2 := eq_one_of_upper_stabilizer hx (g * g) (by rw [mul_smul, hg, hg])
    (by simp [Matrix.mul_apply, Fin.sum_univ_two, hc])
    (by simp [Matrix.mul_apply, Fin.sum_univ_two, hc, hd, hdet])
    (by simp [Matrix.mul_apply, Fin.sum_univ_two, hc, hdet])
  have h01 := congrArg (fun a : SL(2, ℝ) ↦ a 0 1) h2
  simp [Matrix.mul_apply, Fin.sum_univ_two, hd] at h01
  rw [zero_mul]
  linear_combination g 1 1 / 2 * h01 - g 0 1 * hdet

/-- On a nonperiodic horocycle, a small return after at least one unit of time
cannot be upper triangular. -/
theorem eventually_transverse_of_no_period (hx : ¬ ∃ t : ℝ, 0 < t ∧ upper t • x = x) :
    ∀ᶠ g : SL(2, ℝ) in 𝓝 1, ∀ t : ℝ, 1 ≤ t → g • x = upper t • x → g 1 0 ≠ 0 := by
  obtain ⟨k, hk⟩ := exists_slope_of_no_period hx
  have h (i j : Fin 2) : Continuous (fun g : SL(2, ℝ) ↦ g i j) :=
    continuous_subtypeVal.matrix_elem i j
  have hpos := (h 1 1).tendsto 1 |>.eventually (lt_mem_nhds (show (0 : ℝ) < _ by simp))
  have hsmall : Continuous (fun g : SL(2, ℝ) ↦ g 0 1 - k * (g 0 0 - g 1 1)) :=
    (h 0 1).sub (continuous_const.mul ((h 0 0).sub (h 1 1)))
  filter_upwards [hpos, (hsmall.tendsto 1).eventually_lt ((h 1 1).tendsto 1) (by simp)]
    with g hg hs t ht he hc
  have ha : (upper (-t) * g) • x = x := by
    rw [mul_smul, he, ← mul_smul, show upper (-t) = (upper t)⁻¹ from
      (transvection_inv _ _).symm, inv_mul_cancel, one_smul]
  have hkg := hk (upper (-t) * g) ha
    (by simp [upper, transvection_coe, Matrix.mul_apply, Fin.sum_univ_two, hc])
  change g 0 1 - k * (g 0 0 - g 1 1) < g 1 1 at hs
  simp [upper, transvection_coe, Matrix.mul_apply, Fin.sum_univ_two, hc] at hkg
  linarith [le_mul_of_one_le_left hg.le ht]

variable [TopologicalSpace X] [ContinuousSMul SL(2, ℝ) X] [T2Space X]
  [SecondCountableTopology X] [LocallyCompactSpace X] [MulAction.IsPretransitive SL(2, ℝ) X]
  [MeasurableSpace X] [BorelSpace X] {μ : Measure X}

/-- If the periodic points have measure zero, every set of positive measure
contains transverse pairs. Invariance under the time-one map suffices. -/
theorem hasTransverseReturns_of_ae_no_period [IsFiniteMeasure μ]
    (hT : MeasurePreserving (upper 1 • ·) μ μ)
    (h : ∀ᵐ x ∂μ, ¬ ∃ t : ℝ, 0 < t ∧ upper t • x = x) :
    HasTransverseReturns μ := by
  intro Q hQ hμQ
  have hr := hT.conservative.ae_frequently_smul_return SL(2, ℝ) hQ
  obtain ⟨x, hx, hfree, hrec⟩ :=
    ((frequently_ae_mem_iff.mpr hμQ.ne').and_eventually (h.and hr)).exists
  apply frequently_iff.mpr
  intro V hV
  have hi : ∀ᶠ g : SL(2, ℝ) in 𝓝 1, g⁻¹ ∈ V := by
    apply (continuous_inv.tendsto (1 : SL(2, ℝ))).eventually
    simpa
  obtain ⟨W, hW, hw⟩ := eventually_iff_exists_mem.mp
    ((eventually_mem_set.mpr hV).and (hi.and (eventually_transverse_of_no_period hfree)))
  obtain ⟨n, ⟨hn, g, hg, he⟩, hn1⟩ :=
    ((hrec hx W hW).and_eventually (eventually_ge_atTop 1)).exists
  have hpow : (upper 1 • · : X → X)^[n] x = upper n • x := by
    simp [smul_iterate, upper, transvection_pow]
  have hy : g • x ∈ Q := he.symm ▸ hn
  obtain ⟨hgV, hiV, hne⟩ := hw g hg
  rcases (hne n (by exact_mod_cast hn1) (he.trans hpow)).lt_or_gt with hc | hc
  · refine ⟨g⁻¹, hiV, ?_, g • x, hy, by simpa⟩
    simpa [coe_inv, Matrix.adjugate_fin_two]
  exact ⟨g, hgV, hc, x, hx, hy⟩

/-- Either periodic points have positive measure or all positive diagonal
matrices preserve the ergodic horocycle probability. -/
theorem periodic_or_dilation_invariant [IsProbabilityMeasure μ]
    [ErgodicSMul upperSubgroup X μ] :
    μ {x | ∃ t : ℝ, 0 < t ∧ upper t • x = x} ≠ 0 ∨
      ∀ s, MeasurePreserving (dilation s • ·) μ μ := by
  by_cases h : μ {x | ∃ t : ℝ, 0 < t ∧ upper t • x = x} = 0
  · have hT : MeasurePreserving (upper 1 • ·) μ μ :=
      measurePreserving_smul (⟨upper 1, 1, rfl⟩ : upperSubgroup) μ
    exact Or.inr (hasTransverseReturns_of_ae_no_period hT
      (measure_eq_zero_iff_ae_notMem.mp h)).measurePreserving_dilation
  exact Or.inl h

end Ratner.Horocycle
