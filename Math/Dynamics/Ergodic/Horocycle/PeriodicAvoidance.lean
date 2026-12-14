module

public import Math.Dynamics.Ergodic.Horocycle.Nondivergence
public import Math.Dynamics.Ergodic.TimeScale

/-!
# Avoidance of bounded periods

A dilation sends every period below a given bound to a small time.
Nondivergence on the dilated orbit bounds the proportion of time
spent in an open neighborhood of these periodic points.
-/

public section

open Filter MeasureTheory Set Matrix.SpecialLinearGroup
open scoped Topology MatrixGroups ENNReal

namespace Ratner.Horocycle

variable {X : Type*} [MulAction SL(2, ℝ) X] {x : X}

theorem dilation_smul_upper_smul (s t : ℝ) (x : X) :
    dilation s • upper t • x = upper (Real.exp s * t) • dilation s • x := by
  rw [← dilation_conj_upper, mul_smul, inv_smul_smul, mul_smul]

/-- Dilating a nonperiodic point leaves it nonperiodic. -/
theorem no_period_dilation_smul (hx : ¬ ∃ t : ℝ, 0 < t ∧ upper t • x = x)
    (s : ℝ) : ¬ ∃ t : ℝ, 0 < t ∧ upper t • dilation s • x = dilation s • x := by
  rintro ⟨t, ht, he⟩
  refine hx ⟨Real.exp (-s) * t, mul_pos (Real.exp_pos _) ht, ?_⟩
  have h := congrArg (dilation (-s) • ·) he
  rw [dilation_smul_upper_smul, ← dilation_inv, inv_smul_smul] at h
  exact h

/-- A short positive period gives a nontrivial small element of the stabilizer. -/
theorem mem_thinPart_of_return {δ p : ℝ} (hp : 0 < p) (hpδ : p < δ) (h : upper p • x = x) :
    x ∈ thinPart X (smallSet δ) := by
  refine ⟨upper p, ⟨?_, ?_⟩, ?_, h⟩
  · norm_num [traceError, upper, transvection_coe]
  · apply (pi_norm_lt_iff (hp.trans hpδ)).mpr
    intro i
    fin_cases i <;> simp [upper, vector, transvection_coe, abs_of_pos hp, hpδ, hp.trans hpδ]
  intro he
  have h01 := congrArg (fun g : SL(2, ℝ) ↦ g 0 1) he
  exact hp.ne' (by simpa [upper, transvection_coe] using h01)

variable [TopologicalSpace X] [ContinuousSMul SL(2, ℝ) X] [MeasurableSpace X] [BorelSpace X]

/-- Dilation rescales the averaging interval by the same factor as the upper flow. -/
theorem map_timeAverageMeasure_dilation (s T : ℝ) (x : X) :
    (timeAverageMeasure (fun t ↦ upper t • x) T).map (dilation s • ·) =
      timeAverageMeasure (fun t ↦ upper t • dilation s • x) (Real.exp s * T) := by
  have hc (y : X) : Measurable (fun t ↦ upper t • y) :=
    (continuous_upper.smul continuous_const).measurable
  exact map_timeAverageMeasure_mul (measurable_const_smul _) (hc _) (hc _)
    (Real.exp_pos _) (fun t ↦ dilation_smul_upper_smul s t x) T

variable [∀ y : X, DiscreteTopology (MulAction.stabilizer SL(2, ℝ) y)]
  [T2Space X] [LocallyCompactSpace X] [MulAction.IsPretransitive SL(2, ℝ) X]

/-- An open set containing all points of period at most `B` gets arbitrarily
small mass along every nonperiodic orbit for sufficiently long times. -/
theorem exists_open_timeAverageMeasure_le_of_bounded_periods (B : ℝ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ V : Set X, IsOpen V ∧
      (∀ y : X, ∀ p : ℝ, 0 < p → p ≤ B → upper p • y = y → y ∈ V) ∧
      ∀ x : X, (¬ ∃ p : ℝ, 0 < p ∧ upper p • x = x) →
        ∀ᶠ T : ℝ in atTop, timeAverageMeasure (fun t ↦ upper t • x) T V ≤ ENNReal.ofReal ε := by
  obtain ⟨δ, hδ, h⟩ := eventually_timeAverageMeasure_thinPart_le (X := X) hε
  have hlim : Tendsto (fun s ↦ Real.exp s * B) atBot (𝓝 0) := by
    simpa using Real.tendsto_exp_atBot.mul_const B
  obtain ⟨s, hs⟩ := (hlim.eventually (gt_mem_nhds hδ.1)).exists
  let V := thinPart X (smallSet δ)
  have ho : IsOpen V := isOpen_thinPart (isOpen_smallSet δ)
  refine ⟨(dilation s • ·) ⁻¹' V, ho.preimage (continuous_const_smul _), ?_, ?_⟩
  · intro y p hp hB hy
    apply mem_thinPart_of_return (mul_pos (Real.exp_pos s) hp)
      ((mul_le_mul_of_nonneg_left hB (Real.exp_pos s).le).trans_lt hs)
    rw [← dilation_smul_upper_smul, hy]
  intro x hx
  have ht : Tendsto (fun T ↦ Real.exp s * T) atTop atTop :=
    tendsto_id.const_mul_atTop (Real.exp_pos s)
  filter_upwards [ht.eventually (h _ (no_period_dilation_smul hx s))] with T hT
  rwa [← Measure.map_apply (measurable_const_smul _) ho.measurableSet,
    map_timeAverageMeasure_dilation]

end Ratner.Horocycle
