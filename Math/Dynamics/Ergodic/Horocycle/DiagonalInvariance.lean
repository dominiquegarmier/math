module

public import Math.Dynamics.Ergodic.Horocycle.ChangeOfTime
public import Math.Dynamics.Ergodic.Action.Translate
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.Topology.Metrizable.Urysohn

/-!
# Equality of means from transverse returns

Fix a diagonal matrix with first entry `p > 1`. Compare the two trajectories
on an interval of coordinates `[p, q]`. Its length is fixed while the return
approaches the identity. Then let `q` decrease to `p`.
-/

public section

open Filter MeasureTheory Set Matrix.SpecialLinearGroup
open scoped Topology MatrixGroups

namespace Ratner.Horocycle

variable {X : Type*} [TopologicalSpace X] [MulAction SL(2, ℝ) X] [ContinuousSMul SL(2, ℝ) X]
  {f : X → ℝ} {p q : ℝ}

private theorem dist_integral_le {F H : ℝ → ℝ} {ε : ℝ} (hpq : p ≤ q)
    (hF : ContinuousOn F (Icc p q)) (hH : ContinuousOn H (Icc p q))
    (h : ∀ r ∈ Icc p q, dist (F r) (H r) ≤ ε) :
    dist (∫ r in p..q, F r) (∫ r in p..q, H r) ≤ ε * (q - p) := by
  rw [← uIcc_of_le hpq] at hF hH
  rw [dist_eq_norm, ← intervalIntegral.integral_sub hF.intervalIntegrable hH.intervalIntegrable]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := ε) ?_).trans_eq ?_
  · rw [uIoc_of_le hpq]
    exact fun r hr ↦ by simpa only [dist_eq_norm] using h r (Ioc_subset_Icc_self hr)
  rw [abs_of_nonneg (sub_nonneg.mpr hpq)]

/-- The error in the two integrals is at most `ε` times the interval length.
This bound is uniform in the starting point and the two diagonal entries of `g`. -/
theorem eventually_dist_integral_shear_le (hf : Continuous f) (hk : HasCompactSupport f)
    (hp : 0 < p) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ q in 𝓝[>] p, ∀ᶠ c in 𝓝[>] (0 : ℝ), ∀ g : SL(2, ℝ), g 1 0 = c → ∀ x : X,
      dist (∫ r in p..q, f (upper ((r - g 0 0) / c) • g • x))
        (∫ r in p..q, (p / r) ^ 2 *
          f (dilation (2 * Real.log p) • upper ((g 1 1 - r⁻¹) / c) • x)) ≤ ε * (q - p) := by
  have hw : Tendsto (fun z : ℝ × ℝ ↦ (p / z.1) ^ 2) (𝓝 (p, 0)) (𝓝 1) := by
    simpa only [div_self hp.ne', one_pow, Pi.div_apply] using
      ((tendsto_const_nhds (x := p)).div
        (continuous_fst.tendsto (p, (0 : ℝ))) hp.ne').pow 2
  obtain ⟨U, hU, V, hV, h⟩ := mem_nhds_prod_iff.mp
    (eventually_dist_smul_le_of_hasCompactSupport hf hk (tendsto_lower_mul_dilation hp) hw hε)
  obtain ⟨a, b, hab, hU'⟩ := mem_nhds_iff_exists_Ioo_subset.mp hU
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hab.2)]
    with q (hpq : p < q) (hq : q < b)
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hV]
    with c (hc : 0 < c) hcV g hg x
  have hpos (r : ℝ) (hr : r ∈ Icc p q) := hp.trans_le hr.1
  apply dist_integral_le hpq.le
  · exact (hf.comp (continuous_upper.comp
      ((continuous_id.sub continuous_const).div_const c) |>.smul continuous_const)).continuousOn
  · have hi : ContinuousOn (fun r ↦ r⁻¹) (Icc p q) :=
      continuousOn_id.inv₀ (fun r hr ↦ (hpos r hr).ne')
    have ht : ContinuousOn (fun r ↦ upper ((g 1 1 - r⁻¹) / c)) (Icc p q) :=
      continuous_upper.comp_continuousOn ((continuousOn_const.sub hi).div_const c)
    apply ContinuousOn.mul
    · simp only [div_eq_mul_inv]
      exact (continuousOn_const.mul hi).pow 2
    exact hf.comp_continuousOn (continuousOn_const.smul (ht.smul continuousOn_const))
  intro r hr
  have hrU := hU' (show r ∈ Ioo a b from ⟨hab.1.trans_le hr.1, hr.2.trans_lt hq⟩)
  subst c
  rw [upper_smul_eq_of_pos g hc.ne' (hpos r hr)]
  exact h (a := (r, g 1 0)) ⟨hrU, hcV⟩ _

private theorem dist_mean_le {m m' ε : ℝ} (hp : 0 < p) (hpq : p < q)
    (h : dist ((q - p) * m) (p ^ 2 * ((p⁻¹ - q⁻¹) * m')) ≤ ε * (q - p)) :
    dist m (p / q * m') ≤ ε := by
  have heq : p ^ 2 * ((p⁻¹ - q⁻¹) * m') = (q - p) * (p / q * m') := by
    have hq := hp.trans hpq
    field_simp
  rw [heq, Real.dist_eq, ← mul_sub, abs_mul, abs_of_pos (sub_pos.mpr hpq), mul_comm ε] at h
  exact (mul_le_mul_iff_right₀ (sub_pos.mpr hpq)).mp h

/-- For two starting points in a common set of uniform convergence, transverse
returns force the mean of a test to equal the mean of its diagonal translate. -/
theorem mean_eq_of_transverse_returns (hf : Continuous f) (hk : HasCompactSupport f)
    (hp : 1 < p) {Q : Set X} {m m' : ℝ}
    (hQ : TendstoUniformlyOn (timeAverage upper f) (fun _ ↦ m) atTop Q)
    (hQ' : TendstoUniformlyOn
      (timeAverage upper (fun x ↦ f (dilation (2 * Real.log p) • x))) (fun _ ↦ m') atTop Q)
    (hret : ∃ᶠ g : SL(2, ℝ) in 𝓝 1, 0 < g 1 0 ∧ ∃ x ∈ Q, g • x ∈ Q) :
    m = m' := by
  have hs : (1 : SL(2, ℝ)) ∈ closure {g : SL(2, ℝ) | 0 < g 1 0 ∧ ∃ x ∈ Q, g • x ∈ Q} :=
    mem_closure_iff_frequently.mpr hret
  obtain ⟨g, h, hg⟩ := mem_closure_iff_seq_limit.mp hs
  change ∀ i, 0 < g i 1 0 ∧ ∃ x ∈ Q, g i • x ∈ Q at h
  choose x hx hx' using fun i ↦ (h i).2
  have hentry (j k : Fin 2) : Tendsto (fun i ↦ g i j k) atTop
      (𝓝 ((1 : SL(2, ℝ)) j k)) :=
    ((continuous_subtypeVal.matrix_elem j k).tendsto _).comp hg
  have hc : Tendsto (fun i ↦ g i 1 0) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨by simpa using hentry 1 0, Eventually.of_forall fun i ↦ (h i).1⟩
  have hp0 := zero_lt_one.trans hp
  apply eq_of_forall_dist_le
  intro ε hε
  have hlim : Tendsto (fun q ↦ dist m (p / q * m')) (𝓝[>] p) (𝓝 (dist m m')) := by
    have hq : Tendsto id (𝓝[>] p) (𝓝 p) := tendsto_id.mono_left nhdsWithin_le_nhds
    simpa only [Pi.div_apply, id, div_self hp0.ne', one_mul] using
      (tendsto_const_nhds (x := m)).dist
        (((tendsto_const_nhds (x := p)).div hq hp0.ne').mul_const m')
  apply le_of_tendsto hlim
  filter_upwards [self_mem_nhdsWithin, eventually_dist_integral_shear_le hf hk hp0 hε]
    with q (hpq : p < q) hbound
  apply dist_mean_le hp0 hpq
  have h₁ := tendsto_integral_affine_time continuous_upper hf hQ
    (x := fun i ↦ g i • x i) (Eventually.of_forall hx') hc
    (a := fun i ↦ g i 0 0) (by simpa using hentry 0 0) hp hpq.le
  have h₂ := tendsto_integral_inv_time continuous_upper
    (hf.comp (continuous_const.smul continuous_id)) hQ' (Eventually.of_forall hx) hc
    (d := fun i ↦ g i 1 1) (by simpa using hentry 1 1) hp hpq.le
  exact le_of_tendsto (h₁.dist h₂) ((hc.eventually hbound).mono fun i hi ↦ hi _ rfl _)

variable [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  [ErgodicSMul upperSubgroup X μ]

/-- Every set of positive measure contains arbitrarily close pairs related by
matrices outside the upper triangular subgroup. We order each pair so that the
lower left entry is positive. -/
@[expose] def HasTransverseReturns (ν : Measure X) : Prop :=
  ∀ Q : Set X, MeasurableSet Q → 0 < ν Q →
    ∃ᶠ g : SL(2, ℝ) in 𝓝 1, 0 < g 1 0 ∧ ∃ x ∈ Q, g • x ∈ Q

/-- A diagonal translation preserves the integral of each compactly supported
test when the ergodic measure has transverse returns. -/
theorem HasTransverseReturns.integral_dilation (h : HasTransverseReturns μ)
    (hp : 1 < p) (hf : Continuous f) (hk : HasCompactSupport f) :
    (∫ x, f (dilation (2 * Real.log p) • x) ∂μ) = ∫ x, f x ∂μ := by
  obtain ⟨C, _, hb⟩ := exists_pos_bound_of_hasCompactSupport hf hk
  have hε : (0 : ENNReal) < 1 / 4 := by norm_num
  have : ErgodicSMul (Subgroup.oneParameterRange upper
      (transvection_coeff_zero _) (transvection_add _)) X μ :=
    inferInstanceAs (ErgodicSMul upperSubgroup X μ)
  obtain ⟨A, hA, hμA, ha⟩ := exists_tendstoUniformlyOn_timeAverage (μ := μ) continuous_upper
    (transvection_coeff_zero _) (transvection_add _) hf hb hε
  let D := dilation (2 * Real.log p)
  have hf' : Continuous (fun x ↦ f (D • x)) := hf.comp (continuous_const.smul continuous_id)
  obtain ⟨B, hB, hμB, hb'⟩ := exists_tendstoUniformlyOn_timeAverage (μ := μ) continuous_upper
    (transvection_coeff_zero _) (transvection_add _) hf' (fun x ↦ hb (D • x)) hε
  have hab : 0 < μ (A ∩ B) := by
    apply pos_iff_ne_zero.mpr
    rw [ne_eq, ← prob_compl_eq_one_iff (hA.inter hB), compl_inter]
    apply ne_of_lt
    refine ((measure_union_le _ _).trans (add_le_add hμA hμB)).trans_lt ?_
    rw [← ENNReal.toReal_lt_toReal (by finiteness) ENNReal.one_ne_top,
      ENNReal.toReal_add (by finiteness) (by finiteness)]
    norm_num
  exact (mean_eq_of_transverse_returns hf hk hp (ha.mono inter_subset_left)
    (hb'.mono inter_subset_right) (h _ (hA.inter hB) hab)).symm

variable [LocallyCompactSpace X] [SecondCountableTopology X] [T2Space X]

/-- An ergodic horocycle probability with transverse returns is invariant under
the whole group of positive diagonal matrices. -/
theorem HasTransverseReturns.measurePreserving_dilation (h : HasTransverseReturns μ)
    (s : ℝ) : MeasurePreserving (dilation s • ·) μ μ := by
  have hpos (t : ℝ) (ht : 0 < t) : dilation t ∈ μ.smulStabilizer SL(2, ℝ) := by
    have hm : Measurable (dilation t • · : X → X) :=
      (continuous_const.smul continuous_id).measurable
    refine ⟨hm, Measure.ext_of_integral_eq_on_compactlySupported fun f ↦ ?_⟩
    have hf : Continuous (f : X → ℝ) := f.continuous
    rw [integral_map hm.aemeasurable hf.aestronglyMeasurable]
    have hp := Real.one_lt_exp_iff.mpr (half_pos ht)
    simpa only [Real.log_exp, mul_div_cancel₀ _ (two_ne_zero : (2 : ℝ) ≠ 0)] using
      h.integral_dilation hp hf f.hasCompactSupport
  rcases lt_trichotomy s 0 with hs | h0 | hs
  · have hi := (μ.smulStabilizer SL(2, ℝ)).inv_mem (hpos (-s) (neg_pos.mpr hs))
    rw [dilation_inv, neg_neg] at hi
    exact hi
  · simp only [h0, dilation_zero, one_smul]
    exact MeasurePreserving.id μ
  · exact hpos s hs

end Ratner.Horocycle
