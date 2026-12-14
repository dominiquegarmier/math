module

public import Math.Dynamics.Ergodic.FlowAverage
public import Math.Dynamics.Ergodic.Horocycle.Shearing
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Time integrals of nearby horocycles

Use the new upper left entry `r` as the parameter on both trajectories.
One change of time is affine. The other gives a weight proportional to `r⁻²`.
-/

public section

open Filter MeasureTheory Set
open scoped Topology MatrixGroups

namespace Ratner

variable {ι G X : Type*} {l : Filter ι} [Group G] [MulAction G X]
  {u : ℝ → G} {f : X → ℝ} {Q : Set X} {m : ℝ} {x : ι → X} {c : ι → ℝ}

/-- Uniform convergence for starting points in `Q` controls integrals over times
of order `1 / c`. The starting point can depend on `c`. -/
theorem tendsto_mul_timeIntegral_of_uniform
    (hQ : TendstoUniformlyOn (timeAverage u f) (fun _ ↦ m) atTop Q)
    (hx : ∀ᶠ i in l, x i ∈ Q) (hc : Tendsto c l (𝓝[>] 0))
    {A : ι → ℝ} {a : ℝ} (hA : Tendsto A l (𝓝 a)) (ha : 0 < a) :
    Tendsto (fun i ↦ c i * ∫ t in 0..A i / c i, f (u t • x i)) l (𝓝 (a * m)) := by
  have hT : Tendsto (fun i ↦ A i / c i) l atTop := by
    simp only [div_eq_mul_inv]
    exact hA.pos_mul_atTop ha (tendsto_inv_nhdsGT_zero.comp hc)
  have h : Tendsto (fun i ↦ timeAverage u f (A i / c i) (x i)) l (𝓝 m) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [hx, hT.eventually (Metric.tendstoUniformlyOn_iff.mp hQ ε hε)]
      with i hi hi'
    rw [dist_comm]
    exact hi' _ hi
  apply (hA.mul h).congr'
  filter_upwards [hA.eventually (lt_mem_nhds ha), hc.eventually self_mem_nhdsWithin] with i hi hci
  have hc' : 0 < c i := hci
  unfold timeAverage
  field_simp

variable [TopologicalSpace G] [TopologicalSpace X] [ContinuousSMul G X]

/-- Subtract two endpoint limits to obtain the integral on a moving interval. -/
theorem tendsto_mul_intervalIntegral_of_uniform (hu : Continuous u) (hf : Continuous f)
    (hQ : TendstoUniformlyOn (timeAverage u f) (fun _ ↦ m) atTop Q)
    (hx : ∀ᶠ i in l, x i ∈ Q) (hc : Tendsto c l (𝓝[>] 0))
    {A B : ι → ℝ} {a b : ℝ} (hA : Tendsto A l (𝓝 a)) (hB : Tendsto B l (𝓝 b))
    (ha : 0 < a) (hb : 0 < b) :
    Tendsto (fun i ↦ c i * ∫ t in A i / c i..B i / c i, f (u t • x i)) l
      (𝓝 ((b - a) * m)) := by
  rw [sub_mul]
  apply ((tendsto_mul_timeIntegral_of_uniform hQ hx hc hB hb).sub
    (tendsto_mul_timeIntegral_of_uniform hQ hx hc hA ha)).congr
  intro i
  have hF : Continuous (fun t ↦ f (u t • x i)) := hf.comp (hu.smul continuous_const)
  rw [← mul_sub, intervalIntegral.integral_interval_sub_left
    (hF.intervalIntegrable _ _) (hF.intervalIntegrable _ _)]

namespace Horocycle

variable {p q : ℝ}

/-- Integration by substitution for the second time parameter of the shear. -/
theorem integral_inv_time {F : ℝ → ℝ} (hF : Continuous F) (hp : 0 < p) (hpq : p ≤ q)
    (d : ℝ) {b : ℝ} (hb : b ≠ 0) :
    (∫ r in p..q, (p / r) ^ 2 * F ((d - r⁻¹) / b)) =
      p ^ 2 * (b * ∫ t in (d - p⁻¹) / b..(d - q⁻¹) / b, F t) := by
  have hpos (r : ℝ) (hr : r ∈ uIcc p q) : 0 < r := by
    rw [uIcc_of_le hpq] at hr
    exact hp.trans_le hr.1
  have ht : ∀ r ∈ uIcc p q,
      HasDerivAt (fun t ↦ (d - t⁻¹) / b) ((r ^ 2)⁻¹ / b) r := by
    intro r hr
    simpa only [neg_neg] using
      ((hasDerivAt_inv (hpos r hr).ne').const_sub d).div_const b
  have ht' : ContinuousOn (fun r ↦ (r ^ 2)⁻¹ / b) (uIcc p q) :=
    ((continuousOn_id.pow 2).inv₀ fun r hr ↦ pow_ne_zero _ (hpos r hr).ne').div_const b
  rw [← intervalIntegral.integral_deriv_smul_comp ht ht' hF,
    ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro r _
  simp only [Function.comp_apply, smul_eq_mul]
  rw [div_pow, div_eq_mul_inv, ← mul_assoc b, mul_div_cancel₀ _ hb, mul_assoc]

/-- Limit of the integral over the first trajectory with the affine time parameter. -/
theorem tendsto_integral_affine_time (hu : Continuous u) (hf : Continuous f)
    (hQ : TendstoUniformlyOn (timeAverage u f) (fun _ ↦ m) atTop Q)
    (hx : ∀ᶠ i in l, x i ∈ Q) (hc : Tendsto c l (𝓝[>] 0))
    {a : ι → ℝ} (ha : Tendsto a l (𝓝 1)) (hp : 1 < p) (hpq : p ≤ q) :
    Tendsto (fun i ↦ ∫ r in p..q, f (u ((r - a i) / c i) • x i)) l (𝓝 ((q - p) * m)) := by
  rw [← sub_sub_sub_cancel_right q p 1]
  apply (tendsto_mul_intervalIntegral_of_uniform hu hf hQ hx hc
    (tendsto_const_nhds.sub ha) (tendsto_const_nhds.sub ha)
    (sub_pos.mpr hp) (sub_pos.mpr (hp.trans_le hpq))).congr'
  filter_upwards [hc.eventually self_mem_nhdsWithin] with i hi
  have hci : 0 < c i := hi
  simpa only [sub_div, smul_eq_mul] using
    (intervalIntegral.integral_comp_div_sub (a := p) (b := q) (fun t ↦ f (u t • x i))
      hci.ne' (a i / c i)).symm

/-- Limit for the second trajectory with the weight from the derivative. -/
theorem tendsto_integral_inv_time (hu : Continuous u) (hf : Continuous f)
    (hQ : TendstoUniformlyOn (timeAverage u f) (fun _ ↦ m) atTop Q)
    (hx : ∀ᶠ i in l, x i ∈ Q) (hc : Tendsto c l (𝓝[>] 0))
    {d : ι → ℝ} (hd : Tendsto d l (𝓝 1)) (hp : 1 < p) (hpq : p ≤ q) :
    Tendsto (fun i ↦ ∫ r in p..q, (p / r) ^ 2 * f (u ((d i - r⁻¹) / c i) • x i)) l
      (𝓝 (p ^ 2 * ((p⁻¹ - q⁻¹) * m))) := by
  have h1 := tendsto_mul_intervalIntegral_of_uniform hu hf hQ hx hc
    (hd.sub (tendsto_const_nhds (x := p⁻¹))) (hd.sub (tendsto_const_nhds (x := q⁻¹)))
    (sub_pos.mpr (inv_lt_one_of_one_lt₀ hp)) (sub_pos.mpr (inv_lt_one_of_one_lt₀ (hp.trans_le hpq)))
  rw [sub_sub_sub_cancel_left] at h1
  apply (h1.const_mul (p ^ 2)).congr'
  filter_upwards [hc.eventually self_mem_nhdsWithin] with i hi
  have hci : 0 < c i := hi
  exact (integral_inv_time (hf.comp (hu.smul continuous_const))
    (zero_lt_one.trans hp) hpq (d i) hci.ne').symm

end Horocycle

end Ratner
