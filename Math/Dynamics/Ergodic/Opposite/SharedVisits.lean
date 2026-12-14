module

public import Mathlib.Dynamics.BirkhoffSum.Maximal
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Simultaneous visits to sets of large measure

The maximal ergodic inequality bounds the set of points whose orbits
spend more than a quarter of some initial interval outside a test set.
Any two other points visit the test set together at arbitrarily late
times. Ergodicity is unnecessary.
-/

@[expose] public section

open Set Filter MeasureTheory
open scoped ENNReal Topology

namespace Ratner.Opposite

variable {X : Type*} {T : X → X} {A : Set X}

/-- The points that spend too much time outside `A` in some initial interval. -/
def infrequent (T : X → X) (A : Set X) : Set X :=
  {x | ((1 / 4 : ℝ) : EReal) < birkhoffAverageSup T (Aᶜ.indicator (fun _ ↦ (1 : ℝ))) x}

theorem average_compl_le {x : X} (hx : x ∉ infrequent T A) (n : ℕ) :
    birkhoffAverage ℝ T (Aᶜ.indicator (fun _ ↦ (1 : ℝ))) n x ≤ 1 / 4 :=
  EReal.coe_le_coe_iff.mp (le_trans
    (le_iSup (fun m ↦
      ((birkhoffAverage ℝ T (Aᶜ.indicator (fun _ ↦ (1 : ℝ))) m x : ℝ) : EReal)) n)
    (le_of_not_gt hx))

/-- Two points with small maximal averages of the complement return together. -/
theorem frequently_pair_mem {x y : X} (hx : x ∉ infrequent T A) (hy : y ∉ infrequent T A) :
    ∃ᶠ n in atTop, T^[n] x ∈ A ∧ T^[n] y ∈ A := by
  classical
  let f := Aᶜ.indicator (fun _ ↦ (1 : ℝ))
  let u (n : ℕ) := if T^[n] x ∈ A ∧ T^[n] y ∈ A then (1 : ℝ) else 0
  by_contra hn
  have hu : Tendsto u atTop (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [not_frequently.mp hn] with n h
    exact (ite_eq_right h).symm
  have hl (i : ℕ) : 1 ≤ f (T^[i] x) + f (T^[i] y) + u i := by
    by_cases h : T^[i] x ∈ A <;> by_cases k : T^[i] y ∈ A <;> simp [f, u, h, k]
  obtain ⟨n, hn', hn''⟩ := ((eventually_gt_atTop (0 : ℕ)).and
    (hu.cesaro.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num)))).exists
  have hs := mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum (s := Finset.range n) fun i _ ↦ hl i) (inv_nonneg.mpr (Nat.cast_nonneg n))
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_range, Finset.sum_add_distrib,
    mul_add, inv_mul_cancel₀ (show 0 < (n : ℝ) from Nat.cast_pos.mpr hn').ne'] at hs
  have hm (z : X) (hz : z ∉ infrequent T A) :
      (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, f (T^[i] z) ≤ 1 / 4 := by
    simpa only [f, birkhoffAverage, birkhoffSum, smul_eq_mul] using average_compl_le hz n
  linarith [hm x hx, hm y hy]

variable [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]

/-- The exceptional set has measure at most four times the missing mass. -/
theorem measure_infrequent_le (ht : MeasurePreserving T μ μ) (ha : MeasurableSet A) :
    μ (infrequent T A) ≤ 4 * μ Aᶜ := by
  let f := Aᶜ.indicator (fun _ ↦ (1 : ℝ))
  have hi : Integrable f μ := (integrable_const _).indicator ha.compl
  have h := mul_measureReal_lt_birkhoffAverageSup_le_norm μ ht hi (1 / 4)
  have he : (fun x ↦ ‖f x‖) = f := by
    ext x
    simp [f, norm_indicator_eq_indicator_norm]
  rw [he] at h
  unfold f at h
  rw [integral_indicator ha.compl, setIntegral_const, smul_eq_mul, mul_one] at h
  rw [← ENNReal.toReal_le_toReal (measure_ne_top μ _) (by finiteness), ENNReal.toReal_mul]
  norm_num
  change (1 / 4 : ℝ) * (μ (infrequent T A)).toReal ≤ (μ Aᶜ).toReal at h
  linarith

/-- A summable sequence of missing masses gives simultaneous visits on a conull set. -/
theorem exists_conull_shared_visits (ht : MeasurePreserving T μ μ)
    {M : ℕ → Set X} (hm : ∀ k, MeasurableSet (M k))
    (hs : (∑' k, μ (M k)ᶜ) ≠ ∞) :
    ∃ Z : Set X, (∀ᵐ x ∂μ, x ∈ Z) ∧ ∀ x ∈ Z, ∀ y ∈ Z, ∀ᶠ k in atTop,
      ∃ᶠ n in atTop, T^[n] x ∈ M k ∧ T^[n] y ∈ M k := by
  have hsum : (∑' k, μ (infrequent T (M k))) ≠ ∞ := by
    refine ne_of_lt ((tsum_le_tsum (g := fun k ↦ 4 * μ (M k)ᶜ)
      fun k ↦ measure_infrequent_le ht (hm k)).trans_lt ?_)
    rw [ENNReal.tsum_mul_left]
    exact ENNReal.mul_lt_top (by norm_num) hs.lt_top
  refine ⟨{x | ∀ᶠ k in atTop, x ∉ infrequent T (M k)}, ae_eventually_notMem hsum, ?_⟩
  intro x hx y hy
  exact (Filter.Eventually.and hx hy).mono fun _ h ↦ frequently_pair_mem h.1 h.2

end Ratner.Opposite
