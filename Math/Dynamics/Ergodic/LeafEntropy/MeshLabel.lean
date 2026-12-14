module

public import Math.Dynamics.Ergodic.LeafEntropy.CodeEntropy
public import Math.Dynamics.Ergodic.LeafEntropy.MeshShift
import Mathlib.MeasureTheory.Function.Floor

/-!
# Finite labels at each mesh depth

At depth `n`, record the integer part of each shifted coordinate multiplied
by `q^n`. Points with equal labels have close coordinates. Away from the
grid boundaries, small perturbations preserve all coordinates of the label.
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace Ratner.LeafEntropy

variable {q : ℕ} (hq : 1 < q)

include hq in
theorem floor_scaled_lt {x t : ℝ} (hx : x ∈ Icc (0 : ℝ) 1)
    (ht : t ∈ Ioo (0 : ℝ) 1) (n : ℕ) :
    ⌊(x + t) * (q : ℝ) ^ n⌋₊ < q ^ (n + 1) := by
  have hpos := add_nonneg hx.1 ht.1.le
  rw [Nat.floor_lt (mul_nonneg hpos (by positivity)), Nat.cast_pow, pow_succ']
  have h2 : (2 : ℝ) ≤ q := by exact_mod_cast (show 2 ≤ q from hq)
  exact mul_lt_mul_of_pos_right (by linarith [hx.2, ht.2]) (by positivity)

include hq in
/-- Equal grid cells force close coordinates. -/
theorem abs_sub_lt_of_floor_eq {x y t : ℝ} (hx : x ∈ Icc (0 : ℝ) 1)
    (hy : y ∈ Icc (0 : ℝ) 1) (ht : t ∈ Ioo (0 : ℝ) 1) {n : ℕ}
    (h : ⌊(y + t) * (q : ℝ) ^ n⌋₊ = ⌊(x + t) * (q : ℝ) ^ n⌋₊) :
    |y - x| < ((q : ℝ) ^ n)⁻¹ := by
  have hp : 0 < (q : ℝ) ^ n := by positivity
  have hxl := Nat.floor_le (mul_nonneg (add_nonneg hx.1 ht.1.le) hp.le)
  have hxu := Nat.lt_floor_add_one ((x + t) * (q : ℝ) ^ n)
  have hyl := Nat.floor_le (mul_nonneg (add_nonneg hy.1 ht.1.le) hp.le)
  have hyu := Nat.lt_floor_add_one ((y + t) * (q : ℝ) ^ n)
  rw [h] at hyl hyu
  rw [← one_div, lt_div_iff₀ hp, ← abs_of_pos hp, ← abs_mul, abs_lt]
  constructor <;> linarith

include hq in
/-- A point farther from the grid than its perturbation stays in its cell. -/
theorem floor_eq_of_mesh_margin {x y t r : ℝ} (hx : x ∈ Icc (0 : ℝ) 1)
    (hy : y ∈ Icc (0 : ℝ) 1) (ht : t ∈ Ioo (0 : ℝ) 1) {n : ℕ}
    (h : ∀ i : Fin (q ^ (n + 2)), r ≤ |x + t - i.val / (q : ℝ) ^ n|)
    (hxy : |y - x| < r) :
    ⌊(y + t) * (q : ℝ) ^ n⌋₊ = ⌊(x + t) * (q : ℝ) ^ n⌋₊ := by
  have hp : 0 < (q : ℝ) ^ n := by positivity
  let m := ⌊(x + t) * (q : ℝ) ^ n⌋₊
  have hm : m + 1 < q ^ (n + 2) :=
    lt_of_le_of_lt (floor_scaled_lt hq hx ht n)
      (pow_lt_pow_right₀ hq (Nat.lt_succ_self _))
  have h₁ : (m : ℝ) / (q : ℝ) ^ n ≤ x + t :=
    (div_le_iff₀ hp).mpr (Nat.floor_le (mul_nonneg (add_nonneg hx.1 ht.1.le) hp.le))
  have h₂ : x + t < ((m : ℝ) + 1) / (q : ℝ) ^ n :=
    (lt_div_iff₀ hp).mpr (Nat.lt_floor_add_one _)
  have h₃ : r ≤ |x + t - m / (q : ℝ) ^ n| := h ⟨m, by omega⟩
  have h₄ : r ≤ |x + t - ((m : ℝ) + 1) / (q : ℝ) ^ n| := by
    simpa only [Nat.cast_add, Nat.cast_one] using h ⟨m + 1, hm⟩
  rw [abs_of_nonneg (sub_nonneg.mpr h₁)] at h₃
  rw [abs_of_neg (sub_neg.mpr h₂)] at h₄
  rw [Nat.floor_eq_iff (mul_nonneg (add_nonneg hy.1 ht.1.le) hp.le),
    ← div_le_iff₀ hp, ← lt_div_iff₀ hp]
  rw [abs_lt] at hxy
  exact ⟨by change (m : ℝ) / _ ≤ _; linarith, by change _ < ((m : ℝ) + 1) / _; linarith⟩

/-- At depth `n` there are at most `q^(n+1)` cells per coordinate. -/
abbrev MeshLabel (q : ℕ) (ι : Type*) := Σ n : ℕ, ι → Fin (q ^ (n + 1))

variable {X ι : Type*} {f : ι → X → ℝ} {t : ι → ℝ}
  (hf : ∀ i x, f i x ∈ Icc (0 : ℝ) 1) (ht : ∀ i, t i ∈ Ioo (0 : ℝ) 1)
  (d : X → ℕ)

/-- The shifted grid observation with variable depth. -/
noncomputable def meshLabel (x : X) : MeshLabel q ι :=
  ⟨d x, fun i ↦ ⟨_, floor_scaled_lt hq (hf i x) (ht i) (d x)⟩⟩

private theorem meshLabel_ext {y x : MeshLabel q ι} (he : y.1 = x.1)
    (h : ∀ i, (y.2 i).val = (x.2 i).val) : y = x := by
  obtain ⟨ny, cy⟩ := y
  obtain ⟨nx, cx⟩ := x
  change ny = nx at he
  subst ny
  have : cy = cx := funext fun i ↦ Fin.ext (h i)
  rw [this]

/-- A mesh label records the depth and the integer coordinate codes. -/
theorem meshLabel_eq_iff {x y : X} :
    meshLabel hq hf ht d y = meshLabel hq hf ht d x ↔ d y = d x ∧
      ∀ i, ⌊(f i y + t i) * (q : ℝ) ^ d x⌋₊ = ⌊(f i x + t i) * (q : ℝ) ^ d x⌋₊ := by
  constructor
  · intro h
    have he : d y = d x := congrArg Sigma.fst h
    refine ⟨he, fun i ↦ ?_⟩
    have hv := congrArg (fun p : MeshLabel q ι ↦ (p.2 i).val) h
    simp only [meshLabel, he] at hv
    exact hv
  · rintro ⟨he, h⟩
    refine meshLabel_ext he fun i ↦ ?_
    simpa only [meshLabel, he] using h i

variable [MeasurableSpace X] [Finite ι]

omit [MeasurableSpace X] in
theorem discreteMeasurableSpace_meshLabel (q : ℕ) (ι : Type*) [Finite ι] :
    DiscreteMeasurableSpace (MeshLabel q ι) := by
  constructor
  intro s
  apply MeasurableSpace.measurableSet_iInf.mpr
  intro n
  change MeasurableSet ((Sigma.mk n) ⁻¹' s)
  exact .of_discrete

/-- The variable mesh is measurable even across changes of depth. -/
theorem measurable_meshLabel (hm : ∀ i, Measurable (f i)) (hd : Measurable d) :
    Measurable (meshLabel hq hf ht d) := by
  apply measurable_to_countable'
  rintro ⟨n, z⟩
  have he : meshLabel hq hf ht d ⁻¹' {⟨n, z⟩} =
      {x | d x = n} ∩ ⋂ i, {x | ⌊(f i x + t i) * (q : ℝ) ^ n⌋₊ = (z i).val} := by
    ext x
    rw [mem_preimage, mem_singleton_iff, mem_inter_iff, mem_ofPred_eq, mem_iInter]
    constructor
    · intro h
      have he : d x = n := congrArg Sigma.fst h
      refine ⟨he, fun i ↦ ?_⟩
      have hv := congrArg (fun p : MeshLabel q ι ↦ (p.2 i).val) h
      simp only [meshLabel, he] at hv
      exact hv
    · rintro ⟨he, h⟩
      refine meshLabel_ext he fun i ↦ ?_
      simpa only [meshLabel, he, mem_ofPred_eq] using h i
  rw [he]
  exact (measurableSet_eq_fun hd measurable_const).inter
    (MeasurableSet.iInter fun i ↦ measurableSet_eq_fun
      (((hm i).add measurable_const).mul measurable_const).nat_floor measurable_const)

/-- Integrability of the depth gives finite entropy for the mesh. -/
theorem countablePartitionEntropy_meshLabel_ne_top {μ : Measure X} [IsProbabilityMeasure μ]
    (hm : ∀ i, Measurable (f i)) (hd : Measurable d)
    (hfin : (∫⁻ x, (d x : ℝ≥0∞) ∂μ) ≠ ∞) :
    TauCeti.countablePartitionEntropy μ (meshLabel hq hf ht d) ≠ ∞ := by
  classical
  let := Fintype.ofFinite ι
  have := discreteMeasurableSpace_meshLabel q ι
  apply countablePartitionEntropy_ne_top_of_depth (d := q ^ Fintype.card ι)
    (by positivity) _ (measurable_meshLabel hq hf ht d hm hd) hfin
  intro n
  rw [Fintype.card_fun, Fintype.card_fin, ← pow_mul, ← pow_mul, Nat.mul_comm]

end Ratner.LeafEntropy
