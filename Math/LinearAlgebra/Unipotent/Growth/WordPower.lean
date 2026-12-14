module

public import Math.LinearAlgebra.Unipotent.Growth.Chart
public import Mathlib.Algebra.Group.Pointwise.Set.BigOperators

/-!
# Evaluating words at a natural time

A product of exponential paths evaluated at time `n` is the product of
the `n`-th powers of their time-one values. Rescale the generators to
associate a polynomial word with each point of a word ball.
-/

public section

open Set Topology
open scoped Pointwise Polynomial

namespace Ratner.Growth.ExpCoordinates

variable {U R : Type*} [Group U] [TopologicalSpace U]
  [NormedRing R] [NormedAlgebra ℝ R] [Algebra ℚ R]
  (c : ExpCoordinates U R)

@[simp] theorem exp_zero : c.exp 0 = 1 := by
  apply c.injective
  rw [c.rep_exp, map_one]
  exact IsNilpotent.exp_zero

/-- An exponential at a natural multiple of a generator equals the
corresponding power of the exponential. -/
theorem exp_natCast_smul (x : c.lie) (n : ℕ) : c.exp ((n : ℝ) • x) = (c.exp x) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ← ih, Nat.cast_succ, add_smul, one_smul]
    apply c.injective
    rw [c.rep_exp, map_mul, c.rep_exp, c.rep_exp, Submodule.coe_add,
      Submodule.coe_smul_of_tower]
    exact IsNilpotent.exp_add_of_commute ((Commute.refl x.val).smul_left _)
      ((c.nil _ x.property).smul _) (c.nil _ x.property)

/-- Evaluate each factor at time `n` and multiply in list order. -/
@[expose] noncomputable def powerProduct (n : ℕ) (l : List c.lie) : U :=
  (l.map fun x ↦ c.exp x ^ n).prod

theorem rep_powerProduct (n : ℕ) (l : List c.lie) :
    c.rep (c.powerProduct n l) = atTime n (word l) := by
  induction l with
  | nil => simp [powerProduct]
  | cons x l ih =>
    change c.rep ((c.exp x) ^ n * c.powerProduct n l) = _
    rw [word_cons, map_mul, ih, ← c.exp_natCast_smul, c.rep_exp, map_mul,
      atTime_expPath (c.nil _ x.property)]
    rfl

theorem powerProduct_eq_of_word_eq {l m : List c.lie} (he : word l = word m) (n : ℕ) :
    c.powerProduct n l = c.powerProduct n m := by
  apply c.injective
  rw [c.rep_powerProduct, c.rep_powerProduct, he]

theorem powerProduct_append (n : ℕ) (l m : List c.lie) :
    c.powerProduct n (l ++ m) = c.powerProduct n l * c.powerProduct n m := by
  simp [powerProduct]

theorem powerProduct_reverseNeg (n : ℕ) (l : List c.lie) :
    c.powerProduct n (reverseNeg l) = (c.powerProduct n l)⁻¹ := by
  apply eq_inv_of_mul_eq_one_right
  apply c.injective
  rw [map_mul, c.rep_powerProduct, c.rep_powerProduct, ← map_mul,
    word_mul_reverseNeg c.nil, map_one, map_one]

private theorem exists_powerProduct_of_mem_pow {B : Set U} {M : ℝ}
    (hM : ∀ u ∈ B, ‖c.log u‖ ≤ M) {n : ℕ} (hn : 0 < n) {m : ℕ} {u : U}
    (hu : u ∈ B ^ m) :
    ∃ l : List c.lie, l.length = m ∧ WordBound l ((n : ℝ)⁻¹ * M) ∧ c.powerProduct n l = u := by
  induction m generalizing u with
  | zero =>
    rw [pow_zero, mem_one] at hu
    exact ⟨[], rfl, by simp [WordBound], by simp [powerProduct, hu]⟩
  | succ m ih =>
    rw [pow_succ'] at hu
    obtain ⟨v, hv, w, hw, rfl⟩ := hu
    obtain ⟨l, hl, hb, he⟩ := ih hw
    refine ⟨(n : ℝ)⁻¹ • c.log v :: l, by rw [List.length_cons, hl], ?_, ?_⟩
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · change ‖(n : ℝ)⁻¹ • c.log v‖ ≤ _
        rw [norm_smul, Real.norm_of_nonneg (by positivity)]
        exact mul_le_mul_of_nonneg_left (hM v hv) (by positivity)
      · exact hb _ hx
    · change (c.exp ((n : ℝ)⁻¹ • c.log v)) ^ n * c.powerProduct n l = v * w
      rw [← c.exp_natCast_smul, smul_inv_smul₀ (Nat.cast_ne_zero.mpr hn.ne'), c.exp_log, he]

/-- The elements of `B ^ (m * n)` admit word representatives at time `n`
with bounds independent of `n`, also for the inverse word. -/
theorem exists_coeffBound_of_isCompact {B : Set U} (hB : IsCompact B) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (m n : ℕ), 0 < n → ∀ u ∈ B ^ (m * n),
      ∃ l : List c.lie, c.powerProduct n l = u ∧
        CoeffBound (word l) (m * M) ∧ CoeffBound (word (reverseNeg l)) (m * M) := by
  obtain ⟨M, hM⟩ := hB.exists_bound_of_continuousOn c.continuous_log.continuousOn
  refine ⟨max M 0, le_max_right _ _, fun m n hn u hu ↦ ?_⟩
  obtain ⟨l, hl, hb, he⟩ := c.exists_powerProduct_of_mem_pow
    (B := B) (M := max M 0) (fun u hu ↦ le_max_of_le_left (hM u hu)) hn hu
  have hs : ((m * n : ℕ) : ℝ) * ((n : ℝ)⁻¹ * max M 0) = m * max M 0 := by
    rw [Nat.cast_mul, mul_assoc, mul_inv_cancel_left₀ (Nat.cast_ne_zero.mpr hn.ne')]
  refine ⟨l, he, ?_, ?_⟩
  · simpa only [hl, hs] using hb.coeffBound c.norm_one_le c.nil
  · simpa only [reverseNeg_length, hl, hs] using hb.reverseNeg.coeffBound c.norm_one_le c.nil

include c in
/-- The number of powers required is uniform over all compact sets.
The compact set of bases can depend on the original compact set. -/
theorem exists_power_factors [FiniteDimensional ℝ R] :
    ∃ k : ℕ, 0 < k ∧ ∀ B : Set U, IsCompact B → ∃ C : Set U, IsCompact C ∧
      ∀ n : ℕ, 0 < n → ∀ g ∈ B ^ n, ∃ x : Fin k → U, (∀ i, x i ∈ C) ∧
        (List.ofFn (fun i ↦ x i ^ n)).prod = g := by
  obtain ⟨_, hd⟩ := c.degree
  obtain ⟨k, hk, hb⟩ := exists_bounded_length c.norm_one_le c.nil hd
  refine ⟨k, hk, fun B hB ↦ ?_⟩
  obtain ⟨M, hM, h⟩ := c.exists_coeffBound_of_isCompact hB
  obtain ⟨D, _, hc⟩ := hb M hM
  refine ⟨c.exp '' Metric.closedBall 0 D,
    (isCompact_closedBall _ _).image c.continuous_exp, fun n hn g hg ↦ ?_⟩
  obtain ⟨l, he, hl, _⟩ := h 1 n hn g (by rwa [one_mul])
  rw [Nat.cast_one, one_mul] at hl
  obtain ⟨b, hb, hb', hbl⟩ := hc l hl
  subst k
  refine ⟨fun i ↦ c.exp (b.get i), fun i ↦ ⟨b.get i, ?_, rfl⟩, ?_⟩
  · rw [Metric.mem_closedBall, dist_zero_right]
    exact hb' _ (List.get_mem b i)
  · change (List.ofFn ((fun x ↦ c.exp x ^ n) ∘ b.get)).prod = g
    rw [← List.map_ofFn, List.ofFn_get]
    exact (c.powerProduct_eq_of_word_eq hbl n).trans he

end Ratner.Growth.ExpCoordinates

namespace Ratner

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {G : Type*} [Group G] [TopologicalSpace G]
  {ρ : G →* Matrix.GeneralLinearGroup ι ℝ} {U : Subgroup G}

open scoped Matrix.Norms.Operator in
/-- Every element of the `n`-th word ball of a compact set in a closed
connected unipotent subgroup is an ordered product of a fixed number
of `n`-th powers of elements of a second compact set. -/
theorem exists_compact_power_factors [ConnectedSpace U] (hρ : IsClosedEmbedding ρ)
    (hU : IsClosed (U : Set G)) (hn : ∀ u ∈ U, IsNilpotent ((ρ u).val - 1))
    {B : Set U} (hB : IsCompact B) :
    ∃ k : ℕ, 0 < k ∧ ∃ C : Set U, IsCompact C ∧
      ∀ n : ℕ, 0 < n → ∀ g ∈ B ^ n, ∃ x : Fin k → U, (∀ i, x i ∈ C) ∧
        (List.ofFn (fun i ↦ x i ^ n)).prod = g := by
  obtain ⟨c⟩ := Growth.nonempty_expCoordinates hρ hU hn
  obtain ⟨k, hk, hf⟩ := c.exists_power_factors
  exact ⟨k, hk, hf B hB⟩

end Ratner
