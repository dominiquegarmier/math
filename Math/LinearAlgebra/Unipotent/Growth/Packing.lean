module

public import Math.LinearAlgebra.Unipotent.Growth.WordPower
public import Math.LinearAlgebra.Unipotent.Growth.Close

/-!
# Uniform finite covers of word balls

Label a word by its vector of coefficients. For a fixed factor of increase
in the radius the labels stay in a compact set. Sufficiently close labels
then give a quotient in the smaller word ball.
-/

public section

open Filter Set Topology
open scoped Pointwise

namespace Ratner.Growth

variable {U : Type*} [Group U]

section Metric

variable {E : Type*} [PseudoMetricSpace E]

/-- A compact set of labels gives a uniform finite cover whenever close
labels have their quotient in the prescribed set. -/
theorem exists_cover_of_compact_labels {K : Set E} (hK : IsCompact K) {δ : ℝ} (hδ : 0 < δ) :
    ∃ N : ℕ, ∀ (A B : Set U) (f : U → E), MapsTo f A K →
      (∀ x ∈ A, ∀ y ∈ A, dist (f x) (f y) < δ → x⁻¹ * y ∈ B) →
      ∃ s : Finset U, s.card ≤ N ∧ A ⊆ ⋃ x ∈ s, x • B := by
  classical
  obtain ⟨t, ht, he⟩ := Metric.totallyBounded_iff.mp hK.totallyBounded (δ / 2) (by positivity)
  refine ⟨ht.toFinset.card, fun A B f hf hb ↦ ?_⟩
  have ha (z : E) : ∃ x : U, (∃ y ∈ A, dist (f y) z < δ / 2) →
      x ∈ A ∧ dist (f x) z < δ / 2 := by
    by_cases h : ∃ y ∈ A, dist (f y) z < δ / 2
    · obtain ⟨y, hy⟩ := h
      exact ⟨y, fun _ ↦ hy⟩
    · exact ⟨1, fun h' ↦ (h h').elim⟩
  choose x hx using ha
  refine ⟨ht.toFinset.image x, Finset.card_image_le, fun y hy ↦ ?_⟩
  obtain ⟨z, hz, hzy⟩ := mem_iUnion₂.mp (he (hf hy))
  have hd : dist (f y) z < δ / 2 := hzy
  obtain ⟨hxa, hdx⟩ := hx z ⟨y, hy, hd⟩
  apply mem_iUnion₂.mpr
  refine ⟨x z, Finset.mem_image_of_mem x (ht.mem_toFinset.mpr hz), ?_⟩
  apply mem_smul_set_iff_inv_smul_mem.mpr
  apply hb _ hxa _ hy
  exact (dist_triangle_right _ _ z).trans_lt ((add_lt_add hdx hd).trans_eq (add_halves δ))

end Metric

namespace ExpCoordinates

variable [TopologicalSpace U] {R : Type*} [NormedRing R] [NormedAlgebra ℝ R] [Algebra ℚ R]
  (c : ExpCoordinates U R) {B : Set U}

/-- A word whose generators exponentiate into the original neighborhood
takes its value at time `n` in the word ball of radius `length * n`. -/
theorem powerProduct_mem (n : ℕ) {l : List c.lie} (hl : ∀ x ∈ l, c.exp x ∈ B) :
    c.powerProduct n l ∈ B ^ (l.length * n) := by
  induction l with
  | nil => simp [powerProduct]
  | cons x l ih =>
    rw [List.length_cons, Nat.succ_mul, add_comm, pow_add]
    exact Set.mul_mem_mul (Set.pow_mem_pow (hl x (by simp)))
      (ih (fun y hy ↦ hl y (List.mem_cons_of_mem _ hy)))

variable [FiniteDimensional ℝ R]
include c

/-- A fixed change of time converts a coefficient bound into a bound
on the word length at each natural time. -/
theorem exists_small_word (hB : B ∈ 𝓝 1) :
    ∃ k : ℕ, 0 < k ∧ ∃ T : ℝ, ∀ l : List c.lie, CoeffBound (scale T (word l)) 1 →
      ∀ n : ℕ, c.powerProduct n l ∈ B ^ (k * n) := by
  obtain ⟨_, hd⟩ := c.degree
  obtain ⟨k, hk, hb⟩ := exists_bounded_length c.norm_one_le c.nil hd
  obtain ⟨D, _, hc⟩ := hb 1 zero_le_one
  have he : c.exp ⁻¹' B ∈ 𝓝 0 := c.continuous_exp.continuousAt.preimage_mem_nhds
    (by rwa [c.exp_zero])
  obtain ⟨r, hr, hs⟩ := Metric.mem_nhds_iff.mp he
  have ht : ∀ᶠ t : ℝ in 𝓝[≠] 0, ‖t‖ * D < r := by
    have hh := isOpen_lt (show Continuous (fun t : ℝ ↦ ‖t‖ * D) by fun_prop)
      (continuous_const (y := r))
    exact mem_nhdsWithin_of_mem_nhds (hh.mem_nhds (show ‖(0 : ℝ)‖ * D < r by simpa))
  obtain ⟨t, ht, hne⟩ := (ht.and
    (show ∀ᶠ t : ℝ in 𝓝[≠] 0, t ≠ 0 from self_mem_nhdsWithin)).exists
  refine ⟨k, hk, t⁻¹, fun l hl n ↦ ?_⟩
  rw [scale_word c.nil] at hl
  obtain ⟨b, hbk, hbd, hbl⟩ := hc _ hl
  let m := b.map (fun x ↦ t • x)
  have hm : word m = word l := by
    unfold m
    rw [← scale_word c.nil, hbl, ← scale_word c.nil]
    simpa only [inv_inv] using scale_inv_scale t⁻¹ (inv_ne_zero hne) (word l)
  rw [← c.powerProduct_eq_of_word_eq hm n, ← show m.length = k by simp [m, hbk]]
  apply c.powerProduct_mem
  intro x hx
  apply hs
  rw [Metric.mem_ball, dist_zero_right]
  exact (hbd.smul t x hx).trans_lt ht

/-- A fixed enlargement of each large word ball is covered by a
uniformly bounded number of left translates of the original ball. -/
theorem exists_cover_pow_mul (hB : IsCompact B) (hB₁ : B ∈ 𝓝 1) :
    ∃ k : ℕ, 0 < k ∧ ∀ m : ℕ, ∃ N : ℕ, ∀ n : ℕ, 0 < n →
      ∃ s : Finset U, s.card ≤ N ∧ B ^ (m * n) ⊆ ⋃ x ∈ s, x • B ^ (k * n) := by
  obtain ⟨k, hk, T, hT⟩ := c.exists_small_word hB₁
  obtain ⟨M, _, hM⟩ := c.exists_coeffBound_of_isCompact hB
  obtain ⟨d, hd⟩ := c.degree
  refine ⟨k, hk, fun m ↦ ?_⟩
  obtain ⟨δ, hδ, hclose⟩ := exists_dist_coeffVec c.norm_one_le c.nil hd (m * M) T
  obtain ⟨N, hN⟩ := exists_cover_of_compact_labels (U := U)
    (isCompact_closedBall (0 : Fin d → R) ((max 1 (m * M)) ^ d)) hδ
  refine ⟨N, fun n hn ↦ ?_⟩
  choose! l he hl hi using hM m n hn
  refine hN _ _ (fun u ↦ coeffVec d (word (l u))) ?_ ?_
  · intro u hu
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (hl u hu).norm_coeffVec d
  · intro x hx y hy hxy
    have h := hT _ (hclose _ _ (hi x hx) hxy) n
    rwa [c.powerProduct_append, c.powerProduct_reverseNeg, he x hx, he y hy] at h

end ExpCoordinates

variable [TopologicalSpace U] [IsTopologicalGroup U] {B : Set U}

/-- A word ball of a compact set is compact. -/
theorem isCompact_pow (hB : IsCompact B) (n : ℕ) : IsCompact (B ^ n) := by
  induction n with
  | zero =>
    rw [pow_zero]
    exact isCompact_singleton
  | succ n ih =>
    rw [pow_succ]
    exact ih.mul hB

namespace ExpCoordinates

variable {R : Type*} [NormedRing R] [NormedAlgebra ℝ R] [Algebra ℚ R]
  [FiniteDimensional ℝ R] (c : ExpCoordinates U R)

include c in
/-- Cover an enlarged ball by uniformly many translates of the original
ball, including radii smaller than the number of factors in the bounded
word representation. -/
theorem exists_cover_pow (hB : IsCompact B) (hB₁ : B ∈ 𝓝 1) (a : ℕ) :
    ∃ N : ℕ, ∀ n : ℕ, 0 < n →
      ∃ s : Finset U, s.card ≤ N ∧ B ^ (a * n) ⊆ ⋃ x ∈ s, x • B ^ n := by
  obtain ⟨k, hk, h⟩ := c.exists_cover_pow_mul hB hB₁
  obtain ⟨N, hN⟩ := h (a * (k * 2))
  obtain ⟨t, ht⟩ := (isCompact_pow hB (a * k)).elim_finite_subcover
    (fun x : U ↦ x • interior B) (fun x ↦ isOpen_interior.smul x) (by
      intro y _
      exact mem_iUnion.mpr ⟨y, mem_smul_set.mpr
        ⟨1, mem_interior_iff_mem_nhds.mpr hB₁, mul_one y⟩⟩)
  have h1 : 1 ∈ B := mem_of_mem_nhds hB₁
  refine ⟨max N t.card, fun n hn ↦ ?_⟩
  rcases le_total n k with hnk | hkn
  · refine ⟨t, le_max_right _ _, ?_⟩
    apply (Set.pow_subset_pow_right h1 (Nat.mul_le_mul_left a hnk)).trans
    exact ht.trans (iUnion₂_mono fun _ _ ↦
      smul_set_mono (interior_subset.trans (Set.subset_pow h1 hn.ne')))
  have hd := Nat.div_pos hkn hk
  obtain ⟨s, hs, hs'⟩ := hN (n / k) hd
  have he : n ≤ k * 2 * (n / k) := by
    rw [mul_assoc]
    exact (Nat.lt_mul_div_succ n hk).le.trans (Nat.mul_le_mul_left k (by omega))
  refine ⟨s, le_max_of_le_left hs, ?_⟩
  rw [mul_assoc a] at hs'
  exact (Set.pow_subset_pow_right h1 (Nat.mul_le_mul_left a he)).trans
    (hs'.trans (iUnion₂_mono fun _ _ ↦ smul_set_mono
      (Set.pow_subset_pow_right h1 (Nat.mul_div_le n k))))

end ExpCoordinates

end Ratner.Growth
