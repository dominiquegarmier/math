module

public import Math.LinearAlgebra.Unipotent.WordPaths
public import Math.Analysis.Polynomial.Compactness
public import Math.Topology.Algebra.Group.WordLength

/-!
# Polynomial interpolation on word balls

Join the identity to a word of length `n` by a polynomial path sampled
at the natural numbers up to `n`. A bound on the samples on a large
word ball gives a uniform oscillation estimate on a smaller word ball.
-/

@[expose] public section

open Filter Set
open scoped Topology Pointwise

namespace Ratner

variable {G J : Type*} [Group G] {U : Subgroup G} {B : Set U} {q : G → J → ℝ}

/-- A word can be reached at time `n` by a path whose samples at time
`j` have length at most `c * j`. Only the coordinates need to be polynomial. -/
def WordInterpolation (B : Set U) (q : G → J → ℝ) (c d : ℕ) : Prop :=
  ∀ n : ℕ, 0 < n → ∀ u ∈ B ^ n, ∀ g : G, ∃ P : ℝ → J → ℝ,
    IsPolynomialPath d P ∧ P 0 = q g ∧ P n = q (u.val * g) ∧
    ∀ j : ℕ, ∃ w ∈ B ^ (c * j), P j = q (w.val * g)

variable [TopologicalSpace G] [IsTopologicalGroup G] [ConnectedSpace U]

theorem PolynomialWordPaths.exists_wordInterpolation
    (h : PolynomialWordPaths U q) (hB : B ∈ 𝓝 1)
    (hf : ∃ k : ℕ, 0 < k ∧ ∃ C : Set U, IsCompact C ∧
      ∀ n : ℕ, 0 < n → ∀ u ∈ B ^ n, ∃ x : Fin k → U, (∀ i, x i ∈ C) ∧
        (List.ofFn (fun i ↦ x i ^ n)).prod = u) :
    ∃ c d : ℕ, 0 < c ∧ WordInterpolation B q c d := by
  obtain ⟨k, hk, C, hc, hf⟩ := hf
  obtain ⟨p, hp, hs⟩ := exists_subset_pow hB hc
  obtain ⟨d, hd⟩ := h k
  refine ⟨k * p, d, Nat.mul_pos hk hp, fun n hn u hu g ↦ ?_⟩
  obtain ⟨x, hx, he⟩ := hf n hn u hu
  obtain ⟨P, hP, hval⟩ := hd x g
  refine ⟨P, hP, ?_, by rw [hval, he], fun j ↦ ?_⟩
  · have he' : (List.ofFn fun _ : Fin k ↦ (1 : U)).prod = 1 :=
      List.prod_eq_one (by simp)
    simpa [he'] using hval 0
  · exact ⟨_, prod_ofFn_pow_mem_pow (x := x) (fun i ↦ hs (hx i)) j, hval j⟩

variable [Fintype J] {c d : ℕ}

omit [TopologicalSpace G] [IsTopologicalGroup G] [ConnectedSpace U] in
/-- Uniform small oscillation on the inner ball at every scale. -/
theorem WordInterpolation.exists_oscillation_bound
    (h : WordInterpolation B q c d) (h1 : 1 ∈ B)
    {K : Set (J → ℝ)} (hk : IsCompact K) {ε : ℝ} (hε : 0 < ε) :
    ∃ L : ℕ, 0 < L ∧ ∀ n : ℕ, 0 < n → ∀ g : G,
      (∀ v ∈ B ^ (L * n), q (v.val * g) ∈ K) → ∀ u ∈ B ^ n, dist (q (u.val * g)) (q g) < ε := by
  obtain ⟨N, hn, hN⟩ := IsPolynomialPath.exists_inv_scale d hk hε
  refine ⟨c * N * d + 1, Nat.succ_pos _, fun n hpos g hg u hu ↦ ?_⟩
  obtain ⟨P, hp, h0, he, hj⟩ := h n hpos u hu g
  have hs (j : ℕ) (hj' : j ≤ d) : P (((n * N : ℕ) : ℝ) * j) ∈ K := by
    rw [← Nat.cast_mul]
    obtain ⟨v, hv, hval⟩ := hj (n * N * j)
    rw [hval]
    apply hg
    apply pow_subset_pow_right h1 _ hv
    calc
      c * (n * N * j) = c * N * j * n := by ac_rfl
      _ ≤ (c * N * d + 1) * n := Nat.mul_le_mul_right _
        (Nat.le_succ_of_le (Nat.mul_le_mul_left _ hj'))
  have hdist := hN _ (hp.rescale (n * N : ℕ)) hs
  simpa only [Nat.cast_mul, mul_assoc, mul_inv_cancel₀ ((Nat.cast_ne_zero (R := ℝ)).mpr hn.ne'),
    mul_one, mul_zero, h0, he] using hdist

end Ratner
