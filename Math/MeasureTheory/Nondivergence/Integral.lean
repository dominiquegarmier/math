module

public import Math.MeasureTheory.Nondivergence.Height

/-!
# Quantitative nondivergence for the integer lattice

For each nonzero rational subspace, its height must reach a fixed lower
bound somewhere on the interval. This excludes uniformly short vectors
except on a prescribed small fraction of the interval.

The assertion also applies to paths through the identity, where the
integer minors give the required lower bound in every dimension.
-/

public section

open Set MeasureTheory
open scoped ENNReal

namespace Ratner.Lattice

variable {ι : Type*} [Fintype ι] {T : (ι → ℝ) →ₗ[ℝ] (ι → ℝ)}
  {ε δ ρ : ℝ}

/-- At a marked time each nonzero integer vector has an image of controlled
length. Otherwise its line would extend a flag at too small a height. -/
theorem norm_ge_of_marked (hδρ : δ ≤ ρ) (hρ : ρ ≤ 1)
    {F : Submodule ℝ (ι → ℝ) → ℝ → ℝ} {t : ℝ}
    (h : IsMarked (rationalSubspaces ι) F δ ρ t)
    (he : ∀ W, F W t = height T W)
    {x : ι → ℝ} (hx : IsIntegralVector x) (hne : x ≠ 0) :
    δ / (Fintype.card ι + 1 : ℝ) ≤ ‖T x‖ := by
  by_contra! hsmall
  have hm := (lt_div_iff₀ (by positivity)).mp hsmall
  have hh : ‖T x‖ < δ :=
    lt_of_le_of_lt (le_mul_of_one_le_right (norm_nonneg _) (by simp)) hm
  have hs : F (ℝ ∙ x) t < δ := by rw [he]; exact (height_line_le T hx hne).trans_lt hh
  apply h.not_lt_of_sup hδρ (IsIntegralFrame.singleton hx hne).mem hs
  intro W hW hF hn
  obtain ⟨hu, hub⟩ := height_sup_line_le T hW hx hn
  refine ⟨hu, ?_⟩
  rw [he]
  apply hub.trans_lt
  apply lt_of_le_of_lt _ hm
  rw [mul_comm ‖T x‖ (Fintype.card ι + 1 : ℝ)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact mul_le_of_le_one_right (norm_nonneg _) (by rw [← he]; exact hF.2.trans hρ)

/-- A uniform estimate for any polynomial path of linear maps. A different
time may witness the lower bound for each rational subspace. -/
theorem exists_bound_of_heights (ι : Type*) [Fintype ι] (d : ℕ)
    (hε : 0 < ε) (hρ : 0 < ρ) (hρ' : ρ ≤ 1) :
    ∃ α : ℝ, 0 < α ∧ ∀ (Q : ℝ → (ι → ℝ) →ₗ[ℝ] (ι → ℝ)),
      (∀ x, IsPolynomialPath d (fun t ↦ Q t x)) → ∀ {a b : ℝ}, a < b →
      (∀ W ∈ rationalSubspaces ι, ∃ t ∈ Icc a b, ρ ≤ height (Q t) W) →
      volume {t ∈ Icc a b | ∃ x : ι → ℝ, IsIntegralVector x ∧ x ≠ 0 ∧ ‖Q t x‖ < α} ≤
        ENNReal.ofReal (ε * (b - a)) := by
  obtain ⟨δ, hδ, hh⟩ := exists_polynomial_unmarked_bound (Fintype.card ι)
    (Fintype.card ι * d) hε hρ
  have hd := hδ.1
  refine ⟨δ / (Fintype.card ι + 1 : ℝ), by positivity, ?_⟩
  intro Q hQ a b hab hreach
  let F := fun W t ↦ height (Q t) W
  apply (measure_mono _).trans (hh (rationalSubspaces ι) F hasFlagBound_rationalSubspaces
    (fun _ hW ↦ isPolynomialNorm_height hQ hW) hab hreach)
  rintro t ⟨ht, x, hx, hne, hs⟩
  exact ⟨ht, fun hm ↦ hs.not_ge (norm_ge_of_marked (T := Q t) hδ.2.le hρ' hm
    (fun _ ↦ rfl) hx hne)⟩

/-- For polynomial paths through the identity, a single threshold works
for the given dimension, degree bound and fraction. -/
theorem exists_integral_bound (ι : Type*) [Fintype ι] (d : ℕ) (hε : 0 < ε) :
    ∃ α : ℝ, 0 < α ∧ ∀ (Q : ℝ → (ι → ℝ) →ₗ[ℝ] (ι → ℝ)),
      (∀ x, IsPolynomialPath d (fun t ↦ Q t x)) → ∀ {a b : ℝ}, a < b →
      (∃ t ∈ Icc a b, Q t = LinearMap.id) →
      volume {t ∈ Icc a b | ∃ x : ι → ℝ, IsIntegralVector x ∧ x ≠ 0 ∧ ‖Q t x‖ < α} ≤
        ENNReal.ofReal (ε * (b - a)) := by
  obtain ⟨α, hα, hh⟩ := exists_bound_of_heights ι d hε zero_lt_one le_rfl
  refine ⟨α, hα, ?_⟩
  rintro Q hQ a b hab ⟨t, ht, he⟩
  apply hh Q hQ hab
  intro W hW
  exact ⟨t, ht, by rw [he]; exact one_le_height_id hW⟩

end Ratner.Lattice
