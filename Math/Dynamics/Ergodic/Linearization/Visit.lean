module

public import Math.Dynamics.Ergodic.Linearization.TranslatedFrame

/-!
# Polynomial estimates for visits to a singular set

At a visit at least one path is small. Every path of size at most
one there has size below the small threshold. A visit is therefore
unmarked for the poset with only equality as its order.
-/

@[expose] public section

open Set MeasureTheory
open scoped ENNReal

namespace Ratner

variable {d k : ℕ} {ε : ℝ} {f g : ℝ → ℝ}

/-- The maximum of two polynomial norms is a polynomial norm
with the same degree bound. -/
theorem IsPolynomialNorm.max (hf : IsPolynomialNorm d f) (hg : IsPolynomialNorm d g) :
    IsPolynomialNorm d (fun t ↦ max (f t) (g t)) := by
  refine ⟨hf.continuous.max hg.continuous, fun t ↦ ?_⟩
  rcases le_total (f t) (g t) with h | h
  · obtain ⟨p, hp, he, hb⟩ := hg.exists_polynomial t
    exact ⟨p, hp, he.trans (max_eq_right h).symm, fun u ↦ (hb u).trans (le_max_right ..)⟩
  obtain ⟨p, hp, he, hb⟩ := hf.exists_polynomial t
  exact ⟨p, hp, he.trans (max_eq_left h).symm, fun u ↦ (hb u).trans (le_max_left ..)⟩

/-- A common scale controls all sets of times at which the smallest
polynomial norms are separated from size one. -/
theorem exists_polynomial_visit_bound_of_witness (d : ℕ) (hε : 0 < ε) :
    ∃ δ ∈ Ioo (0 : ℝ) 1, ∀ {J : Type*} (F : J → ℝ → ℝ),
      (∀ j, IsPolynomialNorm d (F j)) →
      ∀ (E : Set ℝ),
      (∀ t ∈ E, ∃ j, F j t < δ) →
      (∀ t ∈ E, ∀ j, F j t ≤ 1 → F j t < δ) →
      ∀ T : ℝ, 0 < T → (∀ j, ∃ t ∈ Icc 0 T, 1 ≤ F j t) →
        volume (Icc 0 T ∩ E) ≤ ENNReal.ofReal (ε * T) := by
  obtain ⟨δ, hδ, h⟩ := exists_polynomial_unmarked_bound 1 d hε one_pos
  refine ⟨δ, hδ, ?_⟩
  intro J F hf E he hs T ht h₀
  let : Preorder J := { le := Eq, le_refl := fun _ ↦ rfl, le_trans := fun _ _ _ ↦ Eq.trans }
  have hk : HasFlagBound (univ : Set J) 1 := by
    intro C _ hc
    refine Finset.card_le_one.mpr ?_
    intro a ha b hb
    by_contra hne
    exact (hc ha hb hne).elim hne (fun h ↦ hne (Eq.symm h))
  have hb := h univ F hk (fun i _ ↦ hf i) ht
    (fun i _ ↦ h₀ i)
  rw [sub_zero] at hb
  refine (measure_mono ?_).trans hb
  rintro t ⟨ht, he'⟩
  refine ⟨ht, ?_⟩
  rintro ⟨C, _, _, hc, hl⟩
  have hn (j) : j ∉ C := fun hj ↦ (hs t he' j (hc j hj).2).not_ge (hc j hj).1
  obtain ⟨j, hj⟩ := he t he'
  exact (hj.trans hδ.2).not_ge (hl j (mem_univ _) (hn j) fun i hi ↦ (hn i hi).elim)

/-- A bound at the starting point suffices for all positive times. -/
theorem exists_polynomial_visit_bound (d : ℕ) (hε : 0 < ε) :
    ∃ δ ∈ Ioo (0 : ℝ) 1, ∀ {J : Type*} (F : J → ℝ → ℝ),
      (∀ j, IsPolynomialNorm d (F j)) →
      (∀ j, 1 ≤ F j 0) → ∀ (E : Set ℝ),
      (∀ t ∈ E, ∃ j, F j t < δ) →
      (∀ t ∈ E, ∀ j, F j t ≤ 1 → F j t < δ) →
      ∀ T : ℝ, 0 < T →
        volume (Icc 0 T ∩ E) ≤ ENNReal.ofReal (ε * T) := by
  obtain ⟨δ, hδ, h⟩ := exists_polynomial_visit_bound_of_witness d hε
  exact ⟨δ, hδ, fun F hf h₀ E he hs T ht ↦ h F hf E he hs T ht
    fun i ↦ ⟨0, left_mem_Icc.mpr ht.le, h₀ i⟩⟩

variable {G R : Type*} [Group G] [NormedRing R] [NormedAlgebra ℝ R] [FiniteDimensional ℝ R]
  {ρ : G →* Rˣ} {B : (Fin k → ℝ) →L[ℝ] R} {L : R →L[ℝ] R} {C η : ℝ}

/-- The normalized sizes of the translated frame and its projection. -/
noncomputable def frameSize (ρ : G →* Rˣ) (B : (Fin k → ℝ) →L[ℝ] R)
    (L : R →L[ℝ] R) (C η : ℝ) (g : G) : ℝ :=
  max (C⁻¹ * ‖frameMinors (translatedFrame ρ g B)‖)
    (η⁻¹ * ‖frameMinors (L.comp (translatedFrame ρ g B))‖)

theorem frameSize_le_iff (hC : 0 < C) (hη : 0 < η) {g : G} {r : ℝ} :
    frameSize ρ B L C η g ≤ r ↔
      ‖frameMinors (translatedFrame ρ g B)‖ ≤ C * r ∧
      ‖frameMinors (L.comp (translatedFrame ρ g B))‖ ≤ η * r := by
  rw [frameSize, max_le_iff, inv_mul_le_iff₀ hC, inv_mul_le_iff₀ hη]

theorem frameSize_lt_iff (hC : 0 < C) (hη : 0 < η) {g : G} {r : ℝ} :
    frameSize ρ B L C η g < r ↔
      ‖frameMinors (translatedFrame ρ g B)‖ < C * r ∧
      ‖frameMinors (L.comp (translatedFrame ρ g B))‖ < η * r := by
  rw [frameSize, max_lt_iff, inv_mul_lt_iff₀ hC, inv_mul_lt_iff₀ hη]

theorem continuous_frameSize [TopologicalSpace G] (hρ : Topology.IsClosedEmbedding ρ)
    (B : (Fin k → ℝ) →L[ℝ] R) (L : R →L[ℝ] R) (C η : ℝ) :
    Continuous (frameSize ρ B L C η) := by
  have hc : Continuous (fun g ↦ translatedFrame ρ g B) :=
    (continuous_translatedFrame hρ).comp (continuous_id.prodMk continuous_const)
  exact (continuous_const.mul (continuous_frameMinors.comp hc).norm).max
    (continuous_const.mul (continuous_frameMinors.comp
      ((continuous_const (y := L)).clm_comp hc)).norm)

/-- A polynomial flow gives a polynomial norm for the normalized
size along each translate of the trajectory. -/
theorem isPolynomialNorm_frameSize {u : ℝ → G}
    (hu : ∀ (v : R) (A : R →ₗ[ℝ] ℝ), ∃ p : Polynomial ℝ, p.natDegree ≤ d ∧
      ∀ t, p.eval t = A (conjLinear (ρ (u t)) v))
    (B : (Fin k → ℝ) →L[ℝ] R) (L : R →L[ℝ] R) (hC : 0 < C) (hη : 0 < η) (g : G) :
    IsPolynomialNorm (k * d) (fun t ↦ frameSize ρ B L C η (u t * g)) :=
  ((isPolynomialPath_frameMinors hu B (ContinuousLinearMap.id ℝ R) g).isPolynomialNorm.const_mul
    (inv_nonneg.mpr hC.le)).max
    ((isPolynomialPath_frameMinors hu B L g).isPolynomialNorm.const_mul (inv_nonneg.mpr hη.le))

end Ratner
