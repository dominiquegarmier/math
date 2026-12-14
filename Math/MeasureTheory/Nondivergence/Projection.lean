module

public import Math.MeasureTheory.Nondivergence.Box

/-!
# Maximal minors and short lattice frames

Projection to the rows of a maximal minor distorts the max norm
by at most the number of columns. Apply the box estimates in these coordinates.
-/

public section

open Set Module Matrix
open scoped Matrix.Norms.Elementwise

namespace Ratner.Lattice

variable {ι : Type*} [Fintype ι] {k : ℕ}

/-- A maximal minor gives coordinates with bounded inverse on the span. -/
theorem exists_minor_coordinates {v : Fin k → ι → ℝ} (hv : LinearIndependent ℝ v) :
    ∃ A : Matrix (Fin k) (Fin k) ℝ, A.det ≠ 0 ∧ |A.det| = ‖minors v‖ ∧
      ∀ x : Fin k → ℝ, ‖Fintype.linearCombination ℝ v x‖ ≤ (k : ℝ) * ‖A *ᵥ x‖ := by
  have hex : ∃ r, ‖minors v‖ ≤ ‖minors v r‖ := by
    by_contra! hsmall
    have hp := norm_pos_iff.mpr (minors_ne_zero hv)
    exact lt_irrefl _ ((pi_norm_lt_iff hp).mpr hsmall)
  obtain ⟨r, hr⟩ := hex
  let A := Matrix.of fun i j ↦ v j (r i)
  have ha : |A.det| = ‖minors v‖ := le_antisymm (norm_le_pi_norm (minors v) r) hr
  have hp := norm_pos_iff.mpr (minors_ne_zero hv)
  have hn : 0 < |A.det| := ha.symm ▸ hp
  refine ⟨A, abs_pos.mp hn, ha, ?_⟩
  intro x
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  let y (j : Fin k) := v j i
  have hc (j) : ‖Aᵀ.cramer y j‖ ≤ |A.det| := by
    have he : A.updateRow j y = Matrix.of fun p q ↦ v q (Function.update r j i p) := by
      ext p q
      by_cases h : p = j <;> simp [h, A, y, Function.update_apply]
    rw [Matrix.cramer_apply, Matrix.updateCol_transpose, det_transpose, he, ha]
    exact norm_le_pi_norm (minors v) (Function.update r j i)
  have he : (Fintype.linearCombination ℝ v x) i = x ⬝ᵥ y := by
    simp [Fintype.linearCombination_apply, dotProduct, y]
  rw [he]
  apply le_of_mul_le_mul_left _ hn
  have he' : A.det * (x ⬝ᵥ y) = (A *ᵥ x) ⬝ᵥ Aᵀ.cramer y := by
    rw [← Matrix.vecMul_transpose A x, ← Matrix.dotProduct_mulVec,
      Matrix.mulVec_cramer, det_transpose, dotProduct_smul, smul_eq_mul]
  rw [← Real.norm_eq_abs, ← norm_mul, he', dotProduct]
  apply (norm_sum_le _ _).trans
  rw [show ‖A.det‖ * (k * ‖A *ᵥ x‖) =
    ∑ _ : Fin k, ‖A *ᵥ x‖ * |A.det| by simp [Real.norm_eq_abs]; ring]
  apply Finset.sum_le_sum
  intro j _
  rw [norm_mul]
  exact mul_le_mul (norm_le_pi_norm _ _) (hc j) (norm_nonneg _) (norm_nonneg _)

omit [Fintype ι] in
/-- A nonzero coordinate vector gives a nonzero linear combination. -/
theorem combination_ne_zero {v : Fin k → ι → ℝ} (hv : LinearIndependent ℝ v)
    {x : Fin k → ℝ} (hx : x ≠ 0) : Fintype.linearCombination ℝ v x ≠ 0 := by
  rw [Fintype.linearCombination_apply]
  exact fun he ↦ hx (funext (Fintype.linearIndependent_iff.mp hv x he))

omit [Fintype ι] in
/-- An integral linear combination belongs to the additive group of the columns. -/
theorem combination_mem {v : Fin k → ι → ℝ} {L : Submodule ℤ (ι → ℝ)}
    (hv : ∀ i, v i ∈ L) {x : Fin k → ℝ} (hx : IsIntegralVector x) :
    Fintype.linearCombination ℝ v x ∈ L := by
  rw [Fintype.linearCombination_apply]
  apply L.sum_mem
  intro i _
  obtain ⟨z, hz⟩ := hx i
  rw [← hz, Int.cast_smul_eq_zsmul]
  exact L.smul_mem _ (hv i)

/-- A sufficiently large lower bound on lengths forces a large minor. -/
theorem one_le_norm_minors_of_lower_bound {v : Fin k → ι → ℝ} (hv : LinearIndependent ℝ v)
    (h : ∀ x : Fin k → ℝ, IsIntegralVector x → x ≠ 0 →
      (k : ℝ) + 1 ≤ ‖Fintype.linearCombination ℝ v x‖) : 1 ≤ ‖minors v‖ := by
  obtain ⟨A, ha, he, hc⟩ := exists_minor_coordinates hv
  by_contra! hsmall
  obtain ⟨x, hx, hne, hb⟩ := exists_vector_in_box_of_det A ha
    (a := fun _ ↦ 1) (fun _ ↦ zero_lt_one) (by simpa only [Finset.prod_const_one, he])
  have hn : ‖A *ᵥ x‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).mpr hb
  have hh := (h x hx hne).trans ((hc x).trans
    (mul_le_mul_of_nonneg_left hn (Nat.cast_nonneg _)))
  linarith

/-- For frames of fixed size, a bounded minor norm and a lower bound on lengths
give uniformly short integral combinations whose coefficients span the domain. -/
theorem exists_short_spanning_bound (ι : Type*) [Fintype ι] (k : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ M : ℝ, 0 < M ∧ ∀ v : Fin k → ι → ℝ, LinearIndependent ℝ v → ‖minors v‖ ≤ 1 →
      (∀ x : Fin k → ℝ, IsIntegralVector x → x ≠ 0 →
        δ ≤ ‖Fintype.linearCombination ℝ v x‖) →
      Submodule.span ℝ {x | IsIntegralVector x ∧ ‖Fintype.linearCombination ℝ v x‖ ≤ M} = ⊤ := by
  obtain ⟨M, hM, hh⟩ := exists_bounded_frame_of_det (Fin k)
    (div_pos hδ (show 0 < (k : ℝ) + 1 by positivity))
  refine ⟨k * M + 1, by positivity, ?_⟩
  intro v hv hdet h
  obtain ⟨A, ha, he, hc⟩ := exists_minor_coordinates hv
  have hs (x : Fin k → ℝ) (hx : IsIntegralVector x) (hne : x ≠ 0) :
      δ / (k + 1 : ℝ) ≤ ‖A *ᵥ x‖ := by
    apply (div_le_iff₀ (by positivity : 0 < (k + 1 : ℝ))).mpr
    have h' := (h x hx hne).trans (hc x)
    nlinarith [norm_nonneg (A *ᵥ x)]
  obtain ⟨B, hB, hb⟩ := hh A ha (he.trans_le hdet) hs
  have hi : LinearIndependent ℝ (realMatrix B).col := by
    rw [Matrix.linearIndependent_col_iff_isUnit, Matrix.isUnit_iff_isUnit_det,
      isUnit_iff_ne_zero, det_realMatrix]
    exact_mod_cast hB
  have ht : Submodule.span ℝ (range (realMatrix B).col) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [finrank_span_eq_card hi, finrank_pi]
  apply top_unique
  rw [← ht]
  apply Submodule.span_mono
  rintro _ ⟨j, rfl⟩
  refine ⟨fun i ↦ ⟨B i j, rfl⟩, (hc _).trans ?_⟩
  have hl : ‖A *ᵥ (realMatrix B).col j‖ ≤ M :=
    (pi_norm_le_iff_of_nonneg hM).mpr fun i ↦ (Matrix.norm_le_iff hM).mp hb i j
  exact (mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg _)).trans (by linarith)

/-- A single bound works for every frame in a fixed ambient space. -/
theorem exists_uniform_spanning_bound (ι : Type*) [Fintype ι] {δ : ℝ} (hδ : 0 < δ) :
    ∃ M : ℝ, 0 < M ∧ ∀ {k : ℕ} (v : Fin k → ι → ℝ), LinearIndependent ℝ v →
      ‖minors v‖ ≤ 1 →
      (∀ x : Fin k → ℝ, IsIntegralVector x → x ≠ 0 →
        δ ≤ ‖Fintype.linearCombination ℝ v x‖) →
      Submodule.span ℝ {x | IsIntegralVector x ∧ ‖Fintype.linearCombination ℝ v x‖ ≤ M} = ⊤ := by
  choose M hm hh using fun k ↦ exists_short_spanning_bound ι k hδ
  obtain ⟨R, hR⟩ := ((finite_Iic (Fintype.card ι)).image M).bddAbove
  refine ⟨R, (hm 0).trans_le (hR ⟨0, Nat.zero_le _, rfl⟩), ?_⟩
  intro k v hv hdet h
  have hk := hv.fintype_card_le_finrank
  rw [Fintype.card_fin, finrank_pi] at hk
  apply top_unique
  rw [← hh k v hv hdet h]
  exact Submodule.span_mono fun _ hx ↦ ⟨hx.1, hx.2.trans (hR ⟨k, hk, rfl⟩)⟩

end Ratner.Lattice
