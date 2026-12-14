module

public import Math.Dynamics.Ergodic.Linearization.Sweep
public import Math.Dynamics.Ergodic.Linearization.TranslatedFrame
import Math.LinearAlgebra.Unipotent.Proper

/-!
# Bounded determinant coordinates along a polynomial path

Bounded minors of a tangent frame force preservation of its subspace.
For a path that spans the adjoint representation this gives a normalizer.
-/

public section

open Set Filter Topology Metric MeasureTheory MulAction

namespace Ratner

variable {k d : ℕ} {G R : Type*} [Group G] [NormedRing R] [NormedAlgebra ℝ R]
  [FiniteDimensional ℝ R] {ρ : G →* Rˣ} {H U : Subgroup G}
  {B : (Fin k → ℝ) →L[ℝ] R} {P : R →L[ℝ] (Fin k → ℝ)}
  {a : ℝ → G} {C : ℝ}

private theorem exists_linear_frameMinors_bound (L : R →L[ℝ] R) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ B : (Fin k → ℝ) →L[ℝ] R, Function.Injective B →
      ‖frameMinors (L.comp B)‖ ≤ C * ‖frameMinors B‖ := by
  let M := (k : ℝ) * ‖(ambientCoordinates R).symm.toContinuousLinearMap‖
  have hc : Continuous (fun B : (Fin k → ℝ) →L[ℝ] R ↦ frameMinors (L.comp B)) :=
    continuous_frameMinors.comp (continuous_const.clm_comp continuous_id)
  obtain ⟨C, hC⟩ := (isCompact_closedBall 0 M).exists_bound_of_continuousOn hc.continuousOn
  refine ⟨max C 0, le_max_right .., fun B hi ↦ ?_⟩
  obtain ⟨r, D, hl, _, he, hn, hd⟩ := exists_normalized_frame hi
  have hb : ‖frameMinors (L.comp D)‖ ≤ C :=
    hC D (mem_closedBall_zero_iff.mpr (norm_le_of_normalized_frame hl hd))
  have ht : ‖(((selectedRows r).comp B).toLinearMap).det‖ = ‖frameMinors B‖ := hn
  calc
    _ = ‖frameMinors (L.comp (D.comp ((selectedRows r).comp B)))‖ :=
      congrArg (fun F ↦ ‖frameMinors (L.comp F)‖) he
    _ = ‖frameMinors (L.comp D)‖ * ‖frameMinors B‖ := by
      rw [← ContinuousLinearMap.comp_assoc, frameMinors_comp, norm_smul, ht, mul_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_right (hb.trans (le_max_left ..)) (norm_nonneg _)

variable [TopologicalSpace G] [IsTopologicalGroup G] (hρ : IsClosedEmbedding ρ)
  (h : IsTangentFrame ρ H B P) (ha : IsAdjointSweep ρ U a d)

include hρ h ha in
/-- If all translated minors stay bounded on the positive half-line,
the subgroup is normalized by all the generators. -/
theorem le_normalizer_of_bounded_minors [ConnectedSpace H]
    (hb : ∀ t ≥ 0, ‖frameMinors (translatedFrame ρ (a t) B)‖ ≤ C) :
    U ≤ Subgroup.normalizer (H : Set G) := by
  apply ha.le_normalizer hρ h.closed
  intro t z hz
  have hl : linearTangent ρ H ≤ linearTangent ρ (H.map (MulAut.conj (a t)).toMonoidHom) := by
    rw [← h.range_translatedFrame hρ, ← h.range_eq]
    intro w hw
    by_cases hw₀ : w = 0
    · exact hw₀.symm ▸ Submodule.zero_mem _
    obtain ⟨L, hL⟩ := exists_line_projection hw₀
    obtain ⟨M, hm, hM⟩ := exists_linear_frameMinors_bound L k
    have hp : IsPolynomialPath (k * d)
        (fun t ↦ frameMinors (L.comp (translatedFrame ρ (a t) B))) := by
      simpa only [mul_one] using isPolynomialPath_frameMinors ha.polynomial B L (1 : G)
    have hf : ∃ᶠ s in atTop, ‖frameMinors (L.comp (translatedFrame ρ (a s) B))‖ ≤ M * C :=
      ((eventually_ge_atTop 0).mono fun s hs ↦ (hM _ (h.translatedFrame_injective _)).trans
        (mul_le_mul_of_nonneg_left (hb s hs) hm)).frequently
    apply (hL _ (h.translatedFrame_injective _)).mp
    rw [hp.eq_of_frequently_bounded hf t 0, ha.zero]
    rw [translatedFrame_one]
    exact (hL _ h.left_inv.injective).mpr hw
  have he := Submodule.eq_of_le_of_finrank_le hl
    (finrank_linearTangent_map_conj hρ h.closed _).le
  rw [linearTangent_map_conj hρ h.closed] at he
  exact he.ge ⟨z, hz, rfl⟩

end Ratner
