module

public import Math.Dynamics.Ergodic.Linearization.Minors
public import Math.Dynamics.Ergodic.Linearization.Rigidity

/-!
# Determinants of translated frames

Conjugation translates a tangent frame. The determinants of the
translated frame are polynomial functions of time on a polynomial
line. They transform by a common scalar under a change of frame.
-/

@[expose] public section

open Set Filter Topology NormedSpace Metric MeasureTheory MulAction Polynomial
open scoped NNReal ENNReal

attribute [local instance] TauCeti.normedAlgebraRatOfReal

namespace Ratner

variable {k : ℕ} {G R X : Type*} [Group G] [NormedRing R] [NormedAlgebra ℝ R]
  [FiniteDimensional ℝ R] {ρ : G →* Rˣ} {H : Subgroup G}
  {B : (Fin k → ℝ) →L[ℝ] R} {P : R →L[ℝ] (Fin k → ℝ)}

/-- Translate a frame by conjugation in the linear representation. -/
noncomputable def translatedFrame (ρ : G →* Rˣ) (g : G) (B : (Fin k → ℝ) →L[ℝ] R) :
    (Fin k → ℝ) →L[ℝ] R := (LinearMap.toContinuousLinearMap (conjLinear (ρ g))).comp B

theorem translatedFrame_apply (ρ : G →* Rˣ) (g : G) (B : (Fin k → ℝ) →L[ℝ] R)
    (z : Fin k → ℝ) : translatedFrame ρ g B z = conjLinear (ρ g) (B z) := rfl

@[simp] theorem translatedFrame_one (ρ : G →* Rˣ) (B : (Fin k → ℝ) →L[ℝ] R) :
    translatedFrame ρ 1 B = B := by
  ext z
  rw [translatedFrame_apply, map_one, map_one]
  rfl

theorem translatedFrame_mul (ρ : G →* Rˣ) (g h : G) (B : (Fin k → ℝ) →L[ℝ] R) :
    translatedFrame ρ (g * h) B = translatedFrame ρ g (translatedFrame ρ h B) := by
  ext z
  simp only [translatedFrame_apply, map_mul, mul_apply_eq_comp]

theorem translatedFrame_comp (ρ : G →* Rˣ) (g : G) (B : (Fin k → ℝ) →L[ℝ] R)
    (T : (Fin k → ℝ) →L[ℝ] (Fin k → ℝ)) :
    translatedFrame ρ g (B.comp T) = (translatedFrame ρ g B).comp T := rfl

variable [TopologicalSpace G] (hρ : IsClosedEmbedding ρ) (h : IsTangentFrame ρ H B P)

include hρ in
theorem continuous_translatedFrame :
    Continuous (fun p : G × ((Fin k → ℝ) →L[ℝ] R) ↦ translatedFrame ρ p.1 p.2) := by
  rw [continuous_clm_apply]
  intro z
  exact continuous_conjLinear.comp
    ((hρ.continuous.comp continuous_fst).prodMk (continuous_snd.clm_apply continuous_const))

include h in
theorem IsTangentFrame.translatedFrame_injective (g : G) :
    Function.Injective (translatedFrame ρ g B) :=
  (conjLinear_injective _).comp h.left_inv.injective

include h in
theorem IsTangentFrame.frameMinors_ne_zero (g : G) :
    frameMinors (translatedFrame ρ g B) ≠ 0 :=
  frameMinors_ne_zero_iff.mpr (h.translatedFrame_injective g)

variable [IsTopologicalGroup G]

include hρ h in
theorem IsTangentFrame.range_translatedFrame (g : G) :
    LinearMap.range (translatedFrame ρ g B).toLinearMap =
      linearTangent ρ (H.map (MulAut.conj g).toMonoidHom) := by
  rw [linearTangent_map_conj hρ h.closed, ← h.range_eq]
  exact LinearMap.range_comp _ _

include hρ h in
/-- Normalize each translated frame by selecting one of the finitely
many minors of maximal absolute value. -/
theorem IsTangentFrame.exists_normalized_translatedFrame (g : G) :
    ∃ (r : RowSelection R k) (D : (Fin k → ℝ) →L[ℝ] R),
      IsTangentFrame ρ (H.map (MulAut.conj g).toMonoidHom) D (selectedRows r) ∧
      translatedFrame ρ g B = D.comp ((selectedRows r).comp (translatedFrame ρ g B)) ∧
      |(frameChange ρ B g (selectedRows r)).det| = ‖frameMinors (translatedFrame ρ g B)‖ ∧
      ‖frameMinors D‖ = 1 := by
  obtain ⟨r, D, hl, hr, he, hn, hd⟩ := exists_normalized_frame (h.translatedFrame_injective g)
  exact ⟨r, D, ⟨isClosed_map_conj h.closed g, hr.trans (h.range_translatedFrame hρ g), hl⟩,
    he, hn, hd⟩

omit [IsTopologicalGroup G] [TopologicalSpace G] in
/-- The determinant coordinates of a projected translated frame are
polynomial on every translate of a polynomial conjugation path. -/
theorem isPolynomialPath_frameMinors {d : ℕ} {u : ℝ → G}
    (hu : ∀ (v : R) (A : R →ₗ[ℝ] ℝ), ∃ p : ℝ[X], p.natDegree ≤ d ∧
      ∀ t, p.eval t = A (conjLinear (ρ (u t)) v))
    (B : (Fin k → ℝ) →L[ℝ] R) (L : R →L[ℝ] R) (g : G) :
    IsPolynomialPath (k * d) (fun t ↦ frameMinors (L.comp (translatedFrame ρ (u t * g) B))) := by
  simp_rw [frameMinors_eq_minors, translatedFrame_mul]
  apply Lattice.isPolynomialPath_minors
  intro j i
  exact hu (translatedFrame ρ g B (Pi.single j 1))
    (LinearMap.proj i ∘ₗ (ambientCoordinates R).toLinearEquiv.toLinearMap ∘ₗ L.toLinearMap)

variable [LocallyCompactSpace G]

omit [IsTopologicalGroup G] in
include hρ in
/-- Conjugation by a nearby element expands determinant coordinates
by at most a common factor, independently of the frame. -/
theorem exists_local_frameMinors_bound (k : ℕ) (g : G) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ a in 𝓝 g, ∀ B : (Fin k → ℝ) →L[ℝ] R, Function.Injective B →
      ‖frameMinors (translatedFrame ρ a B)‖ ≤ C * ‖frameMinors B‖ := by
  obtain ⟨K, hk, hg⟩ := exists_compact_mem_nhds g
  let M := (k : ℝ) * ‖(ambientCoordinates R).symm.toContinuousLinearMap‖
  have hc := continuous_frameMinors.comp (continuous_translatedFrame (k := k) hρ)
  obtain ⟨C, hC⟩ := (hk.prod (isCompact_closedBall 0 M)).exists_bound_of_continuousOn
    hc.continuousOn
  refine ⟨max C 1, zero_lt_one.trans_le (le_max_right ..), ?_⟩
  filter_upwards [hg] with a ha
  intro B hi
  obtain ⟨r, D, hl, _, he, hn, hd⟩ := exists_normalized_frame hi
  have hb : ‖frameMinors (translatedFrame ρ a D)‖ ≤ C :=
    hC (a, D) ⟨ha, mem_closedBall_zero_iff.mpr (norm_le_of_normalized_frame hl hd)⟩
  have ht : ‖(((selectedRows r).comp B).toLinearMap).det‖ = ‖frameMinors B‖ := hn
  calc
    _ = ‖frameMinors (translatedFrame ρ a (D.comp ((selectedRows r).comp B)))‖ :=
      congrArg (fun F ↦ ‖frameMinors (translatedFrame ρ a F)‖) he
    _ = ‖frameMinors (translatedFrame ρ a D)‖ * ‖frameMinors B‖ := by
      rw [translatedFrame_comp, frameMinors_comp, norm_smul, ht, mul_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_right (hb.trans (le_max_left ..)) (norm_nonneg _)

variable [MulAction G X] {x : X} [T2Space G] [SecondCountableTopology G]
  [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] [T2Space X]
  [ContinuousSMul G X] [DiscreteTopology (stabilizer G x)] [LocallyCompactSpace X]
  [SecondCountableTopology X] [IsPretransitive G X] (hv : HasFiniteVolumeOrbit H x)

include hρ h hv in
/-- On the discrete stabilizer the determinant coordinates of a frame
from an orbit of finite volume stay away from zero. -/
theorem IsTangentFrame.exists_frameMinors_lower_bound :
    ∃ δ : ℝ, 0 < δ ∧ ∀ g : G, g • x = x → δ ≤ ‖frameMinors (translatedFrame ρ g B)‖ := by
  let N := max ((k : ℝ≥0) * ‖(ambientCoordinates R).symm.toContinuousLinearMap‖₊)
    ‖(ambientCoordinates R).toContinuousLinearMap‖₊
  obtain ⟨μ, hp, hi, hμ⟩ := hv.probability
  obtain ⟨c, hc, hb⟩ := h.exists_local_expPatch_bound hρ hμ x N one_pos
  obtain ⟨δ, _, hd, hd'⟩ := ENNReal.lt_iff_exists_real_btwn.mp hc
  refine ⟨δ, ENNReal.ofReal_pos.mp hd, ?_⟩
  intro g hg
  obtain ⟨r, D, hf, _, hn, hm⟩ := h.exists_normalized_translatedFrame hρ g
  have hdD : ‖D‖ ≤ (N : ℝ) := by
    apply (norm_le_of_normalized_frame hf.left_inv hm).trans
    simp [N]
  have hr : ‖selectedRows r‖ ≤ (N : ℝ) := by
    apply (norm_selectedRows_le _).trans
    simp [N]
  have h' := hb.self_of_nhds g hg hf hdD hr
  rw [hn] at h'
  have : IsProbabilityMeasure (μ.map (g • ·)) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_const_smul _).aemeasurable).mpr hp
  exact (ENNReal.ofReal_le_ofReal_iff (norm_nonneg _)).mp
    (hd'.le.trans (h'.trans (mul_le_of_le_one_right zero_le prob_le_one)))

include hρ h hv in
private theorem one_le_abs_det_of_stabilizer {g : G} (hg : g • x = x)
    (T : (Fin k → ℝ) →L[ℝ] (Fin k → ℝ))
    (ht : translatedFrame ρ g B = B.comp T) :
    1 ≤ |T.toLinearMap.det| := by
  have he (n : ℕ) : ‖frameMinors (translatedFrame ρ (g ^ n) B)‖ =
      |T.toLinearMap.det| ^ n * ‖frameMinors B‖ := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, translatedFrame_mul, ht, translatedFrame_comp, frameMinors_comp,
        norm_smul, Real.norm_eq_abs, ih, pow_succ', mul_assoc]
  have hg' (n : ℕ) : g ^ n • x = x := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, mul_smul, hg, ih]
  obtain ⟨δ, hd, hb⟩ := h.exists_frameMinors_lower_bound hρ hv
  by_contra! hn
  have htend := (tendsto_pow_atTop_nhds_zero_of_lt_one (abs_nonneg _) hn).mul_const
    ‖frameMinors B‖
  rw [zero_mul] at htend
  obtain ⟨n, hn⟩ := (htend.eventually (gt_mem_nhds hd)).exists
  exact hn.not_ge ((hb _ (hg' n)).trans_eq (he n))

include hρ h hv in
private theorem norm_frameMinors_le_of_same_range {b c : G} (hb : b • x = x) (hc : c • x = x)
    (hr : LinearMap.range (translatedFrame ρ b B).toLinearMap =
      LinearMap.range (translatedFrame ρ c B).toLinearMap)
    (a : G) (L : R →L[ℝ] R) :
    ‖frameMinors (L.comp (translatedFrame ρ (a * b) B))‖ ≤
      ‖frameMinors (L.comp (translatedFrame ρ (a * c) B))‖ := by
  let g := b⁻¹ * c
  let T := P.comp (translatedFrame ρ g B)
  have hg : g • x = x := by
    rw [show g = b⁻¹ * c from rfl, mul_smul, hc, ← hb, inv_smul_smul, hb]
  have ht : translatedFrame ρ g B = B.comp T := by
    ext z
    change translatedFrame ρ g B z = B (P (translatedFrame ρ g B z))
    apply Eq.symm
    apply h.right_inv
    rw [← h.range_eq]
    obtain ⟨w, hw⟩ := (show translatedFrame ρ c B z ∈
      LinearMap.range (translatedFrame ρ b B).toLinearMap by rw [hr]; exact ⟨z, rfl⟩)
    change translatedFrame ρ b B w = translatedFrame ρ c B z at hw
    refine ⟨w, ?_⟩
    change B w = translatedFrame ρ (b⁻¹ * c) B z
    rw [translatedFrame_mul, translatedFrame_apply, ← hw,
      ← translatedFrame_apply, ← translatedFrame_mul, inv_mul_cancel, translatedFrame_one]
  have hdet := one_le_abs_det_of_stabilizer hρ h hv hg T ht
  have he : a * c = a * b * g := by simp [g, mul_assoc]
  rw [he, translatedFrame_mul ρ (a * b), ht, translatedFrame_comp,
    ← ContinuousLinearMap.comp_assoc, frameMinors_comp, norm_smul, Real.norm_eq_abs]
  exact le_mul_of_one_le_left (norm_nonneg _) hdet

include hρ h hv in
/-- Stabilizer representatives with the same translated tangent space
give equal norms of all projected determinant coordinates at every
later translate. -/
theorem IsTangentFrame.norm_frameMinors_eq_of_same_range
    {b c : G} (hb : b • x = x) (hc : c • x = x)
    (hr : LinearMap.range (translatedFrame ρ b B).toLinearMap =
      LinearMap.range (translatedFrame ρ c B).toLinearMap)
    (a : G) (L : R →L[ℝ] R) :
    ‖frameMinors (L.comp (translatedFrame ρ (a * b) B))‖ =
      ‖frameMinors (L.comp (translatedFrame ρ (a * c) B))‖ :=
  le_antisymm (norm_frameMinors_le_of_same_range hρ h hv hb hc hr a L)
    (norm_frameMinors_le_of_same_range hρ h hv hc hb hr.symm a L)

end Ratner
