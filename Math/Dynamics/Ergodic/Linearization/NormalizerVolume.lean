module

public import Math.Dynamics.Ergodic.Linearization.BoundedSweep

/-!
# Invariant volume on normalized orbits

A polynomial flow acts with determinant one on each tangent space
that it preserves. For a finite-volume subgroup normalized by such
flows this gives a finite-volume orbit at every point of the closure.
-/

public section

open Set Filter Topology Metric MeasureTheory MulAction Polynomial
open scoped NNReal ENNReal

namespace Ratner

variable {k d : ℕ} {G R X : Type*} [Group G] [NormedRing R] [NormedAlgebra ℝ R]
  [FiniteDimensional ℝ R] {ρ : G →* Rˣ} {H U : Subgroup G}
  {B : (Fin k → ℝ) →L[ℝ] R} {P : R →L[ℝ] (Fin k → ℝ)}
  [TopologicalSpace G] [IsTopologicalGroup G] (hρ : IsClosedEmbedding ρ)
  (h : IsTangentFrame ρ H B P) {u : ℝ → G}

include h in
omit [IsTopologicalGroup G] in
theorem IsTangentFrame.det_frameChange_one :
    (frameChange ρ B 1 P).det = 1 := by
  have he : frameChange ρ B 1 P = LinearMap.id := by
    apply LinearMap.ext
    intro z
    simp only [frameChange, map_one, LinearMap.comp_apply, LinearMap.id_apply]
    exact h.left_inv z
  rw [he, LinearMap.det_id]

include hρ h in
theorem IsTangentFrame.det_frameChange_mul {g b : G}
    (hb : b ∈ Subgroup.normalizer (H : Set G)) :
    (frameChange ρ B (g * b) P).det =
      (frameChange ρ B g P).det * (frameChange ρ B b P).det := by
  have h' : IsTangentFrame ρ (H.map (MulAut.conj b).toMonoidHom) B P :=
    (show H.map (MulAut.conj b).toMonoidHom = H from
      Subgroup.mem_normalizer_iff_map_conj_eq.mp hb).symm ▸ h
  rw [← LinearMap.det_comp]
  congr 1
  apply LinearMap.ext
  intro z
  change P (conjLinear (ρ (g * b)) (B z)) =
    P (conjLinear (ρ g) (B (frameChange ρ B b P z)))
  rw [h.apply_frameChange hρ h', map_mul, map_mul, mul_apply_eq_comp]

include hρ h in
theorem IsTangentFrame.translated_minors_normalizer {g : G}
    (hg : g ∈ Subgroup.normalizer (H : Set G)) :
    frameMinors (translatedFrame ρ g B) = (frameChange ρ B g P).det • frameMinors B := by
  have h' : IsTangentFrame ρ (H.map (MulAut.conj g).toMonoidHom) B P :=
    (show H.map (MulAut.conj g).toMonoidHom = H from
      Subgroup.mem_normalizer_iff_map_conj_eq.mp hg).symm ▸ h
  have he : translatedFrame ρ g B = B.comp (frameChange ρ B g P).toContinuousLinearMap := by
    ext z
    exact (h.apply_frameChange hρ h' z).symm
  rw [he, frameMinors_comp]
  rfl

include hρ h in
/-- The determinant of the adjoint action on a preserved subspace
is one along every polynomial flow. -/
theorem IsTangentFrame.det_frameChange_polynomial
    (h₀ : u 0 = 1) (hm : ∀ s t, u (s + t) = u s * u t)
    (hu : HasAdjointDegree ρ u d) (hn : ∀ t, u t ∈ Subgroup.normalizer (H : Set G))
    (t : ℝ) : (frameChange ρ B (u t) P).det = 1 := by
  obtain ⟨r, hr⟩ := Function.ne_iff.mp (frameMinors_ne_zero_iff.mpr h.left_inv.injective)
  change frameMinors B r ≠ 0 at hr
  have hp : IsPolynomialPath (k * d) (fun t ↦ frameMinors (translatedFrame ρ (u t) B)) := by
    simpa only [mul_one, ContinuousLinearMap.id_comp] using
      isPolynomialPath_frameMinors hu B (ContinuousLinearMap.id ℝ R) (1 : G)
  obtain ⟨p, _, he⟩ := hp r
  let q := p * C (frameMinors B r)⁻¹
  have hq (s) : q.eval s = (frameChange ρ B (u s) P).det := by
    simp only [q, eval_mul, he, eval_C, h.translated_minors_normalizer hρ (hn s),
      Pi.smul_apply, smul_eq_mul]
    rw [mul_assoc, mul_inv_cancel₀ hr, mul_one]
  have hq₀ : q.eval 0 = 1 := by rw [hq, h₀, h.det_frameChange_one]
  have hq₁ : q * q.comp (-X) = 1 := by
    apply eq_of_infinite_eval_eq
    apply Infinite.mono _ (infinite_univ (α := ℝ))
    intro s _
    simp only [mem_ofPred_eq, eval_mul, eval_comp, eval_neg, eval_X, eval_one, hq,
      ← h.det_frameChange_mul hρ (hn (-s)), ← hm, add_neg_cancel, h₀, h.det_frameChange_one]
  have he' : q.degree = 0 := isUnit_iff_degree_eq_zero.mp
    (isUnit_iff_exists_inv.mpr ⟨_, hq₁⟩)
  rw [← hq, ← hq₀, eq_C_of_degree_le_zero he'.le, eval_C, eval_C]

variable {W : G → Prop} (hU : GeneratedByFlows U W)
  (hp : ∀ u : ℝ → G, Continuous u → u 0 = 1 →
    (∀ s t, u (s + t) = u s * u t) → (∀ t, u t ∈ U ∧ W (u t)) →
    ∃ d, HasAdjointDegree ρ u d)
  (hn : U ≤ Subgroup.normalizer (H : Set G))

include hρ h hU hp hn in
/-- The generated group preserves the determinant coordinates of
any closed subgroup that it normalizes. -/
theorem IsTangentFrame.det_frameChange_of_generated {g : G} (hg : g ∈ U) :
    (frameChange ρ B g P).det = 1 := by
  let K : Subgroup G := {
    carrier := {a | a ∈ U ∧ (frameChange ρ B a P).det = 1}
    one_mem' := ⟨U.one_mem, h.det_frameChange_one⟩
    mul_mem' := by
      rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
      exact ⟨U.mul_mem ha hb, by rw [h.det_frameChange_mul hρ (hn hb), ha', hb', one_mul]⟩
    inv_mem' := by
      rintro a ⟨ha, ha'⟩
      have he := h.det_frameChange_mul hρ (g := a⁻¹) (hn ha)
      rw [inv_mul_cancel, h.det_frameChange_one, ha', mul_one] at he
      exact ⟨U.inv_mem ha, he.symm⟩ }
  have hle : U ≤ K := by
    apply hU.le
    intro u hc h₀ hm hu t
    obtain ⟨d, hd⟩ := hp u hc h₀ hm hu
    exact ⟨(hu t).1, h.det_frameChange_polynomial hρ h₀ hm hd (fun s ↦ hn (hu s).1) t⟩
  exact (hle hg).2

variable [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
  [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MulAction G X]
  [ContinuousSMul G X] [IsPretransitive G X] {x y : X}
  [DiscreteTopology (stabilizer G x)] [DiscreteTopology (stabilizer G y)]

include hρ hU hp hn in
/-- Finite volume persists throughout the closure when the acting
group normalizes the subgroup. -/
theorem HasFiniteVolumeOrbit.of_mem_closure_of_normalizer
    (hv : HasFiniteVolumeOrbit H x) (hy : y ∈ closure (orbit U x)) :
    HasFiniteVolumeOrbit H y := by
  obtain ⟨B, P, h⟩ := exists_tangentFrame (ρ := ρ) hv.closed rfl
  let l := comap (fun g : U ↦ g.val • x) (𝓝 y)
  have : l.NeBot := comap_neBot_iff_frequently.mpr (mem_closure_iff_frequently.mp hy)
  let N := max 1 (max ‖B‖₊ ‖P‖₊)
  have hf (g : U) : IsTangentFrame ρ (H.map (MulAut.conj g.val).toMonoidHom) B P := by
    rw [show H.map (MulAut.conj g.val).toMonoidHom = H from
      Subgroup.mem_normalizer_iff_map_conj_eq.mp (hn g.property)]
    exact h
  obtain ⟨J, hJ, hB⟩ := exists_finiteVolumeOrbit_of_bounded_frameChange hρ h hv
    (g := fun g : U ↦ g.val) (l := l) (x := y) (N := N)
    tendsto_comap tendsto_const_nhds hf (Eventually.of_forall fun g ↦ by
      rw [h.det_frameChange_of_generated hρ hU hp hn g.property, abs_one]
      simp [N])
  have : ConnectedSpace J := hJ.connected
  have : ConnectedSpace H := hv.connected
  rw [h.range_eq] at hB
  have he : H = J := le_antisymm
    (le_of_linearTangent_le hρ hv.closed hJ.closed hB.le)
    (le_of_linearTangent_le hρ hJ.closed hv.closed hB.ge)
  exact he.symm ▸ hJ

end Ratner
