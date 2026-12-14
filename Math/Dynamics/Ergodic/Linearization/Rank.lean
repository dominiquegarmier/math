module

public import Math.Dynamics.Ergodic.Linearization.PatchVolume
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Dimension from positive chart mass

Suppose a finite invariant measure gives positive mass to arbitrarily
small pieces of the exponential image of a subspace. Then the subspace
is the whole tangent space of the acting subgroup.
-/

public section

open Set Filter Topology NormedSpace Metric MeasureTheory MulAction
open scoped NNReal ENNReal

attribute [local instance] TauCeti.normedAlgebraRatOfReal
attribute [local instance 100] LieRing.ofAssociativeRing

namespace Ratner

variable {k : ℕ} {G R X : Type*} [Group G] [NormedRing R] [NormedAlgebra ℝ R]
  [FiniteDimensional ℝ R] {ρ : G →* Rˣ} {H : Subgroup G}
  {B : (Fin k → ℝ) →L[ℝ] R} {P : R →L[ℝ] (Fin k → ℝ)}
  [TopologicalSpace G]

/-- An injective linear parametrization of a tangent space extends
to a frame. -/
theorem exists_projection_of_range_eq (hH : IsClosed (H : Set G))
    (hi : Function.Injective B) (hr : LinearMap.range B.toLinearMap = linearTangent ρ H) :
    ∃ P, IsTangentFrame ρ H B P := by
  obtain ⟨P, hp⟩ := B.toLinearMap.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr hi)
  exact ⟨P.toContinuousLinearMap, hH, hr, fun z ↦ LinearMap.congr_fun hp z⟩

/-- Every closed subgroup has a tangent frame in its own dimension. -/
theorem exists_tangentFrame (hH : IsClosed (H : Set G))
    (hk : Module.finrank ℝ (linearTangent ρ H) = k) :
    ∃ B : (Fin k → ℝ) →L[ℝ] R, ∃ P, IsTangentFrame ρ H B P := by
  let T := linearTangent ρ H
  let e := LinearEquiv.ofFinrankEq (R := ℝ) (Fin k → ℝ) T
    (by rw [Module.finrank_pi, Fintype.card_fin, hk])
  let B := T.subtype ∘ₗ e.toLinearMap
  refine ⟨B.toContinuousLinearMap, exists_projection_of_range_eq hH
    (Subtype.val_injective.comp e.injective) ?_⟩
  change LinearMap.range (T.subtype ∘ₗ e.toLinearMap) = T
  rw [LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr e.surjective),
    Submodule.range_subtype]

variable [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] [T2Space X]
  [SecondCountableTopology X] [MulAction G X] [ContinuousSMul G X]
  {μ : Measure X} [IsFiniteMeasure μ] [SMulInvariantMeasure H X μ]
  (hρ : IsClosedEmbedding ρ) {x : X}

include hρ in
private theorem range_eq_top_of_expPatch_pos {m : ℕ} {D : (Fin m → ℝ) →L[ℝ] R}
    {Q : R →L[ℝ] (Fin m → ℝ)} (h : IsTangentFrame ρ H D Q)
    [IsTopologicalGroup G] [DiscreteTopology (stabilizer G x)]
    (T : (Fin k → ℝ) →ₗ[ℝ] (Fin m → ℝ))
    (hp : ∀ r : ℝ, 0 < r → 0 < μ (expPatch ρ D x (T '' closedBall 0 r))) :
    LinearMap.range T = ⊤ := by
  obtain ⟨V, hv, hi⟩ := exists_injOn_orbit (y := x) (1 : G)
  let N := max 1 (max ‖D‖₊ ‖Q‖₊)
  have hn : 1 ≤ N := le_max_left ..
  obtain ⟨r, K, hr, hk, hK⟩ := exists_uniform_chart_bounds (k := m) hρ hv hn
  obtain ⟨⟨p, hc⟩, hmv, hiv⟩ := hK h (by simp [N]) (by simp [N]) r hr le_rfl
  have hi' : InjOn (fun z ↦ linearExp ρ (D z) • x) (closedBall 0 (K * (K * r))) :=
    hi.comp hiv hmv
  have ht : T ⁻¹' closedBall 0 r ∈ 𝓝 0 :=
    T.continuous_of_finiteDimensional.continuousAt
      (by rw [map_zero]; exact closedBall_mem_nhds _ hr)
  obtain ⟨s, hs, hs'⟩ := nhds_basis_closedBall.mem_iff.mp ht
  have hμ (z) : MeasurePreserving (linearExp ρ (D z) • ·) μ μ :=
    measurePreserving_smul (⟨_, h.exp_mem hρ z⟩ : H) μ
  have hu := hc.upper hμ hi' ((isCompact_closedBall _ _).image T.continuous_of_finiteDimensional)
    (image_subset_iff.mpr hs')
  by_contra hh
  have hz : volume (T '' closedBall 0 s) = 0 :=
    measure_mono_null (image_subset_range T _) (volume.addHaar_submodule _ hh)
  rw [hz, mul_zero, zero_mul, nonpos_iff_eq_zero] at hu
  exact (mul_ne_zero (hp s hs).ne'
    (volume.measure_pos_of_mem_nhds (closedBall_mem_nhds _ hr)).ne') hu

include hρ in
/-- A tangent subspace whose small exponential patches have positive
mass for an invariant measure equals the whole tangent space. -/
theorem range_eq_linearTangent_of_expPatch_pos [IsTopologicalGroup G]
    [DiscreteTopology (stabilizer G x)] (hH : IsClosed (H : Set G))
    (hb : ∀ z, B z ∈ linearTangent ρ H)
    (hp : ∀ r : ℝ, 0 < r → 0 < μ (expPatch ρ B x (closedBall 0 r))) :
    LinearMap.range B.toLinearMap = linearTangent ρ H := by
  obtain ⟨D, Q, h⟩ := exists_tangentFrame (ρ := ρ) hH rfl
  let T := Q.toLinearMap ∘ₗ B.toLinearMap
  have he (z : Fin k → ℝ) : D (T z) = B z := h.right_inv (hb z)
  have hr : LinearMap.range T = ⊤ := by
    apply range_eq_top_of_expPatch_pos (μ := μ) (x := x) hρ h
    intro r hr
    simpa only [expPatch, image_image, he] using hp r hr
  apply le_antisymm
  · rintro _ ⟨z, rfl⟩
    exact hb z
  intro v hv
  obtain ⟨z, hz⟩ := LinearMap.range_eq_top.mp hr (Q v)
  refine ⟨z, ?_⟩
  change B z = v
  rw [← he, hz, h.right_inv hv]

end Ratner
