module

public import Math.Dynamics.Ergodic.Linearization.DenseLifts
public import Math.Dynamics.Ergodic.HomogeneousOrbit
import Mathlib.Topology.UrysohnsLemma

/-!
# Dense tails from equidistribution

A positive test function supported near a point of the orbit must
be positive along the forward trajectory. Translation gives density
of every forward tail.
-/

public section

open Set Filter Topology MeasureTheory MulAction

namespace Ratner

variable {G X : Type*} [Group G] [TopologicalSpace X] [MeasurableSpace X]
  [BorelSpace X] [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
  [MulAction G X] {x : X} {u : ℝ → G} {ν : Measure X} [IsProbabilityMeasure ν]

omit [SecondCountableTopology X] in
/-- Genericity for compactly supported functions implies that the
forward trajectory is dense in the support. -/
theorem support_subset_closure_forward {q : ℝ → X}
    (h : ∀ f : X → ℝ, Continuous f → HasCompactSupport f →
      Tendsto (fun T : ℝ ↦ (∫ t in (0 : ℝ)..T, f (q t)) / T)
        atTop (𝓝 (∫ y, f y ∂ν))) : ν.support ⊆ closure (q '' Ici 0) := by
  intro y hy
  by_contra hh
  obtain ⟨f, hf, hz, hk, hb⟩ := exists_continuous_one_zero_of_isCompact
    (isCompact_singleton (x := y)) isClosed_closure (disjoint_singleton_left.mpr hh)
  have hp : 0 < ∫ y, f y ∂ν := by
    apply (integral_pos_iff_support_of_nonneg (fun z ↦ (hb z).1)
      (f.continuous.integrable_of_hasCompactSupport hk)).mpr
    apply (Measure.mem_support_iff_forall _).mp hy
    have he : f y = 1 := hf (mem_singleton y)
    exact (isOpen_ne_fun f.continuous continuous_const).mem_nhds
      (show f y ≠ 0 by rw [he]; exact one_ne_zero)
  obtain ⟨T, ht, hT⟩ := ((h f f.continuous hk).eventually (lt_mem_nhds hp) |>.and
    (eventually_ge_atTop 0)).exists
  have he : (∫ t in (0 : ℝ)..T, f (q t)) = 0 := by
    refine (intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) ?_).trans
      intervalIntegral.integral_zero
    rw [uIcc_of_le hT]
    exact fun t ht ↦ hz (subset_closure (mem_image_of_mem _ ht.1))
  rw [he, zero_div] at ht
  exact lt_irrefl _ ht

variable [TopologicalSpace G] [ContinuousSMul G X]

/-- Every equidistributed trajectory has dense forward tails in a
single closed orbit of finite volume. -/
theorem Equidistributes.exists_dense_tails (h : Equidistributes u x)
    (hm : ∀ s t, u (s + t) = u s * u t) :
    ∃ H : Subgroup G, HasFiniteVolumeOrbit H x ∧ (∀ t, u t ∈ H) ∧ HasDenseTails u H x := by
  obtain ⟨H, hc, hh, hu, ho, _, μ, hp, hμ, hi, hg⟩ := h
  have : SMulInvariantMeasure H X μ :=
    ⟨fun g _ hs ↦ (hi g).measure_preimage hs.nullMeasurableSet⟩
  refine ⟨H, ⟨hc, hh, ho, μ, hp, inferInstance, hμ⟩, hu, ?_⟩
  obtain ⟨z, hz, hs⟩ := ((show ∀ᵐ y ∂μ, y ∈ orbit H x from hμ).and
    (show ∀ᵐ y ∂μ, y ∈ μ.support from Measure.support_mem_ae)).exists
  have hs' : orbit H x ⊆ μ.support := by
    rw [← orbit_eq_iff.mpr hz]
    exact Measure.orbit_subset_support hs
  intro T y hy
  let g : H := ⟨u T, hu T⟩
  have hgy : g⁻¹ • y ∈ orbit H x := by
    obtain ⟨b, rfl⟩ := hy
    exact ⟨g⁻¹ * b, mul_smul ..⟩
  have hf := support_subset_closure_forward hg (hs' hgy)
  have ht := image_closure_subset_closure_image (continuous_const_smul g)
    (mem_image_of_mem _ hf)
  rw [smul_inv_smul, image_image] at ht
  refine closure_mono ?_ ht
  rintro _ ⟨s, hs, rfl⟩
  exact ⟨T + s, le_add_of_nonneg_right hs, by simp only [hm, mul_smul]; rfl⟩

end Ratner
