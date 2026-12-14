module

public import Math.Dynamics.Ergodic.LeafEntropy.ChartDet
public import Math.Dynamics.Ergodic.LeafEntropy.ExpControl
public import Math.Dynamics.Ergodic.LeafEntropy.MatrixChart
public import Math.Dynamics.Ergodic.LeafEntropy.SubgroupAction

/-!
# Determinant formula for contraction subgroups

The Haar factor of the contracting conjugation equals the absolute
determinant on the Lie algebra. The expansion factor in the entropy
bound is its reciprocal.
-/

public section

open Set MeasureTheory Filter TopologicalSpace
open scoped Topology ENNReal

namespace Ratner.LeafEntropy

variable {E G : Type*} [NormedRing E] [NormedAlgebra ℝ E] [FiniteDimensional ℝ E]
  [Group G] {ρ : G →* Eˣ} {s : G} {H : Subgroup G}

private theorem det_conjLinear_inv_mul (ρ : G →* Eˣ)
    (hn : s⁻¹ ∈ Subgroup.normalizer (H : Set G)) (hp : s ∈ Subgroup.normalizer (H : Set G)) :
    LinearMap.det ((conjLinear (ρ s⁻¹)).restrict (conjLinear_mem_lieSpace ρ hn)) *
    LinearMap.det ((conjLinear (ρ s)).restrict (conjLinear_mem_lieSpace ρ hp)) = 1 := by
  rw [← map_mul]
  suffices (conjLinear (ρ s⁻¹)).restrict (conjLinear_mem_lieSpace ρ hn) *
      (conjLinear (ρ s)).restrict (conjLinear_mem_lieSpace ρ hp) = 1 by rw [this, map_one]
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  change (conjLinear (ρ s⁻¹) * conjLinear (ρ s)) (x : E) = (x : E)
  rw [← map_mul, ← map_mul, inv_mul_cancel, map_one, map_one]
  rfl

variable [TopologicalSpace G]
  [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- Compute the Haar factor of conjugation by a contracting matrix. -/
theorem haarChar_eq_lieSpace_det (hρ : Topology.IsClosedEmbedding ρ)
    (hn : s ∈ Subgroup.normalizer (H : Set G)) (hc : IsClosed (H : Set G))
    (h : H ≤ contractingSubgroup s)
    (hF : ∀ x ∈ lieSpace ρ H, Tendsto (fun n ↦ (conjLinear (ρ s))^[n] x) atTop (𝓝 0)) :
    let _ := hc.locallyCompactSpace
    (mulEquivHaarChar (H.normalizerConj ⟨s, hn⟩) : ℝ≥0∞) =
      ENNReal.ofReal |LinearMap.det ((conjLinear (ρ s)).restrict
        (conjLinear_mem_lieSpace ρ hn))| := by
  have := FiniteDimensional.completeSpace ℝ E
  have := hc.locallyCompactSpace
  have : SecondCountableTopology H := Topology.IsEmbedding.subtypeVal.secondCountableTopology
  obtain ⟨φ, hφ, ho, he⟩ := exists_matrix_chart hρ hc
  let R := ((Units.coeHom E).comp ρ).comp H.subtype
  have hR : Continuous R := Units.continuous_val.comp (hρ.continuous.comp continuous_subtypeVal)
  obtain ⟨U, hu, K, hk⟩ := exists_controlsTranslations_exp hφ hR he
  refine haarChar_eq_abs_det MeasureTheory.Measure.haar hφ ho
    (matrix_chart_semiconj hρ.injective hn he) ?_ ?_ hu hk
  · intro x
    have hsem : Function.Semiconj Subtype.val
        ((conjLinear (ρ s)).restrict (conjLinear_mem_lieSpace ρ hn)) (conjLinear (ρ s)) :=
      fun _ ↦ rfl
    rw [Topology.IsEmbedding.subtypeVal.tendsto_nhds_iff]
    simpa only [Function.comp_def, (fun n ↦ hsem.iterate_right n x), Submodule.coe_zero] using
      hF x x.property
  · intro g
    rw [Topology.IsEmbedding.subtypeVal.tendsto_nhds_iff]
    simp only [Function.comp_def, iterate_normalizerConj, Subgroup.coe_one]
    exact h g.property

/-- The entropy factor for the inverse automorphism is the reciprocal determinant. -/
theorem expansionFactor_eq_inv_abs_det (hρ : Topology.IsClosedEmbedding ρ)
    (hn : s ∈ Subgroup.normalizer (H : Set G)) (hc : IsClosed (H : Set G))
    (h : H ≤ contractingSubgroup s)
    (hF : ∀ x ∈ lieSpace ρ H, Tendsto (fun n ↦ (conjLinear (ρ s))^[n] x) atTop (𝓝 0)) :
    expansionFactor s H hn hc =
      (ENNReal.ofReal |LinearMap.det ((conjLinear (ρ s)).restrict
        (conjLinear_mem_lieSpace ρ hn))|)⁻¹ := by
  have := hc.locallyCompactSpace
  rw [← haarChar_eq_lieSpace_det hρ hn hc h hF, expansionFactor]
  dsimp only
  rw [mulEquivHaarChar_symm,
    ENNReal.coe_inv (mulEquivHaarChar_pos _).ne']

/-- For a subgroup that expands under conjugation by `s`, use the direct determinant. -/
theorem expansionFactor_inv_eq_abs_det (hρ : Topology.IsClosedEmbedding ρ)
    (hn : s⁻¹ ∈ Subgroup.normalizer (H : Set G)) (hc : IsClosed (H : Set G))
    (h : H ≤ contractingSubgroup s⁻¹)
    (hF : ∀ x ∈ lieSpace ρ H, Tendsto (fun n ↦ (conjLinear (ρ s⁻¹))^[n] x) atTop (𝓝 0))
    (hp : s ∈ Subgroup.normalizer (H : Set G)) :
    expansionFactor s⁻¹ H hn hc =
      ENNReal.ofReal |LinearMap.det ((conjLinear (ρ s)).restrict
        (conjLinear_mem_lieSpace ρ hp))| := by
  rw [expansionFactor_eq_inv_abs_det hρ hn hc h hF, ← ENNReal.ofReal_inv_of_pos,
    ← abs_inv, inv_eq_of_mul_eq_one_right (det_conjLinear_inv_mul ρ hn hp)]
  exact abs_pos.mpr (left_ne_zero_of_mul_eq_one (det_conjLinear_inv_mul ρ hn hp))

end Ratner.LeafEntropy
