module

public import Math.Dynamics.Ergodic.Opposite.ComponentLie

/-!
# Covariance of the infinitesimal symmetries of a measure

Translation transports a stabilizer by conjugation. Exponential lines
then show that the Lie algebra transforms by linear conjugation. Apply
this rule to the ergodic component kernel under a normalizing symmetry.
-/

public section

open Set Filter MeasureTheory TauCeti Ratner.LeafEntropy
open scoped Topology

namespace Ratner.Opposite

attribute [local instance] TauCeti.normedAlgebraRatOfReal
attribute [local instance 100] LieRing.ofAssociativeRing

variable {E : Type*} [NormedRing E] [NormedAlgebra ℝ E] [FiniteDimensional ℝ E]
  {G X : Type*} [Group G] [TopologicalSpace G] [TopologicalSpace X]
  [MeasurableSpace X] [BorelSpace X] [MulAction G X] [ContinuousSMul G X]
  {ρ : G →* Eˣ} {g : G} {μ ν : Measure X}

/-- A translation conjugates the stabilizer of a measure into that of its image. -/
theorem conj_mem_smulStabilizer (hg : MeasurePreserving (g • ·) μ ν)
    {u : G} (hu : u ∈ μ.smulStabilizer G) : g * u * g⁻¹ ∈ ν.smulStabilizer G := by
  have hi : MeasurePreserving (g⁻¹ • ·) ν μ := MeasurePreserving.symm (MeasurableEquiv.smul g) hg
  have hm : MeasurePreserving (u • ·) μ μ := hu
  change MeasurePreserving ((g * u * g⁻¹) • ·) ν ν
  simpa only [Function.comp_def, mul_smul] using hg.comp (hm.comp hi)

local instance completeCovarianceAlgebra : CompleteSpace E :=
  FiniteDimensional.completeSpace ℝ E

section

variable [FirstCountableTopology G] [HasOuterApproxClosed X] [IsFiniteMeasure μ]
  [IsFiniteMeasure ν] (hρ : Topology.IsClosedEmbedding ρ)

include hρ

theorem conjLinear_mem_lie_stabilizer (hg : MeasurePreserving (g • ·) μ ν)
    {v : E} (hv : v ∈ lieSpace ρ (μ.smulStabilizer G)) :
    conjLinear (ρ g) v ∈ lieSpace ρ (ν.smulStabilizer G) := by
  have hc (η : Measure X) [IsFiniteMeasure η] :
      IsClosed ((η.smulStabilizer G).map ρ : Set Eˣ) :=
    hρ.isClosedMap _ (η.isClosed_smulStabilizer G)
  change v ∈ ((μ.smulStabilizer G).map ρ).linearLieSubalgebra at hv
  change conjLinear (ρ g) v ∈ ((ν.smulStabilizer G).map ρ).linearLieSubalgebra
  rw [Subgroup.mem_linearLieSubalgebra_iff (hc μ), Subgroup.mem_linearLieAlgebra_iff] at hv
  rw [Subgroup.mem_linearLieSubalgebra_iff (hc ν), Subgroup.mem_linearLieAlgebra_iff]
  intro t
  obtain ⟨u, hu, he⟩ := Subgroup.mem_map.mp (hv t)
  refine Subgroup.mem_map.mpr ⟨_, conj_mem_smulStabilizer hg hu, ?_⟩
  rw [map_mul, map_mul, map_inv, he, ← map_smul, semiconj_expUnit,
    TauCeti.ContinuousAut.conj_apply]

theorem lie_stabilizer_eq_map (hg : MeasurePreserving (g • ·) μ ν) :
    lieSpace ρ (ν.smulStabilizer G) =
      (lieSpace ρ (μ.smulStabilizer G)).map (conjLinear (ρ g)) := by
  refine le_antisymm ?_ ?_
  · intro v hv
    have hi : MeasurePreserving (g⁻¹ • ·) ν μ :=
      MeasurePreserving.symm (MeasurableEquiv.smul g) hg
    refine ⟨_, conjLinear_mem_lie_stabilizer hρ hi hv, ?_⟩
    rw [← mul_apply_eq_comp, ← map_mul, ← map_mul, mul_inv_cancel, map_one, map_one,
      one_apply_eq_self]
  · rintro _ ⟨v, hv, rfl⟩
    exact conjLinear_mem_lie_stabilizer hρ hg hv

end

variable [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
  [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X] [HasOuterApproxClosed X]
  [StandardBorelSpace X] [IsFiniteMeasure μ] {P : Subgroup G} [SMulInvariantMeasure P X μ]

/-- A normalizing symmetry transports almost every component Lie algebra. -/
theorem ae_lie_component_eq_map (hρ : Topology.IsClosedEmbedding ρ)
    (hc : IsClosed (P : Set G)) (hn : g ∈ Subgroup.normalizer (P : Set G))
    (hg : MeasurePreserving (g • ·) μ μ) :
    ∀ᵐ x ∂μ, lieSpace ρ ((actionComponentKernel P μ (g • x)).smulStabilizer G) =
      (lieSpace ρ ((actionComponentKernel P μ x).smulStabilizer G)).map (conjLinear (ρ g)) := by
  obtain ⟨Q, hQ, h⟩ := exists_conull_normalizer_covariant hc μ
  filter_upwards [hQ, hg.quasiMeasurePreserving.ae hQ] with x hx hx'
  exact lie_stabilizer_eq_map hρ ⟨hg.measurable, h x hx g hn hx'⟩

end Ratner.Opposite
