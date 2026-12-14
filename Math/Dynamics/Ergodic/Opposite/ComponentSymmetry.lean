module

public import Math.Dynamics.Ergodic.Opposite.LieCovariance
public import Math.Dynamics.Ergodic.Opposite.Generated

/-!
# Infinitesimal symmetries of component measures

A split element and unipotent elements act ergodically and normalize
the group used in the decomposition. Recurrence makes the Lie algebras
of the component stabilizers constant almost everywhere. Integrating
their exponential symmetries gives symmetries of the original measure.
-/

public section

open Set Filter MeasureTheory TauCeti Ratner.LeafEntropy
open scoped Topology

namespace Ratner.Opposite

attribute [local instance] TauCeti.normedAlgebraRatOfReal
attribute [local instance 100] LieRing.ofAssociativeRing

variable {G X : Type*} [Group G] [TopologicalSpace G] [TopologicalSpace X]
  [MeasurableSpace X] [BorelSpace X] [StandardBorelSpace X] [MulAction G X] [ContinuousSMul G X]
  {P : Subgroup G} {μ : Measure X} [IsFiniteMeasure μ]

/-- A transformation that preserves almost every component preserves the measure. -/
theorem mem_stabilizer_of_ae_component {g : G}
    (h : ∀ᵐ x ∂μ, g ∈ (actionComponentKernel P μ x).smulStabilizer G) :
    g ∈ μ.smulStabilizer G := by
  have hm : Measurable (g • · : X → X) := (continuous_const_smul g).measurable
  refine ⟨hm, ?_⟩
  apply Measure.ext
  intro A ha
  rw [Measure.map_apply hm ha, measure_eq_lintegral_actionComponentKernel (M := P) (hm ha),
    measure_eq_lintegral_actionComponentKernel (M := P) ha]
  refine lintegral_congr_ae (h.mono fun x hx ↦ ?_)
  have he : MeasurePreserving (g • ·) (actionComponentKernel P μ x)
      (actionComponentKernel P μ x) := hx
  exact he.measure_preimage ha.nullMeasurableSet

variable {E : Type*} [NormedRing E] [NormedAlgebra ℝ E] [FiniteDimensional ℝ E]
  {ρ : G →* Eˣ} (hρ : Topology.IsClosedEmbedding ρ)

local instance completeSymmetryAlgebra : CompleteSpace E :=
  FiniteDimensional.completeSpace ℝ E

include hρ in
/-- All almost sure infinitesimal symmetries integrate to infinitesimal symmetries. -/
theorem mem_lie_of_ae_component [FirstCountableTopology G] [HasOuterApproxClosed X]
    [NeZero μ] {v : E}
    (h : ∀ᵐ x ∂μ, v ∈ lieSpace ρ ((actionComponentKernel P μ x).smulStabilizer G)) :
    v ∈ lieSpace ρ (μ.smulStabilizer G) := by
  have hc (η : Measure X) [IsFiniteMeasure η] :
      IsClosed ((η.smulStabilizer G).map ρ : Set Eˣ) :=
    hρ.isClosedMap _ (η.isClosed_smulStabilizer G)
  change v ∈ ((μ.smulStabilizer G).map ρ).linearLieSubalgebra
  rw [Subgroup.mem_linearLieSubalgebra_iff (hc μ), Subgroup.mem_linearLieAlgebra_iff]
  intro t
  have ht : ∀ᵐ x ∂μ, TauCeti.expUnit (t • v) ∈
      ((actionComponentKernel P μ x).smulStabilizer G).map ρ := by
    filter_upwards [h] with x hx
    exact Subgroup.mem_linearLieAlgebra_iff.mp
      ((Subgroup.mem_linearLieSubalgebra_iff (hc _)).mp hx) t
  obtain ⟨_, g, _, he⟩ := ht.exists
  refine Subgroup.mem_map.mpr ⟨g, mem_stabilizer_of_ae_component (P := P) ?_, he⟩
  filter_upwards [ht] with x hx
  obtain ⟨a, ha, he'⟩ := Subgroup.mem_map.mp hx
  exact hρ.injective (he'.trans he.symm) ▸ ha

variable [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
  [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X] [HasOuterApproxClosed X]
  {ι : Type*} [Fintype ι] {s : G} {Z : Subgroup G} [SMulInvariantMeasure P X μ]
  [ErgodicSMul (Subgroup.closure (insert s (Z : Set G))) X μ]
  (C : DiagonalAction (conjLinear (ρ s)) ι) (hc : IsClosed (P : Set G))
  (hs : s ∈ Subgroup.normalizer (P : Set G))
  (hz : Z ≤ Subgroup.normalizer (P : Set G)) (hu : ∀ g ∈ Z, IsNilpotent ((ρ g : E) - 1))

include C hρ hc hs hz hu

/-- Almost every component has no infinitesimal symmetry outside the
Lie algebra of the stabilizer of the original measure. -/
theorem ae_lie_component_le [NeZero μ] :
    ∀ᵐ x ∂μ, lieSpace ρ ((actionComponentKernel P μ x).smulStabilizer G) ≤
      lieSpace ρ (μ.smulStabilizer G) := by
  have h := ae_subspace_le_of_generated C hu (nullMeasurableSet_meets_component_lie P μ hρ)
  have he (g : G) (hg : g ∈ insert s (Z : Set G)) :
      ∀ᵐ x ∂μ, lieSpace ρ ((actionComponentKernel P μ (g • x)).smulStabilizer G) =
        (lieSpace ρ ((actionComponentKernel P μ x).smulStabilizer G)).map (conjLinear (ρ g)) :=
    ae_lie_component_eq_map hρ hc (by
      rcases hg with rfl | hg
      · exact hs
      · exact hz hg)
      (measurePreserving_smul (⟨g, Subgroup.subset_closure hg⟩ :
        Subgroup.closure (insert s (Z : Set G))) μ)
  filter_upwards [h he] with x hx v hv
  exact mem_lie_of_ae_component hρ (hx.mono fun y hy ↦ hy hv)

end Ratner.Opposite
