module

public import Math.Dynamics.Ergodic.Opposite.ConnectedSymmetry
public import Math.Dynamics.Ergodic.Opposite.Normal

/-!
# The expanding subgroup of a measure stabilizer

The expanding symmetries of a measure form a closed connected subgroup
when the split element preserves the measure. Symmetries that commute
with the split element normalize this subgroup.
-/

@[expose] public section

open Set MeasureTheory TauCeti Ratner.LeafEntropy

namespace Ratner.Opposite

variable {G X : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] [MulAction G X] [ContinuousSMul G X]
  {s : G} {μ : Measure X}

/-- The part of the measure stabilizer expanded by the split element. -/
noncomputable def expandingStabilizer (s : G) (μ : Measure X) : Subgroup G :=
  μ.smulStabilizer G ⊓ contractingSubgroup s⁻¹

theorem invariant_expandingStabilizer (s : G) (μ : Measure X) :
    SMulInvariantMeasure (expandingStabilizer s μ) X μ := by
  constructor
  intro g A ha
  have h : MeasurePreserving ((g : G) • ·) μ μ := g.property.1
  exact h.measure_preimage ha.nullMeasurableSet

theorem mem_normalizer_expandingStabilizer_of_commute {g : G}
    (hg : g ∈ μ.smulStabilizer G) (hc : Commute g s) :
    g ∈ Subgroup.normalizer (expandingStabilizer s μ : Set G) :=
  Subgroup.inf_normalizer_le_normalizer_inf
    ⟨Subgroup.le_normalizer hg, centralizer_le_normalizer_contracting s⁻¹
      (Subgroup.mem_centralizer_singleton_iff.mpr hc.inv_right)⟩

theorem mem_normalizer_expandingStabilizer (hs : s ∈ μ.smulStabilizer G) :
    s ∈ Subgroup.normalizer (expandingStabilizer s μ : Set G) :=
  mem_normalizer_expandingStabilizer_of_commute hs (Commute.refl s)

variable {E : Type*} [NormedRing E] [NormedAlgebra ℝ E] [FiniteDimensional ℝ E]
variable {ρ : G →* Eˣ} (hρ : Topology.IsClosedEmbedding ρ)

include hρ in
/-- Contraction implies connectedness in a closed linear group. -/
theorem connected_of_le_contracting {H : Subgroup G} (hc : IsClosed (H : Set G))
    (hn : s ∈ Subgroup.normalizer (H : Set G)) (h : H ≤ contractingSubgroup s) :
    ConnectedSpace H := by
  apply isConnected_iff_connectedSpace.mp
  refine ⟨⟨1, H.one_mem⟩, hρ.isEmbedding.isInducing.isPreconnected_image.mp ?_⟩
  rw [← Subgroup.coe_map]
  have hm : H.map ρ ≤ contractingSubgroup (ρ s) := by
    rintro _ ⟨g, hg, rfl⟩
    exact (map_mem_contracting_iff hρ s g).mpr (h hg)
  have := connected_of_contracting (hρ.isClosedMap _ hc) (map_mem_normalizer ρ hn) hm
  exact isPreconnected_iff_preconnectedSpace.mpr inferInstance

variable [FirstCountableTopology G] [HasOuterApproxClosed X] [IsFiniteMeasure μ]
  {ι : Type*} [Fintype ι] (C : DiagonalAction (conjLinear (ρ s)) ι)

include hρ C

theorem isClosed_expandingStabilizer (μ : Measure X) [IsFiniteMeasure μ] :
    IsClosed (expandingStabilizer s μ : Set G) :=
  (μ.isClosed_smulStabilizer G).inter
    (isClosed_contractingSubgroup (C.inverse.splitCoordinates hρ))

theorem connected_expandingStabilizer (hs : s ∈ μ.smulStabilizer G) :
    ConnectedSpace (expandingStabilizer s μ) :=
  connected_of_le_contracting hρ (isClosed_expandingStabilizer hρ C μ)
    (inv_mem (mem_normalizer_expandingStabilizer hs)) inf_le_right

end Ratner.Opposite
