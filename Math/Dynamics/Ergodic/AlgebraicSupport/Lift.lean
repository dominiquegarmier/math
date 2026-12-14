module

public import Math.Dynamics.Ergodic.AlgebraicSupport.Restriction
public import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
import Math.Topology.Algebra.Group.DiscreteStabilizer
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import TauCeti.Topology.MetricSpace.Polish.LocallyCompact

/-!
# From minimal algebraic support to measure classification

Take a minimal algebraic support in the original group. The identity
component of the resulting subgroup has a conull orbit. Model this
orbit by the quotient of the component by a discrete stabilizer.
The group in the model is connected and has full minimal support.
-/

@[expose] public section

open Set MeasureTheory MulAction Matrix Topology

namespace Ratner

universe u v

/-- Measure classification for a connected group with full minimal
support. The group and its space can both have universe `u`. -/
def MinimalMeasureClassification (ι : Type v) [Fintype ι] [DecidableEq ι] : Prop :=
  ∀ {K Y : Type u} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [T2Space K]
    [ConnectedSpace K] [SecondCountableTopology K] [LocallyCompactSpace K]
    [MeasurableSpace K] [BorelSpace K] [TopologicalSpace Y] [T2Space Y]
    [LocallyCompactSpace Y] [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y]
    [StandardBorelSpace Y] [HasOuterApproxClosed Y] [MulAction K Y] [ContinuousSMul K Y]
    [IsPretransitive K Y] {ν : Measure Y} [IsProbabilityMeasure ν]
    {W : Subgroup K} [ErgodicSMul W Y ν] {σ : K →* GeneralLinearGroup ι ℝ},
    IsClosedEmbedding σ → GeneratedByFlows W (fun g ↦ IsNilpotent ((σ g).val - 1)) →
      ∀ y : Y, [DiscreteTopology (stabilizer K y)] →
        MinimalSupport (matrixCoordinates σ) y ν univ → ν.HasClosedHomogeneousOrbit W

variable {G : Type u} {ι : Type v} {X : Type*} [Fintype ι] [DecidableEq ι]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X] [MeasurableSpace X]
  [BorelSpace X] [MulAction G X] [ContinuousSMul G X] [IsPretransitive G X]
  {μ : Measure X} [IsProbabilityMeasure μ] {U : Subgroup G} [ErgodicSMul U X μ]
  {ρ : G →* GeneralLinearGroup ι ℝ}
  (hρ : IsClosedEmbedding ρ) (hU : GeneratedByFlows U (fun g ↦ IsNilpotent ((ρ g).val - 1)))

include hρ hU

/-- Apply the minimal support case on the quotient of a connected
subgroup by the stabilizer of the given base point. -/
theorem MinimalSupport.hasClosedHomogeneousOrbit_of_conull {H K : Subgroup G}
    {x : X} [DiscreteTopology (stabilizer G x)]
    (h : MinimalSupport (matrixCoordinates ρ) x μ (H : Set G))
    [ConnectedSpace K] (hUK : U ≤ K) (hKH : K ≤ H)
    (hK : IsClosed (K : Set G)) (hfull : μ (orbit K x)ᶜ = 0)
    (hm : MinimalMeasureClassification.{u, v} ι) : μ.HasClosedHomogeneousOrbit U := by
  have := secondCountableTopology_of_closed_linear hρ
  have := locallyCompactSpace_of_closed_linear hρ
  have : SecondCountableTopology K := inferInstanceAs (SecondCountableTopology (K : Set G))
  have : LocallyCompactSpace K := hK.locallyCompactSpace
  let _ : MeasurableSpace K := borel K
  have : BorelSpace K := ⟨rfl⟩
  let S := stabilizer K x
  have : DiscreteTopology S := discreteTopology_stabilizer_subgroup (y := x) K
  have : IsClosed (S : Set K) := Subgroup.isClosed_of_discreteTopology
  let _ : MeasurableSpace (K ⧸ S) := borel _
  have : BorelSpace (K ⧸ S) := ⟨rfl⟩
  have := TauCeti.polishSpace_of_weaklyLocallyCompactSpace (K ⧸ S)
  let f := ofQuotientStabilizer K x
  have hc : Continuous f :=
    QuotientGroup.isOpenQuotientMap_mk.continuous_comp_iff.mp
      (show Continuous (fun k : K ↦ k • x) from continuous_id.smul continuous_const)
  have hf := hc.measurableEmbedding (injective_ofQuotientStabilizer K x)
  have he : ∀ (k : K) y, f (k • y) = k • f y := ofQuotientStabilizer_smul K x
  let ν := μ.comap f
  have hμ : ν.map f = μ := by
    rw [show ν = μ.comap f from rfl, hf.map_comap]
    apply Measure.restrict_eq_self_of_ae_mem
    filter_upwards [show ∀ᵐ z ∂μ, z ∈ orbit K x from hfull] with z hz
    obtain ⟨k, rfl⟩ := hz
    exact ⟨QuotientGroup.mk k, rfl⟩
  have : IsProbabilityMeasure (ν.map f) := by rw [hμ]; infer_instance
  have : IsProbabilityMeasure ν := Measure.isProbabilityMeasure_of_map hf.measurable.aemeasurable
  have := ergodicSMul_subgroupOf_of_embedding hf he hμ hUK
  let σ := ρ.comp K.subtype
  have hσ : IsClosedEmbedding σ := hρ.comp hK.isClosedEmbedding_subtypeVal
  let y : K ⧸ S := QuotientGroup.mk (1 : K)
  have := discreteTopology_stabilizer_quotient S y
  have hy : f y = x := one_smul K x
  have hmin : MinimalSupport (matrixCoordinates σ) y ν univ :=
    h.univ_of_embedding hf he hμ hKH hy
  apply hasClosedHomogeneousOrbit_of_embedding hf he hμ hK hUK x
  exact hm hσ (hU.subgroupOf hUK) y hmin

/-- Measure classification on a transitive space follows from the
connected case with full minimal support. The initial action only
needs a discrete point stabilizer. -/
theorem hasClosedHomogeneousOrbit_of_minimal [μ.InnerRegularCompactLTTop]
    (x : X) [DiscreteTopology (stabilizer G x)] (hm : MinimalMeasureClassification.{u, v} ι) :
    μ.HasClosedHomogeneousOrbit U := by
  have := secondCountableTopology_of_closed_linear hρ
  have := locallyCompactSpace_of_closed_linear hρ
  have := hU.connectedSpace
  have hp : μ ((fun g : G ↦ g • x) '' univ) ≠ 0 := by
    rw [image_univ, ← show orbit G x = range (fun g : G ↦ g • x) from rfl,
      orbit_eq_univ, measure_univ]
    exact one_ne_zero
  obtain ⟨H, a, hUH, hH, _, hmin, hfull⟩ :=
    minimal_algebraic_support hρ hU (AlgebraicSet.univ _) hp
  let K := H.ambientConnectedComponentOfOne
  have : ConnectedSpace K := isConnected_iff_connectedSpace.mp
    ⟨⟨1, K.one_mem⟩, H.isPreconnected_ambientConnectedComponentOfOne⟩
  have hUK : U ≤ K := by
    change (U : Set G) ⊆ (H.ambientConnectedComponentOfOne : Set G)
    rw [Subgroup.coe_ambientConnectedComponentOfOne]
    have hu : IsPreconnected (U : Set G) :=
      isPreconnected_iff_preconnectedSpace.mpr inferInstance
    exact hu.subset_connectedComponentIn U.one_mem hUH
  have := discreteTopology_stabilizer_of_isPretransitive (G := G) x (a • x)
  exact hmin.hasClosedHomogeneousOrbit_of_conull hρ hU hUK H.ambientConnectedComponentOfOne_le
    (Subgroup.isClosed_ambientConnectedComponentOfOne hH) hfull hm

/-- The reduction for the quotient of a real linear group by any
discrete subgroup. -/
theorem hasClosedHomogeneousOrbit_quotient_of_minimal {Γ : Subgroup G} [DiscreteTopology Γ]
    [MeasurableSpace (G ⧸ Γ)] [BorelSpace (G ⧸ Γ)] {ν : Measure (G ⧸ Γ)}
    [IsProbabilityMeasure ν] [ErgodicSMul U (G ⧸ Γ) ν]
    (hm : MinimalMeasureClassification.{u, v} ι) : ν.HasClosedHomogeneousOrbit U := by
  have := secondCountableTopology_of_closed_linear hρ
  have := locallyCompactSpace_of_closed_linear hρ
  have : IsClosed (Γ : Set G) := Subgroup.isClosed_of_discreteTopology
  have := TauCeti.polishSpace_of_weaklyLocallyCompactSpace (G ⧸ Γ)
  have := discreteTopology_stabilizer_quotient Γ (QuotientGroup.mk (1 : G))
  exact hasClosedHomogeneousOrbit_of_minimal hρ hU (QuotientGroup.mk (1 : G)) hm

end Ratner
