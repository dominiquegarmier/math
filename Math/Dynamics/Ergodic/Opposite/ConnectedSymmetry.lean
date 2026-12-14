module

public import Math.Dynamics.Ergodic.Opposite.ComponentSymmetry

/-!
# Connected symmetries of component measures

The identity component of a closed subgroup is a closed connected subgroup.
The Lie algebra inclusion for the stabilizers therefore applies to every
continuous family of symmetries through the identity with connected domain.
-/

public section

open Set MeasureTheory TauCeti Ratner.LeafEntropy
open scoped Topology

namespace Ratner.Opposite

attribute [local instance] TauCeti.normedAlgebraRatOfReal
attribute [local instance 100] LieRing.ofAssociativeRing

variable {E : Type*} [NormedRing E] [NormedAlgebra ℝ E] [FiniteDimensional ℝ E]
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {ρ : G →* Eˣ} (hρ : Topology.IsClosedEmbedding ρ)

include hρ in
/-- The identity component of a closed subgroup lies in every closed
subgroup whose Lie algebra contains its Lie algebra. -/
theorem connectedComponent_le_of_lieSpace_le {A B : Subgroup G}
    (ha : IsClosed (A : Set G)) (hb : IsClosed (B : Set G))
    (h : lieSpace ρ A ≤ lieSpace ρ B) :
    (Subgroup.connectedComponentOfOne A).map A.subtype ≤ B := by
  let K := (Subgroup.connectedComponentOfOne A).map A.subtype
  have hk : K ≤ A := by
    rintro _ ⟨a, _, rfl⟩
    exact a.property
  have hc : IsClosed (K : Set G) :=
    ha.isClosedEmbedding_subtypeVal.isClosedMap _ isClosed_connectedComponent
  have hp : IsPreconnected (K : Set G) :=
    isPreconnected_connectedComponent.image _ continuous_subtypeVal.continuousOn
  refine (Subgroup.map_le_map_iff_of_injective hρ.injective).mp
    (Subgroup.le_of_linearLieSubalgebra_le (hρ.isClosedMap _ hc)
      (hp.image _ hρ.continuous.continuousOn) (hρ.isClosedMap _ hb) ?_)
  exact (Subgroup.linearLieSubalgebra_mono (Subgroup.map_mono hk)).trans h

include hρ in
/-- A continuous family through the identity lies in the identity component. -/
theorem mem_of_lieSpace_le {A B : Subgroup G}
    (ha : IsClosed (A : Set G)) (hb : IsClosed (B : Set G))
    (h : lieSpace ρ A ≤ lieSpace ρ B) {T : Type*} [TopologicalSpace T] [PreconnectedSpace T]
    {u : T → G} (hu : Continuous u) {t₀ : T} (h₀ : u t₀ = 1) (hm : ∀ t, u t ∈ A) (t : T) :
    u t ∈ B := by
  let f (r : T) : A := ⟨u r, hm r⟩
  have hf : Continuous f := hu.subtype_mk _
  have hone : (1 : A) ∈ range f := ⟨t₀, Subtype.ext h₀⟩
  exact connectedComponent_le_of_lieSpace_le hρ ha hb h
    ⟨f t, (isPreconnected_range hf).subset_connectedComponent hone (mem_range_self t), rfl⟩

variable {X : Type*} [TopologicalSpace X]
  [MeasurableSpace X] [BorelSpace X] [StandardBorelSpace X] [MulAction G X] [ContinuousSMul G X]
  {P : Subgroup G} {μ : Measure X} [IsFiniteMeasure μ]
variable [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
  [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X] [HasOuterApproxClosed X]
  {ι : Type*} [Fintype ι] {s : G} {Z : Subgroup G} [SMulInvariantMeasure P X μ]
  [ErgodicSMul (Subgroup.closure (insert s (Z : Set G))) X μ]
  (C : DiagonalAction (conjLinear (ρ s)) ι) (hc : IsClosed (P : Set G))
  (hs : s ∈ Subgroup.normalizer (P : Set G))
  (hz : Z ≤ Subgroup.normalizer (P : Set G)) (hu : ∀ g ∈ Z, IsNilpotent ((ρ g : E) - 1))

include C hρ hc hs hz hu

/-- Almost every component has no continuous family of symmetries
through the identity outside the stabilizer of the original measure. -/
theorem ae_connected_component_le [NeZero μ] :
    ∀ᵐ x ∂μ, ∀ u : ℝ → G, Continuous u → u 0 = 1 →
      (∀ t, u t ∈ (actionComponentKernel P μ x).smulStabilizer G) →
      ∀ t, u t ∈ μ.smulStabilizer G := by
  filter_upwards [ae_lie_component_le (μ := μ) hρ C hc hs hz hu] with x hx u huc hu0 hm
  exact mem_of_lieSpace_le hρ (Measure.isClosed_smulStabilizer G _)
    (Measure.isClosed_smulStabilizer G _) hx huc hu0 hm

end Ratner.Opposite
