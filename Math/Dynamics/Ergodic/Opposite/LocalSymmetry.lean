module

public import Math.Dynamics.Ergodic.Opposite.ExpandingStabilizer
import TauCeti.Topology.MetricSpace.Polish.LocallyCompact
import Math.LinearAlgebra.Unipotent.Algebraicity.Exponential

/-!
# Local inclusion of stabilizers

The local exponential chart turns Lie algebra inclusion into subgroup
inclusion near the identity. To test this local condition measurably,
exclude all component symmetries in an open set outside the stabilizer
of the original measure.
-/

public section

open Set Filter MeasureTheory TauCeti Ratner.LeafEntropy
open scoped Topology

namespace Ratner.Opposite

attribute [local instance] TauCeti.normedAlgebraRatOfReal
attribute [local instance 100] LieRing.ofAssociativeRing

variable {G : Type*} [Group G] [TopologicalSpace G]
variable {E : Type*} [NormedRing E] [NormedAlgebra ℝ E] [FiniteDimensional ℝ E]
  {ρ : G →* Eˣ}

local instance completeLocalAlgebra : CompleteSpace E :=
  FiniteDimensional.completeSpace ℝ E

/-- Lie algebra inclusion gives local inclusion for closed subgroups. -/
theorem eventually_mem_of_lieSpace_le (hρ : Topology.IsClosedEmbedding ρ)
    {A B : Subgroup G} (ha : IsClosed (A : Set G)) (hb : IsClosed (B : Set G))
    (h : lieSpace ρ A ≤ lieSpace ρ B) : ∀ᶠ g in 𝓝 (1 : G), g ∈ A → g ∈ B := by
  apply (eventually_nhdsWithin_iff (s := (A : Set G)) (p := fun g ↦ g ∈ B)).mp
  rw [nhdsWithin_eq_map_subtypeVal (show (1 : G) ∈ (A : Set G) from A.one_mem), eventually_map]
  let f (a : A) : A.map ρ := ⟨ρ a, Subgroup.mem_map_of_mem ρ a.property⟩
  have hf : Continuous f := (hρ.continuous.comp continuous_subtypeVal).subtype_mk _
  have ht : Tendsto f (𝓝 1) (𝓝 1) := by
    have h1 : f 1 = 1 := Subtype.ext (map_one ρ)
    exact h1 ▸ hf.tendsto 1
  filter_upwards [ht.eventually (eventually_exists_expUnit_of_isClosed
    (hρ.isClosedMap _ ha))] with g hg
  obtain ⟨x, hx, he⟩ := hg
  have ha' := (Subgroup.mem_linearLieSubalgebra_iff (hρ.isClosedMap _ ha)).mpr hx
  have hb' := (Subgroup.mem_linearLieSubalgebra_iff (hρ.isClosedMap _ hb)).mp (h ha')
  have hm := Subgroup.mem_linearLieAlgebra_iff.mp hb' 1
  rw [one_smul, he] at hm
  exact (Subgroup.mem_map_iff_mem hρ.injective).mp hm

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
  [StandardBorelSpace X] [MulAction G X] [ContinuousSMul G X] [HasOuterApproxClosed X]
  [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
  (P : Subgroup G) (μ : Measure X) [IsFiniteMeasure μ]

/-- Local inclusion over an open test set is measurable up to null sets. -/
theorem nullMeasurableSet_local_symmetry {U : Set G} (hu : IsOpen U) :
    NullMeasurableSet {x | ∀ g ∈ U, g ∈ (actionComponentKernel P μ x).smulStabilizer G →
      g ∈ μ.smulStabilizer G} μ := by
  let := borel G
  let : BorelSpace G := ⟨rfl⟩
  have := TauCeti.polishSpace_of_weaklyLocallyCompactSpace G
  have ho : IsOpen (U \ (μ.smulStabilizer G : Set G)) := hu.sdiff (μ.isClosed_smulStabilizer G)
  have hh := ((ho.measurableSet.preimage measurable_fst).inter
    (measurableSet_component_stabilizer P μ)).nullMeasurableSet_image_snd (μ := μ)
  convert hh.compl using 1
  ext x
  simp
  grind

end Ratner.Opposite
