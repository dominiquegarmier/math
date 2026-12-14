module

public import Math.Dynamics.Ergodic.Opposite.ExponentKernel
public import Math.Dynamics.Ergodic.Opposite.Entropy

/-!
# The normal subgroup of measure symmetries

After opposite invariance, the two determinant identities and inclusion
of all negative directions imply that both full contraction groups
preserve the measure. Their closed join is normal when the ambient
group is connected. It contains every commutator with the split element.
-/

public section

open Set Filter MeasureTheory MulAction Ratner.LeafEntropy
open scoped Topology

namespace Ratner.Opposite

variable {E : Type*} [NormedRing E] [NormedAlgebra ℝ E] [FiniteDimensional ℝ E]
  {G ι : Type*} [Group G] [Fintype ι] {ρ : G →* Eˣ} {s : G} {P : Subgroup G}
  (C : DiagonalAction (conjLinear (ρ s)) ι)
  [TopologicalSpace G] [IsTopologicalGroup G] [FirstCountableTopology G]
  {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
  [HasOuterApproxClosed X] [MulAction G X] [ContinuousSMul G X]
  {μ : Measure X} [IsFiniteMeasure μ] [ConnectedSpace P]
  (hρ : Topology.IsClosedEmbedding ρ)
  (hn : s ∈ Subgroup.normalizer (P : Set G)) (hc : IsClosed (P : Set G))
  (hp : P ≤ contractingSubgroup s⁻¹) (hi : SMulInvariantMeasure P X μ)
  (hneg : ∀ x ∈ ambientSpace ρ, Tendsto (fun n ↦ (conjLinear (ρ s))^[n] x) atTop (𝓝 0) →
    x ∈ restrictedSpace C P)
  (ha1 : LinearMap.det ((conjLinear (ρ s)).restrict (ambientSpace_invariant ρ s)) = 1)

include hρ hn hc hp hi hneg ha1

/-- The two full contraction groups generate measure symmetries. -/
theorem splitKernel_le_stabilizer
    (hm : SMulInvariantMeasure (restrictedGroup C P) X μ)
    (hd1 : LinearMap.det ((conjLinear (ρ s)).restrict (restrictedSpace_invariant C hn)) = 1) :
    splitKernel s ≤ μ.smulStabilizer G := by
  apply Subgroup.topologicalClosure_minimal _ _ (μ.isClosed_smulStabilizer G)
  have h₁ : restrictedGroup C P ≤ μ.smulStabilizer G :=
    fun g hg ↦ measurePreserving_smul (⟨g, hg⟩ : restrictedGroup C P) μ
  have h₂ : P ≤ μ.smulStabilizer G := fun g hg ↦ measurePreserving_smul (⟨g, hg⟩ : P) μ
  rw [restrictedGroup_eq_contracting C hρ hc hneg] at h₁
  rw [expanding_eq_of_det_eq_one C hρ hn hc hp hneg ha1 hd1] at h₂
  exact sup_le h₁ h₂

/-- Each commutator with the split element preserves the measure. -/
theorem commutator_mem_stabilizer [ConnectedSpace G]
    (hm : SMulInvariantMeasure (restrictedGroup C P) X μ)
    (hd1 : LinearMap.det ((conjLinear (ρ s)).restrict (restrictedSpace_invariant C hn)) = 1)
    (g : G) : g * s * g⁻¹ * s⁻¹ ∈ μ.smulStabilizer G :=
  splitKernel_le_stabilizer C hρ hn hc hp hi hneg ha1 hm hd1
    (commutator_mem_splitKernel C hρ g)

end Ratner.Opposite
