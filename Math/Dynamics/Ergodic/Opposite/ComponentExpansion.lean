module

public import Math.Dynamics.Ergodic.Opposite.ComponentContraction
import Math.Dynamics.Ergodic.Action.Decomposition

/-!
# Expanding stabilizers of ergodic components

Let the split element and a unipotent group in its centralizer
generate an ergodic action. Decompose by the expanding stabilizer.
Almost every component has the same expanding stabilizer as the
original measure. This gives the first assertion of MT94, §8.3.
-/

public section

open Set Filter MeasureTheory TauCeti Ratner.LeafEntropy

namespace Ratner.Opposite

variable {G X : Type*} [Group G] [TopologicalSpace G] [TopologicalSpace X]
  [MeasurableSpace X] [BorelSpace X] [StandardBorelSpace X] [MulAction G X] [ContinuousSMul G X]
  {P : Subgroup G} {μ : Measure X} [IsFiniteMeasure μ]
variable [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
  [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X] [HasOuterApproxClosed X]
variable {E : Type*} [NormedRing E] [NormedAlgebra ℝ E] [FiniteDimensional ℝ E]
  {ρ : G →* Eˣ} (hρ : Topology.IsClosedEmbedding ρ) {s : G}
  {ι : Type*} [Fintype ι] {Z : Subgroup G}
  [ErgodicSMul (Subgroup.closure (insert s (Z : Set G))) X μ]
  (C : DiagonalAction (conjLinear (ρ s)) ι) (hz : Z ≤ Subgroup.centralizer {s})
  (hu : ∀ g ∈ Z, IsNilpotent ((ρ g : E) - 1))

include hρ C hz hu

/-- Almost every ergodic component for the expanding stabilizer
has exactly the same expanding stabilizer. -/
theorem ae_expandingStabilizer_eq :
    ∀ᵐ x ∂μ, expandingStabilizer s (actionComponentKernel (expandingStabilizer s μ) μ x) =
      expandingStabilizer s μ := by
  by_cases hzero : μ = 0
  · subst μ
    simp
  have : NeZero μ := ⟨hzero⟩
  let P := expandingStabilizer s μ
  have hi : SMulInvariantMeasure P X μ := invariant_expandingStabilizer s μ
  have hc : IsClosed (P : Set G) := isClosed_expandingStabilizer hρ C μ
  have hr (g : G) (hg : g ∈ insert s (Z : Set G)) : g ∈ μ.smulStabilizer G :=
    measurePreserving_smul (⟨g, Subgroup.subset_closure hg⟩ :
      Subgroup.closure (insert s (Z : Set G))) μ
  have hs := hr s (mem_insert _ _)
  have hn : s ∈ Subgroup.normalizer (P : Set G) := mem_normalizer_expandingStabilizer hs
  have hk : Z ≤ Subgroup.normalizer (P : Set G) := fun g hg ↦
    mem_normalizer_expandingStabilizer_of_commute (hr g (mem_insert_of_mem _ hg))
      (Subgroup.mem_centralizer_singleton_iff.mp (hz hg))
  have hl := ae_lie_component_le (μ := μ) hρ C hc hn hk hu
  have hh := ae_contracting_component_le hρ hc (inv_mem hn) (inv_mem hs) hl
  have : SecondCountableTopology P := Topology.IsEmbedding.subtypeVal.secondCountableTopology
  have hp := ae_smulInvariantMeasure_actionComponentKernel_of_le
    (G := P) (M := P) (μ := μ) le_rfl
  filter_upwards [hh, hp] with x hx hx'
  refine le_antisymm (le_inf hx inf_le_right) ?_
  intro g hg
  exact ⟨measurePreserving_smul (⟨g, hg⟩ : P) (actionComponentKernel P μ x), hg.2⟩

end Ratner.Opposite
