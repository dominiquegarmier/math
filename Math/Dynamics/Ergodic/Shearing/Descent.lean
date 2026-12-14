module

public import Math.LinearAlgebra.Radical
public import Math.Dynamics.Ergodic.Opposite.Normal
import Math.Dynamics.Ergodic.LeafEntropy.MatrixDiagonal
import Mathlib.Topology.Algebra.Group.ClosedSubgroup

/-!
# Descent through the normal core of a stabilizer

The split symmetry from a transverse return cannot have both contraction
groups inside the stabilizer. Otherwise the closed subgroup they generate
would be normal and would lie in the normal core of the stabilizer.
-/

public section

open Matrix Topology Ratner.LeafEntropy Ratner.Opposite
open scoped Matrix.Norms.Operator

namespace Ratner.SplitTests

variable {ι G : Type*} [Fintype ι] [DecidableEq ι] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [ConnectedSpace G] {ρ : G →* GeneralLinearGroup ι ℝ}
  {L U : Subgroup G}
  {s : G} {g : GeneralLinearGroup ι ℝ}

/-- The closed join of the contraction groups escapes any closed
subgroup whose normal core defines the transverse slice for the tests. -/
theorem not_splitKernel_le_of_radicalSlice
    (h : SplitTests (U.map ρ) ((L ⊓ Subgroup.normalizer (U : Set G)).map ρ ⊓
      (U.map ρ ⊔ radicalSlice ρ.range (L.normalCore.map ρ)).topologicalClosure)
      (invariantLevel (U.map ρ) ρ.range) (testDegree ι) g (ρ s))
    (hρ : IsClosedEmbedding ρ) (hL : IsClosed (L : Set G))
    (hp : ∀ u ∈ U, IsNilpotent ((ρ u).val - 1)) : ¬splitKernel s ≤ L := by
  have : ConnectedSpace ρ.range :=
    isConnected_iff_connectedSpace.mp (isConnected_range hρ.continuous)
  have hn : ρ.range ≤
      Subgroup.normalizer (L.normalCore.map ρ : Set (GeneralLinearGroup ι ℝ)) := by
    rw [ρ.range_eq_map]
    exact (Subgroup.map_mono Subgroup.le_normalizer_of_normal).trans
      (Subgroup.le_normalizer_map ρ)
  have hp' : ∀ v ∈ U.map ρ, IsNilpotent (v.val - 1) := by
    rintro _ ⟨u, hu, rfl⟩
    exact hp _ hu
  obtain ⟨_, ⟨a, rfl⟩, ha⟩ := h.exists_commutator_notMem_of_radicalSlice
    hρ.isClosed_range hn (Subgroup.map_le_range ρ U)
    (le_trans inf_le_left (Subgroup.map_le_range ρ _)) hp' h.mem.2
    (hρ.isClosedMap _ (L.normalCore_isClosed hL))
  obtain ⟨b, _, hr, he⟩ := h.split
  let D := DiagonalAction.ofMatrix (s := ρ s) b hr he
  have := splitKernel_normal D hρ
  intro hle
  apply ha
  have hm := Subgroup.normal_le_normalCore.mpr hle (commutator_mem_splitKernel D hρ a)
  exact ⟨_, hm, by simp⟩

end Ratner.SplitTests
