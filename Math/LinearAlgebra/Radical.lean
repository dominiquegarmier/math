module

public import Math.LinearAlgebra.Radical.Product
public import Math.LinearAlgebra.Radical.Weights
public import Math.LinearAlgebra.Radical.Flag
public import Math.LinearAlgebra.InvariantTests.Central
import Math.Dynamics.Ergodic.LeafEntropy.MatrixDiagonal

/-!
# Detecting a split symmetry modulo a normal subgroup

Consider a split symmetry from the invariant tests and the closure of
the product of the unipotent subgroup with the radical slice. If every
nonneutral weight lay in the normal Lie algebra, the symmetry would
commute with the ambient group on the quotients of the radical filtration.
The determinant tests rule this out. Thus a commutator escapes the normal
subgroup, as required in the real case of MT94 §8.2(c).
-/

public section

open Matrix Ratner.LeafEntropy
open scoped Matrix.Norms.Operator

attribute [local instance 100] LieRing.ofAssociativeRing

namespace Ratner.SplitTests

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {U F H N : Subgroup (GeneralLinearGroup ι ℝ)} {g s : GeneralLinearGroup ι ℝ}
  [ConnectedSpace H] (h : SplitTests U F (invariantLevel U H) (testDegree ι) g s)
  (hH : IsClosed (H : Set (GeneralLinearGroup ι ℝ)))
  (hn : H ≤ Subgroup.normalizer (N : Set (GeneralLinearGroup ι ℝ)))
  (hu : U ≤ H) (hf : F ≤ H) (hp : ∀ u ∈ U, IsNilpotent (u.val - 1))
  (hs : s ∈ (U ⊔ radicalSlice H N).topologicalClosure)

include h hH hn hu hf hp hs

/-- The adjoint action of the selected split element has a nonneutral
weight vector outside the normal Lie algebra. -/
theorem exists_weight_notMem_of_radicalSlice :
    ∃ r : ℝ, r ≠ 1 ∧ ∃ x ∈ H.linearLieSubalgebra, conjLinear s x = r • x ∧
      x ∉ N.linearLieSubalgebra := by
  by_contra! hw
  have hle : H ≤ H.ambientConnectedComponentOfOne := by
    change (H : Set (GeneralLinearGroup ι ℝ)) ⊆ ↑H.ambientConnectedComponentOfOne
    rw [Subgroup.coe_ambientConnectedComponentOfOne]
    exact (isConnected_iff_connectedSpace.mpr (inferInstance : ConnectedSpace H)).isPreconnected
      |>.subset_connectedComponentIn H.one_mem Set.Subset.rfl
  obtain ⟨b, r, hr, he⟩ := h.split
  let D := DiagonalAction.ofMatrix (s := s) b hr he
  have hc (x : Matrix ι ι ℝ) (hx : x ∈ H.linearLieSubalgebra) :=
    conj_sub_mem_matrixDerivedRadical_of_weights D hH hn hu hp hs (hle (hf h.mem)) hw hx
  apply h.not_commuting_on_flag hp hu hf (radicalFiltration H) (monotone_radicalFiltration H)
    (radicalFiltration_zero H) (eventually_radicalFiltration_eq_top H).exists
    (fun _ _ ha _ hv ↦ mulVec_mem_radicalFiltration ha hv)
  exact fun i _ ha ↦ commutator_mulVec_mem_radicalFiltration hH (hf h.mem) (hle (hu ha))
    hc i

/-- The selected split element does not centralize the ambient group
modulo the closed normal subgroup. -/
theorem exists_commutator_notMem_of_radicalSlice
    (hN : IsClosed (N : Set (GeneralLinearGroup ι ℝ))) :
    ∃ x ∈ H, x * s * x⁻¹ * s⁻¹ ∉ N := by
  obtain ⟨_, hr, _, hx, he, hne⟩ := h.exists_weight_notMem_of_radicalSlice hH hn hu hf hp hs
  by_contra! hc
  exact hne (mem_linearLieSubalgebra_of_weight_of_commutator_mem hH hN hc hx hr he)

end Ratner.SplitTests
