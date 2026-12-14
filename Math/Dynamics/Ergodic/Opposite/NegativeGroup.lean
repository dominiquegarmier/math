module

public import Math.Dynamics.Ergodic.Opposite.CoreLie

/-!
# The opposite subgroup

Intersect the contracting group with the stabilizer of the invariant
core. The Lie algebra of this closed subgroup consists exactly of the
negative weights of the core.
-/

@[expose] public section

open Set Filter Ratner.LeafEntropy
open scoped Topology

namespace Ratner.Opposite

attribute [local instance] TauCeti.normedAlgebraRatOfReal
attribute [local instance 100] LieRing.ofAssociativeRing

variable {E : Type*} [NormedRing E] [NormedAlgebra ℝ E] [FiniteDimensional ℝ E]
  {ι : Type*} [Fintype ι] {s : Eˣ} {P : Subgroup Eˣ}
  (C : DiagonalAction (conjLinear s) ι)

/-- The subgroup of the contracting group that preserves the invariant core. -/
noncomputable def negativeGroup (P : Subgroup Eˣ) : Subgroup Eˣ :=
  contractingSubgroup s ⊓ spaceStabilizer (coreSpace C P)

theorem negativeGroup_le (P : Subgroup Eˣ) : negativeGroup C P ≤ contractingSubgroup s :=
  inf_le_left

theorem isClosed_negativeGroup (P : Subgroup Eˣ) : IsClosed (negativeGroup C P : Set Eˣ) :=
  (closed_contracting C).inter (isClosed_spaceStabilizer _)

/-- The split element normalizes both subgroups. -/
theorem mem_normalizer_negativeGroup (hn : s ∈ Subgroup.normalizer (P : Set Eˣ)) :
    s ∈ Subgroup.normalizer (negativeGroup C P : Set Eˣ) := by
  have ha := Subgroup.mem_normalizer_iff.mp (mem_normalizer_contractingSubgroup s)
  have hb := Subgroup.mem_normalizer_iff.mp
    (Subgroup.le_normalizer (mem_spaceStabilizer_coreSpace C hn))
  rw [Subgroup.mem_normalizer_iff]
  intro g
  exact and_congr (ha g) (hb g)

/-- The Lie algebra of the opposite subgroup is the contracting part of the core. -/
theorem mem_lie_negativeGroup [ConnectedSpace P] (hc : IsClosed (P : Set Eˣ)) {x : E} :
    x ∈ (negativeGroup C P).linearLieSubalgebra ↔ x ∈ coreSpace C P ∧
      Tendsto (fun n ↦ (conjLinear s)^[n] x) atTop (𝓝 0) := by
  rw [negativeGroup, Subgroup.linearLieSubalgebra_inf (closed_contracting C)
    (isClosed_spaceStabilizer _), LieSubalgebra.mem_inf, mem_lie_contracting C]
  constructor
  · rintro ⟨ht, hx⟩
    have hn : x ∈ nonpositive C := (mem_nonpositive_iff_tendsto C).mpr ⟨0, ht⟩
    exact ⟨mem_coreSpace_of_mem_lie_stabilizer C hc hx hn, ht⟩
  · exact fun h ↦ ⟨h.2, coreSpace_le_lie_stabilizer C P h.1⟩

end Ratner.Opposite
