module

public import Mathlib.Topology.Algebra.Group.Quotient
public import Mathlib.GroupTheory.GroupAction.Quotient
public import Mathlib.Topology.Algebra.OpenSubgroup

/-!
# Stabilizers of points on a quotient by a discrete group
-/

public section

open MulAction Set Topology

namespace Ratner

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- Stabilizers at different points of a transitive action are conjugate,
so discreteness at one point suffices. -/
theorem discreteTopology_stabilizer_of_isPretransitive {X : Type*}
    [MulAction G X] [IsPretransitive G X] (x : X) [DiscreteTopology (stabilizer G x)]
    (y : X) : DiscreteTopology (stabilizer G y) := by
  obtain ⟨g, rfl⟩ := exists_smul_eq G x y
  rw [stabilizer_smul_eq_stabilizer_map_conj]
  let e := (Homeomorph.mulLeft g).trans (Homeomorph.mulRight g⁻¹)
  have hd : IsDiscrete (stabilizer G x : Set G) :=
    isDiscrete_iff_discreteTopology.mpr inferInstance
  exact isDiscrete_iff_discreteTopology.mp (hd.image e.isEmbedding.isInducing)

/-- Every point on a quotient by a discrete subgroup has a discrete stabilizer. -/
theorem discreteTopology_stabilizer_quotient (Γ : Subgroup G) [DiscreteTopology Γ] :
    ∀ y : G ⧸ Γ, DiscreteTopology (stabilizer G y) := by
  have : DiscreteTopology (stabilizer G (QuotientGroup.mk (1 : G) : G ⧸ Γ)) := by
    rw [stabilizer_quotient]
    infer_instance
  exact discreteTopology_stabilizer_of_isPretransitive (QuotientGroup.mk (1 : G))

end Ratner
