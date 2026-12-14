module

public import Mathlib.Topology.Algebra.Group.Matrix
public import Mathlib.Topology.Algebra.Group.Quotient
public import TauCeti.Topology.Algebra.Group.Connected
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Geometry.Manifold.Instances.UnitsOfNormedAlgebra
import TauCeti.Geometry.Lie.Subgroup.IdentityComponent

/-!
# Connected components of real linear groups

The closed subgroup theorem gives local path connectedness. Thus the
identity component of a closed subgroup is open and its component group
is discrete and countable.
-/

public section

open Topology
open scoped Matrix.Norms.Operator Manifold ContDiff

namespace Ratner

private theorem locallyPathConnectedSpace_units {A : Type*} [NormedRing A]
    [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] [CompleteSpace A]
    {K : Subgroup Aˣ} (hK : IsClosed (K : Set Aˣ)) : LocallyPathConnectedSpace K :=
  Subgroup.locallyPathConnectedSpace_of_isClosed 𝓘(ℝ, A) hK

private theorem units_topology (A : Type*) [NormedRing A] [NormedAlgebra ℝ A]
    [FiniteDimensional ℝ A] : SecondCountableTopology Aˣ ∧ LocallyCompactSpace Aˣ := by
  have := FiniteDimensional.proper ℝ A
  exact ⟨Units.isOpenEmbedding_val.isEmbedding.secondCountableTopology,
    Units.isOpenEmbedding_val.locallyCompactSpace⟩

variable {G : Type*} [Group G] [TopologicalSpace G]
  {ι : Type*} [Fintype ι] [DecidableEq ι] {ρ : G →* Matrix.GeneralLinearGroup ι ℝ}

variable {H : Subgroup G} (hρ : IsClosedEmbedding ρ) (hH : IsClosed (H : Set G))

include hρ

/-- A real matrix realization gives second countability of the group. -/
theorem secondCountableTopology_of_closed_linear : SecondCountableTopology G := by
  have : SecondCountableTopology (Matrix.GeneralLinearGroup ι ℝ) :=
    (units_topology (Matrix ι ι ℝ)).1
  exact hρ.isEmbedding.secondCountableTopology

/-- A closed real linear group is locally compact. -/
theorem locallyCompactSpace_of_closed_linear : LocallyCompactSpace G := by
  have : LocallyCompactSpace (Matrix.GeneralLinearGroup ι ℝ) :=
    (units_topology (Matrix ι ι ℝ)).2
  exact hρ.locallyCompactSpace

include hH

/-- Each closed subgroup of a real linear group is locally path connected. -/
theorem locallyPathConnectedSpace_of_closed_linear : LocallyPathConnectedSpace H := by
  let e : H ≃ₜ H.map ρ := hρ.isEmbedding.homeomorphImage (H : Set G)
  have he : IsClosed (H.map ρ : Set (Matrix.GeneralLinearGroup ι ℝ)) :=
    hρ.isClosedMap _ hH
  have : LocallyPathConnectedSpace (H.map ρ) :=
    locallyPathConnectedSpace_units (A := Matrix ι ι ℝ) (K := H.map ρ) he
  exact e.symm.locallyPathConnectedSpace

variable [IsTopologicalGroup G]

/-- The identity component is open in the closed subgroup. -/
theorem isOpen_connectedComponentOfOne_of_closed_linear :
    IsOpen (Subgroup.connectedComponentOfOne H : Set H) := by
  have := locallyPathConnectedSpace_of_closed_linear hρ hH
  exact isOpen_connectedComponent

/-- The group of connected components is discrete. -/
theorem discreteTopology_components_of_closed_linear :
    DiscreteTopology (H ⧸ Subgroup.connectedComponentOfOne H) :=
  QuotientGroup.discreteTopology (isOpen_connectedComponentOfOne_of_closed_linear hρ hH)

/-- Second countability gives at most countably many connected components. -/
theorem countable_components_of_closed_linear :
    Countable (H ⧸ Subgroup.connectedComponentOfOne H) := by
  have := secondCountableTopology_of_closed_linear hρ
  have : SecondCountableTopology H := inferInstanceAs (SecondCountableTopology (H : Set G))
  have := discreteTopology_components_of_closed_linear hρ hH
  exact TopologicalSpace.separableSpace_iff_countable.mp inferInstance

end Ratner
