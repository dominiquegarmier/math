module

public import Math.Dynamics.Ergodic.LeafEntropy.Exterior
public import Math.Topology.Algebra.Group.Unipotent
import TauCeti.LinearAlgebra.Charpoly.Nilpotent

/-!
# Fixed exterior vectors for unipotent actions

A unipotent map restricts to a unipotent map on an invariant subspace.
Its determinant there is one. Hence it fixes the exterior product of
a basis of that subspace.
-/

public section

open Module

namespace Ratner.LeafEntropy

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
  {D : Submodule K V} {F : Module.End K V}

/-- An invariant restriction of a unipotent map is unipotent. -/
theorem restrict_unipotent (hd : ∀ x ∈ D, F x ∈ D) (hu : IsNilpotent (F - 1)) :
    IsNilpotent (F.restrict hd - 1) := by
  obtain ⟨n, hn⟩ := hu
  have h : Function.Semiconj Subtype.val (F.restrict hd - 1 : Module.End K D)
      (F - 1 : Module.End K V) := fun _ ↦ rfl
  refine ⟨n, LinearMap.ext fun x ↦ Subtype.ext ?_⟩
  rw [FunLike.coe_pow_eq_iterate, h.iterate_right n x, ← FunLike.coe_pow_eq_iterate, hn]
  rfl

variable [FiniteDimensional K V]

/-- Unipotent maps preserve volume. -/
theorem det_eq_one_of_unipotent (hu : IsNilpotent (F - 1)) : LinearMap.det F = 1 := by
  let b := Module.finBasis K V
  have hn : IsNilpotent (1 - F) := by simpa using hu.neg
  have hm := (LinearMap.isNilpotent_toMatrix_iff b _).mpr hn
  have he := Matrix.det_smul_one_sub_of_isNilpotent hm (1 : K)
  rwa [map_sub, LinearMap.toMatrix_one, one_smul, sub_sub_cancel, LinearMap.det_toMatrix,
    one_pow] at he

/-- The exterior vector of every invariant subspace is fixed by a unipotent map. -/
theorem map_volumeVector_of_unipotent (hd : ∀ x ∈ D, F x ∈ D) (hu : IsNilpotent (F - 1)) :
    exteriorPower.map (finrank K D) F (volumeVector D) = volumeVector D := by
  rw [map_volumeVector hd, det_eq_one_of_unipotent (restrict_unipotent hd hu), one_smul]

/-- A unipotent matrix fixes the exterior vector of each subspace that it
preserves by conjugation. -/
theorem conj_volumeVector_of_unipotent {E : Type*} [Ring E] [Algebra ℝ E] [FiniteDimensional ℝ E]
    {u : Eˣ} {D : Submodule ℝ E} (hd : ∀ x ∈ D, conjLinear u x ∈ D)
    (hu : IsNilpotent ((u : E) - 1)) :
    exteriorRepresentation conjLinear (finrank ℝ D) u (volumeVector D) = volumeVector D :=
  map_volumeVector_of_unipotent hd (isNilpotent_conjLinear hu)

end Ratner.LeafEntropy
