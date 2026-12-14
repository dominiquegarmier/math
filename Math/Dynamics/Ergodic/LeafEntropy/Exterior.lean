module

public import Mathlib.LinearAlgebra.ExteriorPower.Basis
public import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# The exterior vector of an invariant subspace

Take the exterior product of a basis of a subspace. It gives a nonzero
vector in the exterior power of the ambient space. Every endomorphism
that preserves the subspace acts on this vector by its restricted determinant.
-/

@[expose] public section

open Module exteriorPower

namespace Ratner.LeafEntropy

variable {K V G : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- The action induced by a linear representation on the n-th exterior power. -/
noncomputable def exteriorRepresentation [Monoid G] (ρ : G →* Module.End K V) (n : ℕ) :
    G →* Module.End K (⋀[K]^n V) where
  toFun g := exteriorPower.map n (ρ g)
  map_one' := by rw [map_one]; exact exteriorPower.map_id
  map_mul' g h := by rw [map_mul]; exact exteriorPower.map_comp (ρ h) (ρ g)

theorem exteriorRepresentation_apply [Monoid G] (ρ : G →* Module.End K V) (n : ℕ) (g : G) :
    exteriorRepresentation ρ n g = exteriorPower.map n (ρ g) := rfl

private theorem map_wedge_basis {n : ℕ} (b : Basis (Fin n) K V) (F : Module.End K V) :
    exteriorPower.map n F (ιMulti K n b) = LinearMap.det F • ιMulti K n b := by
  rw [map_apply_ιMulti]
  apply Module.eval_apply_injective K
  apply LinearMap.ext
  intro ℓ
  change ℓ (ιMulti K n (F ∘ b)) = ℓ (LinearMap.det F • ιMulti K n b)
  rw [map_smul, smul_eq_mul]
  let L := ℓ.compAlternatingMap (ιMulti K n)
  change L (F ∘ b) = LinearMap.det F * L b
  have he := DFunLike.congr_fun (L.eq_smul_basis_det b) (F ∘ b)
  rwa [smul_apply, smul_eq_mul, b.det_comp, b.det_self, mul_one, mul_comm] at he

variable [FiniteDimensional K V]

/-- A nonzero exterior product representing the subspace `D`. -/
noncomputable def volumeVector (D : Submodule K V) : ⋀[K]^(finrank K D) V :=
  exteriorPower.map _ D.subtype (ιMulti K _ (Module.finBasis K D))

/-- A basis always gives a nonzero exterior product, including in dimension zero. -/
theorem volumeVector_ne_zero (D : Submodule K V) : volumeVector D ≠ 0 := by
  intro hz
  have hi := exteriorPower.map_injective_field (n := finrank K D) D.subtype_injective
  have h : ιMulti K _ (Module.finBasis K D) = 0 := hi (hz.trans (map_zero _).symm)
  have hh := congrArg (alternatingMapLinearEquiv (Module.finBasis K D).det) h
  rw [alternatingMapLinearEquiv_apply_ιMulti, Basis.det_self, map_zero] at hh
  exact one_ne_zero hh

/-- The eigenvalue on the exterior vector is the determinant on the invariant subspace. -/
theorem map_volumeVector {D : Submodule K V} {F : Module.End K V}
    (hd : ∀ x ∈ D, F x ∈ D) :
    exteriorPower.map (finrank K D) F (volumeVector D) =
      LinearMap.det (F.restrict hd) • volumeVector D := by
  have he : F.comp D.subtype = D.subtype.comp (F.restrict hd) := rfl
  rw [volumeVector, ← LinearMap.comp_apply, ← exteriorPower.map_comp, he,
    exteriorPower.map_comp, LinearMap.comp_apply, map_wedge_basis, map_smul]

end Ratner.LeafEntropy
