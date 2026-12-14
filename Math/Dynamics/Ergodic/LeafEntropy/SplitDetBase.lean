module

public import Mathlib.LinearAlgebra.Determinant

/-!
# Determinants on invariant direct sums

Compute the determinant on an invariant subspace as a product on
complementary subspaces of it. All subspaces use the same ambient space.
-/

public section

namespace Ratner.LeafEntropy

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
  {F : Module.End K V} {A B D : Submodule K V}

/-- Opposite subspaces can be taken inside any invariant ambient subspace. -/
theorem det_restrict_eq_mul [FiniteDimensional K V]
    (ha : ∀ x ∈ A, F x ∈ A) (hb : ∀ x ∈ B, F x ∈ B) (hd : ∀ x ∈ D, F x ∈ D)
    (hi : Disjoint A B) (hs : A ⊔ B = D) :
    LinearMap.det (F.restrict hd) =
      LinearMap.det (F.restrict ha) * LinearMap.det (F.restrict hb) := by
  let f : A × B →ₗ[K] D := {
    toFun p := ⟨p.1 + p.2, hs ▸ Submodule.mem_sup.mpr ⟨_, p.1.property, _, p.2.property, rfl⟩⟩
    map_add' := by
      intro x y
      apply Subtype.ext
      exact add_add_add_comm _ _ _ _
    map_smul' := by
      intro r x
      apply Subtype.ext
      exact (smul_add r (x.1 : V) (x.2 : V)).symm }
  have hf : Function.Bijective f := by
    constructor
    · rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      rintro ⟨x, y⟩ h
      have ht : (x : V) + (y : V) = 0 := congrArg Subtype.val h
      have hx : (x : V) = 0 := Submodule.disjoint_def.mp hi x x.property
        ((eq_neg_of_add_eq_zero_left ht).symm ▸ B.neg_mem y.property)
      have hy : (y : V) = 0 := by simpa [hx] using ht
      exact Prod.ext (Subtype.ext hx) (Subtype.ext hy)
    · intro x
      have hx : (x : V) ∈ A ⊔ B := hs.symm ▸ x.property
      obtain ⟨y, hy, z, hz, ht⟩ := Submodule.mem_sup.mp hx
      exact ⟨(⟨y, hy⟩, ⟨z, hz⟩), Subtype.ext ht⟩
  let e := LinearEquiv.ofBijective f hf
  rw [← LinearMap.det_prodMap, ← LinearMap.det_conj _ e]
  congr 1
  ext x
  obtain ⟨⟨y, z⟩, rfl⟩ := e.surjective x
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply]
  exact map_add F (y : V) (z : V)

/-- Equal invariant subspaces give equal determinants. -/
theorem det_restrict_congr (ha : ∀ x ∈ A, F x ∈ A) (hb : ∀ x ∈ B, F x ∈ B)
    (h : A = B) : LinearMap.det (F.restrict ha) = LinearMap.det (F.restrict hb) := by
  subst B
  rfl

end Ratner.LeafEntropy
