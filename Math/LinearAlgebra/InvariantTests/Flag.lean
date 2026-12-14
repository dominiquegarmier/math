module

public import Math.LinearAlgebra.InvariantTests.Adjoint
import Mathlib.LinearAlgebra.Projection

/-!
# Determinant tests on invariant flags

Let the subspaces `D` and `Z` have intersection `T`. A projection onto
`D` can send `Z` into `T`. If a unipotent map preserves both spaces, the
projection commutes with it modulo `T` on their sum. This suffices for
the determinant calculation.
-/

public section

open Matrix Module

namespace Ratner

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {T D Z : Submodule ℝ E}

theorem exists_projection_of_inf (h : D ⊓ Z = T) :
    ∃ π : E →ₗ[ℝ] D, π.comp D.subtype = LinearMap.id ∧ ∀ x ∈ Z, (π x).val ∈ T := by
  obtain ⟨Q, hq⟩ := T.exists_isCompl
  have hd : Disjoint (Z ⊓ Q) D := by
    apply Submodule.disjoint_def.mpr
    intro x hx hx'
    exact Submodule.disjoint_def.mp hq.disjoint x
      (show x ∈ T by rw [← h]; exact ⟨hx', hx.1⟩) hx.2
  obtain ⟨L, hl, hc⟩ := hd.exists_isCompl
  refine ⟨D.projectionOnto L hc.symm, Submodule.projectionOnto_comp_subtype hc.symm, ?_⟩
  intro x hx
  obtain ⟨v, hv, w, hw, rfl⟩ := Submodule.mem_sup.mp
    (show x ∈ T ⊔ Q by rw [hq.sup_eq_top]; trivial)
  have hv' : v ∈ D ⊓ Z := h.symm ▸ hv
  have hw' : w ∈ L := hl (show w ∈ Z ⊓ Q from ⟨by simpa using Z.sub_mem hx hv'.2, hw⟩)
  rw [map_add, Submodule.projectionOnto_apply_of_mem_right hc.symm hw', add_zero,
    Submodule.projectionOnto_apply_of_mem_left hc.symm hv'.1]
  exact hv

variable [FiniteDimensional ℝ E]

private theorem det_eq_of_sub_mem {A B : End ℝ E}
    (ha : ∀ x ∈ T, A x ∈ T) (he : ∀ x ∈ T, A x = B x) (hq : ∀ x, A x - B x ∈ T) :
    LinearMap.det A = LinearMap.det B := by
  have hb : ∀ x ∈ T, B x ∈ T := fun x hx ↦ (he _ hx) ▸ ha _ hx
  rw [LinearMap.det_eq_det_mul_det T A ha, LinearMap.det_eq_det_mul_det T B hb]
  congr 2
  · exact LinearMap.ext fun x ↦ Subtype.ext (he _ x.property)
  · apply LinearMap.ext
    intro x
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective T x
    exact (Submodule.Quotient.eq T).mpr (hq y)

theorem blockDet_left_of_flag (π : E →ₗ[ℝ] D) (hπ : π.comp D.subtype = LinearMap.id)
    (hz : ∀ x ∈ Z, (π x).val ∈ T) (ht : T ≤ D)
    {u x : End ℝ E} (hu : ∀ v ∈ D, u v ∈ D)
    (hu' : ∀ v ∈ Z, u v ∈ Z) (hut : ∀ v ∈ T, u v ∈ T)
    (hx : ∀ v ∈ D, x v ∈ D ⊔ Z) (hxt : ∀ v ∈ T, x v ∈ T) :
    blockDet π (u.comp x) = LinearMap.det (u.restrict hu) * blockDet π x := by
  have hf (v) (hv : v ∈ D) : (π v).val = v :=
    congrArg Subtype.val (LinearMap.congr_fun hπ (⟨v, hv⟩ : D))
  rw [blockDet, blockDet, ← LinearMap.det_comp]
  apply det_eq_of_sub_mem (T := T.comap D.subtype)
  · intro v hv
    change v.val ∈ T at hv
    change (π (u (x v.val))).val ∈ T
    rw [hf _ (hu _ (ht (hxt _ hv)))]
    exact hut _ (hxt _ hv)
  · intro v hv
    change v.val ∈ T at hv
    apply Subtype.ext
    change (π (u (x v.val))).val = u (π (x v.val)).val
    rw [hf _ (hu _ (ht (hxt _ hv))), hf _ (ht (hxt _ hv))]
  · intro v
    change (π (u (x v.val))).val - u (π (x v.val)).val ∈ T
    obtain ⟨a, ha, b, hb, he⟩ := Submodule.mem_sup.mp (hx _ v.property)
    rw [← he, map_add, map_add, map_add, Submodule.coe_add, Submodule.coe_add, map_add,
      hf _ (hu _ ha), hf _ ha, add_sub_add_left_eq_sub]
    exact T.sub_mem (hz _ (hu' _ hb)) (hut _ (hz _ hb))

section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {U K F : Subgroup (GeneralLinearGroup ι ℝ)} {s g : GeneralLinearGroup ι ℝ}
  {D T Z : Submodule ℝ (ι → ℝ)}

/-- On the inverse image of a block in a quotient, the selected split
element has determinant one if the ratio preserves that inverse image. -/
theorem SplitTests.det_flag (h : SplitTests U F (invariantLevel U K) (testDegree ι) g s)
    (hn : ∀ u ∈ U, IsNilpotent (u.val - 1)) (huk : U ≤ K)
    (he : D ⊓ Z = T)
    (ht : ∀ x ∈ K, ∀ v ∈ T, x.val *ᵥ v ∈ T)
    (hx : ∀ x ∈ K, ∀ v ∈ D, x.val *ᵥ v ∈ D ⊔ Z)
    (hu : ∀ u ∈ U, ∀ v ∈ D, u.val *ᵥ v ∈ D)
    (hz : ∀ u ∈ U, ∀ v ∈ Z, u.val *ᵥ v ∈ Z)
    (hg : ∀ v ∈ D, g.val *ᵥ v ∈ D)
    (hs : ∀ v ∈ D, Matrix.toLin' s.val v ∈ D) :
    LinearMap.det ((Matrix.toLin' s.val).restrict hs) = 1 := by
  obtain ⟨π, hπ, hp⟩ := exists_projection_of_inf he
  have htd : T ≤ D := he ▸ inf_le_left
  have hb := BoundedPolynomial.matrix_block π
  have hm (a b : GeneralLinearGroup ι ℝ) :
      Matrix.toLin' (a * b).val = (Matrix.toLin' a.val).comp (Matrix.toLin' b.val) :=
    Matrix.mulVecLin_mul _ _
  have hi (x : GeneralLinearGroup ι ℝ) (u) (hum : u ∈ U) :
      blockDet π (Matrix.toLin' (x * u).val) = blockDet π (Matrix.toLin' x.val) := by
    rw [hm, blockDet_comp _ _ (hu _ hum),
      det_toLin_restrict_of_unipotent (hn _ hum) (hu _ hum), one_mul]
  have h1 : blockDet π (Matrix.toLin' (1 : GeneralLinearGroup ι ℝ).val) = 1 := by
    rw [Units.val_one, show Matrix.toLin' (1 : Matrix ι ι ℝ) = 1 from Matrix.mulVecLin_one]
    exact blockDet_one π hπ
  rw [← blockDet_restrict π hπ]
  refine h.fixed hb hi h1 ?_ ⟨LinearMap.det ((Matrix.toLin' g.val).restrict hg), fun x ↦ ?_⟩
  · intro b hbm
    refine (hbm _ hb.continuous_gl hi ?_).trans h1
    intro x hxm u hum
    change blockDet π (Matrix.toLin' (u * x).val) = _
    rw [hm, blockDet_left_of_flag π hπ hp htd
      (hu u hum) (hz u hum) (ht u (huk hum)) (hx x hxm) (ht x hxm),
      det_toLin_restrict_of_unipotent (hn _ hum) (hu _ hum), one_mul]
  · rw [hm]
    exact blockDet_comp π _ hg

end

end Ratner
