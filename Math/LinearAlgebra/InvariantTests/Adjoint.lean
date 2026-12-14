module

public import Math.LinearAlgebra.InvariantTests.Bounds
public import Math.LinearAlgebra.InvariantTests.Determinants

/-!
# Determinant consequences of the split tests

A determinant on an invariant subspace is an eigenvalue of right
translation. On a subspace invariant under the ambient group, it also
gives a function invariant on the left under unipotent elements.
-/

@[expose] public section

open Matrix Set Module

namespace Ratner

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The points at which every continuous test invariant on both sides
under `U` takes its value at the identity. The left identity is needed
only for arguments in the ambient subgroup `K`. -/
def invariantLevel {G : Type*} [Group G] [TopologicalSpace G] (U K : Subgroup G) : Set G :=
  {b | ∀ f : G → ℝ, Continuous f → (∀ x, ∀ u ∈ U, f (x * u) = f x) →
    (∀ x ∈ K, ∀ u ∈ U, f (u * x) = f x) → f b = f 1}

theorem BoundedPolynomial.continuous_gl {d : ℕ} {f : GeneralLinearGroup ι ℝ → ℝ}
    (h : BoundedPolynomial (matrixCoordinates (MonoidHom.id _)) d f) : Continuous f := by
  obtain ⟨p, -, hp⟩ := h.exists_polynomial
  exact (p.continuous_eval.comp (continuous_matrixCoordinates
    (ρ := MonoidHom.id _) continuous_id)).congr fun g ↦ (hp g).symm

theorem det_val_eq_one_of_unipotent {g : GeneralLinearGroup ι ℝ}
    (hn : IsNilpotent (g.val - 1)) : g.val.det = 1 := by
  have h := hn.map Matrix.toLinAlgEquiv'
  rw [map_sub, map_one] at h
  rw [← Matrix.det_mulVecLin]
  exact det_eq_one_of_unipotent h

theorem det_toLin_restrict_of_unipotent {g : GeneralLinearGroup ι ℝ}
    (hn : IsNilpotent (g.val - 1)) {D : Submodule ℝ (ι → ℝ)}
    (h : ∀ v ∈ D, Matrix.toLin' g.val v ∈ D) :
    LinearMap.det ((Matrix.toLin' g.val).restrict h) = 1 := by
  apply det_eq_one_of_unipotent
  have hi : ∀ v ∈ D, (1 : End ℝ (ι → ℝ)) v ∈ D := fun _ hv ↦ hv
  change IsNilpotent (_ - (1 : End ℝ (ι → ℝ)).restrict hi)
  rw [LinearMap.restrict_sub h hi]
  have hh := hn.map Matrix.toLinAlgEquiv'
  rw [map_sub, map_one] at hh
  exact Module.End.isNilpotent.restrict _ hh

namespace SplitTests

variable {U K F : Subgroup (GeneralLinearGroup ι ℝ)} {s g : GeneralLinearGroup ι ℝ}
  (h : SplitTests U F (invariantLevel U K) (testDegree ι) g s)
  (hn : ∀ u ∈ U, IsNilpotent (u.val - 1))

include h hn

theorem det_eq_one : s.val.det = 1 := by
  have hi (x : GeneralLinearGroup ι ℝ) (u) (hu : u ∈ U) :
      (x * u).val.det = x.val.det := by
    rw [Units.val_mul, Matrix.det_mul, det_val_eq_one_of_unipotent (hn u hu), mul_one]
  refine h.fixed BoundedPolynomial.det_val hi Matrix.det_one ?_
    ⟨g.val.det, fun x ↦ by rw [Units.val_mul, Matrix.det_mul, mul_comm]⟩
  intro b hb
  refine (hb _ BoundedPolynomial.det_val.continuous_gl hi ?_).trans Matrix.det_one
  intro x _ u hu
  simp only [Units.val_mul, Matrix.det_mul, det_val_eq_one_of_unipotent (hn u hu), one_mul]

omit h in
private theorem adjoint_invariant {D : Submodule ℝ (Matrix ι ι ℝ)}
    (π : Matrix ι ι ℝ →ₗ[ℝ] D) (hu : ∀ u ∈ U, ∀ v ∈ D, conjLinear u v ∈ D)
    (x : GeneralLinearGroup ι ℝ) (u) (hum : u ∈ U) :
    blockDet π (scaledAdjoint (x * u)) = blockDet π (scaledAdjoint x) := by
  rw [map_mul, scaledAdjoint_of_det (det_val_eq_one_of_unipotent (hn u hum)), End.mul_eq_comp,
    blockDet_comp _ _ (hu u hum), det_conjLinear_restrict_eq_one (hn _ hum), one_mul]

/-- The determinant condition for any invariant subspace of the
matrix algebra, including the subspace used in the entropy argument. -/
theorem det_adjoint_ge_one {D : Submodule ℝ (Matrix ι ι ℝ)}
    (hu : ∀ u ∈ U, ∀ v ∈ D, conjLinear u v ∈ D)
    (hs : ∀ v ∈ D, conjLinear s v ∈ D) : 1 ≤ LinearMap.det ((conjLinear s).restrict hs) := by
  obtain ⟨π, hπ⟩ := D.subtype.exists_leftInverse_of_injective D.ker_subtype
  refine h.noncontracting (BoundedPolynomial.adjoint_block π)
    (adjoint_invariant hn π hu) (by rw [map_one, blockDet_one π hπ]) _ (fun x ↦ ?_)
  rw [map_mul, scaledAdjoint_of_det (h.det_eq_one hn), End.mul_eq_comp, blockDet_comp _ _ hs]

omit h hn in
private theorem blockDet_left_of_stable {D : Submodule ℝ (Matrix ι ι ℝ)}
    (π : Matrix ι ι ℝ →ₗ[ℝ] D) (hπ : π.comp D.subtype = LinearMap.id)
    {x u : GeneralLinearGroup ι ℝ} (hx : ∀ v ∈ D, scaledAdjoint x v ∈ D)
    (hu : ∀ v ∈ D, conjLinear u v ∈ D) (hu' : IsNilpotent (u.val - 1)) :
    blockDet π (scaledAdjoint (u * x)) = blockDet π (scaledAdjoint x) := by
  rw [map_mul, scaledAdjoint_of_det (det_val_eq_one_of_unipotent hu'), End.mul_eq_comp,
    blockDet_comp _ _ hx, blockDet_restrict _ hπ hu, det_conjLinear_restrict_eq_one hu',
    mul_one, blockDet_restrict _ hπ hx]

/-- On a subspace invariant under the ambient action, the determinant
of conjugation is exactly one. -/
theorem det_adjoint_eq_one {D : Submodule ℝ (Matrix ι ι ℝ)}
    (huf : U ≤ K) (hf : F ≤ K) (hk : ∀ x ∈ K, ∀ v ∈ D, conjLinear x v ∈ D) :
    LinearMap.det ((conjLinear s).restrict (hk s (hf h.mem))) = 1 := by
  obtain ⟨π, hπ⟩ := D.subtype.exists_leftInverse_of_injective D.ker_subtype
  have hx (x) (hm : x ∈ K) : ∀ v ∈ D, scaledAdjoint x v ∈ D :=
    fun v hv ↦ D.smul_mem x.val.det (hk x hm v hv)
  have hb := BoundedPolynomial.adjoint_block π
  have hi := adjoint_invariant hn π (fun u hu ↦ hk u (huf hu))
  have hone : blockDet π (scaledAdjoint 1) = 1 := by rw [map_one, blockDet_one π hπ]
  rw [← blockDet_restrict π hπ, ← scaledAdjoint_of_det (h.det_eq_one hn)]
  refine h.fixed hb hi hone ?_
    ⟨LinearMap.det ((scaledAdjoint g).restrict (hx _ (hf h.ratio_mem))), fun x ↦ ?_⟩
  · intro b hb'
    exact (hb' _ hb.continuous_gl hi (fun x hxm u hu ↦
      blockDet_left_of_stable π hπ (hx _ hxm) (hk _ (huf hu)) (hn _ hu))).trans hone
  · rw [map_mul, End.mul_eq_comp]
    exact blockDet_comp π _ (hx _ (hf h.ratio_mem))

end SplitTests

end Ratner
