module

public import Math.LinearAlgebra.InvariantTests.Degree
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Determinants of projected maps

Restrict a linear map to a subspace and project the result back to the
subspace. Right composition by a map preserving the subspace multiplies
the determinant by the determinant of the restriction.
-/

@[expose] public section

open Module

namespace Ratner

variable {E G I : Type*} [AddCommGroup E] [Module ℝ E]
  {D : Submodule ℝ E} (π : E →ₗ[ℝ] D) (hπ : π.comp D.subtype = LinearMap.id)

/-- Determinant of a map from the subspace back to itself. -/
noncomputable def blockDet (A : Module.End ℝ E) : ℝ :=
  LinearMap.det (π.comp (A.comp D.subtype))

include hπ in
theorem blockDet_restrict {A : Module.End ℝ E} (ha : ∀ v ∈ D, A v ∈ D) :
    blockDet π A = LinearMap.det (A.restrict ha) := by
  have he : π.comp (A.comp D.subtype) = A.restrict ha := by
    rw [show A.comp D.subtype = D.subtype.comp (A.restrict ha) from rfl, ← LinearMap.comp_assoc,
      hπ, LinearMap.id_comp]
  rw [blockDet, he]

include hπ in
theorem blockDet_one : blockDet π 1 = 1 := by
  rw [blockDet, show (1 : Module.End ℝ E).comp D.subtype = D.subtype from rfl, hπ,
    LinearMap.det_id]

theorem blockDet_comp (A : Module.End ℝ E) {B : Module.End ℝ E} (hb : ∀ v ∈ D, B v ∈ D) :
    blockDet π (A.comp B) = LinearMap.det (B.restrict hb) * blockDet π A := by
  rw [mul_comm, blockDet, blockDet, ← LinearMap.det_comp]
  rfl

theorem blockDet_comp_left {A : Module.End ℝ E} (ha : ∀ v ∈ D, A v ∈ D)
    (h : ∀ v, π (A v) = A.restrict ha (π v)) (B : Module.End ℝ E) :
    blockDet π (A.comp B) = LinearMap.det (A.restrict ha) * blockDet π B := by
  rw [blockDet, blockDet, ← LinearMap.det_comp]
  congr 1
  exact LinearMap.ext fun v ↦ h _

theorem BoundedPolynomial.blockDet [FiniteDimensional ℝ E]
    {c : G → I → ℝ} {d : ℕ} {A : G → Module.End ℝ E}
    (h : ∀ (v : E) (l : E →ₗ[ℝ] ℝ), BoundedPolynomial c d (fun g ↦ l (A g v))) :
    BoundedPolynomial c (finrank ℝ D * d) (fun g ↦ Ratner.blockDet π (A g)) := by
  let b := finBasis ℝ D
  simp only [Ratner.blockDet, ← LinearMap.det_toMatrix b]
  have hh := BoundedPolynomial.det (c := c) (d := d)
    (A := fun g ↦ LinearMap.toMatrix b b (π.comp ((A g).comp D.subtype))) (by
      intro i j
      simp only [LinearMap.toMatrix_apply]
      exact h (b j).val ((b.coord i).comp π))
  rwa [Fintype.card_fin] at hh

end Ratner
