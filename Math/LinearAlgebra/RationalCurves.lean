module

public import Math.LinearAlgebra.RationalCurves.Semialgebraic
public import TauCeti.Geometry.RealAlgebraic.CAD.Existence
public import TauCeti.Geometry.RealAlgebraic.Semialgebraic.Image

/-!
# Semialgebraic pieces of a real linear group

Tarski–Seidenberg implies that matrix products preserve semialgebraic
sets. Thus a subgroup `F` has an algebraic subgroup `H` whose identity
component lies in `F` and which contains, near the identity, each
semialgebraic subset of `F`. In particular, this applies to images of
rational curves and to their inverse images under polynomial tests.
-/

public section

open Set MvPolynomial Topology Filter TauCeti
open scoped Pointwise

namespace Ratner

variable {G ι : Type*} [Group G] [Fintype ι] [DecidableEq ι]
  {ρ : G →* Matrix.GeneralLinearGroup ι ℝ}

/-- Matrix coordinates are injective for a faithful representation. -/
theorem injective_matrixCoordinates (hρ : Function.Injective ρ) :
    Function.Injective (matrixCoordinates ρ) := by
  intro x y h
  exact hρ (Units.ext (Matrix.ext fun i j ↦ congrFun h (i, j)))

/-- The coordinate image of a product is semialgebraic if each factor
has semialgebraic coordinate image. -/
theorem isSemialgebraic_matrixCoordinates_mul (S T : Set G)
    (hs : IsSemialgebraic (matrixCoordinates ρ '' S))
    (ht : IsSemialgebraic (matrixCoordinates ρ '' T)) :
    IsSemialgebraic (matrixCoordinates ρ '' (S * T)) := by
  let e := Equiv.sumArrowEquivProdArrow (ι × ι) (ι × ι) ℝ
  let p : ι × ι → MvPolynomial ((ι × ι) ⊕ (ι × ι)) ℝ :=
    fun ij ↦ ∑ k, X (Sum.inl (ij.1, k)) * X (Sum.inr (k, ij.2))
  have he (f : (ι × ι) ⊕ (ι × ι) → ℝ) (x y : G)
      (hx : matrixCoordinates ρ x = (e f).1) (hy : matrixCoordinates ρ y = (e f).2) :
      matrixCoordinates ρ (x * y) = fun i ↦ eval f (p i) := by
    ext ⟨i, j⟩
    change (ρ (x * y)).val i j = _
    rw [map_mul, Units.val_mul, Matrix.mul_apply]
    simp only [p, map_sum, map_mul, eval_X]
    exact Finset.sum_congr rfl fun k _ ↦
      congrArg₂ (· * ·) (congrFun hx (i, k)) (congrFun hy (k, j))
  convert (hs.preimage_sumArrowEquivProdArrow_prod ht).image_eval p using 1
  ext z
  constructor
  · rintro ⟨_, ⟨x, hx, y, hy, rfl⟩, rfl⟩
    let f := e.symm (matrixCoordinates ρ x, matrixCoordinates ρ y)
    have hf : e f = (matrixCoordinates ρ x, matrixCoordinates ρ y) := e.apply_symm_apply _
    refine ⟨f, ?_, (he f x y (by rw [hf]) (by rw [hf])).symm⟩
    change e f ∈ (matrixCoordinates ρ '' S) ×ˢ (matrixCoordinates ρ '' T)
    rw [hf]
    exact ⟨mem_image_of_mem _ hx, mem_image_of_mem _ hy⟩
  · rintro ⟨f, ⟨⟨x, hx, hx'⟩, ⟨y, hy, hy'⟩⟩, rfl⟩
    exact ⟨x * y, mul_mem_mul hx hy, he f x y hx' hy'⟩

variable [TopologicalSpace G] [IsTopologicalGroup G] (hρ : IsClosedEmbedding ρ)

include hρ in
/-- A single algebraic subgroup `H` contains every semialgebraic piece
of `F` near the identity. The neighborhood can depend on the piece. -/
theorem exists_algebraic_subgroup_of_semialgebraic (F : Subgroup G) :
    ∃ H : Subgroup G, AlgebraicSet (matrixCoordinates ρ) (H : Set G) ∧
      (∀ x : H, x ∈ connectedComponent 1 → x.val ∈ F) ∧
      ∀ S : Set (ι × ι → ℝ), IsSemialgebraic S → S ⊆ matrixCoordinates ρ '' (F : Set G) →
        ∀ᶠ x in 𝓝 (1 : G), matrixCoordinates ρ x ∈ S → x ∈ H := by
  have hc := continuous_matrixCoordinates hρ.continuous
  have hi := injective_matrixCoordinates hρ.isEmbedding.injective
  obtain ⟨H, ha, hf, -, hs⟩ := exists_subgroup_of_semialgebraic
    (algebraicTranslations_matrixCoordinates ρ) isSemialgebraic_matrixCoordinates_mul hc hi F
  refine ⟨H, ha, hf, fun S hS h ↦ ?_⟩
  have he := image_preimage_eq_of_subset (h.trans (image_subset_range _ _))
  have ht : matrixCoordinates ρ ⁻¹' S ⊆ F := by
    exact (preimage_mono h).trans (hi.preimage_image _).subset
  obtain ⟨s, hfs⟩ := hs _ ht (he.symm ▸ hS)
  exact eventually_mem_of_finite_cosets (ha.isClosed hc) hfs

end Ratner
