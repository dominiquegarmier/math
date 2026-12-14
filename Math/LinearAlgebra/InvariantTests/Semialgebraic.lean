module

public import Math.LinearAlgebra.RationalCurves
public import Math.LinearAlgebra.InvariantTests.Representation

/-!
# Semialgebraic sets from polynomial shearing

A polynomial arc on a compact interval has semialgebraic image. The
inverse image under the matrix of tests is semialgebraic in the entries
of the original invertible matrix.
-/

public section

open Matrix Set MvPolynomial TauCeti

namespace Ratner

variable {J ι : Type*} [Fintype ι] [DecidableEq ι] {d : ℕ}

/-- The coordinate image of a polynomial arc on a closed interval. -/
theorem IsPolynomialPath.isSemialgebraic_image_Icc [Finite J] {P : ℝ → J → ℝ}
    (hp : IsPolynomialPath d P) (a b : ℝ) : IsSemialgebraic (P '' Icc a b) := by
  choose p _ he using hp
  have hs : IsSemialgebraic {x : Unit → ℝ | x () ∈ Icc a b} := by
    simpa only [eval_C, eval_X, mem_Icc, Set.ofPred_and] using
      (isSemialgebraic_eval_le (C a) (X ())).inter (isSemialgebraic_eval_le (X ()) (C b))
  convert hs.image_eval (fun i ↦ (p i).toMvPolynomial ()) using 1
  simp only [eval_toMvPolynomial, he]
  ext y
  exact ⟨fun ⟨t, ht, h⟩ ↦ ⟨fun _ ↦ t, ht, h⟩, fun ⟨x, hx, h⟩ ↦ ⟨x (), hx, h⟩⟩

/-- The nonvanishing of the determinant defines the invertible matrices. -/
theorem isSemialgebraic_range_generalLinearGroup :
    IsSemialgebraic (range (matrixCoordinates (MonoidHom.id (GeneralLinearGroup ι ℝ)))) := by
  let A : (ι × ι → ℝ) → Matrix ι ι ℝ := fun x ↦ Matrix.of fun i j ↦ x (i, j)
  obtain ⟨p, -, hp⟩ := (BoundedPolynomial.det (c := id) (A := A)
    (fun i j ↦ BoundedPolynomial.coord (i, j))).exists_polynomial
  convert isSemialgebraic_eval_ne_zero p using 1
  ext x
  change _ ↔ eval (id x) p ≠ 0
  rw [← hp x, ← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det]
  constructor
  · rintro ⟨g, rfl⟩
    exact g.isUnit
  · rintro ⟨g, hg⟩
    exact ⟨g, funext fun ij ↦ congrFun (congrFun hg ij.1) ij.2⟩

variable {U : Subgroup (GeneralLinearGroup ι ℝ)} {k : ℕ}
  (T : InvariantTests (MonoidHom.id (GeneralLinearGroup ι ℝ)) U d k)

theorem InvariantTests.isSemialgebraic_preimage {S : Set (Fin k × Fin k → ℝ)}
    (hs : IsSemialgebraic S) :
    IsSemialgebraic (matrixCoordinates (MonoidHom.id _) '' (T.q ⁻¹' S)) := by
  choose p he using T.polynomial
  convert (isSemialgebraic_range_generalLinearGroup (ι := ι)).inter
    (hs.preimage_eval p) using 1
  ext x
  constructor
  · rintro ⟨g, hg, rfl⟩
    exact ⟨mem_range_self _, by simpa only [mem_preimage, ← he] using hg⟩
  · rintro ⟨⟨g, rfl⟩, hg⟩
    exact ⟨g, by simpa only [mem_preimage, ← he] using hg, rfl⟩

end Ratner
