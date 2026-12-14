module

public import Mathlib.Algebra.Field.Periodic
public import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Transvection
public import TauCeti.MeasureTheory.Group.Lattice.SpecialLinearTwo.Basic

/-!
# A closed horocycle

The matrices `!![1, t; 0, 1]` act on the standard lattice in the plane.
At time one the matrix has integer entries, so the orbit repeats.
-/

public section

open Matrix.SpecialLinearGroup Set
open scoped MatrixGroups

namespace Math.Horocycle

/-- The image of the integer matrices of determinant one in the real group. -/
abbrev Γ : Subgroup SL(2, ℝ) :=
  (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) : SL(2, ℤ) →* SL(2, ℝ)).range

/-- The upper unipotent orbit through the identity coset. -/
noncomputable def orbit (t : ℝ) : SL(2, ℝ) ⧸ Γ :=
  QuotientGroup.mk (transvection zero_ne_one t)

/-- The coset varies continuously with time. -/
theorem continuous_orbit : Continuous orbit := by
  apply QuotientGroup.continuous_mk.comp
  exact (continuous_const.add (continuous_id.matrix_single 0 1)).subtype_mk _

/-- The time-one matrix preserves the standard lattice. -/
theorem periodic_orbit : Function.Periodic orbit 1 := by
  intro t
  unfold orbit
  rw [transvection_add]
  apply QuotientGroup.mk_mul_of_mem
  exact ⟨transvection zero_ne_one 1, by simp⟩

/-- The image of the compact interval `[0, 1]` covers the orbit. -/
theorem isCompact_range_orbit : IsCompact (range orbit) := by
  rw [← periodic_orbit.image_Icc one_pos 0]
  exact isCompact_Icc.image continuous_orbit

/-- The orbit through the standard lattice is closed. -/
theorem isClosed_range_orbit : IsClosed (range orbit) :=
  isCompact_range_orbit.isClosed

/-- The quotient is noncompact, so this closed orbit cannot be dense. -/
theorem not_denseRange_orbit : ¬ DenseRange orbit := by
  intro hd
  apply not_isUniformLattice_range_map_intCast
  refine Subgroup.isUniformLattice_iff_isLattice_and_compactSpace.mpr
    ⟨isLattice_range_map_intCast, ⟨?_⟩⟩
  rw [← hd.closure_range, isClosed_range_orbit.closure_eq]
  exact isCompact_range_orbit

end Math.Horocycle
