module

public import Mathlib.Algebra.Field.Periodic
public import Math.Dynamics.Ergodic.Horocycle.Basic
public import Math.Dynamics.Ergodic.PeriodicOrbit
import Mathlib.Topology.Metrizable.Urysohn
public import TauCeti.MeasureTheory.Group.Lattice.SpecialLinearTwo.Basic

/-!
# A closed horocycle

The matrices `!![1, t; 0, 1]` act on the standard lattice in the plane.
At time one the matrix has integer entries, so the orbit repeats.
-/

public section

open Matrix.SpecialLinearGroup Set Ratner.Horocycle Filter
open scoped MatrixGroups Topology

namespace Math.Horocycle

/-- The image of the integer matrices of determinant one in the real group. -/
abbrev Γ : Subgroup SL(2, ℝ) :=
  (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) : SL(2, ℤ) →* SL(2, ℝ)).range

/-- The upper unipotent orbit through the identity coset. -/
noncomputable def orbit (t : ℝ) : SL(2, ℝ) ⧸ Γ :=
  QuotientGroup.mk (transvection zero_ne_one t)

/-- The coset varies continuously with time. -/
theorem continuous_orbit : Continuous orbit :=
  QuotientGroup.continuous_mk.comp continuous_upper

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

/-- The upper horocycle through the standard lattice equidistributes on its own orbit. -/
theorem equidistributes : Ratner.Equidistributes upper (orbit 0) := by
  refine Ratner.equidistributes_of_return continuous_upper (transvection_coeff_zero _)
    (transvection_add _) one_pos ?_
  have he : upper 1 • orbit 0 = orbit (1 + 0) := by
    unfold orbit
    rw [transvection_add]
    rfl
  rw [he, add_comm]
  exact periodic_orbit 0

/-- The orbit closure statement of the roadmap at the standard lattice. -/
theorem hasHomogeneousOrbitClosure :
    Ratner.HasHomogeneousOrbitClosure upperSubgroup (orbit 0) :=
  equidistributes.hasHomogeneousOrbitClosure (transvection_coeff_zero _) (transvection_add _)

/-- The limiting value is the integral over the interval from zero to one. -/
theorem tendsto_intervalAverage {f : SL(2, ℝ) ⧸ Γ → ℝ} (hf : Continuous f) :
    Tendsto (fun T : ℝ ↦ (∫ t in (0 : ℝ)..T, f (orbit t)) / T) atTop
      (𝓝 (∫ t in (0 : ℝ)..1, f (orbit t))) := by
  simpa using (periodic_orbit.comp f).tendsto_intervalIntegral_div
    (hf.comp continuous_orbit) one_pos

end Math.Horocycle
