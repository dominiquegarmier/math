module

public import Math.Dynamics.Ergodic.HomogeneousOrbit
public import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Transvection
public import TauCeti.Topology.Algebra.Matrix.SpecialLinearGroup

/-!
# The two real horocycle subgroups

The action is on the left. A positive dilation expands the upper subgroup
and contracts the lower subgroup.
-/

@[expose] public section

open Matrix.SpecialLinearGroup Set Filter
open scoped MatrixGroups Topology

namespace Ratner.Horocycle

/-- The upper unipotent flow. -/
noncomputable abbrev upper (t : ℝ) : SL(2, ℝ) := transvection zero_ne_one t

/-- The lower unipotent flow. -/
noncomputable abbrev lower (t : ℝ) : SL(2, ℝ) := transvection one_ne_zero t

/-- The upper horocycle subgroup. -/
noncomputable def upperSubgroup : Subgroup SL(2, ℝ) :=
  Subgroup.oneParameterRange upper (transvection_coeff_zero _) (transvection_add _)

/-- The lower horocycle subgroup. -/
noncomputable def lowerSubgroup : Subgroup SL(2, ℝ) :=
  Subgroup.oneParameterRange lower (transvection_coeff_zero _) (transvection_add _)

/-- The upper parameter map is continuous. -/
theorem continuous_upper : Continuous upper :=
  (continuous_const.add (continuous_id.matrix_single 0 1)).subtype_mk _

/-- The lower parameter map is continuous. -/
theorem continuous_lower : Continuous lower :=
  (continuous_const.add (continuous_id.matrix_single 1 0)).subtype_mk _

instance : ConnectedSpace upperSubgroup :=
  isConnected_iff_connectedSpace.mp (isConnected_range continuous_upper)

instance : ConnectedSpace lowerSubgroup :=
  isConnected_iff_connectedSpace.mp (isConnected_range continuous_lower)

/-- Conjugation by a dilation multiplies the upper coordinate by `exp s`. -/
theorem dilation_conj_upper (s t : ℝ) :
    dilation s * upper t * (dilation s)⁻¹ = upper (Real.exp s * t) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [dilation_conj_apply_zero_zero, dilation_conj_apply_one_zero,
      dilation_conj_apply_zero_one, dilation_conj_apply_one_one, upper,
      transvection_coe]

/-- Conjugation by a dilation multiplies the lower coordinate by `exp (-s)`. -/
theorem dilation_conj_lower (s t : ℝ) :
    dilation s * lower t * (dilation s)⁻¹ = lower (Real.exp (-s) * t) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [dilation_conj_apply_zero_zero, dilation_conj_apply_one_zero,
      dilation_conj_apply_zero_one, dilation_conj_apply_one_one, lower,
      transvection_coe]

/-- The upper horocycle subgroup is closed. The upper right entry recovers
the parameter, including at the identity. -/
theorem isClosed_upperSubgroup : IsClosed (upperSubgroup : Set SL(2, ℝ)) := by
  have he : (upperSubgroup : Set SL(2, ℝ)) = {g | upper (g 0 1) = g} := by
    ext g
    constructor
    · rintro ⟨t, rfl⟩
      simp [upper, transvection_apply_same]
    · exact fun h ↦ ⟨_, h⟩
  rw [he]
  exact isClosed_eq
    (continuous_upper.comp (continuous_subtypeVal.matrix_elem 0 1)) continuous_id

end Ratner.Horocycle
