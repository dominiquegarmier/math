module

public import Math.Dynamics.Ergodic.Opposite.Weights
import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# The Lie algebra of the contracting group

Differentiate the displacement of an exponential line to find its
weight support. Conversely, a contracting vector generates a line
in the contracting group by continuity of the exponential map.
-/

public section

open Set Filter NormedSpace Ratner.LeafEntropy TauCeti.ContinuousAut
open scoped Topology

namespace Ratner.Opposite

attribute [local instance] TauCeti.normedAlgebraRatOfReal
attribute [local instance 100] LieRing.ofAssociativeRing

variable {E : Type*} [NormedRing E] [NormedAlgebra ℝ E] [FiniteDimensional ℝ E]
  {ι : Type*} [Fintype ι] {s : Eˣ} {P : Subgroup Eˣ}
  (C : DiagonalAction (conjLinear s) ι)

local instance completeLineAlgebra : CompleteSpace E :=
  FiniteDimensional.completeSpace ℝ E

/-- Conjugation commutes with the matrix exponential. -/
theorem semiconj_expUnit (s : Eˣ) :
    Function.Semiconj TauCeti.expUnit (conjLinear s) (conj s) := by
  intro x
  apply Units.ext
  rw [TauCeti.expUnit_coe, conj_apply, Units.val_mul, Units.val_mul, TauCeti.expUnit_coe]
  exact exp_units_conj s x

/-- The exponential of any contracting vector is a contracting group element. -/
theorem exp_mem_contracting {x : E}
    (h : Tendsto (fun n ↦ (conjLinear s)^[n] x) atTop (𝓝 0)) :
    TauCeti.expUnit x ∈ contractingSubgroup s := by
  have he := (TauCeti.continuous_expUnit.tendsto _).comp h
  simp only [Function.comp_def, (fun n ↦ (semiconj_expUnit s).iterate_right n x),
    TauCeti.expUnit_zero] at he
  exact he

include C in
theorem closed_contracting : IsClosed (contractingSubgroup s : Set Eˣ) :=
  isClosed_contractingSubgroup (s := s)
    (C.splitCoordinates (ρ := MonoidHom.id Eˣ) Topology.IsClosedEmbedding.id)

include C in
/-- In the matrix algebra, the Lie algebra of the contracting group is
the strictly negative part. -/
theorem mem_lie_contracting {x : E} :
    x ∈ (contractingSubgroup s).linearLieSubalgebra ↔
      Tendsto (fun n ↦ (conjLinear s)^[n] x) atTop (𝓝 0) := by
  rw [Subgroup.mem_linearLieSubalgebra_iff (closed_contracting C),
    Subgroup.mem_linearLieAlgebra_iff]
  constructor
  · intro h
    have hd : HasDerivAt (fun t : ℝ ↦ exp (t • x)) x 0 := by
      simpa using hasDerivAt_exp_smul_const x (0 : ℝ)
    have hm : x ∈ C.part ⊤ (· < 1) := by
      refine deriv_mem_of_sub_mem hd fun t ↦ ⟨trivial, ?_⟩
      have ht := ((C.splitCoordinates (ρ := MonoidHom.id Eˣ)
        Topology.IsClosedEmbedding.id).contracting_iff (TauCeti.expUnit (t • x))).mp (h t)
      change ∀ i, 1 ≤ C.scale i → C.e ((TauCeti.expUnit (t • x) : E) - 1) i = 0 at ht
      rw [TauCeti.expUnit_coe] at ht
      simp only [zero_smul, exp_zero, not_lt]
      exact ht
    exact (C.tendsto_iff _).mpr hm.2
  · intro h t
    apply exp_mem_contracting
    rw [C.tendsto_iff] at h ⊢
    intro i hi
    rw [map_smul, Pi.smul_apply, h i hi, smul_zero]

theorem mem_lie_expanding {x : E} :
    x ∈ (contractingSubgroup s⁻¹).linearLieSubalgebra ↔ x ∈ C.part ⊤ (1 < ·) := by
  have hi : conjLinear s * conjLinear s⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
  have h : DiagonalAction (conjLinear s⁻¹) ι := C.reversed hi
  rw [mem_lie_contracting h, C.tendsto_inv_iff hi, C.mem_part]
  simp

end Ratner.Opposite
