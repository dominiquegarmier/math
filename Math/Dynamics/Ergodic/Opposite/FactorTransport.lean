module

public import Math.Dynamics.Ergodic.Opposite.FactorTangent
import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# Transport of the core by local factorizations

Suppose that `r a` belongs to the nonpositive subgroup times `P` for
every `r` in `P` near one. Write `a = b q⁻¹` with `b` nonpositive.
Translation by `b⁻¹` on the left and `q` on the right gives curves
through the identity. Their derivatives show that conjugation by
`b⁻¹` preserves the nonpositive space plus the Lie algebra of `P`.
-/

public section

open Set Filter NormedSpace Ratner.LeafEntropy
open scoped Topology

namespace Ratner.Opposite

attribute [local instance] TauCeti.normedAlgebraRatOfReal
attribute [local instance 100] LieRing.ofAssociativeRing

variable {E : Type*} [NormedRing E] [NormedAlgebra ℝ E] [FiniteDimensional ℝ E]
  {ι : Type*} [Fintype ι] {s : Eˣ} {P : Subgroup Eˣ}
  (C : DiagonalAction (conjLinear s) ι)

local instance completeTransportAlgebra : CompleteSpace E :=
  FiniteDimensional.completeSpace ℝ E

private theorem factor_translate {a r q : Eˣ}
    (hq : q ∈ P) (hb : ((a * q : Eˣ) : E) ∈ nonpositive C)
    (hf : HasNonpositiveFactor C P ((r * a : Eˣ) : E)) :
    HasNonpositiveFactor C P ((((a * q)⁻¹ * r * (a * q)) : Eˣ) : E) := by
  obtain ⟨v, hv, hm⟩ := hf
  refine ⟨q⁻¹ * v, P.mul_mem (P.inv_mem hq) hv, ?_⟩
  rw [← Units.val_mul, show (a * q)⁻¹ * r * (a * q) * (q⁻¹ * v) =
    (a * q)⁻¹ * (r * a * v) by group, Units.val_mul, Units.val_mul (r * a)]
  exact mul_mem_nonpositive C (inv_mem_nonpositive C hb) hm

variable (hc : IsClosed (P : Set Eˣ)) (hp : P ≤ contractingSubgroup s⁻¹)
  {a : Eˣ} (hf : ∀ᶠ r in 𝓝 (1 : Eˣ), r ∈ P → HasNonpositiveFactor C P ((r * a : Eˣ) : E))

include hc hp hf

private theorem conj_mem_sum_of_factor {q : Eˣ} (hq : q ∈ P)
    (hb : ((a * q : Eˣ) : E) ∈ nonpositive C) {x : E} (hx : x ∈ P.linearLieSubalgebra) :
    conjLinear (a * q)⁻¹ x ∈ nonpositive C ⊔ P.linearLieSubalgebra.toSubmodule := by
  let z := conjLinear (a * q)⁻¹ x
  have hd : HasDerivAt (fun t : ℝ ↦ exp (t • z)) z 0 := by
    simpa using hasDerivAt_exp_smul_const z (0 : ℝ)
  refine mem_sum_of_factor_curve C hp (by simp) hd ?_ hc
  have ht : Tendsto (fun t : ℝ ↦ TauCeti.expUnit (t • x)) (𝓝 0) (𝓝 1) := by
    have hh : Continuous (fun t : ℝ ↦ TauCeti.expUnit (t • x)) :=
      TauCeti.continuous_expUnit.comp (continuous_id.smul continuous_const)
    simpa using hh.tendsto 0
  filter_upwards [ht.eventually hf] with t ht'
  have hm := Subgroup.mem_linearLieAlgebra_iff.mp
    ((Subgroup.mem_linearLieSubalgebra_iff hc).mp hx) t
  rw [← TauCeti.expUnit_coe, show t • z = conjLinear (a * q)⁻¹ (t • x) by rw [map_smul],
    semiconj_expUnit, TauCeti.ContinuousAut.conj_apply, inv_inv]
  exact factor_translate C hq hb (ht' hm)

/-- Local factorization implies inclusion of the transported core in the sum. -/
theorem core_mem_sum_of_factor {y : E} (hy : y ∈ coreSpace C P) :
    conjLinear a y ∈ nonpositive C ⊔ P.linearLieSubalgebra.toSubmodule := by
  have h := hf.self_of_nhds P.one_mem
  rw [one_mul] at h
  obtain ⟨q, hq, hb⟩ := h
  have he : (a * q)⁻¹ ∈ spaceStabilizer
      (nonpositive C ⊔ P.linearLieSubalgebra.toSubmodule) := by
    apply mem_spaceStabilizer_of_mapsTo
    intro z hz
    obtain ⟨v, hv, x, hx, rfl⟩ := Submodule.mem_sup.mp hz
    rw [map_add]
    refine Submodule.add_mem _ (Submodule.mem_sup_left ?_)
      (conj_mem_sum_of_factor C hc hp hf hq hb hx)
    rw [conjLinear_apply]
    exact mul_mem_nonpositive C (mul_mem_nonpositive C (inv_mem_nonpositive C hb) hv) hb
  have hu := he.2 _ ((mem_coreSpace C).mp hy _ (P.inv_mem hq))
  rwa [inv_inv, ← mul_apply_eq_comp, ← map_mul, mul_inv_cancel_right] at hu

end Ratner.Opposite
