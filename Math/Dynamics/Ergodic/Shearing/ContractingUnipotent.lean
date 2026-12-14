module

public import Math.Dynamics.Ergodic.LeafEntropy.ContractingGroup
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.Analysis.Matrix.Normed

/-!
# Contraction implies unipotence

The characteristic polynomial of a displacement from the identity is
unchanged by conjugation. Its evaluation at each real point is continuous.
For a contracting element these evaluations agree with those of the zero
matrix, so the displacement is nilpotent.
-/

public section

open Filter Matrix Polynomial Ratner.LeafEntropy
open scoped Topology Matrix.Norms.Operator

namespace Ratner.Shearing

variable {G ι : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [Fintype ι] [DecidableEq ι] {ρ : G →* GeneralLinearGroup ι ℝ} {s p : G}

/-- All elements of a contracting subgroup act by unipotent matrices. -/
theorem isNilpotent_of_contracting (hρ : Continuous ρ) (hp : p ∈ contractingSubgroup s) :
    IsNilpotent ((ρ p).val - 1) := by
  have he : ((ρ p).val - 1).charpoly = (0 : Matrix ι ι ℝ).charpoly := by
    apply Polynomial.funext
    intro t
    have hc : Continuous (fun a : G ↦ ((ρ a).val - 1).charpoly.eval t) := by
      simp_rw [eval_charpoly]
      exact (continuous_const.sub ((Units.continuous_val.comp hρ).sub continuous_const)).matrix_det
    have ht := hc.continuousAt.tendsto.comp ((mem_contractingSubgroup_iff s p).mp hp)
    rw [map_one, Units.val_one, sub_self] at ht
    apply tendsto_nhds_unique (tendsto_const_nhds (f := atTop (α := ℕ)))
    refine ht.congr fun n ↦ ?_
    simp only [Function.comp_apply, map_mul, map_inv, Units.val_mul]
    rw [← Matrix.charpoly_units_conj (ρ (s ^ n)) ((ρ p).val - 1)]
    simp [mul_sub, sub_mul]
  refine ⟨Fintype.card ι, ?_⟩
  have h := ((ρ p).val - 1).aeval_self_charpoly
  rwa [he, charpoly_zero, map_pow, aeval_X] at h

end Ratner.Shearing
