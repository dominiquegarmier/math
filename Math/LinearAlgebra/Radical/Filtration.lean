module

public import Math.LinearAlgebra.Radical.Matrix
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Topology.Algebra.Group.Matrix
import Math.LinearAlgebra.Unipotent.Growth.Engel

/-!
# Invariant filtration for the bracket with the solvable radical

The next step is the intersection of the inverse images of the current
step under all matrices in the derived radical. The whole group preserves
the filtration. Engel's theorem shows that it reaches the full space.
-/

@[expose] public section

open Matrix Filter
open scoped Matrix.Norms.Operator

attribute [local instance 100] LieRing.ofAssociativeRing

namespace Ratner

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {H : Subgroup (GeneralLinearGroup ι ℝ)}
  {g : GeneralLinearGroup ι ℝ} {x : Matrix ι ι ℝ} {v : ι → ℝ} {k : ℕ}

/-- The increasing filtration on which the derived radical acts
trivially on every successive quotient. -/
noncomputable def radicalFiltration (H : Subgroup (GeneralLinearGroup ι ℝ)) :
    ℕ → Submodule ℝ (ι → ℝ)
  | 0 => ⊥
  | n + 1 => ⨅ x ∈ matrixDerivedRadical H, (radicalFiltration H n).comap x.mulVecLin

/-- The filtration begins with the zero space. -/
@[simp] theorem radicalFiltration_zero (H : Subgroup (GeneralLinearGroup ι ℝ)) :
    radicalFiltration H 0 = ⊥ := rfl

/-- The matrices in the derived radical lower the filtration by one step. -/
theorem mem_radicalFiltration_succ :
    v ∈ radicalFiltration H (k + 1) ↔
      ∀ x ∈ matrixDerivedRadical H, x *ᵥ v ∈ radicalFiltration H k := by
  simp only [radicalFiltration, Submodule.mem_iInf, Submodule.mem_comap, Matrix.mulVecLin_apply]

/-- The filtration is increasing. -/
theorem monotone_radicalFiltration (H : Subgroup (GeneralLinearGroup ι ℝ)) :
    Monotone (radicalFiltration H) := by
  apply monotone_nat_of_le_succ
  intro i
  induction i with
  | zero => exact bot_le
  | succ i ih =>
    intro v hv
    exact mem_radicalFiltration_succ.mpr fun x hx ↦ ih (mem_radicalFiltration_succ.mp hv x hx)

/-- Every element of the subgroup preserves each step of the filtration. -/
theorem mulVec_mem_radicalFiltration (hg : g ∈ H) (hv : v ∈ radicalFiltration H k) :
    g.val *ᵥ v ∈ radicalFiltration H k := by
  induction k generalizing v with
  | zero =>
    rw [radicalFiltration_zero, Submodule.mem_bot] at hv ⊢
    rw [hv, mulVec_zero]
  | succ k ih =>
    apply mem_radicalFiltration_succ.mpr
    intro x hx
    have h := ih (mem_radicalFiltration_succ.mp hv _ (conj_mem_matrixDerivedRadical
      (H.inv_mem hg) hx))
    change g.val *ᵥ ((g.inv * x * g.val) *ᵥ v) ∈ radicalFiltration H k at h
    rwa [mulVec_mulVec, ← mul_assoc, ← mul_assoc, Units.val_inv, one_mul, ← mulVec_mulVec] at h

/-- The filtration reaches the full vector space after finitely many steps. -/
theorem eventually_radicalFiltration_eq_top (H : Subgroup (GeneralLinearGroup ι ℝ)) :
    ∀ᶠ k in atTop, radicalFiltration H k = ⊤ := by
  let L : LieSubalgebra ℝ (Matrix ι ι ℝ) := {
    toSubmodule := matrixDerivedRadical H
    lie_mem' := fun {x y} hx hy ↦ commutator_mem_matrixDerivedRadical
      (matrixRadical_le H (matrixDerivedRadical_le H hx)) (matrixDerivedRadical_le H hy) }
  obtain ⟨F, d, h0, hd, _, hm⟩ := exists_filtration_of_nilpotent_lieSubalgebra L
    fun _ hx ↦ isNilpotent_of_mem_matrixDerivedRadical hx
  have hb (i j : ℕ) (hij : j + i = d) (x : Matrix ι ι ℝ) (hx : x ∈ F j) (v : ι → ℝ) :
      x *ᵥ v ∈ radicalFiltration H i := by
    induction i generalizing j x with
    | zero =>
      rw [add_zero] at hij
      rw [hij, hd, Submodule.mem_bot] at hx
      simp [hx]
    | succ i ih =>
      apply mem_radicalFiltration_succ.mpr
      intro y hy
      rw [mulVec_mulVec]
      exact ih (j + 1) (by omega) _ (hm y hy j x hx)
  filter_upwards [eventually_ge_atTop d] with i hi
  apply eq_top_iff.mpr
  intro v _
  apply monotone_radicalFiltration H hi
  simpa only [one_mulVec] using hb d 0 (zero_add _) 1 (by rw [h0]; exact Submodule.mem_top) v

/-- The derived radical acts by strictly triangular operators in an
increasing filtration invariant under the full subgroup. -/
theorem exists_matrixDerivedRadical_filtration (H : Subgroup (GeneralLinearGroup ι ℝ)) :
    ∃ V : ℕ → Submodule ℝ (ι → ℝ), V 0 = ⊥ ∧ (∀ᶠ i in atTop, V i = ⊤) ∧ Monotone V ∧
      (∀ g ∈ H, ∀ i, ∀ v ∈ V i, g.val *ᵥ v ∈ V i) ∧
      ∀ x ∈ matrixDerivedRadical H, ∀ i, ∀ v ∈ V (i + 1), x *ᵥ v ∈ V i :=
  ⟨radicalFiltration H, radicalFiltration_zero H, eventually_radicalFiltration_eq_top H,
    monotone_radicalFiltration H, fun _ hg _ _ hv ↦ mulVec_mem_radicalFiltration hg hv,
    fun _ hx _ _ hv ↦ mem_radicalFiltration_succ.mp hv _ hx⟩

end Ratner
