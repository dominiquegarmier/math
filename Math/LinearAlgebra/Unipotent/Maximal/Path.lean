module

public import Math.LinearAlgebra.Unipotent.AlgebraicSet
public import TauCeti.Topology.Algebra.Group.Connected
public import Mathlib.Analysis.Matrix.Normed
import TauCeti.Analysis.Normed.Algebra.NilpotentExponential
import TauCeti.Geometry.Lie.Subgroup.Units

/-!
# Unipotent elements of a real algebraic subgroup

The exponential of the finite logarithm interpolates the nonnegative
integer powers by a polynomial path. All equations of the subgroup
therefore hold along this path.
-/

public section

open Matrix (GeneralLinearGroup)
open Set
open scoped Matrix.Norms.Operator

attribute [local instance] TauCeti.normedAlgebraRatOfReal

namespace Ratner

/-- A unipotent unit has a continuous one-parameter group of real powers. -/
theorem exists_unipotent_exp_path {R : Type*} [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R]
    {g : Rˣ} (hn : IsNilpotent (g.val - 1)) :
    ∃ f : ℝ → Rˣ, Continuous f ∧ f 0 = 1 ∧ f 1 = g ∧
      (∀ s t, f (s + t) = f s * f t) ∧ ∀ t, IsNilpotent ((f t).val - 1) := by
  let X := IsNilpotent.log g.val
  let f := fun t : ℝ ↦ TauCeti.expUnit (t • X)
  have hf : Continuous f := TauCeti.continuous_expUnit.comp (continuous_id.smul continuous_const)
  have hf₀ : f 0 = 1 := by simp [f, TauCeti.expUnit_zero]
  have hf₁ : f 1 = g := by
    apply Units.ext
    simp only [f, one_smul, TauCeti.expUnit_coe, X, hn.isNilpotent_log.normedSpace_exp_eq_exp,
      hn.exp_log]
  have hm (s t : ℝ) : f (s + t) = f s * f t := by
    simp only [f, add_smul, TauCeti.expUnit_add_of_commute
      (((Commute.refl X).smul_left s).smul_right t)]
  have hu (t : ℝ) : IsNilpotent ((f t).val - 1) := by
    have h : IsNilpotent (t • X) := hn.isNilpotent_log.smul t
    rw [show (f t).val = _ from TauCeti.expUnit_coe _, h.normedSpace_exp_eq_exp]
    exact h.isNilpotent_exp_sub_one
  exact ⟨f, hf, hf₀, hf₁, hm, hu⟩

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {H : Subgroup (GeneralLinearGroup ι ℝ)} {g : GeneralLinearGroup ι ℝ}

/-- The unipotent element lies in a one-parameter unipotent subgroup
of the identity component. -/
theorem exists_unipotent_path_of_algebraic
    (hH : AlgebraicSet (matrixCoordinates (MonoidHom.id _))
      (H : Set (GeneralLinearGroup ι ℝ))) (hg : g ∈ H) (hn : IsNilpotent (g.val - 1)) :
    ∃ f : ℝ → GeneralLinearGroup ι ℝ, Continuous f ∧ f 0 = 1 ∧ f 1 = g ∧
      (∀ s t, f (s + t) = f s * f t) ∧ (∀ t, IsNilpotent ((f t).val - 1)) ∧
      ∀ t, f t ∈ H.ambientConnectedComponentOfOne := by
  obtain ⟨f, hf, hf₀, hf₁, hm, hu⟩ := exists_unipotent_exp_path hn
  have hp := isPolynomialPath_unipotent (ρ := MonoidHom.id _) continuous_id hf hf₀ hm hu
  have hn' (n : ℕ) : f n = g ^ n := by
    induction n with
    | zero => rw [Nat.cast_zero, hf₀, pow_zero]
    | succ n ih => rw [Nat.cast_succ, hm, ih, hf₁, pow_succ]
  have hsub : range f ⊆ (H : Set (GeneralLinearGroup ι ℝ)) := by
    rintro _ ⟨t, rfl⟩
    apply hH
    intro p h
    obtain ⟨_, he⟩ := exists_degree_bound_eval (Fintype.card ι - 1) p
    obtain ⟨q, _, hq⟩ := he (fun t ↦ matrixCoordinates (MonoidHom.id _) (f t)) hp
    have hz : q = 0 := by
      apply Polynomial.eq_of_infinite_eval_eq
      apply (infinite_range_of_injective (Nat.cast_injective (R := ℝ))).mono
      rintro _ ⟨n, rfl⟩
      change q.eval (n : ℝ) = Polynomial.eval (n : ℝ) 0
      rw [hq, hn', h _ (H.pow_mem hg n), Polynomial.eval_zero]
    rw [← hq, hz, Polynomial.eval_zero]
  refine ⟨f, hf, hf₀, hf₁, hm, hu, ?_⟩
  apply range_subset_iff.mp
  change range f ⊆ (H.ambientConnectedComponentOfOne : Set (GeneralLinearGroup ι ℝ))
  rw [Subgroup.coe_ambientConnectedComponentOfOne]
  exact (isPreconnected_range hf).subset_connectedComponentIn ⟨0, hf₀⟩ hsub

/-- A unipotent element of a real algebraic matrix subgroup belongs to
a connected unipotent subgroup of its identity component. -/
theorem exists_connected_unipotent_subgroup_of_algebraic
    (hH : AlgebraicSet (matrixCoordinates (MonoidHom.id _))
      (H : Set (GeneralLinearGroup ι ℝ))) (hg : g ∈ H) (hn : IsNilpotent (g.val - 1)) :
    ∃ X : Subgroup (GeneralLinearGroup ι ℝ), g ∈ X ∧ X ≤ H.ambientConnectedComponentOfOne ∧
      ConnectedSpace X ∧ ∀ x ∈ X, IsNilpotent (x.val - 1) := by
  obtain ⟨f, hf, hf₀, hf₁, hm, hu, hsub⟩ := exists_unipotent_path_of_algebraic hH hg hn
  let X : Subgroup (GeneralLinearGroup ι ℝ) := {
    carrier := range f
    one_mem' := ⟨0, hf₀⟩
    mul_mem' := by
      rintro _ _ ⟨s, rfl⟩ ⟨t, rfl⟩
      exact ⟨s + t, hm s t⟩
    inv_mem' := by
      rintro _ ⟨s, rfl⟩
      exact ⟨-s, eq_inv_of_mul_eq_one_left (by rw [← hm, neg_add_cancel, hf₀])⟩ }
  refine ⟨X, ⟨1, hf₁⟩, range_subset_iff.mpr hsub,
    isConnected_iff_connectedSpace.mp (isConnected_range hf), ?_⟩
  rintro _ ⟨s, rfl⟩
  exact hu s

end Ratner
