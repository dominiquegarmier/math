module

public import Mathlib.Topology.Algebra.Group.Matrix
public import Mathlib.Analysis.Matrix.Normed
import Math.LinearAlgebra.Unipotent.Growth.Engel
import Mathlib.Tactic.NoncommRing

/-!
# Products of unipotent elements in a normalizer

The products of differences from the identity define a filtration.
The normalizer preserves each step. On each successive quotient, the
subgroup acts trivially. Thus a unipotent element of the normalizer
remains unipotent after multiplication by a subgroup element.
-/

public section

open Matrix (GeneralLinearGroup)
open Topology Set
open scoped Matrix.Norms.Operator

namespace Ratner

section Ring

variable {R : Type*} [Ring R] {V : Subgroup Rˣ} {k : ℕ} {x v : Rˣ} {y z : R}

/-- Every product of `k` differences from the identity kills `y`. -/
private def Killed (V : Subgroup Rˣ) : ℕ → R → Prop
  | 0, y => y = 0
  | k + 1, y => ∀ v ∈ V, Killed V k ((v.val - 1) * y)

private theorem Killed.of_list
    (h : ∀ l : List V, l.length = k → (l.map (fun u ↦ u.val.val - 1)).prod * y = 0) :
    Killed V k y := by
  induction k generalizing y with
  | zero => simpa [Killed] using h [] rfl
  | succ k ih =>
    intro v hv
    apply ih
    intro l hl
    have he := h (l ++ [⟨v, hv⟩]) (by simp [hl])
    rw [List.map_append, List.map_singleton, List.prod_append, List.prod_singleton, mul_assoc] at he
    exact he

private theorem Killed.sub (hy : Killed V k y) (hz : Killed V k z) : Killed V k (y - z) := by
  induction k generalizing y z with
  | zero => simp_all [Killed]
  | succ k ih =>
    intro v hv
    rw [mul_sub]
    exact ih (hy v hv) (hz v hv)

private theorem Killed.add (hy : Killed V k y) (hz : Killed V k z) : Killed V k (y + z) := by
  induction k generalizing y z with
  | zero => simp_all [Killed]
  | succ k ih =>
    intro v hv
    rw [mul_add]
    exact ih (hy v hv) (hz v hv)

private theorem Killed.mul (hy : Killed V k y)
    (hx : x ∈ Subgroup.normalizer (V : Set Rˣ)) : Killed V k (x.val * y) := by
  induction k generalizing y with
  | zero => simp_all [Killed]
  | succ k ih =>
    intro v hv
    have hn := (Subgroup.mem_normalizer_iff.mp (Subgroup.inv_mem _ hx) v).mp hv
    rw [inv_inv] at hn
    have h := ih (hy _ hn)
    rw [Units.val_mul, Units.val_mul, ← mul_assoc, mul_sub, mul_one, ← mul_assoc,
      ← mul_assoc, Units.mul_inv, one_mul, sub_mul, mul_assoc] at h
    rwa [sub_mul, one_mul]

private theorem Killed.pow_sub_one (hy : Killed V k y)
    (hx : x ∈ Subgroup.normalizer (V : Set Rˣ)) (n : ℕ) :
    Killed V k ((x.val - 1) ^ n * y) := by
  induction n with
  | zero => simpa
  | succ n ih =>
    rw [pow_succ', mul_assoc, sub_mul, one_mul]
    exact (ih.mul hx).sub ih

private theorem Killed.pow_difference (hy : Killed V (k + 1) y)
    (hx : x ∈ Subgroup.normalizer (V : Set Rˣ)) (hv : v ∈ V) (n : ℕ) :
    Killed V k (((x * v).val - 1) ^ n * y - (x.val - 1) ^ n * y) := by
  induction n with
  | zero =>
    have hz : Killed V k ((v.val - 1) * y) := hy v hv
    simpa only [pow_zero, sub_self] using hz.sub hz
  | succ n ih =>
    have hs := hy.pow_sub_one (Subgroup.mul_mem _ hx (Subgroup.le_normalizer hv)) n
    have he := (Killed.mul (hs v hv) hx).add ((ih.mul hx).sub ih)
    rw [pow_succ', pow_succ', Units.val_mul]
    rw [Units.val_mul] at he
    convert he using 1
    noncomm_ring

private theorem Killed.pow_eq_zero (hy : Killed V k y)
    (hx : x ∈ Subgroup.normalizer (V : Set Rˣ)) (hv : v ∈ V) {m : ℕ}
    (hm : (x.val - 1) ^ m = 0) : ((x * v).val - 1) ^ (m * k) * y = 0 := by
  induction k generalizing y with
  | zero => simpa [Killed] using hy
  | succ k ih =>
    have h := hy.pow_difference hx hv m
    rw [hm, zero_mul, sub_zero] at h
    rw [Nat.mul_succ, pow_add, mul_assoc]
    exact ih h

/-- A unipotent normalizer times a subgroup element is unipotent if
sufficiently long products of subgroup differences vanish. -/
theorem unipotent_mul_of_normalizer_of_list
    (hd : ∃ d : ℕ, ∀ l : List V, d ≤ l.length →
      (l.map (fun u ↦ u.val.val - 1)).prod = 0)
    (hx : x ∈ Subgroup.normalizer (V : Set Rˣ)) (hn : IsNilpotent (x.val - 1)) (hv : v ∈ V) :
    IsNilpotent ((x * v).val - 1) := by
  obtain ⟨d, hd⟩ := hd
  obtain ⟨m, hm⟩ := hn
  have h : Killed V d 1 := Killed.of_list fun l hl ↦ by rw [hd l hl.ge, zero_mul]
  exact ⟨m * d, by simpa using h.pow_eq_zero hx hv hm⟩

end Ring

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {V : Subgroup (GeneralLinearGroup ι ℝ)} {x v : GeneralLinearGroup ι ℝ}

/-- A unipotent matrix that normalizes a closed connected unipotent subgroup
has unipotent product with every element of the subgroup. -/
theorem unipotent_mul_of_normalizer [ConnectedSpace V]
    (hc : IsClosed (V : Set (GeneralLinearGroup ι ℝ))) (hu : ∀ u ∈ V, IsNilpotent (u.val - 1))
    (hx : x ∈ Subgroup.normalizer (V : Set (GeneralLinearGroup ι ℝ)))
    (hn : IsNilpotent (x.val - 1)) (hv : v ∈ V) : IsNilpotent ((x * v).val - 1) :=
  unipotent_mul_of_normalizer_of_list
    (exists_list_prod_sub_one_eq_zero (ρ := MonoidHom.id _) IsClosedEmbedding.id hc hu) hx hn hv

end Ratner
