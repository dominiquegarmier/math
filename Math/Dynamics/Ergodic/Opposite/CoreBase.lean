module

public import Math.Dynamics.Ergodic.Opposite.Stabilizer

/-!
# The largest invariant subspace inside a given subspace

A vector belongs to this subspace if and only if each of its
conjugates by a member of the group belongs to the given subspace.
-/

@[expose] public section

open Set

namespace Ratner.Opposite

variable {E : Type*} [NormedRing E] [NormedAlgebra ℝ E] {P : Subgroup Eˣ}
  {D M : Submodule ℝ E} {g : Eˣ}

/-- The largest subspace of `M` invariant under conjugation by `P`. -/
def invariantCore (P : Subgroup Eˣ) (M : Submodule ℝ E) : Submodule ℝ E where
  carrier := {x | ∀ p ∈ P, conjLinear p x ∈ M}
  add_mem' := by
    intro x y hx hy p hp
    rw [map_add]
    exact M.add_mem (hx p hp) (hy p hp)
  zero_mem' := by simp
  smul_mem' := by
    intro r x hx p hp
    rw [map_smul]
    exact M.smul_mem r (hx p hp)

theorem mem_invariantCore {x : E} :
    x ∈ invariantCore P M ↔ ∀ p ∈ P, conjLinear p x ∈ M := Iff.rfl

theorem invariantCore_le (P : Subgroup Eˣ) (M : Submodule ℝ E) :
    invariantCore P M ≤ M := by
  intro x hx
  simpa using (mem_invariantCore.mp hx) 1 P.one_mem

/-- Every member of `P` preserves the core. -/
theorem le_spaceStabilizer_core (P : Subgroup Eˣ) (M : Submodule ℝ E) :
    P ≤ spaceStabilizer (invariantCore P M) := by
  have h (p) (hp : p ∈ P) (x) (hx : x ∈ invariantCore P M) :
      conjLinear p x ∈ invariantCore P M := by
    refine mem_invariantCore.mpr fun q hq ↦ ?_
    rw [← mul_apply_eq_comp, ← map_mul]
    exact mem_invariantCore.mp hx _ (P.mul_mem hq hp)
  exact fun p hp ↦ ⟨h p hp, h _ (P.inv_mem hp)⟩

/-- A normalizer of `P` that preserves `M` preserves its invariant core. -/
theorem mem_spaceStabilizer_core (hn : g ∈ Subgroup.normalizer (P : Set Eˣ))
    (hg : g ∈ spaceStabilizer M) : g ∈ spaceStabilizer (invariantCore P M) := by
  have h (a) (ha : a ∈ Subgroup.normalizer (P : Set Eˣ)) (hm : a ∈ spaceStabilizer M)
      (x) (hx : x ∈ invariantCore P M) : conjLinear a x ∈ invariantCore P M := by
    refine mem_invariantCore.mpr fun p hp ↦ ?_
    have ht := hm.1 _ (mem_invariantCore.mp hx _ ((Subgroup.mem_normalizer_iff''.mp ha p).mp hp))
    rw [← mul_apply_eq_comp, ← map_mul] at ht ⊢
    simpa only [← mul_assoc, mul_inv_cancel, one_mul] using ht
  exact ⟨h g hn hg, h _ (inv_mem hn) (inv_mem hg)⟩

/-- An element that preserves each summand preserves their sum. -/
theorem mem_spaceStabilizer_sup (hd : g ∈ spaceStabilizer D) (hm : g ∈ spaceStabilizer M) :
    g ∈ spaceStabilizer (D ⊔ M) := by
  have h (a) (ha : a ∈ spaceStabilizer D) (hb : a ∈ spaceStabilizer M) (x)
      (hx : x ∈ D ⊔ M) : conjLinear a x ∈ D ⊔ M := by
    obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp hx
    rw [map_add]
    exact Submodule.mem_sup.mpr ⟨_, ha.1 y hy, _, hb.1 z hz, rfl⟩
  exact ⟨h g hd hm, h _ (inv_mem hd) (inv_mem hm)⟩

end Ratner.Opposite
