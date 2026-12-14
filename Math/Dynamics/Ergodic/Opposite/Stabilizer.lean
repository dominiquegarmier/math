module

public import Math.Dynamics.Ergodic.Opposite.Commutator

/-!
# Stabilizers of linear subspaces and cosets

The Lie algebra of the stabilizer consists of the matrices whose
commutators preserve the subspace. A connected group that preserves
the subspace fixes a coset whenever its Lie algebra fixes the coset.
-/

@[expose] public section

open Set Filter NormedSpace
open scoped Topology

namespace Ratner.Opposite

attribute [local instance] TauCeti.normedAlgebraRatOfReal
attribute [local instance 100] LieRing.ofAssociativeRing

variable {E : Type*} [NormedRing E] [NormedAlgebra ℝ E] [FiniteDimensional ℝ E]
  {D : Submodule ℝ E} {x : E} {P : Subgroup Eˣ}

omit [FiniteDimensional ℝ E] in
theorem continuous_conjLinear_apply (x : E) : Continuous (fun g : Eˣ ↦ conjLinear g x) := by
  simp only [conjLinear_apply]
  exact (Units.continuous_val.mul continuous_const).mul (Units.continuous_val.comp continuous_inv)

/-- The subgroup of units whose conjugation action preserves `D`. -/
def spaceStabilizer (D : Submodule ℝ E) : Subgroup Eˣ where
  carrier := {g | (∀ y ∈ D, conjLinear g y ∈ D) ∧ (∀ y ∈ D, conjLinear g⁻¹ y ∈ D)}
  one_mem' := by simp
  mul_mem' := by
    rintro g h ⟨hg, hg'⟩ ⟨hh, hh'⟩
    rw [Set.mem_ofPred, map_mul, mul_inv_rev, map_mul]
    exact ⟨fun y hy ↦ hg _ (hh y hy), fun y hy ↦ hh' _ (hg' y hy)⟩
  inv_mem' := by
    rintro g ⟨hg, hg'⟩
    rw [Set.mem_ofPred, inv_inv]
    exact ⟨hg', hg⟩

theorem isClosed_spaceStabilizer (D : Submodule ℝ E) :
    IsClosed (spaceStabilizer D : Set Eˣ) := by
  have h : IsClosed {g : Eˣ | ∀ y ∈ D, conjLinear g y ∈ D} := by
    rw [show {g : Eˣ | ∀ y ∈ D, conjLinear g y ∈ D} =
        ⋂ y ∈ D, {g : Eˣ | conjLinear g y ∈ D} by ext; simp]
    exact isClosed_biInter fun y _ ↦ D.isClosed_of_finiteDimensional.preimage
      (continuous_conjLinear_apply y)
  exact h.inter (h.preimage continuous_inv)

/-- Fix the coset `x + D` by conjugation. -/
def cosetStabilizer (D : Submodule ℝ E) (x : E) : Subgroup Eˣ where
  carrier := {g | g ∈ spaceStabilizer D ∧ conjLinear g x - x ∈ D}
  one_mem' := by simp
  mul_mem' := by
    rintro g h ⟨hg, hgx⟩ ⟨hh, hhx⟩
    refine ⟨(spaceStabilizer D).mul_mem hg hh, ?_⟩
    have he := D.add_mem (hg.1 _ hhx) hgx
    rw [map_sub, sub_add_sub_cancel] at he
    rw [map_mul]
    exact he
  inv_mem' := by
    rintro g ⟨hg, hx⟩
    refine ⟨(spaceStabilizer D).inv_mem hg, ?_⟩
    have he := D.neg_mem (hg.2 _ hx)
    rw [map_sub, neg_sub, ← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one,
      one_apply_eq_self] at he
    exact he

theorem isClosed_cosetStabilizer (D : Submodule ℝ E) (x : E) :
    IsClosed (cosetStabilizer D x : Set Eˣ) :=
  (isClosed_spaceStabilizer D).inter (D.isClosed_of_finiteDimensional.preimage
    ((continuous_conjLinear_apply x).sub continuous_const))

local instance completeStabilizerAlgebra : CompleteSpace E :=
  FiniteDimensional.completeSpace ℝ E

/-- The Lie algebra of the stabilizer is given by the commutator test. -/
theorem mem_lie_spaceStabilizer :
    x ∈ (spaceStabilizer D).linearLieSubalgebra ↔ ∀ y ∈ D, x * y - y * x ∈ D := by
  rw [Subgroup.mem_linearLieSubalgebra_iff (isClosed_spaceStabilizer D),
    Subgroup.mem_linearLieAlgebra_iff]
  constructor
  · exact fun h y hy ↦ commutator_mem_of_conj_exp fun t ↦ D.sub_mem ((h t).1 _ hy) hy
  · intro h t
    have hm (r : ℝ) (y) (hy : y ∈ D) : r • x * y - y * r • x ∈ D := by
      rw [smul_mul_assoc, mul_smul_comm, ← smul_sub]
      exact D.smul_mem _ (h _ hy)
    have he (r : ℝ) (y) (hy : y ∈ D) : conjLinear (TauCeti.expUnit (r • x)) y ∈ D := by
      simpa only [sub_add_cancel] using D.add_mem (conj_exp_sub_mem (hm r) (hm r _ hy)) hy
    refine ⟨he t, ?_⟩
    rw [← TauCeti.expUnit_neg, ← neg_smul]
    exact he (-t)

/-- A connected subgroup that preserves `D` and has Lie algebra in `D` fixes
every coset of `D` represented by an infinitesimal stabilizer of `D`. -/
theorem le_cosetStabilizer [ConnectedSpace P] (hc : IsClosed (P : Set Eˣ))
    (hp : P ≤ spaceStabilizer D) (hd : P.linearLieSubalgebra.toSubmodule ≤ D)
    (hx : x ∈ (spaceStabilizer D).linearLieSubalgebra) : P ≤ cosetStabilizer D x := by
  refine Subgroup.le_of_linearLieSubalgebra_le hc
    (isPreconnected_iff_preconnectedSpace.mpr inferInstance) (isClosed_cosetStabilizer D x) ?_
  intro y hy
  rw [Subgroup.mem_linearLieSubalgebra_iff (isClosed_cosetStabilizer D x),
    Subgroup.mem_linearLieAlgebra_iff]
  intro t
  have ht : t • y ∈ P.linearLieSubalgebra := P.linearLieSubalgebra.smul_mem t hy
  have hm := Subgroup.linearLieSubalgebra_mono hp ht
  have he := (Subgroup.mem_linearLieAlgebra_iff.mp
    ((Subgroup.mem_linearLieSubalgebra_iff hc).mp hy)) t
  refine ⟨hp he, conj_exp_sub_mem (mem_lie_spaceStabilizer.mp hm) ?_⟩
  rw [← neg_sub]
  exact D.neg_mem (mem_lie_spaceStabilizer.mp hx _ (hd ht))

end Ratner.Opposite
