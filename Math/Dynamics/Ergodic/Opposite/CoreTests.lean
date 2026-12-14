module

public import Math.Dynamics.Ergodic.Opposite.FactorTransport

/-!
# Uniform tests for membership in the core

For subspaces of a fixed finite-dimensional vector space, eventual
inclusion in each of an arbitrary family of subspaces implies eventual
inclusion in the intersection. Apply this observation to conjugates
of the core and the tests given by elements of the expanding subgroup.
-/

public section

open Set Filter Ratner.LeafEntropy
open scoped Topology

namespace Ratner.Opposite

/-- Among subspaces eventually containing a given family, there is a least one. -/
theorem exists_least_eventual_bound {V α : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] (f : Filter α) (A : α → Submodule ℝ V) :
    ∃ D : Submodule ℝ V, (∀ᶠ i in f, A i ≤ D) ∧
      ∀ M : Submodule ℝ V, (∀ᶠ i in f, A i ≤ M) → D ≤ M := by
  let S := {n : ℕ | ∃ M : Submodule ℝ V, (∀ᶠ i in f, A i ≤ M) ∧ Module.finrank ℝ M = n}
  have hs : S.Nonempty := ⟨_, ⊤, Eventually.of_forall fun i ↦ le_top, rfl⟩
  obtain ⟨D, hd, he⟩ := Nat.sInf_mem hs
  refine ⟨D, hd, fun M hm ↦ ?_⟩
  have h : ∀ᶠ i in f, A i ≤ D ⊓ M := (hd.and hm).mono fun _ h ↦ le_inf h.1 h.2
  have hr : Module.finrank ℝ D ≤ Module.finrank ℝ (D ⊓ M : Submodule ℝ V) := by
    rw [he]
    exact Nat.sInf_le (s := S) ⟨_, h, rfl⟩
  exact inf_eq_left.mp (Submodule.eq_of_le_of_finrank_le inf_le_left hr)

attribute [local instance] TauCeti.normedAlgebraRatOfReal
attribute [local instance 100] LieRing.ofAssociativeRing

variable {E : Type*} [NormedRing E] [NormedAlgebra ℝ E] [FiniteDimensional ℝ E]
  {ι : Type*} [Fintype ι] {s : Eˣ} {P : Subgroup Eˣ}
  (C : DiagonalAction (conjLinear s) ι)

/-- Tests for individual translates suffice to preserve the whole core. -/
theorem eventually_mem_spaceStabilizer_core {α : Type*} {f : Filter α} {w : α → Eˣ}
    (hc : IsClosed (P : Set Eˣ)) (hp : P ≤ contractingSubgroup s⁻¹)
    (h : ∀ p ∈ P, ∀ᶠ i in f, ∀ᶠ r in 𝓝 (1 : Eˣ), r ∈ P →
      HasNonpositiveFactor C P ((r * (p * w i) : Eˣ) : E)) :
    ∀ᶠ i in f, w i ∈ spaceStabilizer (coreSpace C P) := by
  let A (i : α) := (coreSpace C P).map (conjLinear (w i))
  obtain ⟨D, hd, hmin⟩ := exists_least_eventual_bound f A
  have he : D ≤ coreSpace C P := by
    intro y hy
    refine (mem_coreSpace C).mpr fun p hpp ↦ ?_
    have hm : D ≤ (nonpositive C ⊔ P.linearLieSubalgebra.toSubmodule).comap (conjLinear p) := by
      apply hmin
      filter_upwards [h p hpp] with i hi v hv
      obtain ⟨x, hx, rfl⟩ := hv
      rw [Submodule.mem_comap, ← mul_apply_eq_comp, ← map_mul]
      exact core_mem_sum_of_factor C hc hp hi hx
    exact hm hy
  filter_upwards [hd] with i hi
  exact mem_spaceStabilizer_of_mapsTo fun y hy ↦ he (hi ⟨y, hy, rfl⟩)

end Ratner.Opposite
