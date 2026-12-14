module

public import Math.Dynamics.Ergodic.Opposite.CoreBase
public import Math.Dynamics.Ergodic.Opposite.ExpLines

/-!
# The invariant subspace for opposite invariance

Take the largest subspace in the sum of the nonpositive weights and
the Lie algebra of `P` that is invariant under conjugation by `P`.
Its positive part is exactly the Lie algebra of `P`.
-/

@[expose] public section

open Set Filter Ratner.LeafEntropy
open scoped Topology

namespace Ratner.Opposite

attribute [local instance] TauCeti.normedAlgebraRatOfReal
attribute [local instance 100] LieRing.ofAssociativeRing

variable {E : Type*} [NormedRing E] [NormedAlgebra ℝ E] [FiniteDimensional ℝ E]
  {ι : Type*} [Fintype ι] {s : Eˣ} {P : Subgroup Eˣ}
  (C : DiagonalAction (conjLinear s) ι)

/-- The largest invariant part of the nonpositive weights plus the Lie algebra of `P`. -/
noncomputable def coreSpace (P : Subgroup Eˣ) : Submodule ℝ E :=
  invariantCore P (nonpositive C ⊔ P.linearLieSubalgebra.toSubmodule)

theorem mem_coreSpace {x : E} :
    x ∈ coreSpace C P ↔ ∀ p ∈ P, conjLinear p x ∈
      nonpositive C ⊔ P.linearLieSubalgebra.toSubmodule := Iff.rfl

theorem coreSpace_le (P : Subgroup Eˣ) :
    coreSpace C P ≤ nonpositive C ⊔ P.linearLieSubalgebra.toSubmodule :=
  invariantCore_le _ _

theorem lie_le_coreSpace (P : Subgroup Eˣ) : P.linearLieSubalgebra.toSubmodule ≤ coreSpace C P :=
  fun _ hx ↦ (mem_coreSpace C).mpr fun _ hp ↦
    Submodule.mem_sup_right (Subgroup.conj_mem_linearLieSubalgebra hp hx)

/-- The core is invariant under `P`. -/
theorem le_spaceStabilizer_coreSpace (P : Subgroup Eˣ) :
    P ≤ spaceStabilizer (coreSpace C P) :=
  le_spaceStabilizer_core P _

/-- The split element preserves the core when it normalizes `P`. -/
theorem mem_spaceStabilizer_coreSpace (hn : s ∈ Subgroup.normalizer (P : Set Eˣ)) :
    s ∈ spaceStabilizer (coreSpace C P) := by
  apply mem_spaceStabilizer_core hn
  apply mem_spaceStabilizer_sup (nonpositive_stable C)
  exact ⟨fun _ hx ↦ Subgroup.conj_mem_linearLieSubalgebra_of_mem_normalizer hn hx,
    fun _ hx ↦ Subgroup.conj_mem_linearLieSubalgebra_of_mem_normalizer (inv_mem hn) hx⟩

theorem coreSpace_invariant (hn : s ∈ Subgroup.normalizer (P : Set Eˣ)) :
    ∀ x ∈ coreSpace C P, conjLinear s x ∈ coreSpace C P :=
  (mem_spaceStabilizer_coreSpace C hn).1

/-- The strictly positive part of the core is the Lie algebra of `P`. -/
theorem mem_lie_iff_coreSpace_and_tendsto (hp : P ≤ contractingSubgroup s⁻¹) {x : E} :
    x ∈ P.linearLieSubalgebra ↔ x ∈ coreSpace C P ∧
      Tendsto (fun n ↦ (conjLinear s⁻¹)^[n] x) atTop (𝓝 0) := by
  have hi : conjLinear s * conjLinear s⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
  have h : DiagonalAction (conjLinear s⁻¹) ι := C.reversed hi
  rw [← mem_lie_contracting h]
  constructor
  · exact fun hx ↦ ⟨lie_le_coreSpace C P hx, Subgroup.linearLieSubalgebra_mono hp hx⟩
  · rintro ⟨hx, ht⟩
    obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp (coreSpace_le C P hx)
    have hw : y ∈ (contractingSubgroup s⁻¹).linearLieSubalgebra := by
      simpa only [add_sub_cancel_right] using
        (contractingSubgroup s⁻¹).linearLieSubalgebra.sub_mem ht
          (Subgroup.linearLieSubalgebra_mono hp hz)
    have he := Submodule.disjoint_def.mp (nonpositive_disjoint C) y hy
      ((mem_lie_expanding C).mp hw)
    rwa [he, zero_add]

end Ratner.Opposite
