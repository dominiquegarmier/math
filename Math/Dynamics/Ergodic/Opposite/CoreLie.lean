module

public import Math.Dynamics.Ergodic.Opposite.Core

/-!
# The invariant core is a Lie subalgebra

For two vectors in the core, expand their commutator into the
nonpositive term and the terms that contain a vector in the Lie
algebra of `P`. The latter stay in the core by infinitesimal invariance.
Apply this argument to all conjugates.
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

theorem commutator_mem_coreSpace {x y : E} (hx : x ∈ P.linearLieSubalgebra)
    (hy : y ∈ coreSpace C P) : x * y - y * x ∈ coreSpace C P :=
  mem_lie_spaceStabilizer.mp
    (Subgroup.linearLieSubalgebra_mono (le_spaceStabilizer_coreSpace C P) hx) y hy

private theorem commutator_mem_sum {x y : E} (hx : x ∈ coreSpace C P)
    (hy : y ∈ coreSpace C P) :
    x * y - y * x ∈ nonpositive C ⊔ P.linearLieSubalgebra.toSubmodule := by
  obtain ⟨a, ha, u, hu, rfl⟩ := Submodule.mem_sup.mp (coreSpace_le C P hx)
  obtain ⟨b, hb, v, hv, rfl⟩ := Submodule.mem_sup.mp (coreSpace_le C P hy)
  have ha' : a ∈ coreSpace C P := by
    simpa only [add_sub_cancel_right] using (coreSpace C P).sub_mem hx (lie_le_coreSpace C P hu)
  have h₁ := (nonpositive C).sub_mem (mul_mem_nonpositive C ha hb)
    (mul_mem_nonpositive C hb ha)
  have h₂ := (coreSpace C P).sub_mem (commutator_mem_coreSpace C hu hy)
    (commutator_mem_coreSpace C hv ha')
  have he : (a + u) * (b + v) - (b + v) * (a + u) =
      (a * b - b * a) + ((u * (b + v) - (b + v) * u) - (v * a - a * v)) := by
    noncomm_ring
  rw [he]
  exact Submodule.add_mem _ (Submodule.mem_sup_left h₁) (coreSpace_le C P h₂)

/-- The core is closed under matrix commutators. -/
theorem coreSpace_commutator {x y : E} (hx : x ∈ coreSpace C P) (hy : y ∈ coreSpace C P) :
    x * y - y * x ∈ coreSpace C P := by
  refine (mem_coreSpace C).mpr fun p hp ↦ ?_
  rw [map_sub, conjLinear_mul, conjLinear_mul]
  have h := (le_spaceStabilizer_coreSpace C P hp).1
  exact commutator_mem_sum C (h x hx) (h y hy)

/-- The Lie algebra that supplies the two opposite spaces. -/
noncomputable def coreLie (P : Subgroup Eˣ) : LieSubalgebra ℝ E where
  toSubmodule := coreSpace C P
  lie_mem' := fun hx hy ↦ coreSpace_commutator C hx hy

theorem coreSpace_le_lie_stabilizer (P : Subgroup Eˣ) :
    coreSpace C P ≤ (spaceStabilizer (coreSpace C P)).linearLieSubalgebra.toSubmodule :=
  fun _ hx ↦ mem_lie_spaceStabilizer.mpr fun _ hy ↦ coreSpace_commutator C hx hy

/-- On nonpositive weights, the stabilizer has no extra infinitesimal symmetries. -/
theorem mem_coreSpace_of_mem_lie_stabilizer [ConnectedSpace P] (hc : IsClosed (P : Set Eˣ))
    {x : E} (hx : x ∈ (spaceStabilizer (coreSpace C P)).linearLieSubalgebra)
    (hn : x ∈ nonpositive C) : x ∈ coreSpace C P := by
  have h := le_cosetStabilizer hc (le_spaceStabilizer_coreSpace C P) (lie_le_coreSpace C P) hx
  refine (mem_coreSpace C).mpr fun p hp ↦ ?_
  have he := (nonpositive C ⊔ P.linearLieSubalgebra.toSubmodule).add_mem
    (coreSpace_le C P (h hp).2) (Submodule.mem_sup_left hn)
  rwa [sub_add_cancel] at he

end Ratner.Opposite
