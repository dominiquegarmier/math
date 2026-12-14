module

public import Math.LinearAlgebra.Radical.Adjoint
public import Math.LinearAlgebra.Radical.Filtration

/-!
# Commutation on the quotients of the radical filtration

If the adjoint action of a matrix is trivial on the Lie algebra modulo
the derived radical, then the matrix commutes with the identity component
on every quotient of the radical filtration.
-/

public section

open Matrix
open scoped Matrix.Norms.Operator

attribute [local instance 100] LieRing.ofAssociativeRing

namespace Ratner

/-- A commutator condition on a Lie algebra gives the corresponding
conjugation condition on the identity component. -/
theorem conj_sub_mem_of_commutator_mem {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    [FiniteDimensional ℝ A] {H : Subgroup Aˣ} {x : A} {g : Aˣ} {W : Submodule ℝ A}
    (hH : IsClosed (H : Set Aˣ)) (hg : g ∈ H.ambientConnectedComponentOfOne)
    (hw : ∀ a ∈ H, ∀ y ∈ W, a.val * y * a.inv ∈ W)
    (hx : ∀ y ∈ H.linearLieSubalgebra, y * x - x * y ∈ W) :
    g.val * x * g.inv - x ∈ W := by
  have hle : H.ambientConnectedComponentOfOne ≤
      conjugationKernel H (Submodule.span ℝ {x}) W hw := by
    apply Subgroup.le_of_linearLieSubalgebra_le
      (Subgroup.isClosed_ambientConnectedComponentOfOne hH)
      H.isPreconnected_ambientConnectedComponentOfOne (isClosed_conjugationKernel hH)
    apply le_trans (Subgroup.linearLieSubalgebra_mono H.ambientConnectedComponentOfOne_le)
    intro y hy
    apply mem_linearLieSubalgebra_conjugationKernel hH hy
    intro z hz
    obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.mp hz
    rw [mul_smul_comm, smul_mul_assoc, ← smul_sub]
    exact W.smul_mem _ (hx y hy)
  exact (mem_conjugationKernel_iff.mp (hle hg)).2 x (Submodule.subset_span (Set.mem_singleton x))

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {H : Subgroup (GeneralLinearGroup ι ℝ)} {s u : GeneralLinearGroup ι ℝ}
  {V W : Submodule ℝ (ι → ℝ)}

private noncomputable def mapsInto (V W : Submodule ℝ (ι → ℝ)) :
    Submodule ℝ (Matrix ι ι ℝ) where
  carrier := {x | ∀ v ∈ V, x *ᵥ v ∈ W}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy v hv
    rw [add_mulVec]
    exact W.add_mem (hx _ hv) (hy _ hv)
  smul_mem' := by
    intro t x hx v hv
    rw [smul_mulVec]
    exact W.smul_mem t (hx _ hv)

private theorem conj_mem_mapsInto
    (hv : ∀ g ∈ H, ∀ v ∈ V, g.val *ᵥ v ∈ V)
    (hw : ∀ g ∈ H, ∀ v ∈ W, g.val *ᵥ v ∈ W)
    (g : GeneralLinearGroup ι ℝ) (hg : g ∈ H) (x : Matrix ι ι ℝ) (hx : x ∈ mapsInto V W) :
    g.val * x * g.inv ∈ mapsInto V W := by
  intro v hv'
  rw [← mulVec_mulVec, ← mulVec_mulVec]
  exact hw _ hg _ (hx _ (hv _ (H.inv_mem hg) _ hv'))

/-- The identity component commutes with the split element on a
quotient whenever the Lie algebra has the corresponding property. -/
theorem commutator_mulVec_mem_of_lie (hH : IsClosed (H : Set (GeneralLinearGroup ι ℝ)))
    (hs : s ∈ H) (hu : u ∈ H.ambientConnectedComponentOfOne)
    (hv : ∀ g ∈ H, ∀ v ∈ V, g.val *ᵥ v ∈ V)
    (hw : ∀ g ∈ H, ∀ v ∈ W, g.val *ᵥ v ∈ W)
    (hc : ∀ x ∈ H.linearLieSubalgebra, ∀ v ∈ V, (s.val * x * s.inv - x) *ᵥ v ∈ W)
    (v : ι → ℝ) (hv' : v ∈ V) :
    s.val *ᵥ u.val *ᵥ v - u.val *ᵥ s.val *ᵥ v ∈ W := by
  have hx (x : Matrix ι ι ℝ) (hx : x ∈ H.linearLieSubalgebra) :
      x * s.val - s.val * x ∈ mapsInto V W := by
    intro w hw'
    have hm := W.neg_mem (hc _ hx _ (hv _ hs _ hw'))
    rw [mulVec_mulVec, sub_mul, mul_assoc, Units.inv_val, mul_one, ← neg_mulVec, neg_sub] at hm
    exact hm
  have h := conj_sub_mem_of_commutator_mem hH hu (conj_mem_mapsInto hv hw) hx
  have hm := W.neg_mem (h _ (hv _ (H.ambientConnectedComponentOfOne_le hu) _ hv'))
  rw [mulVec_mulVec, sub_mul, mul_assoc, Units.inv_val, mul_one, ← neg_mulVec, neg_sub,
    sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec] at hm
  exact hm

/-- A symmetry whose adjoint action is trivial modulo the derived
radical commutes with the identity component on each successive quotient
of the radical filtration. -/
theorem commutator_mulVec_mem_radicalFiltration
    (hH : IsClosed (H : Set (GeneralLinearGroup ι ℝ)))
    (hs : s ∈ H) (hu : u ∈ H.ambientConnectedComponentOfOne)
    (hc : ∀ x ∈ H.linearLieSubalgebra, s.val * x * s.inv - x ∈ matrixDerivedRadical H)
    (i : ℕ) (v : ι → ℝ) (hv : v ∈ radicalFiltration H (i + 1)) :
    s.val *ᵥ u.val *ᵥ v - u.val *ᵥ s.val *ᵥ v ∈ radicalFiltration H i :=
  commutator_mulVec_mem_of_lie hH hs hu
    (fun _ hg _ h ↦ mulVec_mem_radicalFiltration hg h)
    (fun _ hg _ h ↦ mulVec_mem_radicalFiltration hg h)
    (fun x hx _ hw ↦ mem_radicalFiltration_succ.mp hw _ (hc x hx)) v hv

end Ratner
