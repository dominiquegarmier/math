module

public import Math.Dynamics.Ergodic.LeafEntropy.Leaf
public import Math.Dynamics.Ergodic.LeafEntropy.Modulus

/-!
# Scaling on a leaf

Here `T` is the inverse of the contracting transformation `s`. The induced
automorphism `D` expands the leaf group. The finer label is `a ∘ T`.
The volume factor in the entropy bound is therefore the Haar factor of `D`.
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped Topology ENNReal

namespace Ratner.LeafEntropy

variable {V X Y : Type*} [Group V] [TopologicalSpace V] [MulAction V X]
  [MeasurableSpace X] {μ : Measure X}

/-- An invertible probability-preserving map which expands the leaf group. -/
structure ExpandingAction (μ : Measure X) (V : Type*) [Group V] [TopologicalSpace V]
    [MulAction V X] where
  /-- The map that expands the leaf. -/
  T : X ≃ᵐ X
  /-- The corresponding automorphism of the acting group. -/
  D : V ≃ₜ* V
  /-- The inverse automorphism contracts the group. -/
  contracting : ∀ v, Tendsto (fun n ↦ D.symm^[n] v) atTop (𝓝 1)
  /-- The transformation respects the group action. -/
  equivariant : ∀ (v : V) (x : X), T (v • x) = D v • T x
  /-- The transformation preserves the measure. -/
  preserving : MeasurePreserving T μ μ

namespace ExpandingAction

variable (A : ExpandingAction μ V)

/-- The inverse map contracts the group action. -/
theorem equivariant_symm (v : V) (x : X) : A.T.symm (v • x) = A.D.symm v • A.T.symm x := by
  apply A.T.injective
  rw [A.T.apply_symm_apply, A.equivariant, A.D.apply_symm_apply, A.T.apply_symm_apply]

theorem equivariant_symm_iterate (v : V) (x : X) (n : ℕ) :
    A.T.symm^[n] (v • x) = A.D.symm^[n] v • A.T.symm^[n] x := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [Function.iterate_succ_apply', ih, A.equivariant_symm]

theorem preserving_symm : MeasurePreserving A.T.symm μ μ :=
  MeasurePreserving.symm A.T A.preserving

variable [IsTopologicalGroup V] [LocallyCompactSpace V]
  [MeasurableSpace V] [BorelSpace V] (m : Measure V) [m.IsHaarMeasure] [m.Regular]

/-- Factor by which the expanding automorphism multiplies leaf volumes. -/
noncomputable def factor : ℝ≥0∞ := mulEquivHaarChar A.D

theorem factor_ne_zero : A.factor ≠ 0 := by
  unfold factor
  exact_mod_cast (mulEquivHaarChar_pos A.D).ne'

theorem factor_ne_top : A.factor ≠ ∞ := ENNReal.coe_ne_top

theorem factor_ge_one : 1 ≤ A.factor :=
  one_le_haarChar_of_contracting (Measure.haar : Measure V) A.contracting

include A in
theorem right_invariant : m.IsMulRightInvariant :=
  isMulRightInvariant_of_contracting m A.contracting

/-- The Haar volume of a translated atom. -/
theorem leafVolume_comp (a : X → Y) (x : X) :
    leafVolume m (a ∘ A.T) x = leafVolume m a (A.T x) / A.factor := by
  have he : leafSet V (a ∘ A.T) x = A.D ⁻¹' leafSet V a (A.T x) := by
    ext v
    simp [leafSet, A.equivariant]
  rw [leafVolume, he, measure_preimage_equiv]
  rfl

variable [MeasurableSMul₂ V X]

/-- Normalization cancels the Haar volume factor. -/
theorem normalizedLeaf_comp_preimage (a : X → Y) (x : X) {s : Set X} (hs : MeasurableSet s) :
    normalizedLeaf m (a ∘ A.T) x (A.T ⁻¹' s) = normalizedLeaf m a (A.T x) s := by
  have he : {v : V | v • x ∈ A.T ⁻¹' s ∧ v • x ∈ atom (a ∘ A.T) x} =
      A.D ⁻¹' {v : V | v • A.T x ∈ s ∧ v • A.T x ∈ atom a (A.T x)} := by
    ext v
    simp [A.equivariant]
  rw [normalizedLeaf_apply m _ _ (A.T.measurable hs), normalizedLeaf_apply m _ _ hs,
    A.leafVolume_comp, he, measure_preimage_equiv]
  exact div_div_cancel A.factor_ne_zero A.factor_ne_top

variable [MeasurableSpace Y] [MeasurableEq Y] {a : X → Y}

/-- If the translated partition refines the original one at `x`, then the
comparison mass at `x` is a ratio of successive leaf volumes. -/
theorem normalizedLeaf_comp_atom (ha : Measurable a) {x : X}
    (h : atom (a ∘ A.T) x ⊆ atom a x) :
    normalizedLeaf m a x (atom (a ∘ A.T) x) =
      leafVolume m a (A.T x) / (A.factor * leafVolume m a x) := by
  rw [normalizedLeaf_atom m (ha.comp A.T.measurable) h, A.leafVolume_comp,
    div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv,
    ENNReal.mul_inv (Or.inl A.factor_ne_zero) (Or.inl A.factor_ne_top), mul_assoc]

end ExpandingAction

end Ratner.LeafEntropy
