module

public import Math.Dynamics.Ergodic.Opposite.ReturnEvents
public import Math.Dynamics.Ergodic.Opposite.ReturnUnipotent
public import Math.Topology.Algebra.Group.Unipotent

/-!
# Invariance of a family of subspaces under split and unipotent generators

Recurrence for each generator turns covariance into invariance almost
everywhere. Ergodicity makes the subspace constant up to null sets.
The generators may form an uncountable set.
-/

public section

open Set Filter MeasureTheory Ratner.LeafEntropy
open scoped Topology

namespace Ratner.Opposite

section

variable {X G Y : Type*} [MeasurableSpace X] [Group G] [MulAction G X]
  [MeasurableConstSMul G X] {μ : Measure X} {S : Set G}
  [SMulInvariantMeasure (Subgroup.closure S) X μ]

/-- Invariance almost everywhere under each generator extends to the generated group. -/
theorem ae_invariant_closure {D : X → Y} (h : ∀ g ∈ S, ∀ᵐ x ∂μ, D (g • x) = D x)
    (r : Subgroup.closure S) : ∀ᵐ x ∂μ, D (r • x) = D x := by
  have ht (g : G) (hg : g ∈ Subgroup.closure S) : MeasurePreserving (g • ·) μ μ :=
    measurePreserving_smul (⟨g, hg⟩ : Subgroup.closure S) μ
  obtain ⟨r, hr⟩ := r
  change ∀ᵐ x ∂μ, D (r • x) = D x
  induction hr using Subgroup.closure_induction with
  | mem g hg => exact h g hg
  | one => simp
  | mul a b _ hb ha' hb' =>
    filter_upwards [(ht b hb).quasiMeasurePreserving.ae ha', hb'] with x hx hy
    rw [mul_smul, hx, hy]
  | inv a ha h' =>
    filter_upwards [(ht _ (inv_mem ha)).quasiMeasurePreserving.ae h'] with x hx
    rwa [smul_inv_smul, eq_comm] at hx

end

private theorem map_eq_of_invariant {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] {F : Module.End ℝ V} {D : Submodule ℝ V}
    (hi : Function.Injective F) (hd : ∀ x ∈ D, F x ∈ D) : D.map F = D := by
  have hfi : Function.Injective (F.restrict hd) :=
    fun _ _ he ↦ Subtype.ext (hi (congrArg Subtype.val he))
  refine le_antisymm ?_ ?_
  · rintro _ ⟨x, hx, rfl⟩
    exact hd x hx
  · intro x hx
    obtain ⟨y, hy⟩ := LinearMap.surjective_of_injective hfi ⟨x, hx⟩
    exact ⟨y, y.property, congrArg Subtype.val hy⟩

variable {E : Type*} [NormedRing E] [NormedAlgebra ℝ E] [FiniteDimensional ℝ E]
  {G ι : Type*} [Group G] [Fintype ι] {ρ : G →* Eˣ} {s : G} {Z : Subgroup G}
  {X : Type*} [MeasurableSpace X] [MulAction G X] [MeasurableConstSMul G X]
  {μ : Measure X} [IsFiniteMeasure μ] {D : X → Submodule ℝ E}
  [ErgodicSMul (Subgroup.closure (insert s (Z : Set G))) X μ]

/-- Almost every initial subspace is contained in almost every other one. -/
theorem ae_subspace_le_of_generated
    (C : DiagonalAction (conjLinear (ρ s)) ι)
    (hu : ∀ g ∈ Z, IsNilpotent ((ρ g : E) - 1))
    (hm : ∀ U : Set E, IsOpen U → NullMeasurableSet (meets D U) μ)
    (he : ∀ g ∈ insert s (Z : Set G), ∀ᵐ x ∂μ, D (g • x) = (D x).map (conjLinear (ρ g))) :
    ∀ᵐ x ∂μ, ∀ᵐ y ∂μ, D x ≤ D y := by
  apply ae_subspace_le_ae (R := Subgroup.closure (insert s (Z : Set G))) hm
  apply ae_invariant_closure
  intro g hg
  have hi : Function.Injective (conjLinear (ρ g)) := by
    intro x y h
    apply_fun conjLinear (ρ g)⁻¹ at h
    rwa [← mul_apply_eq_comp, ← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one,
      one_apply_eq_self, one_apply_eq_self] at h
  have ht : MeasurePreserving (g • ·) μ μ := measurePreserving_smul
    (⟨g, Subgroup.subset_closure hg⟩ : Subgroup.closure (insert s (Z : Set G))) μ
  filter_upwards [ae_returnsToSpace hm ht (he g hg), he g hg] with x hx h
  rw [h]
  apply map_eq_of_invariant hi
  rcases hg with rfl | hg
  · exact hx.invariant_diagonal C
  · exact hx.invariant_unipotent hi (isNilpotent_conjLinear (hu _ hg))

end Ratner.Opposite
