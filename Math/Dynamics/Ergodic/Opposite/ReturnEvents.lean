module

public import Math.Dynamics.Ergodic.Opposite.ReturnSpace
public import Mathlib.Dynamics.Ergodic.Conservative
public import TauCeti.MeasureTheory.MeasurableSpace.Projection
public import Mathlib.Dynamics.Ergodic.Action.Basic

/-!
# Recurrence of a measurable family of subspaces

For each open set in a countable basis, record whether the subspace
meets that set. The projection theorem makes these events measurable
up to null sets. Recurrence of their complements controls all convergent
sequences in the iterated subspaces.
-/

@[expose] public section

open Set Filter MeasureTheory TopologicalSpace
open scoped Topology

namespace Ratner.Opposite

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ] {D : X → Submodule ℝ E}

/-- Points whose subspace meets an open test set. -/
def meets (D : X → Submodule ℝ E) (U : Set E) : Set X :=
  {x | ∃ v ∈ U, v ∈ D x}

omit [FiniteDimensional ℝ E] in
theorem nullMeasurableSet_meets [MeasurableSpace E] [BorelSpace E] [StandardBorelSpace E]
    (hm : MeasurableSet {p : E × X | p.1 ∈ D p.2}) {U : Set E} (hu : IsOpen U) :
    NullMeasurableSet (meets D U) μ := by
  have he : meets D U = Prod.snd '' ((Prod.fst ⁻¹' U) ∩ {p : E × X | p.1 ∈ D p.2}) := by
    ext x
    simp [meets]
  rw [he]
  exact ((hu.measurableSet.preimage measurable_fst).inter hm).nullMeasurableSet_image_snd

variable (hm : ∀ U : Set E, IsOpen U → NullMeasurableSet (meets D U) μ)

include hm in
/-- An equivariant family returns to its initial subspace almost everywhere. -/
theorem ae_returnsToSpace {T : X → X} {F : Module.End ℝ E} (ht : MeasurePreserving T μ μ)
    (he : ∀ᵐ x ∂μ, D (T x) = (D x).map F) : ∀ᵐ x ∂μ, ReturnsToSpace F (D x) := by
  have hi : ∀ᵐ x ∂μ, ∀ n : ℕ, D (T^[n] x) = (D x).map (F ^ n) := by
    rw [ae_all_iff]
    intro n
    induction n with
    | zero => exact Eventually.of_forall fun x ↦ by rw [pow_zero]; exact (D x).map_id.symm
    | succ n ih =>
      filter_upwards [ih, (ht.iterate n).quasiMeasurePreserving.ae he] with x hx h
      rw [Function.iterate_succ_apply', h, hx, ← Submodule.map_comp, pow_succ']
      rfl
  obtain ⟨B, hb, _, hB⟩ := exists_countable_basis E
  have hr : ∀ᵐ x ∂μ, ∀ U ∈ B, x ∉ meets D U →
      ∃ᶠ n in atTop, T^[n] x ∉ meets D U :=
    (ae_ball_iff hb).mpr fun U hu ↦ ht.conservative.ae_mem_imp_frequently_image_mem
      (hm _ (hB.isOpen hu)).compl
  filter_upwards [hi, hr] with x hx hrx f v hf hv
  by_contra hn
  obtain ⟨U, hu, hvU, hU⟩ := hB.mem_nhds_iff.mp
    ((D x).isClosed_of_finiteDimensional.isOpen_compl.mem_nhds hn)
  have hm : x ∉ meets D U := fun ⟨_, ht, hw⟩ ↦ hU ht hw
  obtain ⟨n, h₁, h₂⟩ := ((hrx U hu hm).and_eventually
    (hv.eventually (eventually_mem_set.mpr ((hB.isOpen hu).mem_nhds hvU)))).exists
  exact h₁ ⟨f n, h₂, (hx n).symm ▸ hf n⟩

include hm in
omit [IsFiniteMeasure μ] in
/-- An invariant family over an ergodic action is constant up to null sets. -/
theorem ae_subspace_le_ae {R : Type*} [SMul R X] [ErgodicSMul R X μ]
    (he : ∀ r : R, ∀ᵐ x ∂μ, D (r • x) = D x) : ∀ᵐ x ∂μ, ∀ᵐ y ∂μ, D x ≤ D y := by
  obtain ⟨B, hb, _, hB⟩ := exists_countable_basis E
  have h : ∀ᵐ x ∂μ, ∀ U ∈ B, x ∈ meets D U → ∀ᵐ y ∂μ, y ∈ meets D U := by
    refine (ae_ball_iff hb).mpr fun U hu ↦ ?_
    have hs : EventuallyEmptyOrUniv (meets D U) (ae μ) := by
      apply MeasureTheory.aeconst_of_forall_preimage_smul_ae_eq R (hm U (hB.isOpen hu))
      intro r
      filter_upwards [he r] with x hx
      simp [meets, hx]
    rcases eventuallyEmptyOrUniv_iff.mp hs with h | h
    · exact Eventually.of_forall fun _ _ ↦ h
    · exact h.mono fun _ hn hm ↦ (hn hm).elim
  filter_upwards [h] with x hx
  have ht : ∀ᵐ y ∂μ, ∀ U ∈ B, x ∈ meets D U → y ∈ meets D U := by
    refine (ae_ball_iff hb).mpr fun U hu ↦ ?_
    by_cases hm : x ∈ meets D U
    · exact (hx U hu hm).mono fun _ h _ ↦ h
    · exact Eventually.of_forall fun _ h ↦ (hm h).elim
  filter_upwards [ht] with y hy v hv
  by_contra hn
  obtain ⟨U, hu, hvU, hU⟩ := hB.mem_nhds_iff.mp
    ((D y).isClosed_of_finiteDimensional.isOpen_compl.mem_nhds hn)
  obtain ⟨w, hw, h'⟩ := hy U hu ⟨v, hvU, hv⟩
  exact hU hw h'

end Ratner.Opposite
