module

public import TauCeti.Dynamics.Ergodic.Action.DenseSubgroup
import Mathlib.Algebra.Group.Submonoid.Membership
import Mathlib.Data.Set.Countable

/-!
# Moving between two sets of positive measure

For an ergodic action of a separable group, some translate of the first
set overlaps the second in positive measure. The proof passes to a
countable dense subgroup to take a measurable union.
-/

public section

open MeasureTheory Set Filter TopologicalSpace
open scoped Pointwise

namespace Ratner

variable {G X : Type*} [Group G] [TopologicalSpace G] [SeparableSpace G]

/-- A countable dense subgroup of a separable group. -/
theorem exists_countable_dense_subgroup (G : Type*) [Group G] [TopologicalSpace G]
    [SeparableSpace G] : ∃ H : Subgroup G, Countable H ∧ Dense (H : Set G) := by
  obtain ⟨D, hc, hd⟩ := exists_countable_dense G
  refine ⟨Subgroup.closure D, ?_, hd.mono Subgroup.subset_closure⟩
  have h : (D ∪ D⁻¹).Countable := hc.union (by
    simpa using hc.image (fun g ↦ g⁻¹))
  have : Countable (↥(D ∪ D⁻¹)) := h.to_subtype
  suffices hc : ((Subgroup.closure D).toSubmonoid : Set G).Countable from hc.to_subtype
  rw [Subgroup.closure_toSubmonoid, Submonoid.closure_eq_image_prod, ← Set.range_list_map_coe]
  exact (countable_range _).image _

variable [TopologicalSpace X] [MeasurableSpace X] [R1Space X] [BorelSpace X]
  [MulAction G X] [ContinuousSMul G X] {μ : Measure X}
  [IsFiniteMeasure μ] [μ.InnerRegularCompactLTTop] [ErgodicSMul G X μ]

variable (G) in
/-- Some element of the group moves a positive part of the first set
into the second. -/
theorem exists_smul_inter_ne_zero {A B : Set X} (ha : μ A ≠ 0)
    (hb : μ B ≠ 0) (hm : MeasurableSet B) :
    ∃ g : G, μ (A ∩ (fun x ↦ g • x) ⁻¹' B) ≠ 0 := by
  obtain ⟨D, hc, hd⟩ := exists_countable_dense_subgroup G
  have : ErgodicSMul D X μ := D.ergodicSMul_of_dense hd
  let S := {x : X | ∃ d : D, d • x ∈ B}
  have he : S = ⋃ d : D, (fun x ↦ d • x) ⁻¹' B := by ext; simp [S]
  have hs : MeasurableSet S := by
    rw [he]
    exact MeasurableSet.iUnion fun d ↦ hm.preimage (measurable_const_smul d)
  have hi (g : D) : (fun x ↦ g • x) ⁻¹' S =ᵐ[μ] S := by
    refine ae_of_all μ fun x ↦ ?_
    change (∃ h : D, h • g • x ∈ B) ↔ ∃ h : D, h • x ∈ B
    exact ⟨fun ⟨h, hh⟩ ↦ ⟨h * g, by rwa [mul_smul]⟩,
      fun ⟨h, hh⟩ ↦ ⟨h * g⁻¹, by rwa [mul_smul, inv_smul_smul]⟩⟩
  have h := aeconst_of_forall_preimage_smul_ae_eq D hs.nullMeasurableSet hi
  have hfull : ∀ᵐ x ∂μ, x ∈ S := by
    refine (eventuallyEmptyOrUniv_iff.mp h).resolve_right fun hS ↦ hb ?_
    apply measure_mono_null _ (ae_iff.mp hS)
    intro x hx
    exact fun hn ↦ hn ⟨1, by rwa [one_smul]⟩
  by_contra! hall
  apply ha
  have hn : μ (A ∩ S) = 0 := by
    rw [he, inter_iUnion]
    exact measure_iUnion_null fun d ↦ hall d.val
  apply measure_eq_zero_iff_ae_notMem.mpr
  filter_upwards [hfull, measure_eq_zero_iff_ae_notMem.mp hn] with x hx hn ha
  exact hn ⟨ha, hx⟩

end Ratner
