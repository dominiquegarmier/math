module

public import Mathlib.Dynamics.Ergodic.Conservative
public import Mathlib.Topology.Algebra.MulAction
import Mathlib.Topology.Algebra.Group.OpenMapping
import Mathlib.Topology.Baire.LocallyCompactRegular

/-!
# Recurrence inside a prescribed measurable set

For a transitive action the orbit map is open. Thus returns to a small
neighborhood lift to group elements near the identity.
-/

public section

open Filter Set TopologicalSpace
open scoped Topology

namespace MeasureTheory.Conservative

variable {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]
  [SecondCountableTopology Y] {ν : Measure Y} {T : Y → Y}

/-- Almost every point of a measurable set returns to that set in every
neighborhood of the point. -/
theorem ae_frequently_mem_inter (hT : Conservative T ν) {Q : Set Y} (hQ : MeasurableSet Q) :
    ∀ᵐ y ∂ν, y ∈ Q → ∀ V ∈ 𝓝 y, ∃ᶠ n in atTop, T^[n] y ∈ Q ∩ V := by
  have h : ∀ᵐ y ∂ν, ∀ W ∈ countableBasis Y, y ∈ Q ∩ W →
      ∃ᶠ n in atTop, T^[n] y ∈ Q ∩ W := by
    rw [ae_ball_iff (countable_countableBasis Y)]
    exact fun W hW ↦ hT.ae_mem_imp_frequently_image_mem
      (hQ.inter (isOpen_of_mem_countableBasis hW).measurableSet).nullMeasurableSet
  filter_upwards [h] with y hy hyQ V hV
  obtain ⟨W, hW, hyW, hWV⟩ := (isBasis_countableBasis Y).mem_nhds_iff.mp hV
  exact (hy W hW ⟨hyQ, hyW⟩).mono fun _ hn ↦ ⟨hn.1, hWV hn.2⟩

/-- Express returns in any neighborhood of the identity of the acting group.
The conservative map need not be an element of this group. -/
theorem ae_frequently_smul_return (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [SigmaCompactSpace G] [MulAction G Y] [ContinuousSMul G Y]
    [MulAction.IsPretransitive G Y] [T2Space Y] [LocallyCompactSpace Y]
    (hT : Conservative T ν) {Q : Set Y} (hQ : MeasurableSet Q) :
    ∀ᵐ y ∂ν, y ∈ Q → ∀ V ∈ 𝓝 (1 : G),
      ∃ᶠ n in atTop, T^[n] y ∈ Q ∧ ∃ g ∈ V, g • y = T^[n] y := by
  filter_upwards [hT.ae_frequently_mem_inter hQ] with y hy hyQ V hV
  have hm := (isOpenMap_smul_of_sigmaCompact y).image_mem_nhds hV
  rw [one_smul] at hm
  exact hy hyQ _ hm

end MeasureTheory.Conservative
