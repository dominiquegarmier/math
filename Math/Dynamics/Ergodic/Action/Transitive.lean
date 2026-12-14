module

public import Mathlib.Dynamics.Ergodic.Action.Basic
public import Mathlib.MeasureTheory.Group.Prod

/-!
# Almost everywhere statements on transitive spaces

Right translation preserves the null sets of a left invariant measure.
Fubini's theorem therefore transfers a statement on the space to a statement
on the group for every starting point.
-/

public section

open Filter Set MeasureTheory

namespace Ratner

variable {G X : Type*} [Group G] [MulAction G X] [MulAction.IsPretransitive G X]
  [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G]
  [MeasurableSpace X] [MeasurableSMul₂ G X]
  (mG : Measure G) [SFinite mG] [mG.IsMulLeftInvariant]
  {μ : Measure X} [SFinite μ] [SMulInvariantMeasure G X μ]

/-- A null set for the invariant measure pulls back to a null set along every
orbit map. The measure on the group need only be left invariant and s-finite. -/
theorem quasiMeasurePreserving_smul_const [NeZero μ] (x : X) :
    QuasiMeasurePreserving (fun g : G ↦ g • x) mG μ := by
  refine ⟨(measurable_smul_const x).aemeasurable, Measure.AbsolutelyContinuous.mk ?_⟩
  intro s hs hμs
  have ha : ∀ᵐ g ∂mG, ∀ᵐ y ∂μ, g • y ∉ s :=
    Eventually.of_forall fun g ↦ (measurePreserving_smul g μ).quasiMeasurePreserving.ae
      (measure_eq_zero_iff_ae_notMem.mp hμs)
  have h : ∀ᵐ y ∂μ, ∀ᵐ g ∂mG, g • y ∉ s :=
    (Measure.ae_ae_comm (p := fun g y ↦ g • y ∉ s)
      (hs.compl.preimage measurable_smul)).mp ha
  obtain ⟨y, hy⟩ := h.exists
  obtain ⟨a, rfl⟩ := MulAction.exists_smul_eq G y x
  rw [Measure.map_apply (measurable_smul_const _) hs, measure_eq_zero_iff_ae_notMem]
  exact ((quasiMeasurePreserving_mul_right mG a).ae hy).mono fun g hg ↦ by
    simpa only [mem_preimage, mul_smul] using hg

/-- For a fixed s-finite measure `ν`, almost every group element sends almost
every point of `ν` into any set of full invariant measure. -/
theorem ae_ae_smul_of_ae [NeZero μ] (ν : Measure X) [SFinite ν]
    {p : X → Prop} (hp : ∀ᵐ x ∂μ, p x) :
    ∀ᵐ g ∂mG, ∀ᵐ x ∂ν, p (g • x) := by
  obtain ⟨s, hs, hms, hμs⟩ := exists_measurable_superset_of_null (ae_iff.mp hp)
  have h : ∀ᵐ g ∂mG, ∀ᵐ x ∂ν, g • x ∉ s := by
    rw [Measure.ae_ae_comm (p := fun g x ↦ g • x ∉ s) (hms.compl.preimage measurable_smul)]
    exact Eventually.of_forall fun x ↦ (quasiMeasurePreserving_smul_const mG x).ae
      (measure_eq_zero_iff_ae_notMem.mp hμs)
  exact h.mono fun _ hg ↦ hg.mono fun _ hx ↦ by_contra fun hn ↦ hx (hs hn)

include mG in
/-- A transitive action is ergodic for any invariant s-finite measure.
The group must admit a nonzero s-finite left invariant measure. -/
theorem ergodicSMul_of_isPretransitive [NeZero mG] : ErgodicSMul G X μ := by
  constructor
  intro s hs hi
  have h : ∀ᵐ x ∂μ, ∀ᵐ g ∂mG, g • x ∈ s ↔ x ∈ s := by
    rw [← Measure.ae_ae_comm (p := fun g x ↦ g • x ∈ s ↔ x ∈ s)
      ((hs.preimage measurable_smul).iff (hs.preimage measurable_snd))]
    exact Eventually.of_forall fun g ↦ eventuallyEqSet_iff.mp (hi g)
  apply eventuallyEmptyOrUniv_iff.mpr
  by_cases h0 : μ s = 0
  · exact Or.inr (measure_eq_zero_iff_ae_notMem.mp h0)
  obtain ⟨x, hx, hx'⟩ := ((frequently_ae_mem_iff.mpr h0).and_eventually h).exists
  left
  filter_upwards [h] with y hy
  obtain ⟨a, ha⟩ := MulAction.exists_smul_eq G x y
  obtain ⟨g, hg, hg'⟩ := (hy.and ((quasiMeasurePreserving_mul_right mG a).ae hx')).exists
  apply hg.mp
  rw [← ha, ← mul_smul]
  exact hg'.mpr hx

end Ratner
