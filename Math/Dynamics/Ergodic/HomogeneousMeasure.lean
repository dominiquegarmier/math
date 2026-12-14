/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Dynamics.Ergodic.Action.Basic
public import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
public import Mathlib.MeasureTheory.Measure.Support
public import TauCeti.Topology.Algebra.Group.Connected
import TauCeti.MeasureTheory.Group.Action
import TauCeti.MeasureTheory.Group.TranslationStabilizer
import TauCeti.MeasureTheory.Measure.Support

/-!
# Closed orbits and homogeneous ergodic measures

Almost every orbit of an ergodic action is dense in the support of the measure.
For a connected acting subgroup, the identity component of the stabilizer of the
measure is a canonical candidate for the group in measure classification.
-/

public section

open Filter Set MeasureTheory MulAction
open scoped Topology

variable {G X : Type*} [Group G] [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
  [MulAction G X] {μ : Measure X}

section DenseOrbit

variable [ContinuousConstSMul G X]

/-- A continuous action that preserves the measure preserves its support. -/
theorem MeasureTheory.Measure.orbit_subset_support [SMulInvariantMeasure G X μ]
    {x : X} (hx : x ∈ μ.support) : orbit G x ⊆ μ.support := by
  rintro _ ⟨g, rfl⟩
  have hg := measurePreserving_smul g μ
  have h := Measure.mem_support_map_of_continuousAt hg.measurable.aemeasurable
    (continuous_const_smul g).continuousAt hx
  rwa [hg.map_eq] at h

variable (G) [ErgodicSMul G X μ]

/-- Almost every orbit meets a given open set of positive measure. -/
theorem ErgodicSMul.ae_exists_smul_mem_of_isOpen {s : Set X} (hs : IsOpen s)
    (hμs : μ s ≠ 0) : ∀ᵐ x ∂μ, ∃ g : G, g • x ∈ s := by
  let A := {x : X | ∃ g : G, g • x ∈ s}
  have ho : IsOpen A := by
    have : A = ⋃ g : G, (g • ·) ⁻¹' s := by ext; simp [A]
    rw [this]
    exact isOpen_iUnion fun g ↦ hs.preimage (continuous_const_smul g)
  have hi (g : G) : (g • ·) ⁻¹' A =ᵐ[μ] A := by
    refine ae_of_all μ fun x ↦ ?_
    change (∃ h : G, h • g • x ∈ s) ↔ ∃ h : G, h • x ∈ s
    exact ⟨fun ⟨h, hh⟩ ↦ ⟨h * g, by rwa [mul_smul]⟩,
      fun ⟨h, hh⟩ ↦ ⟨h * g⁻¹, by rwa [mul_smul, inv_smul_smul]⟩⟩
  have h := MeasureTheory.aeconst_of_forall_preimage_smul_ae_eq G
    ho.measurableSet.nullMeasurableSet hi
  refine (eventuallyEmptyOrUniv_iff.mp h).resolve_right fun hA ↦ hμs ?_
  apply measure_mono_null _ (ae_iff.mp hA)
  exact fun x hx h ↦ h ⟨1, by rwa [one_smul]⟩

open TopologicalSpace in
/-- For a second-countable space, almost every orbit has closure equal to the support.
The acting group need not be countable. -/
theorem ErgodicSMul.ae_closure_orbit_eq_support [SecondCountableTopology X] :
    ∀ᵐ x ∂μ, closure (orbit G x) = μ.support := by
  have hb := isBasis_countableBasis X
  have h : ∀ᵐ x ∂μ, ∀ s ∈ countableBasis X, μ s ≠ 0 → ∃ g : G, g • x ∈ s := by
    rw [ae_ball_iff (countable_countableBasis X)]
    intro s hs
    by_cases hμs : μ s = 0
    · simp [hμs]
    exact (ae_exists_smul_mem_of_isOpen G (hb.isOpen hs) hμs).mono fun _ hx _ ↦ hx
  filter_upwards [h, Measure.support_mem_ae (μ := μ)] with x hx hxs
  refine Subset.antisymm
    (closure_minimal (Measure.orbit_subset_support hxs) Measure.isClosed_support) ?_
  intro y hy
  refine mem_closure_iff.mpr fun s hs hys ↦ ?_
  obtain ⟨t, ht, hyt, hts⟩ := hb.mem_nhds_iff.mp (hs.mem_nhds hys)
  have hμt := (Measure.mem_support_iff_forall y).mp hy t ((hb.isOpen ht).mem_nhds hyt)
  obtain ⟨g, hg⟩ := hx t ht hμt.ne'
  exact ⟨g • x, hts hg, g, rfl⟩

end DenseOrbit

namespace MeasureTheory.Measure

variable (G) [TopologicalSpace G] [ContinuousSMul G X] (μ)

/-- The subgroup of elements whose action preserves the measure. -/
@[expose] def smulStabilizer : Subgroup G where
  carrier := {g : G | MeasurePreserving (g • ·) μ μ}
  one_mem' := by
    change MeasurePreserving ((1 : G) • ·) μ μ
    simp only [one_smul]
    exact MeasurePreserving.id μ
  mul_mem' := by
    intro g h hg hh
    change MeasurePreserving ((g * h) • ·) μ μ
    simpa only [mul_smul, Function.comp_def] using
      (show MeasurePreserving (g • ·) μ μ from hg).comp hh
  inv_mem' := by
    intro g hg
    exact MeasurePreserving.symm (MeasurableEquiv.smul g) hg

/-- A finite measure has closed stabilizer. -/
theorem isClosed_smulStabilizer [FirstCountableTopology G] [HasOuterApproxClosed X]
    [IsFiniteMeasure μ] : IsClosed (μ.smulStabilizer G : Set G) := by
  have h : (μ.smulStabilizer G : Set G) = {g : G | μ.map (g • ·) = μ} := by
    ext g
    exact ⟨fun (hg : MeasurePreserving (g • ·) μ μ) ↦ hg.map_eq,
      fun hg ↦ ⟨(continuous_const_smul g).measurable, hg⟩⟩
  rw [h]
  exact μ.isClosed_setOf_map_smul_eq_self

variable [IsTopologicalGroup G]

/-- The connected component of the identity in the stabilizer of the measure. -/
@[expose] def connectedSmulStabilizer : Subgroup G :=
  (μ.smulStabilizer G).ambientConnectedComponentOfOne

instance : SMulInvariantMeasure (μ.connectedSmulStabilizer G) X μ where
  measure_preimage_smul g _ hs := by
    have hg : MeasurePreserving (g.val • ·) μ μ :=
      (μ.smulStabilizer G).ambientConnectedComponentOfOne_le g.property
    exact hg.measure_preimage hs.nullMeasurableSet

instance : ConnectedSpace (μ.connectedSmulStabilizer G) :=
  isConnected_iff_connectedSpace.mp
    ⟨⟨1, (μ.connectedSmulStabilizer G).one_mem⟩,
      (μ.smulStabilizer G).isPreconnected_ambientConnectedComponentOfOne⟩

variable {G μ}

/-- A connected subgroup that preserves the measure lies in its connected stabilizer. -/
theorem le_connectedSmulStabilizer {U : Subgroup G} [ConnectedSpace U]
    [SMulInvariantMeasure U X μ] : U ≤ μ.connectedSmulStabilizer G := by
  change (U : Set G) ⊆ ((μ.smulStabilizer G).ambientConnectedComponentOfOne : Set G)
  rw [Subgroup.coe_ambientConnectedComponentOfOne]
  have hU : IsPreconnected (U : Set G) := isPreconnected_iff_preconnectedSpace.mpr inferInstance
  exact hU.subset_connectedComponentIn U.one_mem fun g hg ↦
    measurePreserving_smul (⟨g, hg⟩ : U) μ

/-- The closed homogeneous orbit conclusion of measure classification. A connected
closed subgroup containing `U` preserves `μ` and has a closed orbit of full measure. -/
@[expose] def HasClosedHomogeneousOrbit (μ : Measure X) (U : Subgroup G) : Prop :=
  ∃ (L : Subgroup G) (x : X), U ≤ L ∧ IsClosed (L : Set G) ∧ ConnectedSpace L ∧
    IsClosed (orbit L x) ∧ μ (orbit L x)ᶜ = 0 ∧
    ∀ l : L, MeasurePreserving (fun y : X ↦ l • y) μ μ

end MeasureTheory.Measure

namespace ErgodicSMul

variable [TopologicalSpace G] [ContinuousSMul G X]
  [SecondCountableTopology X] {U L : Subgroup G}

/-- Suppose a subgroup of symmetries contains the ergodic subgroup.
If a set of positive measure consists of points with closed orbits under the larger
subgroup, one such orbit equals the support. -/
theorem exists_orbit_eq_support [ErgodicSMul U X μ] [SMulInvariantMeasure L X μ]
    (hUL : U ≤ L)
    (h : μ {x | IsClosed (orbit L x)} ≠ 0) :
    ∃ x : X, orbit L x = μ.support := by
  have hf : ∃ᵐ x ∂μ, IsClosed (orbit L x) := frequently_ae_iff.mpr h
  obtain ⟨x, hx, hd⟩ := (hf.and_eventually (ae_closure_orbit_eq_support U)).exists
  have hxs : x ∈ μ.support := hd ▸ subset_closure (mem_orbit_self (M := U) x)
  refine ⟨x, Subset.antisymm (Measure.orbit_subset_support hxs) ?_⟩
  rw [← hd]
  exact closure_minimal (fun _ ⟨u, hu⟩ ↦ ⟨⟨u.val, hUL u.property⟩, hu⟩) hx

/-- If the smaller group has a closed orbit equal to the support, every larger
group of symmetries acts transitively on the support. -/
theorem _root_.MeasureTheory.Measure.ae_orbit_eq_support_of_orbit_eq_support
    [SMulInvariantMeasure L X μ] (hUL : U ≤ L) {x : X} (hx : orbit U x = μ.support) :
    ∀ᵐ y ∂μ, orbit L y = μ.support := by
  filter_upwards [Measure.support_mem_ae (μ := μ)] with y hy
  refine Subset.antisymm (Measure.orbit_subset_support hy) ?_
  have he : orbit U y = orbit U x := orbit_eq_iff.mpr (hx.symm ▸ hy)
  rw [← hx, ← he]
  exact fun _ ⟨u, hu⟩ ↦ ⟨⟨u.val, hUL u.property⟩, hu⟩

variable [IsTopologicalGroup G] [FirstCountableTopology G] [HasOuterApproxClosed X]
  [IsProbabilityMeasure μ]

/-- A connected ergodic action admits a closed homogeneous orbit of full measure
if and only if the connected stabilizer has closed orbits on a set of positive measure.
In the reverse direction, this stabilizer itself gives the required subgroup. -/
theorem hasClosedHomogeneousOrbit_iff (U : Subgroup G) [ConnectedSpace U]
    [ErgodicSMul U X μ] :
    μ.HasClosedHomogeneousOrbit U ↔
    μ {x | IsClosed (orbit (μ.connectedSmulStabilizer G) x)} ≠ 0 := by
  constructor
  · rintro ⟨L, x, hUL, -, hL, hc, hμ, hp⟩
    have : SMulInvariantMeasure L X μ :=
      ⟨fun l _ hs ↦ (hp l).measure_preimage hs.nullMeasurableSet⟩
    have ho : ∀ᵐ y ∂μ, IsClosed (orbit L y) := by
      filter_upwards [show orbit L x ∈ ae μ from hμ] with y hy
      rwa [orbit_eq_iff.mpr hy]
    obtain ⟨y, hy⟩ := exists_orbit_eq_support hUL (frequently_ae_iff.mp ho.frequently)
    have hle := Measure.le_connectedSmulStabilizer (μ := μ) (U := L)
    have ha := Measure.ae_orbit_eq_support_of_orbit_eq_support hle hy
    exact frequently_ae_iff.mp (ha.mono fun _ he ↦ he.symm ▸ Measure.isClosed_support).frequently
  · intro h
    have hle := Measure.le_connectedSmulStabilizer (μ := μ) (U := U)
    obtain ⟨x, hx⟩ := exists_orbit_eq_support hle h
    exact ⟨μ.connectedSmulStabilizer G, x, hle,
      Subgroup.isClosed_ambientConnectedComponentOfOne (μ.isClosed_smulStabilizer G),
      inferInstance, hx.symm ▸ Measure.isClosed_support,
      by rw [hx]; exact Measure.measure_compl_support, fun l ↦ measurePreserving_smul l μ⟩

/-- Two connected subgroups with ergodic actions give the same homogeneity criterion.
This transfers measure classification from an ergodic maximal unipotent subgroup. -/
theorem hasClosedHomogeneousOrbit_of_ergodic_subgroup
    (U V : Subgroup G) [ConnectedSpace U] [ConnectedSpace V]
    [ErgodicSMul U X μ] [ErgodicSMul V X μ]
    (h : μ.HasClosedHomogeneousOrbit V) :
    μ.HasClosedHomogeneousOrbit U :=
  (hasClosedHomogeneousOrbit_iff U).mpr ((hasClosedHomogeneousOrbit_iff V).mp h)

/-- Closed orbits on a set of positive measure suffice. The acting subgroup itself
need not be closed. This includes periodic orbits. -/
theorem hasClosedHomogeneousOrbit_of_frequently_isClosed (U : Subgroup G)
    [ConnectedSpace U] [ErgodicSMul U X μ] (h : μ {x | IsClosed (orbit U x)} ≠ 0) :
    μ.HasClosedHomogeneousOrbit U := by
  obtain ⟨x, hx⟩ := exists_orbit_eq_support (le_refl U) h
  have hle := Measure.le_connectedSmulStabilizer (μ := μ) (U := U)
  have ha := Measure.ae_orbit_eq_support_of_orbit_eq_support hle hx
  apply (hasClosedHomogeneousOrbit_iff U).mpr
  exact frequently_ae_iff.mp (ha.mono fun _ he ↦ he.symm ▸ Measure.isClosed_support).frequently

/-- A point of positive mass has finite orbit. Thus an ergodic probability with an
atom satisfies the closed homogeneous orbit conclusion. -/
theorem hasClosedHomogeneousOrbit_of_measure_singleton_ne_zero [T1Space X]
    (U : Subgroup G) [ConnectedSpace U] [ErgodicSMul U X μ] {x : X} (hx : μ {x} ≠ 0) :
    μ.HasClosedHomogeneousOrbit U := by
  have := finite_orbit_of_measure_singleton_ne_zero (G := U) hx
  exact hasClosedHomogeneousOrbit_of_frequently_isClosed U fun h ↦
    hx (measure_mono_null (singleton_subset_iff.mpr (Set.toFinite (orbit U x)).isClosed) h)

end ErgodicSMul
