/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Math.Dynamics.Ergodic.Action.Decomposition
import Mathlib.MeasureTheory.Measure.ContinuousPreimage

/-!
# The Mautner phenomenon for ergodic components

If conjugation by elements of a group contracts a measure-preserving transformation
to the identity, then this transformation preserves every invariant event up to a
null set. Thus it preserves almost every component for that group.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology symmDiff

namespace TauCeti

variable {G X : Type*} [Group G] [TopologicalSpace G]
  [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] [MulAction G X]
  [ContinuousSMul G X] {μ : Measure X}

variable {A : Subgroup G} [SMulInvariantMeasure A X μ] {u : G} {s : Set X}

/-- Conjugating a symmetry by an element that preserves an event does not change
the measure of the symmetric difference with that event. -/
private theorem measure_symmDiff_preimage_conj (a : A) (hu : MeasurePreserving (u • ·) μ μ)
    (hs : MeasurableSet s) (ha : (a • ·) ⁻¹' s =ᵐ[μ] s) :
    μ (((((a : G) * u * (a : G)⁻¹) • ·) ⁻¹' s) ∆ s) = μ (((u • ·) ⁻¹' s) ∆ s) := by
  let f : X → X := fun x ↦ ((a : G) * u * (a : G)⁻¹) • x
  have hf : Measurable f := (continuous_const_smul _).measurable
  rw [← (measurePreserving_smul a μ).measure_preimage
    ((hs.preimage hf).symmDiff hs).nullMeasurableSet, preimage_symmDiff]
  have he : (a • ·) ⁻¹' (f ⁻¹' s) = (u • ·) ⁻¹' ((a • ·) ⁻¹' s) := by
    ext x
    change ((a : G) * u * (a : G)⁻¹) • ((a : G) • x) ∈ s ↔ (a : G) • u • x ∈ s
    rw [mul_smul, inv_smul_smul, mul_smul]
  rw [he]
  exact measure_congr (ae_eq_set_symmDiff (hu.quasiMeasurePreserving.preimage_ae_eq ha) ha)

variable [IsFiniteMeasure μ] [R1Space X] [μ.InnerRegularCompactLTTop]

/-- The Mautner phenomenon for events. Suppose a sequence in `A` contracts `u` by
conjugation. Then `u` preserves every almost invariant event for `A` up to a null set. -/
theorem preimage_smul_ae_eq_of_tendsto_conj (a : ℕ → A)
    (h : Tendsto (fun n ↦ (a n : G) * u * (a n : G)⁻¹) atTop (𝓝 1))
    (hu : MeasurePreserving (u • ·) μ μ) (hs : MeasurableSet[aeSMulInvariants A μ] s) :
    (u • ·) ⁻¹' s =ᵐ[μ] s := by
  obtain ⟨hs, hi⟩ := measurableSet_aeSMulInvariants.mp hs
  let F : C(G, C(X, X)) := (⟨fun p : G × X ↦ p.1 • p.2, continuous_smul⟩ : C(G × X, X)).curry
  have hmp (n : ℕ) : MeasurePreserving (F ((a n : G) * u * (a n : G)⁻¹)) μ μ := by
    change MeasurePreserving (((a n : G) * u * (a n : G)⁻¹) • ·) μ μ
    simp only [mul_smul]
    exact (measurePreserving_smul (a n) μ).comp (hu.comp (measurePreserving_smul (a n)⁻¹ μ))
  have hone : (F 1 : X → X) = id := funext fun x ↦ one_smul G x
  have ht := tendsto_measure_symmDiff_preimage_nhds_zero
    ((F.continuous.tendsto 1).comp h) (.of_forall hmp)
    (by rw [hone]; exact MeasurePreserving.id μ) hs.nullMeasurableSet (measure_ne_top μ s)
  simp only [hone, preimage_id] at ht
  rw [← measure_symmDiff_eq_zero_iff]
  exact tendsto_nhds_unique tendsto_const_nhds
    (ht.congr fun n ↦ measure_symmDiff_preimage_conj (a n) hu hs (hi _))

/-- If each element of `U` contracts under conjugation by a sequence in `A`, every
almost invariant event for `A` is almost invariant for `U`. The sequence may depend
on the element. -/
theorem aeSMulInvariants_le_of_tendsto_conj {U : Subgroup G} [SMulInvariantMeasure U X μ]
    (h : ∀ u : U, ∃ a : ℕ → A,
      Tendsto (fun n ↦ (a n : G) * (u : G) * (a n : G)⁻¹) atTop (𝓝 1)) :
    aeSMulInvariants A μ ≤ aeSMulInvariants U μ := by
  intro s hs
  refine measurableSet_aeSMulInvariants.mpr ⟨(measurableSet_aeSMulInvariants.mp hs).1, ?_⟩
  intro u
  obtain ⟨a, ha⟩ := h u
  exact preimage_smul_ae_eq_of_tendsto_conj (u := (u : G)) a ha
    (measurePreserving_smul u μ) hs

/-- **Mautner invariance of ergodic components.** Suppose `A` and `U` preserve a finite
measure. If elements of `A` contract each element of `U` by conjugation, almost every
component for `A` is both `A`-ergodic and `U`-invariant. For the expanding subgroup
of a single element, use its negative powers as the contracting sequence. -/
theorem ae_ergodicSMul_and_smulInvariantMeasure_of_tendsto_conj
    [SecondCountableTopology G] [StandardBorelSpace X] [HasOuterApproxClosed X]
    {U : Subgroup G} [SMulInvariantMeasure U X μ]
    (h : ∀ u : U, ∃ a : ℕ → A,
      Tendsto (fun n ↦ (a n : G) * (u : G) * (a n : G)⁻¹) atTop (𝓝 1)) :
    ∀ᵐ x ∂μ, ErgodicSMul A X (actionComponentKernel A μ x) ∧
      SMulInvariantMeasure U X (actionComponentKernel A μ x) := by
  have : SecondCountableTopology A := inferInstanceAs (SecondCountableTopology (A : Set G))
  have : SecondCountableTopology U := inferInstanceAs (SecondCountableTopology (U : Set G))
  exact ae_ergodicSMul_actionComponentKernel_of_continuousSMul.and
    (ae_smulInvariantMeasure_actionComponentKernel_of_le (aeSMulInvariants_le_of_tendsto_conj h))

section Cyclic

variable {H Y : Type*} [Group H] [MeasurableSpace Y] [MulAction H Y]
  [MeasurableConstSMul H Y] {ν : Measure Y} {b : H}

/-- If a group element preserves a measure, so does the cyclic group it generates. -/
theorem _root_.MeasureTheory.MeasurePreserving.smulInvariantMeasure_zpowers
    (hb : MeasurePreserving (b • ·) ν ν) : SMulInvariantMeasure (Subgroup.zpowers b) Y ν := by
  have hp (n : ℕ) : MeasurePreserving (b ^ n • ·) ν ν := by
    simpa only [smul_iterate] using hb.iterate n
  refine ⟨fun c s hs ↦ ?_⟩
  have hc : MeasurePreserving (c.val • ·) ν ν := by
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp c.property
    rw [← hk]
    cases k with
    | ofNat n => simpa using hp n
    | negSucc n =>
      rw [zpow_negSucc]
      exact MeasurePreserving.symm (MeasurableEquiv.smul _) (hp (n + 1))
  exact hc.measure_preimage hs.nullMeasurableSet

/-- Ergodicity of a cyclic group action gives ergodicity of its generator. -/
theorem _root_.ErgodicSMul.ergodic_of_zpowers [ErgodicSMul (Subgroup.zpowers b) Y ν] :
    Ergodic (b • ·) ν := by
  let a : Subgroup.zpowers b := ⟨b, Subgroup.mem_zpowers b⟩
  refine ⟨measurePreserving_smul a ν, ⟨fun s hs hi ↦ ?_⟩⟩
  have ha : a⁻¹ ∈ MulAction.aestabilizer (Subgroup.zpowers b) ν s := by
    rw [MulAction.mem_aestabilizer, ← preimage_smul]
    exact hi
  apply MeasureTheory.aeconst_of_forall_preimage_smul_ae_eq (Subgroup.zpowers b) hs
  intro c
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp c.property
  have hc : a ^ k = c := Subtype.ext hk
  rw [preimage_smul, ← MulAction.mem_aestabilizer, ← hc, ← inv_zpow]
  exact Subgroup.zpow_mem _ ha k

end Cyclic

/-- For a single symmetry `b`, disintegration gives ergodic measures for the actual map
`x ↦ b • x`. Almost every component retains all symmetries that conjugation by
integer powers of `b` contracts. The powers can have either sign. -/
theorem ae_ergodic_and_smulInvariantMeasure_of_tendsto_pow_conj
    [SecondCountableTopology G] [StandardBorelSpace X] [HasOuterApproxClosed X]
    {U : Subgroup G} [SMulInvariantMeasure U X μ] {b : G} (hb : MeasurePreserving (b • ·) μ μ)
    (h : ∀ u : U, ∃ k : ℕ → ℤ,
      Tendsto (fun n ↦ b ^ k n * (u : G) * (b ^ k n)⁻¹) atTop (𝓝 1)) :
    ∀ᵐ x ∂μ, Ergodic (b • ·) (actionComponentKernel (Subgroup.zpowers b) μ x) ∧
      SMulInvariantMeasure U X (actionComponentKernel (Subgroup.zpowers b) μ x) := by
  have := hb.smulInvariantMeasure_zpowers
  have ha := ae_ergodicSMul_and_smulInvariantMeasure_of_tendsto_conj
    (μ := μ) (A := Subgroup.zpowers b) (U := U)
    fun u ↦ by
      obtain ⟨k, hk⟩ := h u
      exact ⟨fun n ↦ ⟨b ^ k n, Subgroup.zpow_mem_zpowers b (k n)⟩, hk⟩
  filter_upwards [ha] with x hx
  obtain ⟨he, hi⟩ := hx
  exact ⟨ErgodicSMul.ergodic_of_zpowers, hi⟩

end TauCeti
