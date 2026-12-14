module

public import Math.Dynamics.Ergodic.Linearization.PatchLimit
import Math.Dynamics.Ergodic.Normal.OrbitSection
import Math.Topology.Algebra.Group.DiscreteStabilizer
import Math.Dynamics.Ergodic.HomogeneousMeasure
import Mathlib.Topology.Metrizable.Urysohn

/-!
# Joining two finite-volume orbits

Suppose one subgroup normalizes a second subgroup. Average the
invariant probability of the second orbit over representatives of the
first orbit. This gives an invariant probability for the closed join.
-/

public section

open Set Filter Topology MeasureTheory MulAction

namespace Ratner

variable {G X : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
  [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MulAction G X]
  [ContinuousSMul G X] {x : X} [DiscreteTopology (stabilizer G x)]
  {H J : Subgroup G} {μ ν : Measure X}
  (hH : HasFiniteVolumeOrbit H x) (hJ : HasFiniteVolumeOrbit J x)
  (hn : J ≤ Subgroup.normalizer (H : Set G))

include hn in
omit [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
    [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X] in
private theorem translated_invariant [SMulInvariantMeasure H X μ] (j : J) :
    SMulInvariantMeasure H X (μ.map (j • ·)) := by
  have hj : H.map (MulAut.conj j.val).toMonoidHom = H :=
    Subgroup.mem_normalizer_iff_map_conj_eq.mp (hn j.property)
  exact hj ▸ smulInvariantMeasure_map_conj (H := H) (μ := μ) j.val

include hn in
omit [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
    [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
    [DiscreteTopology (stabilizer G x)] in
private theorem translated_full (hμ : μ (orbit H x)ᶜ = 0) (j : J) :
    μ.map (j • ·) (orbit H (j • x))ᶜ = 0 := by
  have hj : H.map (MulAut.conj j.val).toMonoidHom = H :=
    Subgroup.mem_normalizer_iff_map_conj_eq.mp (hn j.property)
  exact hj ▸ map_smul_orbit_compl j.val hμ

variable [IsPretransitive G X]

include hn in
omit [LocallyCompactSpace X] [SecondCountableTopology X] in
private theorem translated_eq_of_smul_eq [IsProbabilityMeasure μ] [SMulInvariantMeasure H X μ]
    (hc : IsClosed (H : Set G)) (hμ : μ (orbit H x)ᶜ = 0) {a b : J}
    (he : a • x = b • x) : μ.map (a • ·) = μ.map (b • ·) := by
  have : LocallyCompactSpace H := hc.locallyCompactSpace
  have : SecondCountableTopology H := inferInstanceAs (SecondCountableTopology (H : Set G))
  have : DiscreteTopology (stabilizer G (a • x)) := by
    exact discreteTopology_stabilizer_of_isPretransitive x _
  have := discreteTopology_stabilizer_subgroup (y := a • x) H
  have : IsProbabilityMeasure (μ.map (a • ·)) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_const_smul _).aemeasurable).mpr inferInstance
  have : IsProbabilityMeasure (μ.map (b • ·)) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_const_smul _).aemeasurable).mpr inferInstance
  have := translated_invariant (μ := μ) hn a
  have := translated_invariant (μ := μ) hn b
  exact invariant_probability_unique_of_orbit (translated_full hn hμ a)
    (by rw [he]; exact translated_full hn hμ b)

omit [LocallyCompactSpace X] in
include hH hJ hn in
private theorem exists_join_measure :
    ∃ m : Measure X, IsProbabilityMeasure m ∧
      (J ⊔ H) ≤ m.smulStabilizer G ∧ m (orbit (J ⊔ H : Subgroup G).topologicalClosure x)ᶜ = 0 := by
  obtain ⟨μ, hμ, hi, hμ'⟩ := hH.probability
  obtain ⟨ν, hν, hj, hν'⟩ := hJ.probability
  have : LocallyCompactSpace J := hJ.closed.locallyCompactSpace
  have : SecondCountableTopology J := inferInstanceAs (SecondCountableTopology (J : Set G))
  let _ := borel J
  have : BorelSpace J := ⟨rfl⟩
  obtain ⟨σ, hσ, hs⟩ := exists_measurable_orbit_section J x
  let F (p : X × X) := σ p.1 • p.2
  have hf : Measurable F := (hσ.comp measurable_fst).smul measurable_snd
  let m := (ν.prod μ).map F
  let κ (z : X) := μ.map (σ z • ·)
  have hk (S : Set X) (hS : MeasurableSet S) :
      Measurable (fun z ↦ κ z S) ∧ m S = ∫⁻ z, κ z S ∂ν := by
    have he (z : X) : κ z S = μ (Prod.mk z ⁻¹' (F ⁻¹' S)) :=
      Measure.map_apply (measurable_const_smul _) hS
    simp_rw [he]
    exact ⟨measurable_measure_prodMk_left (hS.preimage hf), by
      rw [show m = _ from rfl, Measure.map_apply hf hS, Measure.prod_apply (hS.preimage hf)]⟩
  refine ⟨m, (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).mpr inferInstance,
    sup_le ?_ ?_, ?_⟩
  · intro j h
    let b : J := ⟨j, h⟩
    refine show MeasurePreserving (b • ·) m m from ⟨measurable_const_smul _, ?_⟩
    ext S hS
    rw [Measure.map_apply (measurable_const_smul _) hS,
      (hk _ (hS.preimage (measurable_const_smul b))).2, (hk _ hS).2,
      ← (measurePreserving_smul b ν).lintegral_comp (hk S hS).1]
    apply lintegral_congr_ae
    filter_upwards [show ∀ᵐ z ∂ν, z ∈ orbit J x from hν'] with z hz
    have hb : b • z ∈ orbit J x := by
      obtain ⟨a, rfl⟩ := hz
      exact ⟨b * a, mul_smul ..⟩
    have he : (b * σ z) • x = σ (b • z) • x := by rw [mul_smul, hs z hz, hs _ hb]
    change κ z ((b • ·) ⁻¹' S) = μ.map (σ (b • z) • ·) S
    rw [← translated_eq_of_smul_eq hn hH.closed hμ' he, ← Measure.map_apply
      (measurable_const_smul b) hS]
    unfold κ
    rw [Measure.map_map (measurable_const_smul b) (measurable_const_smul _)]
    simp only [Function.comp_def, mul_smul]
  · intro a ha
    let b : H := ⟨a, ha⟩
    refine show MeasurePreserving (b • ·) m m from ⟨measurable_const_smul _, ?_⟩
    ext S hS
    rw [Measure.map_apply (measurable_const_smul _) hS,
      (hk _ (hS.preimage (measurable_const_smul b))).2, (hk _ hS).2]
    apply lintegral_congr
    intro z
    have : SMulInvariantMeasure H X (κ z) := translated_invariant hn (σ z)
    exact (measurePreserving_smul b (κ z)).measure_preimage hS.nullMeasurableSet
  let K := (J ⊔ H : Subgroup G).topologicalClosure
  have hc : IsClosed (K : Set G) := Subgroup.isClosed_topologicalClosure _
  have hm : m (orbit K x)ᶜ = 0 := by
    rw [(hk _ (measurableSet_orbit_of_isClosed hc x).compl).2]
    rw [← lintegral_zero (μ := ν)]
    apply lintegral_congr
    intro z
    unfold κ
    rw [Measure.map_apply (measurable_const_smul _)
      (measurableSet_orbit_of_isClosed hc x).compl]
    rw [preimage_compl]
    refine measure_mono_null (compl_subset_compl.mpr ?_) hμ'
    rintro _ ⟨a, rfl⟩
    exact ⟨⟨_, Subgroup.le_topologicalClosure _
      (Subgroup.mul_mem_sup (σ z).property a.property)⟩, mul_smul (σ z).val a.val x⟩
  exact hm

include hH hJ hn in
/-- When one subgroup normalizes another, their closed join also
has a finite-volume orbit at the same point. -/
theorem HasFiniteVolumeOrbit.join :
    HasFiniteVolumeOrbit (J ⊔ H : Subgroup G).topologicalClosure x := by
  obtain ⟨m, hm, hs, hfull⟩ := exists_join_measure hH hJ hn
  let K := (J ⊔ H : Subgroup G).topologicalClosure
  have hc : IsClosed (K : Set G) := Subgroup.isClosed_topologicalClosure _
  have hinv : K ≤ m.smulStabilizer G :=
    Subgroup.topologicalClosure_minimal _ hs (m.isClosed_smulStabilizer G)
  have hi : SMulInvariantMeasure K X m := by
    constructor
    intro a S hS
    have hp : MeasurePreserving (a • ·) m m := hinv a.property
    exact hp.measure_preimage hS.nullMeasurableSet
  refine ⟨hc, ?_, isClosed_orbit_of_invariant_probability hc hfull,
    m, hm, hi, hfull⟩
  apply isConnected_iff_connectedSpace.mp
  apply IsConnected.closure
  rw [Subgroup.coe_mul_of_left_le_normalizer_right J H hn]
  have h₁ := isConnected_iff_connectedSpace.mpr hJ.connected
  have h₂ := isConnected_iff_connectedSpace.mpr hH.connected
  change IsConnected (image2 (· * ·) (J : Set G) (H : Set G))
  rw [← image_prod]
  exact (h₁.prod h₂).image (fun p ↦ p.1 * p.2) continuous_mul.continuousOn

end Ratner
