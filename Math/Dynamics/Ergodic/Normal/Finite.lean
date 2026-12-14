module

public import Math.Dynamics.Ergodic.Normal.Lift
public import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.Topology.Algebra.Group.OpenMapping
import Mathlib.Topology.Baire.LocallyCompactRegular

/-!
# Injective orbit charts and local finiteness of the lift
-/

public section

open Filter Set MeasureTheory MulAction Topology
open scoped Pointwise ENNReal

namespace Ratner

variable {G X : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MulAction G X] {y : X}

/-- Discrete stabilizers give an injective chart near every group element. -/
theorem exists_injOn_orbit [DiscreteTopology (stabilizer G y)] (g : G) :
    ∃ V ∈ 𝓝 g, InjOn (fun k : G ↦ k • y) V := by
  have hd : IsDiscrete (stabilizer G y : Set G) :=
    isDiscrete_iff_discreteTopology.mpr inferInstance
  obtain ⟨U, ho, hu⟩ :=
    isDiscrete_iff_forall_mem_exists_isOpen.mp hd 1 (stabilizer G y).one_mem
  have h1 : (1 : G) ∈ U := (show 1 ∈ U ∩ (stabilizer G y : Set G) from hu.symm ▸ rfl).1
  have hp : {p : G × G | p.1⁻¹ * p.2 ∈ U} ∈ 𝓝 (g, g) :=
    (ho.preimage (continuous_fst.inv.mul continuous_snd)).mem_nhds (by simpa using h1)
  obtain ⟨A, ha, B, hb, hab⟩ := mem_nhds_prod_iff.mp hp
  refine ⟨A ∩ B, inter_mem ha hb, ?_⟩
  intro a ha' b hb' h
  change a • y = b • y at h
  have he : a⁻¹ * b ∈ U ∩ (stabilizer G y : Set G) := by
    refine ⟨hab (show (a, b) ∈ A ×ˢ B from ⟨ha'.1, hb'.2⟩), ?_⟩
    change (a⁻¹ * b) • y = y
    rw [mul_smul, ← h, inv_smul_smul]
  rw [hu] at he
  exact inv_mul_eq_one.mp he

variable [TopologicalSpace X] [T2Space X] [ContinuousSMul G X]

/-- In a transitive space the same group neighborhood works for all
base points in some neighborhood of the specified point. -/
theorem exists_uniform_injOn_orbit [SigmaCompactSpace G] [BaireSpace X]
    [IsPretransitive G X] [DiscreteTopology (stabilizer G y)] :
    ∃ V ∈ 𝓝 (1 : G), ∃ W ∈ 𝓝 y, ∀ x ∈ W, InjOn (fun g : G ↦ g • x) V := by
  obtain ⟨V, hv, hi⟩ := exists_injOn_orbit (y := y) (1 : G)
  have hp : {p : G × G | p.1 * p.2 ∈ V} ∈ 𝓝 (1, 1) :=
    continuous_mul.continuousAt (by simpa using hv)
  obtain ⟨A, ha, B, hb, hab⟩ := mem_nhds_prod_iff.mp hp
  have hn := (isOpenMap_smul_of_sigmaCompact y (G := G)).image_mem_nhds hb
  rw [one_smul] at hn
  refine ⟨A, ha, _, hn, ?_⟩
  rintro _ ⟨b, hb', rfl⟩ a ha' c hc' he
  apply mul_right_cancel (b := b)
  exact hi (hab (show (a, b) ∈ A ×ˢ B from ⟨ha', hb'⟩))
    (hab (show (c, b) ∈ A ×ˢ B from ⟨hc', hb'⟩)) (by simpa only [mul_smul] using he)

variable [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  [MeasurableSpace X] [BorelSpace X] {μ : Measure X} (a : OrbitLift G y μ)
  [DiscreteTopology (stabilizer G y)] [Countable (stabilizer G y)]

/-- The lift is locally finite, since each injective compact chart has
mass at most the total mass of the original measure. -/
theorem OrbitLift.isLocallyFiniteMeasure [IsFiniteMeasure μ] :
    IsLocallyFiniteMeasure a.measure := by
  constructor
  intro g
  obtain ⟨V, hv, hi⟩ := exists_injOn_orbit (y := y) g
  obtain ⟨K, hK, hg, hk⟩ := exists_compact_subset isOpen_interior (mem_interior_iff_mem_nhds.mpr hv)
  have hm := (hK.image (show Continuous (fun g : G ↦ g • y) from
    continuous_id.smul continuous_const)).isClosed.measurableSet
  refine ⟨K, mem_interior_iff_mem_nhds.mp hg, ?_⟩
  rw [a.measure_eq_of_injOn hK.isClosed.measurableSet hm (hi.mono (hk.trans interior_subset))
    (fun _ _ ↦ Iff.rfl)]
  exact measure_lt_top _ _

end Ratner
