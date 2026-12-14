module

public import Math.Dynamics.Ergodic.AlgebraicSupport.Reduction
public import Math.Dynamics.Ergodic.Action.ChangeGroup
public import Math.Dynamics.Ergodic.Normal.ClosedOrbit
import Math.Topology.Algebra.Group.DiscreteStabilizer
import TauCeti.Dynamics.Ergodic.Action.Map

/-!
# Change of space for measure classification

Restrict the action to a closed subgroup with an orbit of full measure.
Use a measurable embedding from a transitive space onto this orbit.
Minimal algebraic support passes to the transitive space. A homogeneous
probability there gives a closed homogeneous orbit in the ambient space.
-/

public section

open Set MeasureTheory MulAction Topology

namespace Ratner

variable {G X Y ι : Type*} [Group G] {H K U : Subgroup G}

/-- Restrict the generation condition to a subgroup containing the
acting group. -/
theorem GeneratedByFlows.subgroupOf [TopologicalSpace G] {P : G → Prop}
    (h : GeneratedByFlows U P) (hle : U ≤ K) :
    GeneratedByFlows (U.subgroupOf K) (fun k ↦ P k.val) := by
  unfold GeneratedByFlows
  apply le_antisymm
  · apply (Subgroup.map_le_map_iff_of_injective (f := K.subtype) Subtype.val_injective).mp
    rw [Subgroup.map_subgroupOf_eq_of_le hle]
    apply h.le
    intro u hc h0 hm hu t
    let v : ℝ → K := fun t ↦ ⟨u t, hle (hu t).1⟩
    refine ⟨v t, ?_, rfl⟩
    exact Subgroup.subset_closure ⟨v, hc.subtype_mk _, Subtype.ext h0,
      fun s t ↦ Subtype.ext (hm s t), fun s ↦ hu s, t, rfl⟩
  · apply (Subgroup.closure_le _).mpr
    rintro _ ⟨u, _, _, _, hu, t, rfl⟩
    exact (hu t).1

variable [MeasurableSpace X] [MulAction G X] [MeasurableSpace Y] [MulAction K Y]
  {μ : Measure X} {ν : Measure Y} {f : Y → X}
  (hf : MeasurableEmbedding f) (he : ∀ (k : K) y, f (k • y) = k • f y) (hμ : ν.map f = μ)

include hf he hμ

/-- A subgroup action on a model of the orbit is ergodic if the
original action is ergodic. -/
theorem ergodicSMul_subgroupOf_of_embedding [ErgodicSMul U X μ] (hle : U ≤ K) :
    ErgodicSMul (U.subgroupOf K) Y ν := by
  apply (hf.ergodicSMul_map_iff (fun u : U.subgroupOf K ↦ he u.val)).mp
  rw [hμ]
  have : ErgodicSMul ((U.subgroupOf K).map K.subtype) X μ := by
    rw [Subgroup.map_subgroupOf_eq_of_le hle]
    infer_instance
  exact ergodicSMul_of_map K.subtype (fun _ _ ↦ rfl) _

/-- Every algebraic set of positive projected measure in the model
contains the full subgroup. -/
theorem MinimalSupport.univ_of_embedding [IsProbabilityMeasure ν] [IsPretransitive K Y]
    {c : G → ι → ℝ} {x : X} (h : MinimalSupport c x μ (H : Set G)) (hKH : K ≤ H)
    {y : Y} (hy : f y = x) : MinimalSupport (c ∘ K.subtype) y ν univ := by
  refine ⟨AlgebraicSet.univ _, ?_, ?_⟩
  · rw [image_univ, ← show orbit K y = range (fun k : K ↦ k • y) from rfl,
      orbit_eq_univ, measure_univ]
    exact one_ne_zero
  intro S _ hS hp
  apply eq_univ_of_forall
  intro k
  apply hS
  intro p hp'
  let T := {g : G | MvPolynomial.eval (c g) p = 0}
  have hT : AlgebraicSet c T := fun g hg ↦ hg p fun _ h ↦ h
  have heq : (H : Set G) ∩ T = (H : Set G) := by
    apply h.minimal _ inter_subset_left (h.algebraic.inter hT)
    rw [← hμ, hf.map_apply]
    apply mt (measure_mono_null _) hp
    rintro _ ⟨a, ha, rfl⟩
    exact ⟨a.val, ⟨hKH a.property, hp' a ha⟩, by rw [he, hy]; rfl⟩
  exact (show k.val ∈ (H : Set G) ∩ T from heq.symm ▸ hKH k.property).2

variable [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] [SecondCountableTopology G]
  [LocallyCompactSpace G] [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
  [BorelSpace X] [ContinuousSMul G X] [IsPretransitive G X] [IsProbabilityMeasure μ]
  [TopologicalSpace Y]

/-- A closed homogeneous orbit upstairs gives a closed homogeneous
orbit downstairs. Finite invariant volume gives closedness in the
ambient space without any assumption of a topological embedding. -/
theorem hasClosedHomogeneousOrbit_of_embedding (hK : IsClosed (K : Set G))
    (hUK : U ≤ K) (x : X) [DiscreteTopology (stabilizer G x)]
    (h : ν.HasClosedHomogeneousOrbit (U.subgroupOf K)) : μ.HasClosedHomogeneousOrbit U := by
  obtain ⟨L, y, hUL, hL, hc, _, hfull, hi⟩ := h
  let D := L.map K.subtype
  have hd : IsClosed (D : Set G) := hK.isClosedEmbedding_subtypeVal.isClosedMap _ hL
  have hd' : ConnectedSpace D := isConnected_iff_connectedSpace.mp
    ((isConnected_iff_connectedSpace.mpr hc).image _ continuous_subtypeVal.continuousOn)
  have hUD : U ≤ D := by
    simpa only [Subgroup.map_subgroupOf_eq_of_le hUK] using
      Subgroup.map_mono (f := K.subtype) hUL
  have : SMulInvariantMeasure L Y ν :=
    ⟨fun l _ hs ↦ (hi l).measure_preimage hs.nullMeasurableSet⟩
  have : SMulInvariantMeasure L X μ := by
    rw [← hμ]
    exact (hf.smulInvariantMeasure_map_iff (fun l : L ↦ he l.val)).mpr inferInstance
  have : SMulInvariantMeasure D X μ := by
    constructor
    rintro ⟨_, l, hl, rfl⟩ A hA
    exact SMulInvariantMeasure.measure_preimage_smul (⟨l, hl⟩ : L) hA
  have hh : μ (orbit D (f y))ᶜ = 0 := by
    rw [← hμ, hf.map_apply, preimage_compl]
    apply measure_mono_null (compl_subset_compl.mpr _) hfull
    rintro _ ⟨l, rfl⟩
    exact ⟨⟨_, l.val, l.property, rfl⟩, (he l.val y).symm⟩
  have := discreteTopology_stabilizer_of_isPretransitive (G := G) x (f y)
  exact ⟨D, f y, hUD, hd, hd', isClosed_orbit_of_invariant_probability hd hh, hh,
    fun d ↦ measurePreserving_smul d μ⟩

end Ratner
