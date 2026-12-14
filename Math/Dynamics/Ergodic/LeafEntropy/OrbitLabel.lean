module

public import Math.Dynamics.Ergodic.LeafEntropy.Leaf
public import Mathlib.MeasureTheory.MeasurableSpace.CountablyGenerated

/-!
# A measurable label for the intersection of an atom and an orbit

Record the original label and the values of the normalized leaf measure
on a countable family of tests. These tests identify each probability.
Equal positive leaf measures can occur only on the same orbit. This
construction does not need a measurable choice of orbit representatives.
-/

@[expose] public section

open MeasureTheory MeasurableSpace Set MulAction
open scoped ENNReal

namespace Ratner.LeafEntropy

section Tests

variable {X : Type*} [MeasurableSpace X] [CountablyGenerated X]

/-- Finite intersections of a fixed sequence of generators. -/
noncomputable def measureTest (X : Type*) [MeasurableSpace X] [CountablyGenerated X]
    (I : Finset ℕ) : Set X :=
  ⋂ i ∈ (I : Set ℕ), natGeneratingSequence X i

theorem measurableSet_measureTest (I : Finset ℕ) : MeasurableSet (measureTest X I) :=
  MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun _ ↦ measurableSet_natGeneratingSequence i

/-- Evaluations on the countable test family identify any finite measure. -/
theorem measure_eq_of_test_eq {μ ν : Measure X} [IsFiniteMeasure μ]
    (h : ∀ I, μ (measureTest X I) = ν (measureTest X I)) : μ = ν := by
  have hpi : IsPiSystem (range (measureTest X)) := by
    rintro _ ⟨I, rfl⟩ _ ⟨J, rfl⟩ _
    exact ⟨I ∪ J, by simp only [measureTest, Finset.coe_union, biInter_union]⟩
  have hgen : ‹MeasurableSpace X› = generateFrom (range (measureTest X)) := by
    refine le_antisymm ?_ (generateFrom_le ?_)
    · conv_lhs => rw [← generateFrom_natGeneratingSequence X]
      apply generateFrom_mono
      rintro _ ⟨i, rfl⟩
      exact ⟨{i}, by simp [measureTest]⟩
    · rintro _ ⟨I, rfl⟩
      exact measurableSet_measureTest I
  apply Measure.ext_of_generateFrom_of_iUnion _ (fun _ ↦ univ) hgen hpi (iUnion_const _)
    (fun _ ↦ ⟨∅, by simp [measureTest]⟩) (fun _ ↦ measure_ne_top _ _)
  rintro _ ⟨I, rfl⟩
  exact h I

end Tests

variable {X V Y : Type*} [MeasurableSpace X] [CountablyGenerated X] [Group V]
  [MeasurableSpace V] [MulAction V X] (m : Measure V) {a : X → Y}

/-- The original label and a countable code for the conditional Haar law. -/
noncomputable def orbitLabel (a : X → Y) (x : X) : Y × (Finset ℕ → ℝ≥0∞) :=
  (a x, fun I ↦ normalizedLeaf m a x (measureTest X I))

section

variable [MeasurableSMul₂ V X] [MeasurableSpace Y] [MeasurableEq Y]

theorem measurable_orbitLabel [SFinite m] (ha : Measurable a) :
    Measurable (orbitLabel m a) :=
  ha.prodMk (Measurable.of_eval fun I ↦ Measure.measurable_measure.mp
    (measurable_normalizedLeaf m ha) _ (measurableSet_measureTest I))

omit [MeasurableSpace Y] [MeasurableEq Y] in
theorem orbitLabel_eq_of_mem [MeasurableMul V] [m.IsMulRightInvariant] {x y : X}
    (hy : y ∈ atom a x) (ho : y ∈ orbit V x) : orbitLabel m a y = orbitLabel m a x := by
  simp only [orbitLabel, mem_atom.mp hy, normalizedLeaf_eq_of_mem m hy ho]

end

variable [MeasurableSMul₂ V X] [TopologicalSpace X] [T2Space X] [OpensMeasurableSpace X]
  [TopologicalSpace V] [SigmaCompactSpace V] [ContinuousSMul V X]

omit [MeasurableSpace V] [MeasurableSMul₂ V X] [CountablyGenerated X] in
/-- Every orbit of a countable union of compact sets is measurable. -/
theorem measurableSet_orbit (x : X) : MeasurableSet (orbit V x) := by
  obtain ⟨K, hK, hk⟩ := isSigmaCompact_range (show Continuous (fun v : V ↦ v • x) from
    continuous_id.smul continuous_const)
  change MeasurableSet (range (fun v : V ↦ v • x))
  rw [← hk]
  exact MeasurableSet.iUnion fun n ↦ (hK n).isClosed.measurableSet

/-- A positive finite orbit label cuts its original atom down to one orbit. -/
theorem atom_orbitLabel [MeasurableMul V] [m.IsMulRightInvariant] {x : X}
    (hp : leafVolume m a x ≠ 0) (hf : leafVolume m a x ≠ ∞) :
    atom (orbitLabel m a) x = atom a x ∩ orbit V x := by
  have := isProbabilityMeasure_normalizedLeaf m hp hf
  ext y
  constructor
  · intro hy
    have h : orbitLabel m a x = orbitLabel m a y := (mem_atom.mp hy).symm
    have he : normalizedLeaf m a x = normalizedLeaf m a y :=
      measure_eq_of_test_eq fun I ↦ congrArg (fun z ↦ z.2 I) h
    refine ⟨congrArg Prod.fst h.symm, ?_⟩
    have hm : normalizedLeaf m a x (orbit V x) = 1 := by
      rw [normalizedLeaf_apply m a x (measurableSet_orbit x)]
      have hset : {v : V | v • x ∈ orbit V x ∧ v • x ∈ atom a x} = leafSet V a x :=
        Set.ext fun v ↦ and_iff_right (show v • x ∈ orbit V x from ⟨v, rfl⟩)
      rw [hset]
      exact ENNReal.div_self hp hf
    rw [he, normalizedLeaf_apply m a y (measurableSet_orbit x)] at hm
    by_contra hn
    have hset : {v : V | v • y ∈ orbit V x ∧ v • y ∈ atom a y} = ∅ := by
      apply eq_empty_of_forall_notMem
      rintro v ⟨⟨g, hg⟩, -⟩
      change g • x = v • y at hg
      exact hn ⟨v⁻¹ * g, by simp only [mul_smul, hg, inv_smul_smul]⟩
    rw [hset] at hm
    simp at hm
  · exact fun hy ↦ orbitLabel_eq_of_mem m hy.1 hy.2

end Ratner.LeafEntropy
