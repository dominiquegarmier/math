module

public import Mathlib.Dynamics.Ergodic.Conservative
public import Mathlib.Topology.Separation.Regular

/-!
# Support and recurrence in the domain of a map

We keep all points of a closed set whose every neighborhood projects
to a set of positive measure. Almost every fiber loses no points.
The same countable basis lifts recurrence to every point of almost
every fiber.
-/

@[expose] public section

open Filter MeasureTheory Set TopologicalSpace
open scoped Topology

namespace Ratner

variable {G X : Type*} [TopologicalSpace G] [MeasurableSpace X]
  (π : G → X) (ν : Measure X) (M : Set G)

/-- Points of the set that are visible in every neighborhood under projection. -/
def essentialLifts : Set G :=
  {a ∈ M | ∀ V ∈ 𝓝 a, ν (π '' (M ∩ V)) ≠ 0}

variable [SecondCountableTopology G]

/-- In almost every fiber, every point of the set is an essential lift. -/
theorem ae_mem_essentialLifts :
    ∀ᵐ x ∂ν, ∀ a ∈ M, π a = x → a ∈ essentialLifts π ν M := by
  have h : ∀ᵐ x ∂ν, ∀ V ∈ countableBasis G,
      x ∈ π '' (M ∩ V) → ν (π '' (M ∩ V)) ≠ 0 := by
    rw [ae_ball_iff (countable_countableBasis G)]
    intro V _
    by_cases he : ν (π '' (M ∩ V)) = 0
    · filter_upwards [measure_eq_zero_iff_ae_notMem.mp he] with x hx hmem
      exact (hx hmem).elim
    exact Eventually.of_forall fun _ _ ↦ he
  filter_upwards [h] with x hx a ha he
  refine ⟨ha, fun V hV hzero ↦ ?_⟩
  obtain ⟨W, hw, haW, hWV⟩ := (isBasis_countableBasis G).mem_nhds_iff.mp hV
  exact hx W hw ⟨a, ⟨ha, haW⟩, he⟩
    (measure_mono_null (image_mono (inter_subset_inter_right _ hWV)) hzero)

/-- A positive projected set has an essential lift. -/
theorem essentialLifts_nonempty (h : ν (π '' M) ≠ 0) :
    (essentialLifts π ν M).Nonempty := by
  obtain ⟨_, ⟨a, ha, rfl⟩, he⟩ := (frequently_ae_iff.mpr h).and_eventually
    (ae_mem_essentialLifts π ν M) |>.exists
  exact ⟨a, he _ ha rfl⟩

omit [SecondCountableTopology G] in
/-- A closed property of almost every lifted fiber holds at every
essential lift. -/
theorem mem_of_ae_of_mem_essentialLifts {S : Set G} (hs : IsClosed S)
    (he : ∀ᵐ x ∂ν, ∀ a ∈ M, π a = x → a ∈ S)
    {a : G} (ha : a ∈ essentialLifts π ν M) : a ∈ S := by
  by_contra hn
  apply ha.2 Sᶜ (hs.isOpen_compl.mem_nhds hn)
  apply measure_eq_zero_iff_ae_notMem.mpr
  filter_upwards [he] with x hx
  rintro ⟨b, ⟨hb, hbs⟩, hbx⟩
  exact hbs (hx b hb hbx)

variable [LocallyCompactSpace G] [TopologicalSpace X] [T2Space X] [OpensMeasurableSpace X]
  {π M ν}

/-- Images of relatively open pieces of a closed set are measurable. -/
theorem measurableSet_image_inter_open (hπ : Continuous π) (hM : IsClosed M)
    {V : Set G} (hV : IsOpen V) : MeasurableSet (π '' (M ∩ V)) := by
  have : LocallyCompactSpace V := hV.locallyCompactSpace
  have hc : IsSigmaCompact (Subtype.val ⁻¹' M : Set V) :=
    isSigmaCompact_iff_sigmaCompactSpace.mpr (by
      have := (hM.preimage (continuous_subtypeVal (p := (· ∈ V)))).locallyCompactSpace
      infer_instance)
  have he : (π ∘ Subtype.val) '' (Subtype.val ⁻¹' M : Set V) = π '' (M ∩ V) := by
    ext x
    constructor
    · rintro ⟨⟨y, hy⟩, hm, rfl⟩
      exact ⟨y, ⟨hm, hy⟩, rfl⟩
    · rintro ⟨y, ⟨hm, hy⟩, rfl⟩
      exact ⟨⟨y, hy⟩, hm, rfl⟩
  obtain ⟨K, hK, hk⟩ := hc.image (hπ.comp continuous_subtypeVal)
  rw [← he, ← hk]
  exact MeasurableSet.iUnion fun n ↦ (hK n).isClosed.measurableSet

/-- Almost every fiber returns to the set arbitrarily close to each of
its original lifts. The return times tend to infinity. -/
theorem ae_exists_lift_return (hπ : Continuous π) (hM : IsClosed M)
    {T : X → X} (hT : Conservative T ν) :
    ∀ᵐ x ∂ν, ∀ a ∈ M, π a = x →
      ∃ (n : ℕ → ℕ) (b : ℕ → G), Tendsto n atTop atTop ∧ Tendsto b atTop (𝓝 a) ∧
        ∀ i, b i ∈ M ∧ π (b i) = T^[n i] x := by
  have h : ∀ᵐ x ∂ν, ∀ W ∈ countableBasis G,
      x ∈ π '' (M ∩ W) → ∃ᶠ n in atTop, T^[n] x ∈ π '' (M ∩ W) := by
    rw [ae_ball_iff (countable_countableBasis G)]
    exact fun W hW ↦ hT.ae_mem_imp_frequently_image_mem
      (measurableSet_image_inter_open hπ hM (isOpen_of_mem_countableBasis hW)).nullMeasurableSet
  filter_upwards [h] with x hx a ha he
  obtain ⟨V, hv⟩ := (𝓝 a).exists_antitone_basis
  have step (i : ℕ) : ∃ n b, i ≤ n ∧ b ∈ V i ∧ b ∈ M ∧ π b = T^[n] x := by
    obtain ⟨W, hW, haw, hwv⟩ := (isBasis_countableBasis G).mem_nhds_iff.mp (hv.mem i)
    obtain ⟨n, hn, b, ⟨hb, hbw⟩, hbe⟩ :=
      frequently_atTop.mp (hx W hW ⟨a, ⟨ha, haw⟩, he⟩) i
    exact ⟨n, b, hn, hwv hbw, hb, hbe⟩
  choose n b hn hb hm using step
  exact ⟨n, b, tendsto_atTop_mono hn tendsto_id, hv.tendsto hb, hm⟩

end Ratner
