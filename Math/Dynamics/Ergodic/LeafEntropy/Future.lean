module

public import Math.Dynamics.Ergodic.LeafEntropy.Bridge
public import Math.Dynamics.Ergodic.LeafEntropy.Monotonicity
public import Math.Dynamics.Ergodic.LeafEntropy.FiniteObservation
public import TauCeti.Dynamics.Ergodic.MeasureEntropy.Future
import TauCeti.Dynamics.Ergodic.MeasureEntropy.Congr

/-!
# Entropy of increasing partitions

The future label reads the positive times of a countable observation.
Its translate adds exactly the current observation. The entropy of this
refinement equals the entropy rate of the observation. Every increasing
partition has conditional entropy at most the total entropy.
-/

@[expose] public section

open MeasureTheory MeasurableSpace Set Filter
open scoped ENNReal

namespace Ratner.LeafEntropy

variable {X Y Z : Type*} [MeasurableSpace X] [mZ : MeasurableSpace Z]
  {μ : Measure X} (T : X ≃ᵐ X) {b : X → Z}

/-- The label at all positive times, with time zero omitted. -/
def futureLabel (b : X → Z) (x : X) (n : ℕ) := b (T^[n + 1] x)

theorem measurable_futureLabel (hb : Measurable b) : Measurable (futureLabel T b) :=
  measurable_pi_iff.mpr fun n ↦ hb.comp (T.measurable.iterate (n + 1))

/-- The future label generates the sigma algebra of all positive times. -/
theorem comap_futureLabel (b : X → Z) :
    MeasurableSpace.comap (futureLabel T b) inferInstance =
      ⨆ j : ℕ, mZ.comap (b ∘ T^[j + 1]) := by
  rw [MeasurableSpace.pi, MeasurableSpace.comap_iSup]
  simp only [MeasurableSpace.comap_comp]
  rfl

omit [MeasurableSpace Z] in
/-- Translating the future label adds the present observation. -/
theorem atom_futureLabel_comp (b : X → Z) (x : X) :
    atom (futureLabel T b ∘ T.symm) x = atom b x ∩ atom (futureLabel T b) x := by
  ext y
  simp only [mem_inter_iff, mem_atom, Function.comp_apply, funext_iff, futureLabel,
    Function.iterate_succ_apply, T.apply_symm_apply]
  exact ⟨fun h ↦ ⟨h 0, fun n ↦ h (n + 1)⟩, fun h n ↦ by cases n with
    | zero => exact h.1
    | succ n => exact h.2 n⟩

variable [StandardBorelSpace X] [Nonempty X] [IsProbabilityMeasure μ]

section Countable

variable [Countable Z] [MeasurableSingletonClass Z]

/-- The entropy of the present observation given the future equals the rate. -/
theorem conditionalLabelEntropy_futureLabel (hT : MeasurePreserving T μ μ)
    (hb : Measurable b) (hfin : TauCeti.countablePartitionEntropy μ b ≠ ∞) :
    conditionalLabelEntropy μ b (futureLabel T b) = TauCeti.partitionEntropyRate μ T b := by
  rw [conditionalLabelEntropy_eq_condExp hb (measurable_futureLabel T hb), comap_futureLabel,
    TauCeti.partitionEntropyRate_eq_condExpCountablePartitionEntropy_future hT hb hfin]

/-- The translated label and the present observation have equal conditional
entropy given the future. Thus this refinement computes the entropy rate. -/
theorem conditionalLabelEntropy_comp_futureLabel (hT : MeasurePreserving T μ μ)
    (hb : Measurable b) (hfin : TauCeti.countablePartitionEntropy μ b ≠ ∞) :
    conditionalLabelEntropy μ (futureLabel T b ∘ T.symm) (futureLabel T b) =
      TauCeti.partitionEntropyRate μ T b := by
  rw [← conditionalLabelEntropy_futureLabel T hT hb hfin]
  apply lintegral_congr_ae
  filter_upwards [ae_mem_atom (measurable_futureLabel T hb) μ] with x hx
  apply congrArg atomInformation
  unfold conditionalMass
  rw [atom_futureLabel_comp]
  apply measure_congr
  filter_upwards [hx] with y hy
  exact and_iff_left hy

end Countable

variable [MeasurableSpace Y] [StandardBorelSpace Y] {a : X → Y}

/-- Conditional entropy of any increasing partition is bounded by total
entropy. The partition itself can have uncountably many atoms. -/
theorem conditionalLabelEntropy_le_measureEntropy (hT : MeasurePreserving T μ μ)
    (ha : Measurable a) (hinc : ∀ᵐ x ∂μ, atom (a ∘ T.symm) x ⊆ atom a x) :
    conditionalLabelEntropy μ (a ∘ T.symm) a ≤ TauCeti.measureEntropy μ T := by
  let s := {x | ∀ j : ℕ, atom (a ∘ T.symm) (T^[j] x) ⊆ atom a (T^[j] x)}
  have hs : ∀ᵐ x ∂μ, x ∈ s := ae_all_iff.mpr fun j ↦
    (hT.iterate j).quasiMeasurePreserving.ae hinc
  have href (x : X) (hx : x ∈ s) (y : X) (h : a y = a x) (j : ℕ) :
      a (T^[j] y) = a (T^[j] x) := by
    induction j with
    | zero => exact h
    | succ j ih =>
      apply hx (j + 1)
      simp only [mem_atom, Function.comp_apply, Function.iterate_succ_apply',
        T.symm_apply_apply, ih]
  apply conditionalLabelEntropy_le_of_finite (ha.comp T.symm.measurable) ha
  intro n p hp
  let b := p ∘ (a ∘ T.symm)
  have hb : Measurable b := hp.comp (ha.comp T.symm.measurable)
  refine le_trans ?_ (TauCeti.partitionEntropyRate_le_measureEntropy_of_finite T hb)
  rw [← conditionalLabelEntropy_futureLabel T hT hb (TauCeti.countablePartitionEntropy_ne_top μ b)]
  apply conditionalLabelEntropy_mono ha hb (measurable_futureLabel T hb) hs
  intro x hx y _ hy
  funext j
  simp only [futureLabel, b, Function.comp_apply, Function.iterate_succ_apply',
    T.symm_apply_apply, href x hx y hy j]

end Ratner.LeafEntropy
