module

public import Math.Dynamics.Ergodic.Horocycle.Equidistribution
public import Math.Topology.Algebra.Group.DiscreteStabilizer
public import Mathlib.Topology.Algebra.Group.Quotient
public import Mathlib.Topology.Algebra.OpenSubgroup
public import Mathlib.Topology.Algebra.ProperAction.Basic

/-!
# Ratner's theorems for the upper flow on real SL₂ quotients

These are the three statements of the Ratner section of the roadmap for
the upper unipotent subgroup. The orbit statements hold for every point.
-/

public section

open MeasureTheory Set Ratner.Horocycle
open scoped MatrixGroups Topology

namespace Ratner.SL2Quotient

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]
  [MeasurableSpace (SL(2, ℝ) ⧸ Γ)] [BorelSpace (SL(2, ℝ) ⧸ Γ)]
  (μ : Measure (SL(2, ℝ) ⧸ Γ)) [IsProbabilityMeasure μ]
  (hμ : ∀ g : SL(2, ℝ), MeasurePreserving (fun x ↦ g • x) μ μ)

include μ hμ

/-- The measure classification statement of §4.2.5 for the upper flow on a
real SL₂ quotient. -/
theorem ratner_measure_classification (ν : Measure (SL(2, ℝ) ⧸ Γ)) [IsProbabilityMeasure ν]
    (hν : ErgodicSMul upperSubgroup (SL(2, ℝ) ⧸ Γ) ν) :
    ∃ (L : Subgroup SL(2, ℝ)) (x : SL(2, ℝ) ⧸ Γ), upperSubgroup ≤ L ∧
      IsClosed (L : Set SL(2, ℝ)) ∧ ConnectedSpace L ∧
      IsClosed (range (fun l : L ↦ l • x)) ∧ ν (range (fun l : L ↦ l • x))ᶜ = 0 ∧
      ∀ l : L, MeasurePreserving (fun y ↦ l • y) ν ν := by
  have : SMulInvariantMeasure SL(2, ℝ) (SL(2, ℝ) ⧸ Γ) μ :=
    ⟨fun g _ hs ↦ (hμ g).measure_preimage hs.nullMeasurableSet⟩
  exact Horocycle.ratner_measure_classification μ

/-- The orbit closure statement of §4.2.4 for every upper horocycle. -/
theorem ratner_orbit_closure (x : SL(2, ℝ) ⧸ Γ) :
    ∃ L : Subgroup SL(2, ℝ), upperSubgroup ≤ L ∧ IsClosed (L : Set SL(2, ℝ)) ∧
      ConnectedSpace L ∧ closure (range (fun u : upperSubgroup ↦ u • x)) =
        range (fun l : L ↦ l • x) ∧
      ∃ ν : Measure (SL(2, ℝ) ⧸ Γ), IsProbabilityMeasure ν ∧
        ν (range (fun l : L ↦ l • x))ᶜ = 0 ∧
        ∀ l : L, MeasurePreserving (fun y ↦ l • y) ν ν := by
  have := discreteTopology_stabilizer_quotient Γ
  have : SMulInvariantMeasure SL(2, ℝ) (SL(2, ℝ) ⧸ Γ) μ :=
    ⟨fun g _ hs ↦ (hμ g).measure_preimage hs.nullMeasurableSet⟩
  exact Horocycle.ratner_orbit_closure μ x

/-- The equidistribution statement of §4.2.6 for every upper horocycle. -/
theorem ratner_equidistribution (x : SL(2, ℝ) ⧸ Γ) :
    ∃ L : Subgroup SL(2, ℝ), IsClosed (L : Set SL(2, ℝ)) ∧ ConnectedSpace L ∧
      (∀ t, upper t ∈ L) ∧ IsClosed (range (fun l : L ↦ l • x)) ∧
      closure (range (fun t : ℝ ↦ upper t • x)) = range (fun l : L ↦ l • x) ∧
      ∃ ν : Measure (SL(2, ℝ) ⧸ Γ), IsProbabilityMeasure ν ∧
        ν (range (fun l : L ↦ l • x))ᶜ = 0 ∧
        (∀ l : L, MeasurePreserving (fun y ↦ l • y) ν ν) ∧
        ∀ f : SL(2, ℝ) ⧸ Γ → ℝ, Continuous f → HasCompactSupport f →
          Filter.Tendsto (fun T : ℝ ↦ (∫ t in (0 : ℝ)..T, f (upper t • x)) / T)
            Filter.atTop (𝓝 (∫ y, f y ∂ν)) := by
  have := discreteTopology_stabilizer_quotient Γ
  have : SMulInvariantMeasure SL(2, ℝ) (SL(2, ℝ) ⧸ Γ) μ :=
    ⟨fun g _ hs ↦ (hμ g).measure_preimage hs.nullMeasurableSet⟩
  exact Horocycle.ratner_equidistribution μ x

variable (ν : Measure (SL(2, ℝ) ⧸ Γ))

/-- Orbit closure holds almost everywhere for any choice of initial distribution. -/
theorem ae_ratner_orbit_closure :
    ∀ᵐ x ∂ν, HasHomogeneousOrbitClosure upperSubgroup x :=
  Filter.Eventually.of_forall (ratner_orbit_closure Γ μ hμ)

/-- Equidistribution holds almost everywhere for any choice of initial distribution. -/
theorem ae_ratner_equidistribution : ∀ᵐ x ∂ν, Equidistributes upper x :=
  Filter.Eventually.of_forall (ratner_equidistribution Γ μ hμ)

end Ratner.SL2Quotient
