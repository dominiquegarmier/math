module

public import Math.Dynamics.Ergodic.Horocycle.MeasureClassification
public import Math.Dynamics.Ergodic.Action.ComponentOrbit
public import Mathlib.Topology.Algebra.Group.Quotient
public import Mathlib.Topology.Algebra.OpenSubgroup
public import Mathlib.Topology.Algebra.ProperAction.Basic
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.Topology.Metrizable.Urysohn
import TauCeti.Topology.MetricSpace.Polish.LocallyCompact

/-!
# Ratner's theorems for the upper flow on real SL₂ quotients

Measure classification holds for every ergodic probability. The component
argument also gives the orbit closure and equidistribution conclusions
almost everywhere for every finite invariant measure.
-/

public section

open MeasureTheory Set Ratner.Horocycle
open scoped MatrixGroups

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

variable (ν : Measure (SL(2, ℝ) ⧸ Γ)) [IsFiniteMeasure ν]
  [SMulInvariantMeasure upperSubgroup (SL(2, ℝ) ⧸ Γ) ν]

/-- Almost every orbit of any finite upper-invariant measure has a homogeneous
closure with finite volume. -/
theorem ae_ratner_orbit_closure :
    ∀ᵐ x ∂ν, HasHomogeneousOrbitClosure upperSubgroup x := by
  have := TauCeti.polishSpace_of_weaklyLocallyCompactSpace (SL(2, ℝ) ⧸ Γ)
  exact ae_hasHomogeneousOrbitClosure_of_classification upperSubgroup
    (fun η _ ↦ ratner_measure_classification Γ μ hμ η)

/-- For almost every starting point the upper flow equidistributes on its own
orbit closure. The original finite measure can have many ergodic components. -/
theorem ae_ratner_equidistribution : ∀ᵐ x ∂ν, Equidistributes upper x := by
  have := TauCeti.polishSpace_of_weaklyLocallyCompactSpace (SL(2, ℝ) ⧸ Γ)
  have : SMulInvariantMeasure (Subgroup.oneParameterRange upper
      (Matrix.SpecialLinearGroup.transvection_coeff_zero _)
      (Matrix.SpecialLinearGroup.transvection_add _)) (SL(2, ℝ) ⧸ Γ) ν :=
    inferInstanceAs (SMulInvariantMeasure upperSubgroup (SL(2, ℝ) ⧸ Γ) ν)
  exact ae_equidistributes_of_classification continuous_upper
    (Matrix.SpecialLinearGroup.transvection_coeff_zero _)
    (Matrix.SpecialLinearGroup.transvection_add _)
    (fun η _ ↦ ratner_measure_classification Γ μ hμ η)

end Ratner.SL2Quotient
