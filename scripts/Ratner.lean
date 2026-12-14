/-
SPDX-License-Identifier: Apache-2.0
The statements come from the Tau Ceti roadmap, commit abc5578b5a5fa422afb54201754d0e85d95a3e0d.
See TauCetiRoadmap/GeometryOfNumbersAndQuadraticArithmetic/Suggested.lean, lines 178–237.
This file adds proofs and lists the axioms of the three theorems.
See ../LICENSES/Apache-2.0.txt.
-/
module

public import Math.Ratner
public import Mathlib.Algebra.Lie.Semisimple.Defs
public import Mathlib.Geometry.Manifold.GroupLieAlgebra

/-!
# Check the three target signatures in the Ratner section

Each example keeps the assumptions and conclusion of the corresponding
roadmap theorem. The library results use fewer assumptions.
-/

public section

open MeasureTheory Module
open scoped Topology

section Ratner

open scoped Manifold ContDiff

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [hdim : FiniteDimensional ℝ E] [CompleteSpace E] [TopologicalSpace G] [ChartedSpace E G]
  [Group G] [LieGroup 𝓘(ℝ, E) (minSmoothness ℝ 3) G] [IsTopologicalGroup G]
  [hmanifold : IsManifold 𝓘(ℝ, E) ∞ G]
  [T2Space G] [SecondCountableTopology G] [hconn : ConnectedSpace G]
  [hsemisimple : LieAlgebra.IsSemisimple ℝ (GroupLieAlgebra 𝓘(ℝ, E) G)]
  {d : ℕ} (ρ : G →* Matrix.GeneralLinearGroup (Fin d) ℝ)
  (hρ : Topology.IsClosedEmbedding ρ)
  (Γ : Subgroup G) [DiscreteTopology Γ]
  [MeasurableSpace (G ⧸ Γ)] [BorelSpace (G ⧸ Γ)]
  (μ : Measure (G ⧸ Γ)) [IsProbabilityMeasure μ]
  (hμ : ∀ g : G, MeasurePreserving (fun x : G ⧸ Γ => g • x) μ μ)
  (U : Subgroup G) [ConnectedSpace U]
  (hU : U = Subgroup.closure {g : G | ∃ u : ℝ → G,
    Continuous u ∧ u 0 = 1 ∧ (∀ s t, u (s + t) = u s * u t) ∧
    (∀ t, u t ∈ U ∧ IsNilpotent ((ρ (u t) : Matrix (Fin d) (Fin d) ℝ) - 1)) ∧
    g ∈ Set.range u})

include ρ hρ μ hμ hU hdim hmanifold hconn hsemisimple

example (x : G ⧸ Γ) :
    ∃ L : Subgroup G, U ≤ L ∧ IsClosed (L : Set G) ∧ ConnectedSpace L ∧
      closure (Set.range (fun u : U => u • x)) = Set.range (fun l : L => l • x) ∧
      ∃ ν : Measure (G ⧸ Γ), IsProbabilityMeasure ν ∧
        ν (Set.range (fun l : L => l • x))ᶜ = 0 ∧
        ∀ l : L, MeasurePreserving (fun y : G ⧸ Γ => l • y) ν ν :=
  Ratner.ratner_orbit_closure ρ hρ Γ μ hμ U hU x

example (ν : Measure (G ⧸ Γ)) [IsProbabilityMeasure ν]
    (hν : ErgodicSMul U (G ⧸ Γ) ν) :
    ∃ (L : Subgroup G) (x : G ⧸ Γ), U ≤ L ∧ IsClosed (L : Set G) ∧
      ConnectedSpace L ∧ IsClosed (Set.range (fun l : L => l • x)) ∧
      ν (Set.range (fun l : L => l • x))ᶜ = 0 ∧
      ∀ l : L, MeasurePreserving (fun y : G ⧸ Γ => l • y) ν ν :=
  Ratner.ratner_measure_classification ρ hρ Γ U hU ν hν

omit [ConnectedSpace U] hU in
example (u : ℝ → G) (hu : Continuous u) (hu0 : u 0 = 1)
    (humul : ∀ s t, u (s + t) = u s * u t)
    (hunip : ∀ t, IsNilpotent ((ρ (u t) : Matrix (Fin d) (Fin d) ℝ) - 1))
    (x : G ⧸ Γ) :
    ∃ L : Subgroup G, IsClosed (L : Set G) ∧ ConnectedSpace L ∧
      (∀ t, u t ∈ L) ∧ IsClosed (Set.range (fun l : L => l • x)) ∧
      closure (Set.range (fun t : ℝ => u t • x)) = Set.range (fun l : L => l • x) ∧
      ∃ ν : Measure (G ⧸ Γ), IsProbabilityMeasure ν ∧
        ν (Set.range (fun l : L => l • x))ᶜ = 0 ∧
        (∀ l : L, MeasurePreserving (fun y : G ⧸ Γ => l • y) ν ν) ∧
        ∀ f : G ⧸ Γ → ℝ, Continuous f → HasCompactSupport f →
          Filter.Tendsto (fun T : ℝ => (∫ t in (0 : ℝ)..T, f (u t • x)) / T)
            Filter.atTop (nhds (∫ y, f y ∂ν)) :=
  Ratner.ratner_equidistribution ρ hρ Γ μ hμ u hu hu0 humul hunip x

end Ratner

#print axioms Ratner.ratner_orbit_closure
#print axioms Ratner.ratner_measure_classification
#print axioms Ratner.ratner_equidistribution
