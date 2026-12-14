module

public import Math.Dynamics.Ergodic.Horocycle.Quotient
public import Math.Dynamics.Ergodic.Horocycle.Faithful
public import Math.Dynamics.Ergodic.Horocycle.TraceTwo

/-!
# Ratner's three theorems for real SL₂

These are the statements of §4.2.4–6 of the Tau Ceti roadmap for real SL₂.
The representation can have any dimension. The generation condition
already implies connectedness of the acting subgroup.
-/

public section

open MeasureTheory Set Ratner.Horocycle
open scoped MatrixGroups Topology

namespace Ratner.SL2

local notation "G" => SL(2, ℝ)

variable {d : ℕ} (ρ : G →* Matrix.GeneralLinearGroup (Fin d) ℝ)
  (hρ : Topology.IsClosedEmbedding ρ)
  (Γ : Subgroup G) [DiscreteTopology Γ]
  [MeasurableSpace (G ⧸ Γ)] [BorelSpace (G ⧸ Γ)]
  (μ : Measure (G ⧸ Γ)) [IsProbabilityMeasure μ]
  (hμ : ∀ g : G, MeasurePreserving (fun x : G ⧸ Γ ↦ g • x) μ μ)
  (U : Subgroup G)
  (hU : U = Subgroup.closure {g : G | ∃ u : ℝ → G,
    Continuous u ∧ u 0 = 1 ∧ (∀ s t, u (s + t) = u s * u t) ∧
    (∀ t, u t ∈ U ∧ IsNilpotent ((ρ (u t) : Matrix (Fin d) (Fin d) ℝ) - 1)) ∧
    g ∈ range u})

include ρ hρ μ hμ hU

/-- Orbit closure for every starting point in the quotient. -/
theorem ratner_orbit_closure (x : G ⧸ Γ) :
    ∃ L : Subgroup G, U ≤ L ∧ IsClosed (L : Set G) ∧ ConnectedSpace L ∧
      closure (range (fun u : U ↦ u • x)) = range (fun l : L ↦ l • x) ∧
      ∃ ν : Measure (G ⧸ Γ), IsProbabilityMeasure ν ∧
        ν (range (fun l : L ↦ l • x))ᶜ = 0 ∧
        ∀ l : L, MeasurePreserving (fun y : G ⧸ Γ ↦ l • y) ν ν := by
  have : SMulInvariantMeasure G (G ⧸ Γ) μ :=
    ⟨fun g _ hs ↦ (hμ g).measure_preimage hs.nullMeasurableSet⟩
  have := discreteTopology_stabilizer_quotient Γ
  exact orbit_closure_of_trace_two (P := fun g ↦ IsNilpotent ((ρ g).val - 1)) μ hU
    (fun _ ↦ trace_two_of_unipotent_image hρ.continuous hρ.injective) x

/-- Measure classification for every ergodic invariant probability. -/
theorem ratner_measure_classification (ν : Measure (G ⧸ Γ)) [IsProbabilityMeasure ν]
    (hν : ErgodicSMul U (G ⧸ Γ) ν) :
    ∃ (L : Subgroup G) (x : G ⧸ Γ), U ≤ L ∧ IsClosed (L : Set G) ∧
      ConnectedSpace L ∧ IsClosed (range (fun l : L ↦ l • x)) ∧
      ν (range (fun l : L ↦ l • x))ᶜ = 0 ∧
      ∀ l : L, MeasurePreserving (fun y : G ⧸ Γ ↦ l • y) ν ν := by
  have : SMulInvariantMeasure G (G ⧸ Γ) μ :=
    ⟨fun g _ hs ↦ (hμ g).measure_preimage hs.nullMeasurableSet⟩
  exact classification_of_trace_two (P := fun g ↦ IsNilpotent ((ρ g).val - 1)) μ hU
    (fun _ ↦ trace_two_of_unipotent_image hρ.continuous hρ.injective)

omit hU in
/-- Equidistribution of every trajectory of a one-parameter unipotent flow. -/
theorem ratner_equidistribution (u : ℝ → G) (hu : Continuous u) (hu0 : u 0 = 1)
    (humul : ∀ s t, u (s + t) = u s * u t)
    (hunip : ∀ t, IsNilpotent ((ρ (u t) : Matrix (Fin d) (Fin d) ℝ) - 1))
    (x : G ⧸ Γ) :
    ∃ L : Subgroup G, IsClosed (L : Set G) ∧ ConnectedSpace L ∧
      (∀ t, u t ∈ L) ∧ IsClosed (range (fun l : L ↦ l • x)) ∧
      closure (range (fun t : ℝ ↦ u t • x)) = range (fun l : L ↦ l • x) ∧
      ∃ ν : Measure (G ⧸ Γ), IsProbabilityMeasure ν ∧
        ν (range (fun l : L ↦ l • x))ᶜ = 0 ∧
        (∀ l : L, MeasurePreserving (fun y : G ⧸ Γ ↦ l • y) ν ν) ∧
        ∀ f : G ⧸ Γ → ℝ, Continuous f → HasCompactSupport f →
          Filter.Tendsto (fun T : ℝ ↦ (∫ t in (0 : ℝ)..T, f (u t • x)) / T)
            Filter.atTop (𝓝 (∫ y, f y ∂ν)) := by
  have : SMulInvariantMeasure G (G ⧸ Γ) μ :=
    ⟨fun g _ hs ↦ (hμ g).measure_preimage hs.nullMeasurableSet⟩
  have := discreteTopology_stabilizer_quotient Γ
  exact equidistribution_of_trace_two μ hu hu0 humul
    (trace_two_of_unipotent_image hρ.continuous hρ.injective hu hu0 humul hunip) x

end Ratner.SL2
