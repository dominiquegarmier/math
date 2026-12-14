module

public import Math.Dynamics.Ergodic.Opposite.StepTwoCriterion
public import Math.Dynamics.Ergodic.Linearization.Adjustments

/-!
# MT94, §10.5, Step 2

Invariance under the opposite subgroup lets us take transverse returns
outside the algebraic obstruction. Rescaling these returns would violate
the compact return condition. Hence all strictly contracting directions
of the ambient Lie algebra belong to the restricted core.
-/

public section

open Set Filter MeasureTheory Matrix MulAction Ratner.LeafEntropy
open scoped ENNReal Topology Matrix.Norms.Operator

namespace Ratner.Opposite

variable {G X ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  [FirstCountableTopology G] [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
  [T2Space X] [MulAction G X]
  {ρ : G →* GeneralLinearGroup ι ℝ} {s : G} {P : Subgroup G}
  (C : DiagonalAction (conjLinear (ρ s)) κ) (hρ : Topology.IsClosedEmbedding ρ)
  [SecondCountableTopology X] [ContinuousSMul G X] [IsPretransitive G X] [ConnectedSpace P]
  (hc : IsClosed (P : Set G)) (hn : s ∈ Subgroup.normalizer (P : Set G))
  (μ : Measure X) [IsProbabilityMeasure μ] (x : X)
  (hmin : MinimalSupport (matrixCoordinates ρ) x μ univ)

include hρ hc hn hmin

/-- The restricted core contains the negative weight space of the ambient Lie algebra. -/
theorem negative_le_restrictedSpace (hm : SMulInvariantMeasure (restrictedGroup C P) X μ)
    (h : ∀ ε : ℝ≥0∞, 0 < ε → ∃ Q : Set X, IsCompact Q ∧ μ Qᶜ < ε ∧
      ∀ {g : ℕ → G} {j : ℕ → ℕ} {w : G}, Tendsto g atTop (𝓝 1) → Tendsto j atTop atTop →
        Tendsto (fun i ↦ (s ^ j i)⁻¹ * g i * s ^ j i) atTop (𝓝 w) →
        w ∈ contractingSubgroup s → (∀ i, ∃ x ∈ Q, g i • x ∈ Q) → w ∈ restrictedGroup C P) :
    ∀ y ∈ ambientSpace ρ, Tendsto (fun n ↦ (conjLinear (ρ s))^[n] y) atTop (𝓝 0) →
      y ∈ restrictedSpace C P := by
  obtain ⟨π, hπ, he⟩ := exists_tangent_retraction C (mem_normalizer_restrictedGroup C hn)
  have hN := isClosed_restrictedGroup C hρ P
  have ht := eventually_eq_one_of_transverse hρ hN π hπ
  have ha := exists_adjusted_returns hρ hN π hπ μ x hmin
  exact negative_le_of_coreTests_eq_univ C hρ hc hn
    (coreTests_eq_univ_of_adjustment C hρ hn μ π he ht ha h)

end Ratner.Opposite
