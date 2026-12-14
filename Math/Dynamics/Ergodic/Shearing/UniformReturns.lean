module

public import Math.Dynamics.Ergodic.Action.MatchedLimit
public import Math.MeasureTheory.Doubling.Visits

/-!
# Uniform returns for shearing

The same set of initial points controls the component probabilities
and the frequency of visits at every scale.
-/

@[expose] public section

open MeasureTheory Set Filter TauCeti
open scoped ENNReal Pointwise Topology

namespace Ratner

variable {G X : Type*} [Group G] [TopologicalSpace G] [MulAction G X] [TopologicalSpace X]
  [MeasurableSpace X] [StandardBorelSpace X]

/-- Initial points in `Q` belong to a compact component domain. For each
positive error bound, a compact family of translates of the domain
contains all but that fraction of every orbit segment. -/
def UniformReturns (U : Subgroup G) [MeasurableSpace U] (μ : Measure X) [IsFiniteMeasure μ]
    (m : Measure U) (F : ℕ → Set U) (Q : Set X) : Prop :=
  ∃ C : Set X, ComponentDomain U μ C ∧ Q ⊆ C ∧ ∀ r : ℝ≥0∞, 0 < r → ∃ V : Set U,
    IsCompact V ∧ ∀ x ∈ Q, ∀ n, 0 < n →
      m (F n ∩ (· • x) ⁻¹' (V • C)ᶜ) ≤ r * m (F n)

variable [IsTopologicalGroup G] [T2Space G]
  [SecondCountableTopology G] [LocallyCompactSpace G]
  [BorelSpace X] [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X]
  [HasOuterApproxClosed X] [ContinuousSMul G X]
  {U : Subgroup G} [MeasurableSpace U] [BorelSpace U]
  {m : Measure U} [m.IsHaarMeasure] [m.IsMulRightInvariant]
  {F : ℕ → Set U} {D : ℝ≥0∞}

/-- The complement of the uniform set can have arbitrarily small measure. -/
theorem exists_uniformReturns (hU : IsClosed (U : Set G))
    (h : DoublingFamily m F D) (μ : Measure X) [IsFiniteMeasure μ] [SMulInvariantMeasure U X μ]
    {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ Q : Set X, UniformReturns U μ m F Q ∧ μ Qᶜ < ε := by
  have : SecondCountableTopology U := Topology.IsEmbedding.subtypeVal.secondCountableTopology
  have : LocallyCompactSpace U := hU.locallyCompactSpace
  obtain ⟨C, hc, hmc⟩ := exists_componentDomain hU μ (ENNReal.half_pos hε).ne'
  obtain ⟨Q, hq, hmq, hv⟩ := h.exists_uniform_visits μ hc.compact (ENNReal.half_pos hε).ne'
  refine ⟨Q, ⟨C, hc, hq, hv⟩, ?_⟩
  have hs : Qᶜ ⊆ Cᶜ ∪ (C \ Q) := by grind
  exact ((measure_mono hs).trans (measure_union_le _ _)).trans_lt
    ((ENNReal.add_lt_add hmc hmq).trans_eq (ENNReal.add_halves ε))

end Ratner
