module

public import Math.Dynamics.Ergodic.Opposite.TransverseLimit
public import Math.Dynamics.Ergodic.Opposite.AlgebraicObstruction

/-!
# Adjusted returns force the full contracting subgroup

Apply the first exit argument to a return sequence transverse to the
opposite subgroup and outside the algebraic obstruction. The compact
return condition puts the limit in the opposite subgroup. Transversality
excludes this. Hence the algebraic obstruction is the full group.
-/

public section

open Set Filter MeasureTheory Matrix Ratner.LeafEntropy
open scoped ENNReal Topology Matrix.Norms.Operator

namespace Ratner.Opposite

variable {G X ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  [FirstCountableTopology G] [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
  [T2Space X] [MulAction G X]
  {ρ : G →* GeneralLinearGroup ι ℝ} {s : G} {P : Subgroup G}
  (C : DiagonalAction (conjLinear (ρ s)) κ) (hρ : Topology.IsClosedEmbedding ρ)
  (hn : s ∈ Subgroup.normalizer (P : Set G)) (μ : Measure X)

include hn in
omit [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  [FirstCountableTopology G] in
theorem coreTests_mul_mem {g k : G} (hg : g ∈ coreTests C P) (hk : k ∈ restrictedGroup C P) :
    g * k ∈ coreTests C P :=
  mul_mem_determinantLimits (mem_spaceStabilizer_coreSpace C (map_mem_normalizer ρ hn)) hg hk.2

include hρ hn in
/-- The compact return condition and transverse returns force every core test. -/
theorem coreTests_eq_univ_of_adjustment
    (π : Matrix ι ι ℝ →ₗ[ℝ] linearTangent ρ (restrictedGroup C P))
    (he : ∀ x, (π (conjLinear (ρ s⁻¹) x) : Matrix ι ι ℝ) = conjLinear (ρ s⁻¹) (π x))
    (ht : ∀ᶠ a in 𝓝 (1 : G), a ∈ restrictedGroup C P → π ((ρ a).val - 1) = 0 → a = 1)
    (ha : ∃ ε : ℝ≥0∞, 0 < ε ∧ ∀ Q : Set X, MeasurableSet Q → μ Qᶜ < ε →
      ∀ S : Set G, AlgebraicSet (matrixCoordinates ρ) S → S ≠ univ →
      (∀ g ∈ S, ∀ n ∈ restrictedGroup C P, g * n ∈ S) →
      ∃ g : ℕ → G, Tendsto g atTop (𝓝 1) ∧ ∀ i, g i ∉ S ∧
        π ((ρ (g i)).val - 1) = 0 ∧ ∃ y ∈ Q, g i • y ∈ Q)
    (h : ∀ ε : ℝ≥0∞, 0 < ε → ∃ Q : Set X, IsCompact Q ∧ μ Qᶜ < ε ∧
      ∀ {g : ℕ → G} {j : ℕ → ℕ} {w : G}, Tendsto g atTop (𝓝 1) → Tendsto j atTop atTop →
        Tendsto (fun i ↦ (s ^ j i)⁻¹ * g i * s ^ j i) atTop (𝓝 w) →
        w ∈ contractingSubgroup s → (∀ i, ∃ x ∈ Q, g i • x ∈ Q) → w ∈ restrictedGroup C P) :
    coreTests C P = univ := by
  by_contra hn'
  obtain ⟨ε, hε, ha'⟩ := ha
  obtain ⟨Q, hQ, hsmall, hlim⟩ := h ε hε
  obtain ⟨g, hg, hgi⟩ := ha' Q hQ.measurableSet hsmall (coreTests C P)
    (algebraicSet_coreTests C P) hn' (fun _ hb _ hk ↦ coreTests_mul_mem C hn hb hk)
  have hneg (i : ℕ) : (ρ (g i)).val ∉ nonpositive C.inverse := fun hv ↦
    (hgi i).1 (mem_determinantLimits_of_nonnegative C hv)
  obtain ⟨φ, j, w, hφ, hj, hout, hw, hr⟩ :=
    exists_transverse_limit C hρ π he ht hg hneg (fun i ↦ (hgi i).2.1)
  exact hout (hlim (hg.comp hφ.tendsto_atTop) hj hr hw (fun i ↦ (hgi (φ i)).2.2))

end Ratner.Opposite
