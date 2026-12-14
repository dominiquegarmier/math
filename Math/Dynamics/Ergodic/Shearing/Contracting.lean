module

public import Math.Dynamics.Ergodic.Opposite.ComponentExpansion
public import Math.Dynamics.Ergodic.Shearing.DilationEscape
public import Math.Dynamics.Ergodic.Shearing.Selection
import Math.Dynamics.Ergodic.Shearing.ContractingUnipotent
import Math.Topology.Algebra.Group.LinearComponents

/-!
# Contracting limits of returns to compact sets

This proves the return condition in MT94, §8.3. A contracting limit
outside the opposite group gives a nontrivial expanding coset by shearing.
The component measure would then have an extra expanding symmetry.
-/

public section

open Set Filter MeasureTheory Matrix TauCeti Ratner.LeafEntropy Ratner.Shearing
open scoped Pointwise Topology ENNReal Matrix.Norms.Operator

namespace Ratner.Opposite

variable {G X ι κ : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [SecondCountableTopology G] [LocallyCompactSpace G]
  [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X] [StandardBorelSpace X] [HasOuterApproxClosed X]
  [MulAction G X] [ContinuousSMul G X] {μ : Measure X} [IsProbabilityMeasure μ]
  [Fintype ι] [DecidableEq ι] [Fintype κ]
  {ρ : G →* GeneralLinearGroup ι ℝ} {s : G} {P : Subgroup G}
  (C : DiagonalAction (conjLinear (ρ s)) κ) (hρ : Topology.IsClosedEmbedding ρ)
  (hc : IsClosed (P : Set G)) (hn : s ∈ Subgroup.normalizer (P : Set G))
  (hp : P ≤ contractingSubgroup s⁻¹)

include hρ hc hn hp

/-- Arbitrarily large compact sets constrain the limits of rescaled
displacements to the opposite subgroup. -/
theorem exists_compact_contracting_returns [ConnectedSpace P] [SMulInvariantMeasure P X μ]
    (hae : ∀ᵐ x ∂μ, expandingStabilizer s (actionComponentKernel P μ x) = P) :
    ∀ ε : ℝ≥0∞, 0 < ε → ∃ Q : Set X, IsCompact Q ∧ μ Qᶜ < ε ∧
      ∀ {g : ℕ → G} {j : ℕ → ℕ} {w : G}, Tendsto g atTop (𝓝 1) → Tendsto j atTop atTop →
        Tendsto (fun i ↦ (s ^ j i)⁻¹ * g i * s ^ j i) atTop (𝓝 w) →
        w ∈ contractingSubgroup s → (∀ i, ∃ x ∈ Q, g i • x ∈ Q) → w ∈ restrictedGroup C P := by
  have : SecondCountableTopology P := Topology.IsEmbedding.subtypeVal.secondCountableTopology
  have : LocallyCompactSpace P := hc.locallyCompactSpace
  have := locallyPathConnectedSpace_of_closed_linear hρ hc
  let : MeasurableSpace P := borel P
  have : BorelSpace P := ⟨rfl⟩
  let m : Measure P := Measure.haar
  have hu (p) (h : p ∈ P) := isNilpotent_of_contracting hρ.continuous (hp h)
  have := isMulRightInvariant_of_unipotent hρ hc hu m
  have ha := algebraicSet_of_closed_unipotent hρ hc hu
  obtain ⟨J, q, hq, -, hs, he⟩ := exists_coset_coordinates hu hρ.continuous ha
  obtain ⟨k, ⟨A⟩⟩ := exists_cosetSamples hρ.continuous (p := Subtype.val) he P
  obtain ⟨B, hb, hx⟩ := DilationBase.exists_base (tends_of_expanding hn hp)
    (finite_range A.x).isCompact
  have hd := hb.doubling m
  intro ε hε
  obtain ⟨Q, hQ, hr, hm, hκ⟩ := exists_compact_uniformReturns_of_ae hc hd hae hε.ne'
  refine ⟨Q, hQ, hm, ?_⟩
  intro g j w hg hj hgj hw hret
  by_contra hout
  choose a haQ hag using hret
  obtain ⟨x, hxQ, ψ, hψ, hx'⟩ := hQ.tendsto_subseq haQ
  have hψ' := hψ.tendsto_atTop
  have hfix (b : G) (h : ∀ u : P, q (u.val * b) = q b) :=
    mem_normalizer_of_fixed_coset ha (algebraicTranslations_matrixCoordinates ρ) hs h
  obtain ⟨W, hcW, hw1⟩ := exists_compact_mem_nhds (1 : G)
  obtain ⟨φ, hφ, b, hbp, hne, hl⟩ := exists_expanding_limit C hρ hc hn hp m A hb hx hq hs hfix
    hcW hw1 (hg.comp hψ') (hj.comp hψ') (hgj.comp hψ') hw hout
  have hφ' := hφ.tendsto_atTop
  obtain ⟨b', -, hsym, heq⟩ := hl.exists_symmetry hc
    (fun n h ↦ (hd.compact n h).measurableSet) hr hq ((hg.comp hψ').comp hφ')
    (hx'.comp hφ') (.of_forall fun i ↦ ⟨haQ (ψ (φ i)), hag (ψ (φ i))⟩)
  have hdiff := (hs b b').mp heq.symm
  have hb' : b' ∈ contractingSubgroup s⁻¹ := by
    simpa using mul_mem hbp (hp hdiff)
  have hmem : b' ∈ P := (hκ x hxQ) ▸
    (show b' ∈ expandingStabilizer s (actionComponentKernel P μ x) from ⟨hsym, hb'⟩)
  exact hne (heq.symm.trans ((hs 1 b').mpr (by simpa using hmem)).symm)

end Ratner.Opposite
