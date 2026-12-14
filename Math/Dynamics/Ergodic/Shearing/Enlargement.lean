module

public import Math.Dynamics.Ergodic.Shearing.Symmetries
public import Math.Dynamics.Ergodic.Normal.Normalizer
import Math.Dynamics.Ergodic.Action.LocalLift
import TauCeti.Topology.MetricSpace.Polish.LocallyCompact
import Mathlib.Topology.Metrizable.Urysohn
import Math.Topology.Algebra.Group.DiscreteStabilizer

/-!
# The choice between a homogeneous measure and additional symmetries

Take an ergodic probability for a closed connected unipotent group.
Either a normalizer orbit has positive measure, or transverse returns
give a nonconstant polynomial family of measure symmetries modulo the
acting subgroup. This argument works for any closed linear embedding.
-/

public section

open Filter MeasureTheory Set MulAction TauCeti
open scoped Pointwise Topology ENNReal

namespace Ratner

variable {G X : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MulAction G X] [MeasurableSpace X] {μ : Measure X}

section

variable [SecondCountableTopology G]

/-- If no orbit of `H` has positive measure, transverse returns are
available at a single point of any positive set. -/
theorem exists_transverse_returns {H : Subgroup G} {A : Set X} (x : X)
    (ha : μ (A ∩ orbit G x) ≠ 0) (hz : ∀ y, μ (orbit H y) = 0) :
    ∃ y ∈ A, ∃ g : ℕ → G, Tendsto g atTop (𝓝 1) ∧ ∀ i, g i ∉ H ∧ g i • y ∈ A := by
  let π : G → X := fun a ↦ a • x
  have hp : μ (π '' (π ⁻¹' A)) ≠ 0 := by
    apply mt (measure_mono_null _) ha
    rintro _ ⟨hy, u, rfl⟩
    exact ⟨u, hy, rfl⟩
  obtain ⟨a, ha, he⟩ := essentialLifts_nonempty π μ _ hp
  have h (V : Set G) (hv : V ∈ 𝓝 1) : ∃ b ∈ V, b ∉ H ∧ b • (a • x) ∈ A := by
    let W := (· * a⁻¹) ⁻¹' V
    have hw : W ∈ 𝓝 a := (continuous_mul_const a⁻¹).continuousAt (by simpa using hv)
    obtain ⟨y, ⟨u, ⟨hu, hv'⟩, rfl⟩, hy⟩ := ((frequently_ae_iff.mpr (he W hw)).and_eventually
      (measure_eq_zero_iff_ae_notMem.mp (hz (a • x)))).exists
    have h' : (u * a⁻¹) • (a • x) = π u := by rw [← mul_smul, inv_mul_cancel_right]
    exact ⟨u * a⁻¹, hv', fun h ↦ hy ⟨⟨_, h⟩, h'⟩, h' ▸ hu⟩
  obtain ⟨V, hv⟩ := (𝓝 (1 : G)).exists_antitone_basis
  choose g hg ht using fun n ↦ h (V n) (hv.mem n)
  exact ⟨a • x, ha, g, hv.tendsto hg, ht⟩

end

variable [T2Space G] [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
  [BorelSpace X] [ContinuousSMul G X] [IsProbabilityMeasure μ]
  {ι : Type*} [Fintype ι] [DecidableEq ι] {ρ : G →* Matrix.GeneralLinearGroup ι ℝ}
  {U : Subgroup G} [ConnectedSpace U] [ErgodicSMul U X μ]
  (hρ : Topology.IsClosedEmbedding ρ) (hU : IsClosed (U : Set G))
  (hn : ∀ u ∈ U, IsNilpotent ((ρ u).val - 1))

include hρ hU hn

/-- A single positive set suffices for all transverse sequences of
returns and all polynomial coordinate systems of the given type. -/
theorem exists_positive_set_for_shearing [SecondCountableTopology X] [StandardBorelSpace X]
    [HasOuterApproxClosed X] {J : Type*} [Finite J] :
    ∃ A : Set X, μ A ≠ 0 ∧ ∀ x ∈ A, ∀ g : ℕ → G, Tendsto g atTop (𝓝 1) →
      (∀ i, g i ∉ Subgroup.normalizer (U : Set G) ∧ g i • x ∈ A) →
      ∀ q : G → J → ℝ, Continuous q → (∀ a b : G, q a = q b ↔ a⁻¹ * b ∈ U) →
      PolynomialWordPaths U q → PolynomialSymmetries U (μ.smulStabilizer G) g q := by
  have := secondCountableTopology_of_closed_linear hρ
  have := locallyCompactSpace_of_closed_linear hρ
  have : SecondCountableTopology U := Topology.IsEmbedding.subtypeVal.secondCountableTopology
  have : LocallyCompactSpace U := hU.locallyCompactSpace
  let : MeasurableSpace U := borel U
  have : BorelSpace U := ⟨rfl⟩
  let m : Measure U := Measure.haar
  obtain ⟨C, hc, hc1⟩ := exists_compact_mem_nhds (1 : U)
  let B := C ∪ C⁻¹
  have hb : IsCompact B := hc.union hc.inv
  have hb1 : B ∈ 𝓝 1 := mem_of_superset hc1 subset_union_left
  have hs : B⁻¹ = B := by ext; simp [B, Set.mem_inv, or_comm]
  obtain ⟨D, hd⟩ := exists_doublingFamily_pow_of_unipotent hρ hU hn m hb hb1 hs
  have := isMulRightInvariant_of_unipotent hρ hU hn m
  obtain ⟨Q, hQ, hq⟩ := exists_uniformReturns hU hd μ one_ne_zero
  let A := {x ∈ Q | actionComponentKernel U μ x = μ}
  have hp : μ A ≠ 0 := by
    intro h
    have hem : ∀ᵐ x ∂μ, x ∈ Qᶜ := by
      filter_upwards [measure_eq_zero_iff_ae_notMem.mp h,
        ErgodicSMul.ae_actionComponentKernel_eq (M := U) inferInstance] with x hx he
      exact fun h' ↦ hx ⟨h', he⟩
    have hfull : Qᶜ =ᵐ[μ] univ := hem.mono fun _ hx ↦ iff_true_intro hx
    exact hq.ne ((measure_congr hfull).trans measure_univ)
  refine ⟨A, hp, fun x hx g hg he q hqc hsep hw ↦ ?_⟩
  have heq : actionComponentKernel U μ x = μ := hx.2
  have : SMulInvariantMeasure U X (actionComponentKernel U μ x) := heq.symm ▸
    (inferInstance : SMulInvariantMeasure U X μ)
  have h := hQ.polynomialSymmetries hρ hU hn hb hb1 hqc hsep hw hg
    (fun i ↦ (he i).1) (tendsto_const_nhds (x := x)) (.of_forall fun i ↦ ⟨hx.1, (he i).2.1⟩)
  rwa [heq] at h

variable [IsPretransitive G X]

/-- An ergodic measure in a linear homogeneous space with discrete
stabilizers is homogeneous or admits a polynomial family of additional
symmetries in the normalizer. -/
theorem homogeneous_or_polynomialSymmetries (x : X) [DiscreteTopology (stabilizer G x)]
    {J : Type*} [Finite J] (q : G → J → ℝ) (hq : Continuous q)
    (hs : ∀ a b : G, q a = q b ↔ a⁻¹ * b ∈ U) (hp : PolynomialWordPaths U q) :
    μ.HasClosedHomogeneousOrbit U ∨
      ∃ g : ℕ → G, Tendsto g atTop (𝓝 1) ∧ (∀ i, g i ∉ Subgroup.normalizer (U : Set G)) ∧
        PolynomialSymmetries U (μ.smulStabilizer G) g q := by
  have := secondCountableTopology_of_closed_linear hρ
  have := locallyCompactSpace_of_closed_linear hρ
  have := secondCountableTopology_of_isPretransitive G x
  have := TauCeti.polishSpace_of_weaklyLocallyCompactSpace X
  by_cases h : ∃ y : X, μ (orbit (Subgroup.normalizer (U : Set G)) y) ≠ 0
  · obtain ⟨y, hy⟩ := h
    have := discreteTopology_stabilizer_of_isPretransitive (G := G) x y
    exact Or.inl (hasClosedHomogeneousOrbit_of_normalizer_orbit hρ le_rfl hy)
  push Not at h
  obtain ⟨A, ha, he⟩ := exists_positive_set_for_shearing (μ := μ) (J := J) hρ hU hn
  obtain ⟨y, hy, g, hg, hh⟩ := exists_transverse_returns (A := A) x (by
    rwa [orbit_eq_univ, inter_univ]) h
  exact Or.inr ⟨g, hg, fun i ↦ (hh i).1, he y hy g hg hh q hq hs hp⟩

end Ratner
