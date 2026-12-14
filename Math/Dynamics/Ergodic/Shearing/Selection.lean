module

public import Math.Dynamics.Ergodic.Shearing.Slice
public import Math.Dynamics.Ergodic.Shearing.TestLimits
public import Math.Dynamics.Ergodic.Shearing.Descent
import Mathlib.Topology.Algebra.Group.ClosedSubgroup
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.Topology.Metrizable.Urysohn
import Math.Topology.Algebra.Group.DiscreteStabilizer

/-!
# Choosing a split symmetry of an ergodic probability

An orbit of the normalizer can already give homogeneity. Otherwise
use the transverse returns, the polynomial arc and the split tests.
The selected element normalizes the unipotent group and its contraction
groups cannot both preserve the probability.
-/

public section

open Matrix Set MeasureTheory Filter Topology TauCeti MulAction
open scoped ENNReal Pointwise Matrix.Norms.Operator

namespace Ratner

variable {G X : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
  [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X] [StandardBorelSpace X]
  [HasOuterApproxClosed X] [MulAction G X] [ContinuousSMul G X]
  {μ : Measure X} [IsProbabilityMeasure μ] {U : Subgroup G}

section

variable [SecondCountableTopology G] [LocallyCompactSpace G]
  [MeasurableSpace U] [BorelSpace U] {m : Measure U} [m.IsHaarMeasure]
  [m.IsMulRightInvariant] {F : ℕ → Set U} {D : ℝ≥0∞}

/-- A compact set with uniform returns can satisfy any additional
almost sure property. -/
theorem exists_compact_uniformReturns_of_ae (hU : IsClosed (U : Set G))
    (h : DoublingFamily m F D) [SMulInvariantMeasure U X μ] {p : X → Prop}
    (hp : ∀ᵐ x ∂μ, p x) {ε : ℝ≥0∞} (he : ε ≠ 0) :
    ∃ Q : Set X, IsCompact Q ∧ UniformReturns U μ m F Q ∧ μ Qᶜ < ε ∧ ∀ x ∈ Q, p x := by
  obtain ⟨A, ⟨C, hc, ha, hr⟩, hh⟩ := exists_uniformReturns hU h μ he
  let T := {x ∈ A | p x}
  have heq : T =ᵐ[μ] A := hp.mono fun x hx ↦ and_iff_left hx
  have he' : μ Tᶜ < ε := by rwa [measure_congr heq.compl]
  obtain ⟨V, hv, ho, hm⟩ := Tᶜ.exists_isOpen_lt_of_lt ε he'
  have ht : Vᶜ ⊆ T := compl_subset_comm.mp hv
  have hv' : Vᶜ ⊆ A := ht.trans fun _ h ↦ h.1
  refine ⟨Vᶜ, hc.compact.of_isClosed_subset ho.isClosed_compl (hv'.trans ha),
    ⟨C, hc, hv'.trans ha, ?_⟩, by rwa [compl_compl], fun _ hx ↦ (ht hx).2⟩
  intro r h
  obtain ⟨B, hb, hB⟩ := hr r h
  exact ⟨B, hb, fun x hx ↦ hB x (hv' hx)⟩

end

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {ρ : G →* GeneralLinearGroup ι ℝ}
  (hρ : IsClosedEmbedding ρ) (hv : MaximalUnipotent ρ (μ.smulStabilizer G) U)
  [ErgodicSMul U X μ]

include hρ hv

private theorem exists_arc_in_slice {x : X} (hfull : μ (orbit G x)ᶜ = 0)
    {N : Subgroup G} [N.Normal] [SMulInvariantMeasure N X μ] (hn : IsClosed (N : Set G))
    (hz : ∀ y, μ (orbit (Subgroup.normalizer (↑(N ⊔ U) : Set G)) y) = 0)
    {J : Type*} [Finite J] (q : G → J → ℝ) (hqc : Continuous q)
    (hsep : ∀ x y, q x = q y ↔ x⁻¹ * y ∈ U) (hp : PolynomialWordPaths U q) :
    ∃ a : ℕ → G, Tendsto a atTop (𝓝 1) ∧ (∀ i, ρ (a i) ∈ radicalSlice ρ.range (N.map ρ)) ∧
      PolynomialSymmetries U (μ.smulStabilizer G) a q := by
  have := secondCountableTopology_of_closed_linear hρ
  have := locallyCompactSpace_of_closed_linear hρ
  have := hv.connected
  have : SecondCountableTopology U := Topology.IsEmbedding.subtypeVal.secondCountableTopology
  have : LocallyCompactSpace U := hv.closed.locallyCompactSpace
  let : MeasurableSpace U := borel U
  have : BorelSpace U := ⟨rfl⟩
  let m : Measure U := Measure.haar
  obtain ⟨C, hc, hc1⟩ := exists_compact_mem_nhds (1 : U)
  let B := C ∪ C⁻¹
  have hb : IsCompact B := hc.union hc.inv
  have hb1 : B ∈ 𝓝 1 := mem_of_superset hc1 subset_union_left
  have hs : B⁻¹ = B := by ext; simp [B, Set.mem_inv, or_comm]
  obtain ⟨D, hd⟩ := exists_doublingFamily_pow_of_unipotent hρ hv.closed hv.unipotent m hb hb1 hs
  have := isMulRightInvariant_of_unipotent hρ hv.closed hv.unipotent m
  obtain ⟨ε, he, hr⟩ := exists_slice_returns hρ hn hfull hz
  have hκ := ErgodicSMul.ae_actionComponentKernel_eq (M := U) (μ := μ) inferInstance
  obtain ⟨Q, hc, hQ, hm, he'⟩ := exists_compact_uniformReturns_of_ae hv.closed hd hκ he.ne'
  obtain ⟨g, a, hg, ha⟩ := hr Q hc.measurableSet hm
  obtain ⟨z, hz, φ, hφ, ht⟩ := hc.tendsto_subseq (x := a) (fun i ↦ (ha i).2.2.1)
  have hμ := he' z hz
  have : SMulInvariantMeasure U X (actionComponentKernel U μ z) :=
    hμ.symm ▸ (inferInstance : SMulInvariantMeasure U X μ)
  have heq := hQ.polynomialSymmetries hρ hv.closed hv.unipotent hb hb1 hqc hsep hp
    (hg.comp hφ.tendsto_atTop) (fun i ↦ (ha (φ i)).2.1) ht
    (.of_forall fun i ↦ (ha (φ i)).2.2)
  rw [hμ] at heq
  exact ⟨_, hg.comp hφ.tendsto_atTop, fun i ↦ (ha (φ i)).1, heq⟩

open Ratner.Opposite

/-- A split symmetry with the determinant estimates of MT94, §6.3,
and the condition on the normal subgroup from §8.2. -/
structure SplitSymmetry (ρ : G →* GeneralLinearGroup ι ℝ) (U L : Subgroup G) (s : G) : Prop where
  mem : s ∈ L
  normalizes : s ∈ Subgroup.normalizer (U : Set G)
  split : ∃ (b : Module.Basis ι ℝ (ι → ℝ)) (r : ι → ℝ),
    (∀ i, 0 < r i) ∧ ∀ i, (ρ s).val *ᵥ b i = r i • b i
  noncentral : ¬∀ u ∈ U, Commute s u
  det_lower : ∀ {D : Submodule ℝ (Matrix ι ι ℝ)},
    (∀ u ∈ U.map ρ, ∀ v ∈ D, conjLinear u v ∈ D) →
    ∀ hs : ∀ v ∈ D, conjLinear (ρ s) v ∈ D, 1 ≤ LinearMap.det ((conjLinear (ρ s)).restrict hs)
  det_ambient : LinearMap.det ((conjLinear (ρ s)).restrict (ambientSpace_invariant ρ s)) = 1
  kernel : ¬splitKernel s ≤ L

variable [ConnectedSpace G] [IsPretransitive G X]

/-- If an ergodic probability for a maximal unipotent subgroup is
not homogeneous, it has a split symmetry with the required bounds. -/
theorem homogeneous_or_splitSymmetry (x : X) [DiscreteTopology (stabilizer G x)] :
    μ.HasClosedHomogeneousOrbit U ∨ ∃ s : G, SplitSymmetry ρ U (μ.smulStabilizer G) s := by
  have := secondCountableTopology_of_closed_linear hρ
  have := locallyCompactSpace_of_closed_linear hρ
  have := hv.connected
  let L := μ.smulStabilizer G
  let N := L.normalCore
  have hi {P : Subgroup G} (hp : P ≤ L) : SMulInvariantMeasure P X μ := by
    refine ⟨fun p _ ha ↦ ?_⟩
    have hm : MeasurePreserving (p.val • ·) μ μ := hp p.property
    exact hm.measure_preimage ha.nullMeasurableSet
  have hL := μ.isClosed_smulStabilizer G
  by_cases h : ∃ y, μ (orbit (Subgroup.normalizer (↑(N ⊔ U) : Set G)) y) ≠ 0
  · obtain ⟨y, hy⟩ := h
    have := discreteTopology_stabilizer_of_isPretransitive (G := G) x y
    have := hi (P := N ⊔ U) (sup_le L.normalCore_le hv.le)
    exact Or.inl (hasClosedHomogeneousOrbit_of_normalizer_orbit hρ le_sup_right hy)
  push Not at h
  have := hi (P := N) L.normalCore_le
  have hv' := hv.map hρ
  have := hv'.connected
  have ha := algebraicSet_of_closed_unipotent (ρ := MonoidHom.id _) IsClosedEmbedding.id
    hv'.closed hv'.unipotent
  obtain ⟨k, ⟨T⟩⟩ := exists_invariantTests ha hv'.unipotent (testDegree ι)
  obtain ⟨a, hat, haw, har⟩ := exists_arc_in_slice hρ hv (x := x) (by simp [orbit_eq_univ])
    (L.normalCore_isClosed hL) h (T.q ∘ ρ) ((T.continuous continuous_id).comp hρ.continuous)
    (T.comp_eq_iff hρ.injective) (T.comp_paths hv.unipotent)
  let W := U.map ρ ⊔ radicalSlice ρ.range (N.map ρ)
  have hu : U.map ρ ≤ W.topologicalClosure := le_sup_left.trans W.le_topologicalClosure
  obtain ⟨g, s, ht⟩ := har.exists_split T hρ hL hv W.isClosed_topologicalClosure hu hat
    (fun i ↦ W.le_topologicalClosure ((le_sup_right : _ ≤ W) (haw i)))
  obtain ⟨s, ⟨hs, hn⟩, rfl⟩ := ht.mem.1
  have huf := Subgroup.map_le_range ρ U
  have hf := le_trans (inf_le_left (b := W.topologicalClosure))
    (Subgroup.map_le_range ρ (L ⊓ Subgroup.normalizer (U : Set G)))
  refine Or.inr ⟨s, hs, hn, ht.split, ?_, fun hD ↦ ht.det_adjoint_ge_one hv'.unipotent hD,
    ?_, ht.not_splitKernel_le_of_radicalSlice hρ hL hv.unipotent⟩
  · intro hc
    apply ht.not_central hv'.unipotent huf hf
    rintro _ ⟨u, hu, rfl⟩
    exact (hc u hu).map ρ
  · exact ht.det_adjoint_eq_one (D := ambientSpace ρ) hv'.unipotent huf hf
      (fun u hu _ hv ↦ Subgroup.conj_mem_linearLieSubalgebra hu hv)

end Ratner
