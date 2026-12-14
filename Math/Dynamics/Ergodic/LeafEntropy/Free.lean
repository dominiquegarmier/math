module

public import Math.Dynamics.Ergodic.LeafEntropy.Expansion
public import Math.Dynamics.Ergodic.Action.ThickPart
import Mathlib.Dynamics.Ergodic.Conservative

/-!
# Freeness on contracting leaves

At a point with discrete stabilizer, some neighborhood of the identity
contains no nontrivial element of that stabilizer. Almost every such point
returns infinitely often to the set of points with the same neighborhood.
Contraction sends each stabilizer element into the neighborhood at a return.
-/

public section

open MeasureTheory Set Filter TopologicalSpace MulAction
open scoped Topology

namespace Ratner.LeafEntropy

variable {X V : Type*} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
  [SecondCountableTopology X] [MeasurableSpace X] [OpensMeasurableSpace X]
  [Group V] [TopologicalSpace V] [T2Space V] [LocallyCompactSpace V]
  [SecondCountableTopology V] [MulAction V X] [ContinuousSMul V X]

/-- For a continuous action, the points with a nonidentity stabilizer element
in a prescribed open set form a Borel set. Transitivity is unnecessary. -/
theorem measurableSet_thinPart {U : Set V} (hU : IsOpen U) :
    MeasurableSet (thinPart X U) := by
  let E : Set (X × V) := {p | p.2 ∈ U ∧ p.2 ≠ 1} ∩ {p | p.2 • p.1 = p.1}
  have ho : IsOpen {p : X × V | p.2 ∈ U ∧ p.2 ≠ 1} :=
    (hU.preimage continuous_snd).inter (isOpen_ne_fun continuous_snd continuous_const)
  have hc : IsClosed {p : X × V | p.2 • p.1 = p.1} :=
    isClosed_eq (continuous_snd.smul continuous_fst) continuous_fst
  have he : IsLocallyClosed E := ho.isLocallyClosed.inter hc.isLocallyClosed
  have := he.locallyCompactSpace
  have hs : IsSigmaCompact E := isSigmaCompact_iff_sigmaCompactSpace.mpr inferInstance
  have hproj : thinPart X U = Prod.fst '' E := by
    ext x
    constructor
    · rintro ⟨v, hv, hne, hfix⟩
      exact ⟨(x, v), ⟨⟨hv, hne⟩, hfix⟩, rfl⟩
    · rintro ⟨⟨x, v⟩, ⟨⟨hv, hne⟩, hfix⟩, rfl⟩
      exact ⟨v, hv, hne, hfix⟩
  obtain ⟨K, hK, hk⟩ := hs.image continuous_fst
  rw [hproj, ← hk]
  exact MeasurableSet.iUnion fun n ↦ (hK n).isClosed.measurableSet

variable {μ : Measure X} [IsFiniteMeasure μ] (A : ExpandingAction μ V)

include A in
/-- An expanding action with discrete stabilizers has almost surely free leaves. -/
theorem ExpandingAction.ae_free
    [∀ x : X, DiscreteTopology (stabilizer V x)] :
    ∀ᵐ x ∂μ, Function.Injective (fun v : V ↦ v • x) := by
  have hret : ∀ᵐ x ∂μ, ∀ U ∈ countableBasis V, x ∈ (thinPart X U)ᶜ →
      ∃ᶠ n in atTop, A.T.symm^[n] x ∈ (thinPart X U)ᶜ := by
    rw [ae_ball_iff (countable_countableBasis V)]
    intro U hU
    have hm : MeasurableSet (thinPart X U) :=
      measurableSet_thinPart (isOpen_of_mem_countableBasis hU)
    exact A.preserving_symm.conservative.ae_mem_imp_frequently_image_mem
      hm.compl.nullMeasurableSet
  filter_upwards [hret] with x hx
  have hdisc : IsDiscrete (stabilizer V x : Set V) :=
    isDiscrete_iff_discreteTopology.mpr inferInstance
  obtain ⟨U, ⟨hU, h1⟩, hu⟩ :=
    (isBasis_countableBasis V).nhds_hasBasis.exists_inter_eq_singleton_of_mem_discrete
      hdisc (show (1 : V) ∈ (stabilizer V x : Set V) from (stabilizer V x).one_mem)
  have hthick : x ∈ (thinPart X U)ᶜ := by
    rintro ⟨v, hv, hne, hfix⟩
    have hm : v ∈ U ∩ (stabilizer V x : Set V) := ⟨hv, hfix⟩
    rw [hu] at hm
    exact hne hm
  intro v w heq
  let g := w⁻¹ * v
  have hfix : g • x = x := by
    change v • x = w • x at heq
    unfold g
    rw [mul_smul, heq, inv_smul_smul]
  have hev : ∀ᶠ n in atTop, A.D.symm^[n] g ∈ U :=
    A.contracting g ((isOpen_of_mem_countableBasis hU).mem_nhds h1)
  obtain ⟨n, hn, hgn⟩ := ((hx U hU hthick).and_eventually hev).exists
  have hgn1 : A.D.symm^[n] g = 1 := by
    by_contra hne
    exact hn ⟨_, hgn, hne, by rw [← A.equivariant_symm_iterate, hfix]⟩
  have hg : g = 1 := A.D.symm.injective.iterate n
    (hgn1.trans (Function.iterate_fixed (map_one A.D.symm) n).symm)
  exact (inv_mul_eq_one.mp hg).symm

end Ratner.LeafEntropy
