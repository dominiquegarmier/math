module

public import Math.Dynamics.Ergodic.LeafEntropy.ContractingGroup
public import Math.Dynamics.Ergodic.LeafEntropy.StableEntropy

/-!
# Contracting leaf actions of one group element

Let `s` preserve the probability. For each normalized contracting subgroup
the inverse of `s` gives the expanding action. In split coordinates the
full contracting subgroup is closed, so the return-box theorem applies.
-/

@[expose] public section

open MeasureTheory MulAction Set Filter TauCeti.ContinuousAut
open scoped Topology ENNReal

namespace Ratner.LeafEntropy

variable {G X : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace X] [MulAction G X] [MeasurableConstSMul G X]
  {μ : Measure X} {s : G} {H W : Subgroup G}

omit [TopologicalSpace G] [IsTopologicalGroup G] in
theorem smul_symm (s : G) : (MeasurableEquiv.smul (α := X) s).symm = MeasurableEquiv.smul s⁻¹ := by
  ext x
  rfl

omit [IsTopologicalGroup G] [MeasurableConstSMul G X] [MeasurableSpace X] in
theorem isClosedEmbedding_inclusion (h : H ≤ W) (hc : IsClosed (H : Set G)) :
    Topology.IsClosedEmbedding (Subgroup.inclusion h) :=
  Topology.IsClosedEmbedding.of_comp (g := fun w : W ↦ (w : G))
    Topology.IsEmbedding.subtypeVal (Topology.IsClosedEmbedding.subtypeVal hc)

/-- The expanding map on any normalized contracting subgroup is
multiplication by the inverse element. -/
noncomputable def subgroupAction (hs : MeasurePreserving (s • ·) μ μ)
    (hn : s ∈ Subgroup.normalizer (H : Set G)) (h : H ≤ contractingSubgroup s) :
    ExpandingAction μ H where
  T := (MeasurableEquiv.smul s).symm
  D := (H.normalizerConj ⟨s, hn⟩).symm
  preserving := MeasurePreserving.symm _ hs
  contracting v := by
    rw [Topology.IsEmbedding.subtypeVal.tendsto_nhds_iff]
    simp only [ContinuousMulEquiv.symm_symm, Function.comp_def, iterate_normalizerConj,
      Subgroup.coe_one]
    exact h v.property
  equivariant v x := by
    rw [smul_symm, MeasurableEquiv.smul_apply, Subgroup.smul_def,
      Subgroup.smul_def, Subgroup.coe_normalizerConj_symm_apply, Subgroup.coe_inv]
    simp [mul_smul]

/-- The action of the full contracting subgroup of `s`. -/
noncomputable abbrev fullAction (hs : MeasurePreserving (s • ·) μ μ) :
    ExpandingAction μ (contractingSubgroup s) :=
  subgroupAction hs (mem_normalizer_contractingSubgroup s) le_rfl

/-- The full contracting orbits correspond to conjugation by `s`. -/
noncomputable def ambientAction (hs : MeasurePreserving (s • ·) μ μ)
    (hc : IsClosed (contractingSubgroup s : Set G)) :
    FullStableAction (fullAction hs) G where
  D := conj s
  ι := (contractingSubgroup s).subtype
  closed := Topology.IsClosedEmbedding.subtypeVal hc
  action _ _ := rfl
  commute v := by
    change conj s (v : G) =
      (((contractingSubgroup s).normalizerConj ⟨s, mem_normalizer_contractingSubgroup s⟩) v : G)
    rw [conj_apply, Subgroup.coe_normalizerConj_apply, Subgroup.coe_inv]
  full g h := ⟨⟨g, h⟩, rfl⟩
  equivariant g x := by
    change s • (g • x) = conj s g • s • x
    simp [conj_apply, mul_smul]

variable [MeasurableSpace G] [BorelSpace G] [LocallyCompactSpace G]

/-- The Haar factor of conjugation by `s⁻¹` on a closed normalized subgroup. -/
noncomputable def expansionFactor (s : G) (H : Subgroup G)
    (hn : s ∈ Subgroup.normalizer (H : Set G)) (hc : IsClosed (H : Set G)) : ℝ≥0∞ := by
  have := hc.locallyCompactSpace
  exact (mulEquivHaarChar (H.normalizerConj ⟨s, hn⟩).symm : ℝ≥0∞)

/-- The expansion factor in the leaf entropy calculation is the Haar
factor of the inverse conjugation on the subgroup. -/
theorem subgroupAction_factor (hs : MeasurePreserving (s • ·) μ μ)
    (hn : s ∈ Subgroup.normalizer (H : Set G)) (h : H ≤ contractingSubgroup s)
    (hc : IsClosed (H : Set G)) :
    let _ := hc.locallyCompactSpace
    (subgroupAction hs hn h).factor = expansionFactor s H hn hc := by
  rfl

end Ratner.LeafEntropy
