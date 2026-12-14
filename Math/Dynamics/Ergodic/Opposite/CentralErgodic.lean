module

public import Math.Dynamics.Ergodic.Opposite.Generation
public import Math.Dynamics.Ergodic.Action.Mautner
import Math.Dynamics.Ergodic.HomogeneousMeasure
import TauCeti.MeasureTheory.Group.AEStabilizer

/-!
# Ergodicity of a split symmetry with the neutral subgroup

The neutral, expanding and contracting directions span the Lie algebra
of a connected subgroup normalized by a split symmetry. An event invariant
under the symmetry and the neutral subgroup is invariant under the other
two subgroups by the Mautner phenomenon. This proves the ergodicity
statement in MT94 §8.3.
-/

public section

open Set Filter MeasureTheory MulAction Ratner.LeafEntropy
open scoped Topology

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] TauCeti.normedAlgebraRatOfReal

namespace Ratner.Opposite

variable {E : Type*} [NormedRing E] [NormedAlgebra ℝ E] [FiniteDimensional ℝ E]
  {G ι : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [Fintype ι]
  {ρ : G →* Eˣ} {s : G} {U D : Subgroup G}
  (C : DiagonalAction (conjLinear (ρ s)) ι) (hρ : Topology.IsClosedEmbedding ρ)
  (hn : s ∈ Subgroup.normalizer (U : Set G)) (hU : IsClosed (U : Set G))

include C hρ hU in
private theorem mem_lie_of_contracting_in_subgroup (hle : U ⊓ contractingSubgroup s ≤ D)
    {x : E} (hx : x ∈ lieSpace ρ U)
    (ht : Tendsto (fun n ↦ (conjLinear (ρ s))^[n] x) atTop (𝓝 0)) :
    x ∈ lieSpace ρ D := by
  have ha : x ∈ ambientSpace ρ := Subgroup.linearLieSubalgebra_mono (Subgroup.map_le_range ρ U) hx
  apply Subgroup.linearLieSubalgebra_mono (Subgroup.map_mono hle (f := ρ))
  rw [Subgroup.map_inf U _ ρ hρ.injective, Subgroup.linearLieSubalgebra_inf
    (hρ.isClosedMap _ hU) (hρ.isClosedMap _ (isClosed_contractingSubgroup (C.splitCoordinates hρ)))]
  exact ⟨hx, (mem_lie_contractingSubgroup C hρ).mpr ⟨ha, ht⟩⟩

include hρ hU in
omit [IsTopologicalGroup G] in
private theorem mem_lie_of_fixed_in_subgroup (hd : IsClosed (D : Set G))
    (hle : U ⊓ Subgroup.centralizer {s} ≤ D) {x : E} (hx : x ∈ lieSpace ρ U)
    (he : conjLinear (ρ s) x = x) : x ∈ lieSpace ρ D := by
  have := FiniteDimensional.completeSpace ℝ E
  have hm : IsClosed (D.map ρ : Set Eˣ) := hρ.isClosedMap _ hd
  have hu : IsClosed (U.map ρ : Set Eˣ) := hρ.isClosedMap _ hU
  change x ∈ (D.map ρ).linearLieSubalgebra
  rw [Subgroup.mem_linearLieSubalgebra_iff hm, Subgroup.mem_linearLieAlgebra_iff]
  intro t
  obtain ⟨a, ha, he'⟩ := Subgroup.mem_map.mp (Subgroup.mem_linearLieAlgebra_iff.mp
    ((Subgroup.mem_linearLieSubalgebra_iff hu).mp hx) t)
  refine ⟨a, hle ⟨ha, Subgroup.mem_centralizer_singleton_iff.mpr ?_⟩, he'⟩
  apply Commute.of_map hρ.injective
  have h := semiconj_expUnit (ρ s) (t • x)
  rw [map_smul, he, ← he', TauCeti.ContinuousAut.conj_apply] at h
  exact eq_mul_inv_iff_mul_eq.mp h

variable [ConnectedSpace U]

include C hρ hn hU

/-- Inside a connected subgroup normalized by a split symmetry, the two
opposite contraction subgroups and the centralizer generate a dense subgroup. -/
theorem le_of_inf_opposites (hd : IsClosed (D : Set G))
    (hneg : U ⊓ contractingSubgroup s ≤ D) (hpos : U ⊓ contractingSubgroup s⁻¹ ≤ D)
    (hz : U ⊓ Subgroup.centralizer {s} ≤ D) : U ≤ D := by
  have hu : IsConnected (U : Set G) := isConnected_iff_connectedSpace.mpr inferInstance
  apply (Subgroup.map_le_map_iff_of_injective hρ.injective).mp
  apply Subgroup.le_of_linearLieSubalgebra_le (hρ.isClosedMap _ hU)
    (hu.image ρ hρ.continuous.continuousOn).isPreconnected (hρ.isClosedMap _ hd)
  change lieSpace ρ U ≤ lieSpace ρ D
  apply C.le_of_weight_vectors (conjLinear_mem_lieSpace ρ hn)
  intro r x hx hw
  rcases lt_trichotomy r 1 with hr | rfl | hr
  · apply mem_lie_of_contracting_in_subgroup C hρ hU hneg hx
    exact (C.tendsto_iff _).mpr fun i hi ↦ hw i (fun he ↦ hi (he.symm ▸ hr))
  · exact mem_lie_of_fixed_in_subgroup hρ hU hd hz hx (by simpa using apply_weight C hw)
  · have hi : conjLinear (ρ s) * conjLinear (ρ s⁻¹) = 1 := by
      rw [← map_mul, ← map_mul, mul_inv_cancel, map_one, map_one]
    apply mem_lie_of_contracting_in_subgroup C.inverse hρ hU hpos hx
    exact (C.tendsto_inv_iff hi _).mpr fun i hi ↦ hw i (fun he ↦ hi (he.symm ▸ hr))

variable {X : Type*} [TopologicalSpace X] [R1Space X] [MeasurableSpace X] [BorelSpace X]
  [MulAction G X] [ContinuousSMul G X] {μ : Measure X} [IsFiniteMeasure μ]
  [μ.InnerRegularCompactLTTop] [ErgodicSMul U X μ]

/-- Any measure-preserving subgroup containing the split symmetry and
the neutral subgroup of `U` acts ergodically. -/
theorem ergodicSMul_of_mem_of_inf_centralizer_le [SMulInvariantMeasure D X μ]
    (hs : s ∈ D) (hz : U ⊓ Subgroup.centralizer {s} ≤ D) : ErgodicSMul D X μ := by
  constructor
  intro B hB hi
  let M := aestabilizer U μ B
  let T := M.map U.subtype
  have hclosed : IsClosed (T : Set G) :=
    hU.isClosedEmbedding_subtypeVal.isClosedMap _
      (TauCeti.isClosed_aestabilizer (G := U) hB.nullMeasurableSet)
  have hmem (u : G) (hu : u ∈ U) (hb : (u • ·) ⁻¹' B =ᵐ[μ] B) : u ∈ T := by
    let a : U := ⟨u, hu⟩
    have ha : a⁻¹ ∈ M := by
      rw [show M = aestabilizer U μ B from rfl, mem_aestabilizer, ← preimage_smul]
      exact hb
    exact ⟨a, (Subgroup.inv_mem_iff M).mp ha, rfl⟩
  have hcontract (a : G) (ha : a ∈ D) : U ⊓ contractingSubgroup a ≤ T := by
    intro u hu
    apply hmem u hu.1
    exact TauCeti.preimage_smul_ae_eq_of_tendsto_conj
      (fun n ↦ (⟨a ^ n, D.pow_mem ha n⟩ : D))
      ((mem_contractingSubgroup_iff a u).mp hu.2)
      (measurePreserving_smul (⟨u, hu.1⟩ : U) μ)
      (TauCeti.measurableSet_aeSMulInvariants.mpr ⟨hB, hi⟩)
  have hle : U ≤ T := le_of_inf_opposites C hρ hn hU hclosed (hcontract s hs)
    (hcontract s⁻¹ (D.inv_mem hs)) (fun u hu ↦ hmem u hu.1 (hi ⟨u, hz hu⟩))
  apply MulAction.aeconst_of_aestabilizer_eq_top U hB.nullMeasurableSet
  apply top_unique
  intro u _
  obtain ⟨v, hv, he⟩ := hle u.property
  exact (show v = u from Subtype.ext he) ▸ hv

/-- In MT94 §8.3 the subgroup generated by the symmetry and the
neutral subgroup of `U` acts ergodically on the original measure. -/
theorem ergodicSMul_closure_insert_inf_centralizer (hs : MeasurePreserving (s • ·) μ μ) :
    ErgodicSMul (Subgroup.closure (insert s (↑(U ⊓ Subgroup.centralizer {s}) : Set G))) X μ := by
  let D := Subgroup.closure (insert s (↑(U ⊓ Subgroup.centralizer {s}) : Set G))
  have hd : D ≤ μ.smulStabilizer G := by
    apply (Subgroup.closure_le _).mpr
    intro a ha
    rcases Set.mem_insert_iff.mp ha with rfl | ha
    · exact hs
    · exact measurePreserving_smul (⟨a, ha.1⟩ : U) μ
  have : SMulInvariantMeasure D X μ := by
    constructor
    intro a B hB
    have ha : MeasurePreserving (a.val • ·) μ μ := hd a.property
    exact ha.measure_preimage hB.nullMeasurableSet
  exact ergodicSMul_of_mem_of_inf_centralizer_le C hρ hn hU
    (Subgroup.subset_closure (Set.mem_insert _ _))
    (fun _ ha ↦ Subgroup.subset_closure (Set.mem_insert_of_mem _ ha))

end Ratner.Opposite
