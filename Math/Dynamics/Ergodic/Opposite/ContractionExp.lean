module

public import Math.Dynamics.Ergodic.Opposite.NegativeGroup
import Math.LinearAlgebra.Unipotent.Algebraicity.Exponential

/-!
# The exponential parametrization of a contraction subgroup

Conjugation sends each element into a neighborhood where the Cartan
chart applies. Conjugating the resulting exponential back gives a
global parametrization. In particular, the subgroup is connected.
-/

public section

open Set Filter Ratner.LeafEntropy TauCeti.ContinuousAut
open scoped Topology

namespace Ratner.Opposite

attribute [local instance] TauCeti.normedAlgebraRatOfReal
attribute [local instance 100] LieRing.ofAssociativeRing

variable {E : Type*} [NormedRing E] [NormedAlgebra ℝ E] [FiniteDimensional ℝ E]
  {s : Eˣ} {H : Subgroup Eˣ}

local instance completeContractionAlgebra : CompleteSpace E :=
  FiniteDimensional.completeSpace ℝ E

/-- A closed normalized subgroup of the contraction group is the exponential
image of its entire Lie algebra. -/
theorem subgroup_eq_exp_image (hc : IsClosed (H : Set Eˣ))
    (hn : s ∈ Subgroup.normalizer (H : Set Eˣ)) (h : H ≤ contractingSubgroup s) :
    (H : Set Eˣ) = TauCeti.expUnit '' (H.linearLieSubalgebra : Set E) := by
  ext g
  constructor
  · intro hg
    let a : H := ⟨g, hg⟩
    let D := H.normalizerConj ⟨s, hn⟩
    have ht : Tendsto (fun n ↦ D^[n] a) atTop (𝓝 1) := by
      rw [Topology.IsEmbedding.subtypeVal.tendsto_nhds_iff]
      simp only [D, Function.comp_def, iterate_normalizerConj, Subgroup.coe_one]
      exact h hg
    obtain ⟨n, x, hx, he⟩ := (ht.eventually (eventually_exists_expUnit_of_isClosed hc)).exists
    have hm := (Subgroup.mem_linearLieSubalgebra_iff hc).mpr hx
    refine ⟨conjLinear (s ^ n)⁻¹ x,
      Subgroup.conj_mem_linearLieSubalgebra_of_mem_normalizer (inv_mem (pow_mem hn n)) hm, ?_⟩
    rw [semiconj_expUnit, he, conj_apply]
    simp only [D, iterate_normalizerConj, iterate_conj, a, inv_inv, inv_mul_cancel_left,
      inv_mul_cancel, mul_one, mul_assoc]
  · rintro ⟨x, hx, rfl⟩
    have he := (Subgroup.mem_linearLieAlgebra_iff.mp
      ((Subgroup.mem_linearLieSubalgebra_iff hc).mp hx)) 1
    rwa [one_smul] at he

/-- Contraction forces connectedness of every closed normalized subgroup. -/
theorem connected_of_contracting (hc : IsClosed (H : Set Eˣ))
    (hn : s ∈ Subgroup.normalizer (H : Set Eˣ)) (h : H ≤ contractingSubgroup s) :
    ConnectedSpace H := by
  apply isConnected_iff_connectedSpace.mp
  rw [subgroup_eq_exp_image hc hn h]
  exact (H.linearLieSubalgebra.toSubmodule.convex.isConnected ⟨0,
    H.linearLieSubalgebra.zero_mem⟩).image _ TauCeti.continuous_expUnit.continuousOn

variable {ι : Type*} [Fintype ι] {P : Subgroup Eˣ}
  (C : DiagonalAction (conjLinear s) ι)

/-- The opposite subgroup is connected. -/
theorem connected_negativeGroup (hn : s ∈ Subgroup.normalizer (P : Set Eˣ)) :
    ConnectedSpace (negativeGroup C P) :=
  connected_of_contracting (isClosed_negativeGroup C P) (mem_normalizer_negativeGroup C hn)
    (negativeGroup_le C P)

/-- The opposite subgroup is exactly the exponential of the negative part of the core. -/
theorem negativeGroup_eq_exp [ConnectedSpace P] (hc : IsClosed (P : Set Eˣ))
    (hn : s ∈ Subgroup.normalizer (P : Set Eˣ)) :
    (negativeGroup C P : Set Eˣ) = TauCeti.expUnit ''
      {x ∈ coreSpace C P | Tendsto (fun n ↦ (conjLinear s)^[n] x) atTop (𝓝 0)} := by
  rw [subgroup_eq_exp_image (isClosed_negativeGroup C P) (mem_normalizer_negativeGroup C hn)
    (negativeGroup_le C P)]
  congr 1
  ext x
  exact mem_lie_negativeGroup C hc

end Ratner.Opposite
