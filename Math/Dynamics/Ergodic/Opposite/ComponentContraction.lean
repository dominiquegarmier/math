module

public import Math.Dynamics.Ergodic.Opposite.LocalSymmetry

/-!
# Contraction and local inclusion of component stabilizers

Conjugation by a normalizing symmetry carries a component stabilizer
to the next one. At each return to a fixed neighborhood test the new
stabilizer is locally contained in the original measure stabilizer.
Contraction therefore puts every contracting symmetry of the component
in the original stabilizer.
-/

public section

open Set Filter MeasureTheory TopologicalSpace TauCeti Ratner.LeafEntropy
open scoped Topology

namespace Ratner.Opposite

variable {G X : Type*} [Group G] [TopologicalSpace G] [TopologicalSpace X]
  [MeasurableSpace X] [BorelSpace X] [StandardBorelSpace X] [MulAction G X] [ContinuousSMul G X]
  {P : Subgroup G} {μ : Measure X} [IsFiniteMeasure μ]
variable [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
  [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X] [HasOuterApproxClosed X]
variable {E : Type*} [NormedRing E] [NormedAlgebra ℝ E] [FiniteDimensional ℝ E]
  {ρ : G →* Eˣ} (hρ : Topology.IsClosedEmbedding ρ) {s : G}

include hρ

/-- Local inclusion near the identity detects all contracting symmetries. -/
theorem ae_contracting_component_le [SMulInvariantMeasure P X μ]
    (hc : IsClosed (P : Set G)) (hn : s ∈ Subgroup.normalizer (P : Set G))
    (hs : s ∈ μ.smulStabilizer G)
    (hl : ∀ᵐ x ∂μ, lieSpace ρ ((actionComponentKernel P μ x).smulStabilizer G) ≤
      lieSpace ρ (μ.smulStabilizer G)) :
    ∀ᵐ x ∂μ, (actionComponentKernel P μ x).smulStabilizer G ⊓ contractingSubgroup s ≤
      μ.smulStabilizer G := by
  let A (x : X) := (actionComponentKernel P μ x).smulStabilizer G
  let S (U : Set G) := {x | ∀ g ∈ U, g ∈ A x → g ∈ μ.smulStabilizer G}
  have ht : MeasurePreserving (s • ·) μ μ := hs
  obtain ⟨B, hb, _, hB⟩ := exists_countable_basis G
  have hr : ∀ᵐ x ∂μ, ∀ U ∈ B, x ∈ S U → ∃ᶠ n : ℕ in atTop, s ^ n • x ∈ S U := by
    refine (ae_ball_iff hb).mpr fun U hu ↦ ?_
    simpa only [smul_iterate] using ht.conservative.ae_mem_imp_frequently_image_mem
      (nullMeasurableSet_local_symmetry P μ (hB.isOpen hu))
  obtain ⟨Q, hQ, h⟩ := exists_conull_normalizer_covariant hc μ
  have hq : ∀ᵐ x ∂μ, ∀ n : ℕ, s ^ n • x ∈ Q := by
    refine ae_all_iff.mpr fun n ↦ ?_
    have hp : MeasurePreserving ((s ^ n) • ·) μ μ := pow_mem hs n
    exact hp.quasiMeasurePreserving.ae hQ
  filter_upwards [hr, hl, hQ, hq] with x hrx hlx hx hqx g hg
  have hloc := eventually_mem_of_lieSpace_le hρ (Measure.isClosed_smulStabilizer G _)
    (Measure.isClosed_smulStabilizer G _) hlx
  obtain ⟨U, hu, h1, hU⟩ := hB.mem_nhds_iff.mp hloc
  have hm : x ∈ S U := fun _ hg ↦ hU hg
  have htend := (mem_contractingSubgroup_iff s g).mp hg.2
  obtain ⟨n, hrn, hgn⟩ := ((hrx U hu hm).and_eventually
    (htend.eventually (eventually_mem_set.mpr ((hB.isOpen hu).mem_nhds h1)))).exists
  have hp : MeasurePreserving ((s ^ n) • ·) μ μ := pow_mem hs n
  have hc' : MeasurePreserving ((s ^ n) • ·) (actionComponentKernel P μ x)
      (actionComponentKernel P μ (s ^ n • x)) :=
    ⟨hp.measurable, h x hx (s ^ n) (pow_mem hn n) (hqx n)⟩
  exact (Subgroup.mem_normalizer_iff.mp (Subgroup.le_normalizer (pow_mem hs n)) g).mpr
    (hrn _ hgn (conj_mem_smulStabilizer hc' hg.1))

end Ratner.Opposite
