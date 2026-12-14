module

public import Math.Dynamics.Ergodic.LeafEntropy.ComponentOpposite
public import Math.Dynamics.Ergodic.LeafEntropy.SplitMatrix

/-!
# Opposite invariance from a determinant bound

The sign condition for the determinant implies the required Haar
factor comparison. Entropy forces equality of the factors and gives
invariance under the contracting subgroup. The determinant is one.
-/

public section

open MeasureTheory Set Filter MulAction TauCeti.ContinuousAut
open scoped ENNReal Topology

namespace Ratner.LeafEntropy

variable {G X E ι : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [StandardBorelSpace X] [Nonempty X] [MulAction G X] [ContinuousSMul G X]
  [IsPretransitive G X] [∀ x : X, DiscreteTopology (stabilizer G x)]
  [NormedRing E] [NormedAlgebra ℝ E] [FiniteDimensional ℝ E] [Fintype ι]
  {μ : Measure X} [IsFiniteMeasure μ] [NeZero μ] {s : G}
  {ρ : G →* Eˣ} {D : Submodule ℝ E}
  (C : DiagonalAction (conjLinear (ρ s)) ι)
  (hρ : Topology.IsClosedEmbedding ρ) (hs : MeasurePreserving (s • ·) μ μ)
  (hd : ∀ x ∈ D, conjLinear (ρ s) x ∈ D)
  {N P : Subgroup G}
  (hn : s ∈ Subgroup.normalizer (N : Set G)) (hN : IsClosed (N : Set G))
  (hp : s⁻¹ ∈ Subgroup.normalizer (P : Set G)) (hP : IsClosed (P : Set G))
  (hnc : N ≤ contractingSubgroup s) (hpc : P ≤ contractingSubgroup s⁻¹)
  (hneg : ∀ x, x ∈ lieSpace ρ N ↔ x ∈ D ∧
    Tendsto (fun n ↦ (conjLinear (ρ s))^[n] x) atTop (𝓝 0))
  (hpos : ∀ x, x ∈ lieSpace ρ P ↔ x ∈ D ∧
    Tendsto (fun n ↦ (conjLinear (ρ s⁻¹))^[n] x) atTop (𝓝 0))

include C hρ hs hn hp hN hP hnc hpc hneg hpos in
/-- For a nonzero finite measure, a determinant bound gives both opposite
invariance and equality in the bound. The split element need not be ergodic. -/
theorem opposite_invariance_of_det (hi : SMulInvariantMeasure P X μ)
    {Z : Set X} (hZ : ∀ᵐ x ∂μ, x ∈ Z)
    (ho : ∀ x ∈ Z, ∀ y ∈ Z, y ∈ orbit (contractingSubgroup s) x → y ∈ orbit N x)
    (hb : 1 ≤ |LinearMap.det ((conjLinear (ρ s)).restrict hd)|) :
    SMulInvariantMeasure N X μ ∧ LinearMap.det ((conjLinear (ρ s)).restrict hd) = 1 := by
  have hf := (expansionFactor_le_iff_one_le_det C hd hn hp hneg hpos hρ hN hP hnc hpc).mpr hb
  have A := C.splitCoordinates hρ
  refine ⟨opposite_invariance A hs hn hN hp hP hnc hpc hi hZ ho hf, ?_⟩
  apply (expansionFactor_eq_iff_det_eq_one C hd hn hp hneg hpos hρ hN hP hnc hpc).mp
  apply le_antisymm hf
  have hcomp := TauCeti.ae_ergodic_and_smulInvariantMeasure_of_tendsto_pow_conj (U := P) hs
    (fun u ↦ ⟨fun n ↦ -(n : ℤ), by
      simpa only [zpow_neg, zpow_natCast, inv_pow] using
        (mem_contractingSubgroup_iff _ _).mp (hpc u.property)⟩)
  obtain ⟨x, hx, hzx⟩ := (hcomp.and (ae_component_of_ae (M := Subgroup.zpowers s) hZ)).exists
  exact (opposite_factor_le_and_equality A hx.1 hn hN hp hP hnc hpc hx.2 hzx ho).1

end Ratner.LeafEntropy
