module

public import Math.Dynamics.Ergodic.LeafEntropy.Stationary
import Math.Dynamics.Ergodic.LeafEntropy.Coupling

/-!
# The stationary average equals the original probability

The joint law of a base point and a sample from its normalized leaf law
couples the two measures on the same contracting orbit. Stationarity
therefore identifies the marginals.
-/

public section

open MeasureTheory ProbabilityTheory Set MulAction
open scoped ENNReal

namespace Ratner.LeafEntropy

section Kernel

variable {V X Y : Type*} [Group V] [MulAction V X] [MeasurableSpace V]
  [MeasurableSpace X] [MeasurableSMul₂ V X] [MeasurableSpace Y] [MeasurableEq Y]
  (m : Measure V) [SFinite m] {a : X → Y} (ha : Measurable a)

/-- The normalized leaf measures form a finite kernel. -/
@[expose] noncomputable def leafKernel (ha : Measurable a) : Kernel X X :=
  ⟨normalizedLeaf m a, measurable_normalizedLeaf m ha⟩

instance : IsFiniteKernel (leafKernel m ha) where
  exists_univ_le := by
    refine ⟨1, ENNReal.one_lt_top, fun x ↦ ?_⟩
    change normalizedLeaf m a x univ ≤ 1
    rw [normalizedLeaf, smul_apply, smul_eq_mul, leafMeasure_univ, mul_comm, ← div_eq_mul_inv]
    exact ENNReal.div_self_le_one

end Kernel

private theorem fst_compProd_of_ae_probability {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] {κ : Kernel X X} [IsFiniteKernel κ]
    (h : ∀ᵐ x ∂μ, IsProbabilityMeasure (κ x)) :
    MeasurePreserving Prod.fst (μ ⊗ₘ κ) μ := by
  refine ⟨measurable_fst, ?_⟩
  ext s hs
  rw [Measure.map_apply measurable_fst hs,
    show Prod.fst ⁻¹' s = s ×ˢ (univ : Set X) by ext; simp,
    Measure.compProd_apply_prod hs MeasurableSet.univ]
  have he : (fun x ↦ κ x univ) =ᵐ[μ.restrict s] (fun _ ↦ (1 : ℝ≥0∞)) := by
    filter_upwards [ae_restrict_of_ae h] with x hx using measure_univ
  rw [lintegral_congr_ae he, lintegral_const, Measure.restrict_apply_univ, one_mul]

variable {X V Y : Type*} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
  [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [StandardBorelSpace X] [Nonempty X]
  [Group V] [TopologicalSpace V] [IsTopologicalGroup V] [T2Space V]
  [LocallyCompactSpace V] [SecondCountableTopology V] [MeasurableSpace V] [BorelSpace V]
  [MulAction V X] [ContinuousSMul V X] [MeasurableSpace Y] [MeasurableEq Y]
  {μ : Measure X} [IsProbabilityMeasure μ]
  (A : ExpandingAction μ V) (m : Measure V) [m.IsHaarMeasure]
  (η : SubordinatePartition μ V Y)
  [∀ x : X, DiscreteTopology (stabilizer V x)]

/-- Equality of the fine-label laws makes the average Haar law equal to
the original measure. -/
theorem leafAverage_eq_of_sameFineLaw (hinc : η.Increasing A.T) (he : SameFineLaw A m η) :
    leafAverage μ m η.label = μ := by
  let κ := leafKernel m η.measurable
  have hfst : MeasurePreserving Prod.fst (μ ⊗ₘ κ) μ :=
    fst_compProd_of_ae_probability (η.ae_isProbabilityMeasure_normalizedLeaf m A.ae_free)
  have hsnd : MeasurePreserving Prod.snd (μ ⊗ₘ κ) (leafAverage μ m η.label) :=
    ⟨measurable_snd, Measure.snd_compProd μ κ⟩
  have hmem : ∀ᵐ p ∂(μ ⊗ₘ κ), p.2 ∈ atom η.label p.1 := by
    apply (Measure.ae_compProd_iff
      (measurableSet_eq_fun (η.measurable.comp measurable_snd)
        (η.measurable.comp measurable_fst))).mpr
    exact Filter.Eventually.of_forall (ae_mem_atom_normalizedLeaf m η.measurable)
  symm
  apply A.eq_of_orbit_coupling (measurePreserving_leafAverage A m η hinc he) hfst hsnd
  filter_upwards [hfst.quasiMeasurePreserving.ae η.ae_atom_subset_orbit, hmem]
    with p hp hq using hp hq

end Ratner.LeafEntropy
