module

public import Math.Dynamics.Ergodic.Normal.Orbit
import Math.Topology.Algebra.Group.DiscreteStabilizer
import TauCeti.Topology.Algebra.Group.Subgroup
import Mathlib.Topology.Algebra.Group.OpenMapping
import Mathlib.Topology.Metrizable.Urysohn
import Mathlib.Topology.Baire.LocallyCompactRegular

/-!
# A normalizer orbit criterion for measure classification

A positive-measure orbit of the normalizer of a subgroup of symmetries
suffices if that subgroup contains the acting group. In particular, one
can take the identity component of the stabilizer of the probability.
-/

public section

open MeasureTheory Set MulAction Topology

namespace Ratner

variable {G X : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MulAction G X] [TopologicalSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
  [ContinuousSMul G X] {μ : Measure X} [IsProbabilityMeasure μ]
  {N U : Subgroup G}

/-- Conjugation by a normalizing element preserves the closure. -/
theorem normalizer_le_normalizer_closure (N : Subgroup G) :
    Subgroup.normalizer (N : Set G) ≤ Subgroup.normalizer (N.topologicalClosure : Set G) := by
  rw [Subgroup.le_normalizer_iff]
  intro g hg
  have h : MapsTo (fun x ↦ g * x * g⁻¹) (N : Set G) (N : Set G) :=
    fun x hx ↦ (Subgroup.mem_normalizer_iff.mp hg x).mp hx
  exact fun _ hx ↦ h.closure (by fun_prop) hx

omit [T2Space X] in
/-- The closure of a subgroup of symmetries preserves the probability. -/
theorem smulInvariantMeasure_closure [FirstCountableTopology G] [HasOuterApproxClosed X]
    [SMulInvariantMeasure N X μ] : SMulInvariantMeasure N.topologicalClosure X μ := by
  have h : N ≤ μ.smulStabilizer G := fun n hn ↦
    measurePreserving_smul (⟨n, hn⟩ : N) μ
  constructor
  intro g s hs
  have hp : MeasurePreserving (g.val • ·) μ μ :=
    N.topologicalClosure_minimal h (μ.isClosed_smulStabilizer G) g.property
  exact hp.measure_preimage hs.nullMeasurableSet

variable [T2Space G] [IsPretransitive G X] [LocallyCompactSpace X]

variable (G) in
omit [MeasurableSpace X] [BorelSpace X] [T2Space G] in
/-- A transitive continuous action transfers second countability to
the locally compact space on which the group acts. -/
theorem secondCountableTopology_of_isPretransitive
    [SecondCountableTopology G] [LocallyCompactSpace G] (y : X) :
    SecondCountableTopology X := by
  have h : IsOpenQuotientMap (fun g : G ↦ g • y) :=
    ⟨exists_smul_eq G y, continuous_id.smul continuous_const, isOpenMap_smul_of_sigmaCompact y⟩
  exact h.secondCountableTopology

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {ρ : G →* Matrix.GeneralLinearGroup ι ℝ}
  [ConnectedSpace U] [ErgodicSMul U X μ]

/-- A positive-measure orbit of the normalizer of any subgroup of
symmetries that contains the acting group gives measure classification.
The subgroup of symmetries need not be closed. -/
theorem hasClosedHomogeneousOrbit_of_normalizer_orbit
    [SMulInvariantMeasure N X μ] (hρ : IsClosedEmbedding ρ) (hUN : U ≤ N)
    {y : X} [DiscreteTopology (stabilizer G y)]
    (hy : μ (orbit (Subgroup.normalizer (N : Set G)) y) ≠ 0) :
    μ.HasClosedHomogeneousOrbit U := by
  have := secondCountableTopology_of_closed_linear hρ
  have := locallyCompactSpace_of_closed_linear hρ
  have := secondCountableTopology_of_isPretransitive G y
  have := smulInvariantMeasure_closure (N := N) (μ := μ)
  let H := Subgroup.normalizer (N.topologicalClosure : Set G)
  have hH : IsClosed (H : Set G) := Subgroup.isClosed_normalizer N.isClosed_topologicalClosure
  have hUH : U ≤ H := hUN.trans (N.le_topologicalClosure.trans Subgroup.le_normalizer)
  have hp : μ (orbit H y) ≠ 0 := by
    intro he
    apply hy
    apply measure_mono_null _ he
    rintro _ ⟨g, rfl⟩
    exact ⟨Subgroup.inclusion (normalizer_le_normalizer_closure N) g, rfl⟩
  exact hasClosedHomogeneousOrbit_of_normal_in_subgroup hρ hH N.isClosed_topologicalClosure
    le_rfl (hUN.trans N.le_topologicalClosure) Subgroup.le_normalizer
    (measure_compl_orbit_eq_zero hH hUH hp)

/-- For the normalizer of the connected stabilizer of the probability,
the positive-measure orbit condition is also necessary. -/
theorem hasClosedHomogeneousOrbit_iff_normalizer_orbit
    (hρ : IsClosedEmbedding ρ) (y : X) [DiscreteTopology (stabilizer G y)] :
    μ.HasClosedHomogeneousOrbit U ↔
      ∃ z : X, μ (orbit (Subgroup.normalizer (μ.connectedSmulStabilizer G : Set G)) z) ≠ 0 := by
  constructor
  · rintro ⟨L, z, _, _, hL, _, hz, hp⟩
    have : SMulInvariantMeasure L X μ :=
      ⟨fun l _ hs ↦ (hp l).measure_preimage hs.nullMeasurableSet⟩
    have hle := Measure.le_connectedSmulStabilizer (μ := μ) (U := L)
    have he : μ (orbit L z) ≠ 0 :=
      frequently_ae_iff.mp (show ∀ᵐ x ∂μ, x ∈ orbit L z from hz).frequently
    refine ⟨z, fun h ↦ he (measure_mono_null ?_ h)⟩
    rintro _ ⟨l, rfl⟩
    exact ⟨Subgroup.inclusion (hle.trans Subgroup.le_normalizer) l, rfl⟩
  · rintro ⟨z, hz⟩
    have := discreteTopology_stabilizer_of_isPretransitive (G := G) y z
    exact hasClosedHomogeneousOrbit_of_normalizer_orbit hρ Measure.le_connectedSmulStabilizer hz

end Ratner
