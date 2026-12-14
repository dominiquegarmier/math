module

public import Math.Dynamics.Ergodic.Normal.Finite
public import Math.Dynamics.Ergodic.HomogeneousMeasure
public import Math.Dynamics.Ergodic.Action.ConnectedOrbit
import Math.Dynamics.Ergodic.Nondivergence.Unimodular
import Math.Topology.Algebra.Group.DiscreteStabilizer
import Mathlib.Topology.Baire.LocallyCompactRegular

/-!
# Closedness of an orbit with finite invariant volume

Give the quotient of the acting subgroup by the point stabilizer its own
invariant probability. Near each point of the ambient space, the stabilizers
avoid a common neighborhood of the identity except for the identity itself.
The corresponding subset of the subgroup quotient is compact. Its continuous
image therefore contains all local limit points of the orbit.
-/

public section

open Filter Set MeasureTheory MulAction Topology

namespace Ratner

variable {G X : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [SecondCountableTopology G] [T2Space G]
  [TopologicalSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
  [MulAction G X] [ContinuousSMul G X] {μ : Measure X}

section Quotient

variable {y : X} [MeasurableSpace (G ⧸ stabilizer G y)]
  [BorelSpace (G ⧸ stabilizer G y)]

/-- An invariant probability on an orbit gives an invariant probability
on the quotient by the point stabilizer. The orbit need not be closed. -/
theorem exists_quotient_probability_of_orbit [IsProbabilityMeasure μ]
    [SMulInvariantMeasure G X μ] (hy : μ (orbit G y)ᶜ = 0) :
    ∃ ν : Measure (G ⧸ stabilizer G y), IsProbabilityMeasure ν ∧
      SMulInvariantMeasure G (G ⧸ stabilizer G y) ν := by
  let _ := borel G
  have : BorelSpace G := ⟨rfl⟩
  obtain ⟨σ, hσ, hs⟩ := exists_measurable_orbit_section G y
  let q : X → G ⧸ stabilizer G y := fun x ↦ QuotientGroup.mk (σ x)
  have hq : Measurable q := QuotientGroup.continuous_mk.measurable.comp hσ
  refine ⟨μ.map q, ⟨?_⟩, ?_⟩
  · rw [Measure.map_apply hq MeasurableSet.univ, preimage_univ, measure_univ]
  constructor
  intro g s hs'
  have he : (μ.map q).map (g • ·) = μ.map q := by
    rw [Measure.map_map (measurable_const_smul g) hq]
    calc
      _ = μ.map (q ∘ (g • ·)) := by
        apply Measure.map_congr
        filter_upwards [show ∀ᵐ x ∂μ, x ∈ orbit G y from hy] with x hx
        have hgx : g • x ∈ orbit G y := by
          obtain ⟨k, rfl⟩ := hx
          exact ⟨_, mul_smul g k y⟩
        apply injective_ofQuotientStabilizer G y
        change ofQuotientStabilizer G y (g • q x) = ofQuotientStabilizer G y (q (g • x))
        rw [ofQuotientStabilizer_smul]
        exact (congrArg (g • ·) (hs x hx)).trans (hs _ hgx).symm
      _ = _ := by rw [← Measure.map_map hq (measurable_const_smul g),
        (measurePreserving_smul g μ).map_eq]
  exact (MeasurePreserving.mk (measurable_const_smul g) he).measure_preimage
    hs'.nullMeasurableSet

end Quotient

omit [LocallyCompactSpace G] [SecondCountableTopology G] [T2Space G]
    [TopologicalSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X] [ContinuousSMul G X]
    [IsTopologicalGroup G] in
/-- The stabilizer in a subgroup of the acting group is again discrete. -/
theorem discreteTopology_stabilizer_subgroup {y : X} [DiscreteTopology (stabilizer G y)]
    (K : Subgroup G) : DiscreteTopology (stabilizer K y) := by
  have hd : IsDiscrete (stabilizer G y : Set G) :=
    isDiscrete_iff_discreteTopology.mpr inferInstance
  have hc : Continuous (fun g : K ↦ (g : G)) := continuous_subtypeVal
  exact isDiscrete_iff_discreteTopology.mp (hd.preimage hc.continuousOn Subtype.val_injective)

variable [IsPretransitive G X] [LocallyCompactSpace X] [IsProbabilityMeasure μ]

/-- An orbit of a closed subgroup that carries an invariant probability
is closed when the ambient action is transitive with discrete stabilizers. -/
theorem isClosed_orbit_of_invariant_probability {H : Subgroup G}
    [SMulInvariantMeasure H X μ] (hH : IsClosed (H : Set G)) {y : X}
    [DiscreteTopology (stabilizer G y)] (hy : μ (orbit H y)ᶜ = 0) :
    IsClosed (orbit H y) := by
  have : SecondCountableTopology H := inferInstanceAs (SecondCountableTopology (H : Set G))
  have : LocallyCompactSpace H := hH.locallyCompactSpace
  have := discreteTopology_stabilizer_subgroup (y := y) H
  let S := stabilizer H y
  have : IsClosed (S : Set H) := Subgroup.isClosed_of_discreteTopology
  let _ := borel (H ⧸ S)
  have : BorelSpace (H ⧸ S) := ⟨rfl⟩
  obtain ⟨ν, hν, hνinv⟩ := exists_quotient_probability_of_orbit hy
  let f := ofQuotientStabilizer H y
  have hf : Continuous f :=
    QuotientGroup.isOpenQuotientMap_mk.continuous_comp_iff.mp
      (show Continuous (fun h : H ↦ h • y) from continuous_id.smul continuous_const)
  apply isClosed_of_closure_subset
  intro z hz
  have := discreteTopology_stabilizer_of_isPretransitive (G := G) y z
  obtain ⟨V, hV, W, hW, hi⟩ := exists_uniform_injOn_orbit (G := G) (y := z)
  let U := (Subtype.val : H → G) ⁻¹' interior V
  have ho : IsOpen U := isOpen_interior.preimage continuous_subtypeVal
  have h1 : 1 ∈ U := mem_interior_iff_mem_nhds.mpr hV
  have := discreteTopology_stabilizer_quotient S (QuotientGroup.mk (1 : H))
  have hk := isCompact_compl_thinPart_of_discrete_stabilizer ν
    (QuotientGroup.mk (1 : H)) ho h1
  have hz' : z ∈ closure (f '' (thinPart (H ⧸ S) U)ᶜ) := by
    apply mem_closure_iff_frequently.mpr
    refine ((mem_closure_iff_frequently.mp hz).and_eventually
      (show ∀ᶠ x in 𝓝 z, x ∈ W from hW)).mono ?_
    rintro _ ⟨⟨h, rfl⟩, hx⟩
    let q : H ⧸ S := QuotientGroup.mk h
    refine ⟨q, ?_, rfl⟩
    rintro ⟨u, hu, hne, hfix⟩
    apply hne
    apply Subtype.ext
    apply hi _ hx (interior_subset hu) (mem_of_mem_nhds hV)
    change u • f q = (1 : G) • f q
    rw [one_smul, ← ofQuotientStabilizer_smul, hfix]
  obtain ⟨q, _, rfl⟩ := (hk.image hf).isClosed.closure_subset hz'
  exact ofQuotientStabilizer_mem_orbit H y q

omit [LocallyCompactSpace G] [SecondCountableTopology G] in
/-- In a linear group, one can also require the subgroup to be connected
if a connected subgroup acts ergodically on the original orbit. -/
theorem hasClosedHomogeneousOrbit_of_invariant_probability
    {ι : Type*} [Fintype ι] [DecidableEq ι] {ρ : G →* Matrix.GeneralLinearGroup ι ℝ}
    {U H : Subgroup G} [ConnectedSpace U] [ErgodicSMul U X μ] [SMulInvariantMeasure H X μ]
    (hρ : IsClosedEmbedding ρ) (hH : IsClosed (H : Set G)) (hUH : U ≤ H)
    {y : X} [DiscreteTopology (stabilizer G y)] (hy : μ (orbit H y)ᶜ = 0) :
    μ.HasClosedHomogeneousOrbit U := by
  have := secondCountableTopology_of_closed_linear hρ
  have := locallyCompactSpace_of_closed_linear hρ
  obtain ⟨L, x, hUL, hLH, hL, hLc, _, hx⟩ :=
    exists_connected_subgroup_orbit_of_closed hρ hH hUH y hy
  have := discreteTopology_stabilizer_of_isPretransitive (G := G) y x
  have hp (l : L) : MeasurePreserving (fun z : X ↦ l • z) μ μ :=
    measurePreserving_smul (Subgroup.inclusion hLH l) μ
  have : SMulInvariantMeasure L X μ :=
    ⟨fun l _ hs ↦ (hp l).measure_preimage hs.nullMeasurableSet⟩
  exact ⟨L, x, hUL, hL, hLc, isClosed_orbit_of_invariant_probability hL hx, hx, hp⟩

end Ratner
