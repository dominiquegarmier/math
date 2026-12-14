module

public import Math.Dynamics.Ergodic.HomogeneousOrbit
public import Mathlib.Topology.Algebra.Group.Basic

/-!
# Change of the acting group

Suppose that an action factors through a continuous closed homomorphism.
The image of a closed connected subgroup is closed and connected.
Its orbits, invariant probabilities and time averages stay the same.
-/

public section

open MeasureTheory Set MulAction

namespace Ratner

section

variable {H G X : Type*} [Group H] [Group G] [MulAction H X] [MulAction G X]
  (φ : H →* G) (ha : ∀ (g : H) (x : X), φ g • x = g • x)

include ha

/-- The image subgroup has exactly the original orbits. -/
theorem orbit_map_eq (L : Subgroup H) (x : X) : orbit (L.map φ) x = orbit L x := by
  ext y
  constructor
  · rintro ⟨⟨_, g, hg, rfl⟩, rfl⟩
    exact ⟨⟨g, hg⟩, (ha g x).symm⟩
  · rintro ⟨⟨g, hg⟩, rfl⟩
    exact ⟨⟨_, g, hg, rfl⟩, ha g x⟩

variable [MeasurableSpace X] {ν : Measure X}

/-- Pull ergodicity back along the homomorphism. -/
theorem ergodicSMul_of_map (U : Subgroup H) [ErgodicSMul (U.map φ) X ν] :
    ErgodicSMul U X ν := by
  have : SMulInvariantMeasure U X ν := by
    constructor
    rintro ⟨g, hg⟩ s hs
    have he : (fun x : X ↦ g • x) = (fun x : X ↦ φ g • x) := funext (ha g) |>.symm
    change ν ((fun x : X ↦ g • x) ⁻¹' s) = ν s
    rw [he]
    exact SMulInvariantMeasure.measure_preimage_smul
      (⟨_, g, hg, rfl⟩ : U.map φ) hs
  constructor
  intro s hs he
  apply ErgodicSMul.aeconst_of_forall_preimage_smul_ae_eq (G := U.map φ) hs
  rintro ⟨_, g, hg, rfl⟩
  change (fun x : X ↦ φ g • x) ⁻¹' s =ᵐ[ν] s
  rw [funext (ha g)]
  exact he ⟨g, hg⟩

private theorem map_preserves {L : Subgroup H}
    (hp : ∀ l : L, MeasurePreserving (fun x : X ↦ l • x) ν ν) :
    ∀ l : L.map φ, MeasurePreserving (fun x : X ↦ l • x) ν ν := by
  rintro ⟨_, g, hg, rfl⟩
  change MeasurePreserving (fun x : X ↦ φ g • x) ν ν
  rw [funext (ha g)]
  exact hp ⟨g, hg⟩

variable [TopologicalSpace H] [TopologicalSpace G] [TopologicalSpace X]
  (hc : Continuous φ) (hf : IsClosedMap φ)

include hc hf

/-- A closed homogeneous orbit is also homogeneous for the image subgroup. -/
theorem hasClosedHomogeneousOrbit_map {U : Subgroup H} (h : ν.HasClosedHomogeneousOrbit U) :
    ν.HasClosedHomogeneousOrbit (U.map φ) := by
  obtain ⟨L, x, hUL, hL, hconn, ho, hs, hp⟩ := h
  have hk : IsConnected (L : Set H) := isConnected_iff_connectedSpace.mpr hconn
  refine ⟨L.map φ, x, Subgroup.map_mono hUL, hf _ hL,
    isConnected_iff_connectedSpace.mp (hk.image φ hc.continuousOn), ?_⟩
  rw [orbit_map_eq φ ha]
  exact ⟨ho, hs, map_preserves φ ha hp⟩

/-- Applying the homomorphism to a flow preserves equidistribution. -/
theorem equidistributes_map {u : ℝ → H} {x : X} (h : Equidistributes u x) :
    Equidistributes (φ ∘ u) x := by
  obtain ⟨L, hL, hconn, hu, ho, he, ν, hi, hs, hp, hgen⟩ := h
  have hk : IsConnected (L : Set H) := isConnected_iff_connectedSpace.mpr hconn
  refine ⟨L.map φ, hf _ hL, isConnected_iff_connectedSpace.mp (hk.image φ hc.continuousOn),
    fun t ↦ ⟨_, hu t, rfl⟩, ?_⟩
  rw [orbit_map_eq φ ha]
  simp only [Function.comp_apply, ha]
  exact ⟨ho, he, ν, hi, hs, map_preserves φ ha hp, hgen⟩

/-- The image of a homogeneous orbit closure has the same invariant probability. -/
theorem hasHomogeneousOrbitClosure_map {U : Subgroup H} {x : X}
    (h : HasHomogeneousOrbitClosure U x) : HasHomogeneousOrbitClosure (U.map φ) x := by
  obtain ⟨L, hUL, hL, hconn, he, ν, hi, hs, hp⟩ := h
  have hk : IsConnected (L : Set H) := isConnected_iff_connectedSpace.mpr hconn
  refine ⟨L.map φ, Subgroup.map_mono hUL, hf _ hL,
    isConnected_iff_connectedSpace.mp (hk.image φ hc.continuousOn), ?_⟩
  rw [orbit_map_eq φ ha, orbit_map_eq φ ha]
  exact ⟨he, ν, hi, hs, map_preserves φ ha hp⟩

end

variable {A B Y : Type*} [Group A] [Group B] [MulAction B Y] (f : A →* B)

/-- Invariance passes to an action through a homomorphism. -/
theorem smulInvariantMeasure_compHom [MeasurableSpace Y] (μ : Measure Y)
    [SMulInvariantMeasure B Y μ] :
    letI := MulAction.compHom Y f
    SMulInvariantMeasure A Y μ := by
  let _ := MulAction.compHom Y f
  exact ⟨fun g _ hs ↦ SMulInvariantMeasure.measure_preimage_smul (f g) hs⟩

/-- An injective continuous change of group preserves discrete stabilizers. -/
theorem discreteTopology_stabilizer_compHom [TopologicalSpace A] [TopologicalSpace B]
    (hcont : Continuous f) (hinj : Function.Injective f) (x : Y)
    [DiscreteTopology (stabilizer B x)] :
    letI := MulAction.compHom Y f
    DiscreteTopology (stabilizer A x) := by
  have hs : IsDiscrete (stabilizer B x : Set B) := isDiscrete_iff_discreteTopology.mpr
    (inferInstanceAs (DiscreteTopology (stabilizer B x)))
  exact isDiscrete_iff_discreteTopology.mp (hs.preimage hcont.continuousOn hinj)

end Ratner
