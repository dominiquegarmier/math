module

public import Math.Dynamics.Ergodic.Linearization.Rigidity
import Mathlib.Topology.Bases

/-!
# Lifts of points with dense polynomial trajectories

Lift an orbit point to the acting group. In these coordinates the
trajectory is conjugated by the lift and starts at the fixed base point.
The set of lifts with dense forward tails is Borel.
-/

@[expose] public section

open Set Filter Topology Metric MeasureTheory MulAction Polynomial

attribute [local instance] TauCeti.normedAlgebraRatOfReal

namespace Ratner

variable {G R X : Type*} [Group G] [NormedRing R] [NormedAlgebra ℝ R]
  [FiniteDimensional ℝ R] {ρ : G →* Rˣ} {H : Subgroup G}
  {v : R} {u : ℝ → G} {d : ℕ}

/-- An exponential line with a common degree bound for conjugation. -/
structure IsPolynomialLine (ρ : G →* Rˣ) (u : ℝ → G) (v : R) (d : ℕ) : Prop where
  map_eq (t : ℝ) : ρ (u t) = TauCeti.expUnit (t • v)
  polynomial (z : R) (A : R →ₗ[ℝ] ℝ) : ∃ p : ℝ[X], p.natDegree ≤ d ∧
    ∀ t, p.eval t = A (conjLinear (ρ (u t)) z)

theorem IsPolynomialLine.conjugate (h : IsPolynomialLine ρ u v d) (g : G) :
    IsPolynomialLine ρ (fun t ↦ g * u t * g⁻¹) (conjLinear (ρ g) v) d := by
  constructor
  · intro t
    rw [map_mul, map_mul, map_inv, h.map_eq, ← map_smul]
    exact (TauCeti.expUnit_units_conj _ _).symm
  intro z A
  obtain ⟨p, hp, he⟩ := h.polynomial (conjLinear (ρ g⁻¹) z) (A ∘ₗ conjLinear (ρ g))
  refine ⟨p, hp, fun t ↦ ?_⟩
  simp only [he, LinearMap.comp_apply, map_mul, mul_apply_eq_comp]

theorem IsPolynomialLine.hasPolynomialConjugation (h : IsPolynomialLine ρ u v d) :
    HasPolynomialConjugation v := by
  intro z A
  obtain ⟨p, _, hp⟩ := h.polynomial z A
  exact ⟨p, fun t ↦ by rw [hp, h.map_eq]⟩

variable [TopologicalSpace G] (hρ : IsClosedEmbedding ρ) (hu : IsPolynomialLine ρ u v d)

include hρ hu in
theorem IsPolynomialLine.linearExp_eq (t : ℝ) : linearExp ρ (t • v) = u t :=
  linearExp_of_eq hρ (hu.map_eq t)

include hρ hu in
theorem IsPolynomialLine.mem_linearTangent_iff (hH : IsClosed (H : Set G)) :
    v ∈ linearTangent ρ H ↔ ∀ t, u t ∈ H := by
  rw [Ratner.mem_linearTangent_iff hρ hH]
  constructor
  · intro h t
    obtain ⟨a, ha, he⟩ := h t
    rwa [← hρ.injective (he.trans (hu.map_eq t).symm)]
  exact fun h t ↦ ⟨_, h t, hu.map_eq t⟩

variable [MulAction G X] [TopologicalSpace X] {x : X} {g : G}

/-- The lifts for which the conjugated flow has dense forward tails
in the given subgroup orbit. -/
def denseLifts (u : ℝ → G) (H : Subgroup G) (x : X) : Set G :=
  {g | (∀ t, g⁻¹ * u t * g ∈ H) ∧ HasDenseTails (fun t ↦ g⁻¹ * u t * g) H x}

include hρ hu in
theorem IsPolynomialLine.conj_mem_linearTangent (hH : IsClosed (H : Set G))
    (hg : g ∈ denseLifts u H x) :
    conjLinear (ρ g⁻¹) v ∈ linearTangent ρ H := by
  apply ((hu.conjugate g⁻¹).mem_linearTangent_iff hρ hH).mpr
  simpa only [inv_inv] using hg.1

include hρ hu in
theorem IsPolynomialLine.hasDensePolynomialLine (hH : IsClosed (H : Set G))
    (hg : g ∈ denseLifts u H x) : HasDensePolynomialLine ρ H x := by
  refine ⟨_, hu.conj_mem_linearTangent hρ hH hg, (hu.conjugate g⁻¹).hasPolynomialConjugation, ?_⟩
  simpa only [(hu.conjugate g⁻¹).linearExp_eq hρ, inv_inv] using hg.2

variable [IsTopologicalGroup G]

include hρ hu in
/-- Every subgroup of the same dimension containing the conjugated
direction must coincide with the subgroup in which the orbit is dense. -/
theorem IsPolynomialLine.eq_of_incidence [LocallyCompactSpace G]
    [Countable (stabilizer G x)] [MeasurableSpace X] (hH : HasFiniteVolumeOrbit H x)
    (hg : g ∈ denseLifts u H x) {K : Subgroup G} (hk : HasFiniteVolumeOrbit K x)
    (hd : Module.finrank ℝ (linearTangent ρ K) ≤ Module.finrank ℝ (linearTangent ρ H))
    (hv : conjLinear (ρ g⁻¹) v ∈ linearTangent ρ K) : H = K := by
  have : ConnectedSpace H := hH.connected
  have : ConnectedSpace K := hk.connected
  refine eq_of_orbit_subset_of_finrank_le (x := x) hρ hH.closed hk.closed ?_ hd
  refine (hg.2 0).trans (closure_minimal ?_ hk.orbit_closed)
  rintro _ ⟨t, _, rfl⟩
  have hm := ((hu.conjugate g⁻¹).mem_linearTangent_iff hρ hk.closed).mp hv t
  rw [inv_inv] at hm
  exact ⟨⟨_, hm⟩, rfl⟩

omit [IsTopologicalGroup G] in
/-- Change the base point of a dense tail by conjugating the subgroup. -/
theorem mem_denseLifts_of_conjugate [ContinuousSMul G X]
    (hu : ∀ t, u t ∈ H) (hd : HasDenseTails u H (g • x)) :
    g ∈ denseLifts u (H.map (MulAut.conj g⁻¹).toMonoidHom) x := by
  constructor
  · intro t
    exact ⟨_, hu t, by simp⟩
  intro T
  rintro _ ⟨b, rfl⟩
  obtain ⟨c, hc, he⟩ := b.property
  change g⁻¹ * c * g⁻¹⁻¹ = b.val at he
  rw [inv_inv] at he
  have hmem := hd T (mem_orbit (g • x) (⟨c, hc⟩ : H))
  have hh := image_closure_subset_closure_image (continuous_const_smul g⁻¹)
    (mem_image_of_mem _ hmem)
  rw [image_image] at hh
  change b.val • x ∈ _
  rw [← he]
  simp only [mul_smul] at hh ⊢
  exact hh

/-- Translating a finite-volume orbit conjugates its subgroup. -/
theorem HasFiniteVolumeOrbit.conjugate [MeasurableSpace X] [BorelSpace X] [ContinuousSMul G X]
    (hv : HasFiniteVolumeOrbit H x) (g : G) :
    HasFiniteVolumeOrbit (H.map (MulAut.conj g).toMonoidHom) (g • x) := by
  obtain ⟨μ, hμ, hi, ho⟩ := hv.probability
  refine ⟨isClosed_map_conj hv.closed g, ?_, ?_, μ.map (g • ·),
    (Measure.isProbabilityMeasure_map_iff (measurable_const_smul _).aemeasurable).mpr hμ,
    smulInvariantMeasure_map_conj _, map_smul_orbit_compl g ho⟩
  · have hc : IsConnected (H : Set G) := isConnected_iff_connectedSpace.mpr hv.connected
    have ht : Continuous (fun a : G ↦ g * a * g⁻¹) := by fun_prop
    exact isConnected_iff_connectedSpace.mp (hc.image _ ht.continuousOn)
  have he : orbit (H.map (MulAut.conj g).toMonoidHom) (g • x) =
      (g⁻¹ • ·) ⁻¹' orbit H x := by
    ext y
    constructor
    · rintro ⟨a, rfl⟩
      obtain ⟨b, hb, he⟩ := a.property
      refine ⟨⟨b, hb⟩, ?_⟩
      change b • x = g⁻¹ • a.val • g • x
      change g * b * g⁻¹ = a.val at he
      rw [← he, mul_smul, inv_smul_smul, mul_smul, inv_smul_smul]
    rintro ⟨a, ha⟩
    refine ⟨⟨_, a.val, a.property, rfl⟩, ?_⟩
    change a.val • x = g⁻¹ • y at ha
    change (g * a.val * g⁻¹) • (g • x) = y
    rw [mul_smul, inv_smul_smul, mul_smul, ha, smul_inv_smul]
  rw [he]
  exact hv.orbit_closed.preimage (continuous_const_smul _)

variable [MeasurableSpace G] [BorelSpace G] [ContinuousSMul G X] [SecondCountableTopology X]

/-- Lifts with a dense line in a fixed closed subgroup form a Borel set. -/
theorem measurableSet_denseLifts (u : ℝ → G) (hH : IsClosed (H : Set G)) (x : X) :
    MeasurableSet (denseLifts u H x) := by
  obtain ⟨b, hb, _, hb'⟩ := TopologicalSpace.exists_countable_basis X
  have : Countable b := countable_coe_iff.mpr hb
  let C := {g : G | ∀ t, g⁻¹ * u t * g ∈ H}
  have hc : IsClosed C := by
    change IsClosed {g : G | ∀ t, g⁻¹ * u t * g ∈ H}
    rw [ofPred_forall]
    exact isClosed_iInter fun t ↦ hH.preimage ((continuous_inv.mul continuous_const).mul
      continuous_id)
  let S (p : ℕ × b) := {g : G | (orbit H x ∩ p.2.val).Nonempty →
    ∃ t : ℝ, p.1 ≤ t ∧ (g⁻¹ * u t * g) • x ∈ p.2.val}
  have hs (p : ℕ × b) : IsOpen (S p) := by
    by_cases h : (orbit H x ∩ p.2.val).Nonempty
    · simp only [S, h, true_implies, ofPred_exists, ofPred_and]
      apply isOpen_iUnion
      intro t
      have h₀ : IsOpen {g : G | (p.1 : ℝ) ≤ t} := by
        by_cases ht : (p.1 : ℝ) ≤ t <;> simp [ht]
      exact h₀.inter
        ((hb'.isOpen p.2.property).preimage
          (((continuous_inv.mul continuous_const).mul continuous_id).smul continuous_const))
    simp only [S, h, false_implies, ofPred_true, isOpen_univ]
  have he : denseLifts u H x = C ∩ ⋂ p, S p := by
    ext g
    rw [mem_inter_iff, mem_iInter]
    constructor
    · rintro ⟨hg, hd⟩
      refine ⟨hg, ?_⟩
      rintro ⟨n, W⟩ ⟨y, hy, hw⟩
      obtain ⟨_, hw', t, ht, rfl⟩ :=
        mem_closure_iff_nhds.mp (hd n hy) _ ((hb'.isOpen W.property).mem_nhds hw)
      exact ⟨t, ht, hw'⟩
    rintro ⟨hg, h⟩
    refine ⟨hg, fun T y hy ↦ mem_closure_iff_nhds.mpr fun U hu ↦ ?_⟩
    obtain ⟨n, hn⟩ := exists_nat_gt T
    obtain ⟨W, hw, hyw, hwu⟩ := hb'.mem_nhds_iff.mp hu
    obtain ⟨t, ht, ht'⟩ := h (n, ⟨W, hw⟩) ⟨y, hy, hyw⟩
    exact ⟨_, hwu ht', t, hn.le.trans ht, rfl⟩
  rw [he]
  exact hc.measurableSet.inter (MeasurableSet.iInter fun p ↦ (hs p).measurableSet)

end Ratner
