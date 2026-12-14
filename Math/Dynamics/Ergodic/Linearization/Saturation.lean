module

public import Math.Dynamics.Ergodic.Linearization.Join
public import Math.Dynamics.Ergodic.Linearization.NormalizerIsolation
import Math.Dynamics.Ergodic.Normal.Normalizer

/-!
# Maximal normalized orbits in an orbit closure

At a point of the orbit closure, maximize the dimension of a normalized
subgroup whose orbit stays in the closure. Joining it with the orbit of
a dense polynomial line cannot increase its dimension.
-/

@[expose] public section

open Set Filter Topology MeasureTheory MulAction

namespace Ratner

variable {G R X : Type*} [Group G] [TopologicalSpace G] [TopologicalSpace X]
  [MeasurableSpace X] [MulAction G X] {x y : X} {H J U : Subgroup G}

/-- A normalized subgroup with finite volume at the original point
and an orbit in the closure at the chosen point. -/
structure NormalizedOrbit (U : Subgroup G) (x y : X) (J : Subgroup G) : Prop where
  finiteVolume : HasFiniteVolumeOrbit J x
  normalized : U ≤ Subgroup.normalizer (J : Set G)
  subset : orbit J y ⊆ closure (orbit U x)

/-- Once the subgroup contains the acting group, its orbit is the
entire closure. -/
theorem NormalizedOrbit.hasHomogeneousOrbitClosure [BorelSpace X] [ContinuousSMul G X]
    (hJ : NormalizedOrbit U x y J) (h : U ≤ J) : HasHomogeneousOrbitClosure U x := by
  have hs : closure (orbit U x) ⊆ orbit J x := by
    refine closure_minimal ?_ hJ.finiteVolume.orbit_closed
    rintro _ ⟨a, rfl⟩
    exact ⟨⟨_, h a.property⟩, rfl⟩
  have hy : y ∈ orbit J x := hs (hJ.subset (mem_orbit_self _))
  obtain ⟨μ, hμ, hi, hμ'⟩ := hJ.finiteVolume.probability
  refine ⟨J, h, hJ.finiteVolume.closed, hJ.finiteVolume.connected, Subset.antisymm hs ?_,
    μ, hμ, hμ', fun j ↦ measurePreserving_smul j μ⟩
  rw [← orbit_eq_iff.mpr hy]
  exact hJ.subset

variable [IsTopologicalGroup G] [ContinuousSMul G X]

omit [IsTopologicalGroup G] [MeasurableSpace X] in
private theorem smul_mem_closure_orbit {b : G} (hb : b ∈ U)
    (hy : y ∈ closure (orbit U x)) : b • y ∈ closure (orbit U x) := by
  have he := image_closure_subset_closure_image (continuous_const_smul b) (mem_image_of_mem _ hy)
  refine closure_mono ?_ he
  rintro _ ⟨_, ⟨a, rfl⟩, rfl⟩
  exact ⟨⟨_, U.mul_mem hb a.property⟩, mul_smul b a.val x⟩

variable {u : ℝ → G}

/-- A normalized orbit can be translated along a flow and then
along the closure of the flow. -/
theorem NormalizedOrbit.join_subset (hJ : NormalizedOrbit U x y J)
    (hn : J ≤ Subgroup.normalizer (H : Set G))
    (hu : ∀ t, u t ∈ U) (hd : HasDenseTails u H y) :
    orbit (J ⊔ H : Subgroup G).topologicalClosure y ⊆ closure (orbit U x) := by
  have hj : (↑(J ⊔ H : Subgroup G) : Set G) ⊆ (fun g : G ↦ g • y) ⁻¹' closure (orbit U x) := by
    rw [Subgroup.coe_mul_of_left_le_normalizer_right J H hn]
    rintro _ ⟨j, hj, b, hb, rfl⟩
    change (j * b) • y ∈ closure (orbit U x)
    rw [mul_smul]
    have hb' : b • y ∈ orbit H y := ⟨⟨b, hb⟩, rfl⟩
    have hd' := image_closure_subset_closure_image (continuous_const_smul j)
      (mem_image_of_mem _ (hd 0 hb'))
    rw [image_image] at hd'
    refine closure_minimal ?_ isClosed_closure hd'
    rintro _ ⟨t, _, rfl⟩
    have hj' : (u t)⁻¹ * j * u t ∈ J := by
      simpa using (Subgroup.mem_normalizer_iff.mp (hJ.normalized (U.inv_mem (hu t))) j).mp hj
    have ht : ((u t)⁻¹ * j * u t) • y ∈ orbit J y := ⟨⟨_, hj'⟩, rfl⟩
    simpa only [mul_smul, smul_inv_smul] using smul_mem_closure_orbit (hu t) (hJ.subset ht)
  rintro _ ⟨b, rfl⟩
  exact closure_minimal hj (isClosed_closure.preimage (continuous_id.smul continuous_const))
    b.property

variable [T2Space G] [T2Space X] [BorelSpace X]

omit [ContinuousSMul G X] [IsTopologicalGroup G] in
theorem normalizedOrbit_bot (hy : y ∈ closure (orbit U x)) : NormalizedOrbit U x y ⊥ := by
  have ho (z : X) : orbit (⊥ : Subgroup G) z = {z} := by
    ext a
    constructor
    · rintro ⟨g, rfl⟩
      change g.val • z = z
      rw [Subgroup.mem_bot.mp g.property, one_smul]
    rintro rfl
    exact mem_orbit_self _
  have hc : IsClosed ((⊥ : Subgroup G) : Set G) := isClosed_singleton
  have hi : SMulInvariantMeasure (⊥ : Subgroup G) X (Measure.dirac x) := by
    constructor
    intro b S _
    change Measure.dirac x ((b.val • ·) ⁻¹' S) = _
    simp [Subgroup.mem_bot.mp b.property]
  refine ⟨⟨hc, inferInstance, by rw [ho]; exact isClosed_singleton,
    Measure.dirac x, inferInstance, hi, by simp [ho]⟩, ?_, by simpa [ho] using hy⟩
  rw [Subgroup.normalizer_eq_top]
  exact le_top

variable [NormedRing R] [NormedAlgebra ℝ R] [FiniteDimensional ℝ R]
  {ρ : G →* Rˣ} (hρ : IsClosedEmbedding ρ)

omit [ContinuousSMul G X] [IsTopologicalGroup G] in
include hρ in
/-- A maximal normalized orbit exists by finite dimensionality. -/
theorem exists_maximal_normalizedOrbit (hy : y ∈ closure (orbit U x)) :
    ∃ J, Maximal (NormalizedOrbit U x y) J := by
  classical
  let P (n : ℕ) := ∃ J, NormalizedOrbit U x y J ∧ Module.finrank ℝ (linearTangent ρ J) = n
  have hp : P (Module.finrank ℝ (linearTangent ρ ⊥)) := ⟨⊥, normalizedOrbit_bot hy, rfl⟩
  obtain ⟨J, hJ, he⟩ := Nat.findGreatest_spec (Submodule.finrank_le _) hp
  refine ⟨J, hJ, ?_⟩
  intro K hK hj
  have : ConnectedSpace K := hK.finiteVolume.connected
  apply ge_of_eq
  apply eq_of_linearTangent_finrank_le hρ hJ.finiteVolume.closed hK.finiteVolume.closed hj
  rw [he]
  exact Nat.le_findGreatest (Submodule.finrank_le _) ⟨K, hK, rfl⟩

variable [LocallyCompactSpace G] [SecondCountableTopology G]
  [LocallyCompactSpace X] [SecondCountableTopology X] [IsPretransitive G X]
  [DiscreteTopology (stabilizer G x)] [DiscreteTopology (stabilizer G y)]
  {W : G → Prop} (hU : GeneratedByFlows U W)
  (hp : ∀ u : ℝ → G, Continuous u → u 0 = 1 →
    (∀ s t, u (s + t) = u s * u t) → (∀ t, u t ∈ U ∧ W (u t)) →
    ∃ d, HasAdjointDegree ρ u d)

include hρ hU hp in
/-- If a normalized finite-volume orbit contains a dense line at
the chosen point, maximality forces containment of the subgroup. -/
theorem le_maximal_normalizedOrbit {d : ℕ} {v : R}
    (hJ : Maximal (NormalizedOrbit U x y) J)
    (hv : HasFiniteVolumeOrbit H x) (hvy : HasFiniteVolumeOrbit H y)
    (hn : U ≤ Subgroup.normalizer (H : Set G)) (hu : IsPolynomialLine ρ u v d)
    (hne : v ≠ 0) (hmem : ∀ t, u t ∈ U) (hH : ∀ t, u t ∈ H)
    (hd : HasDenseTails u H y) : H ≤ J := by
  have : ConnectedSpace J := hJ.1.finiteVolume.connected
  have hl : (1 : G) ∈ denseLifts u H y := by
    simp only [denseLifts, mem_ofPred_eq, inv_one, one_mul, mul_one]
    exact ⟨hH, hd⟩
  have hjn := le_normalizer_of_orbit_subset_closure hρ hU hp hn hv hvy hu hne hl hJ.1.subset
  have hle := (J ⊔ H).le_topologicalClosure
  refine (le_sup_right.trans hle).trans (hJ.le_of_ge ?_ (le_sup_left.trans hle))
  exact ⟨hv.join hJ.1.finiteVolume hjn,
    ((le_inf hJ.1.normalized hn).trans (J.inf_normalizer_le_normalizer_sup H)).trans
      (normalizer_le_normalizer_closure _), hJ.1.join_subset hjn hmem hd⟩

end Ratner
