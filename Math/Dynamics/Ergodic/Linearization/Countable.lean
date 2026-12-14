module

public import Math.Dynamics.Ergodic.Linearization.Isolation
public import Math.Dynamics.Ergodic.Linearization.Minors

/-!
# Countably many subgroup types

Fix the center of the orbit. Normalize a tangent frame using a maximal
minor. For a fixed dimension, projection, norm bound and lower mass
bound, isolation makes the set of frames countable.
-/

public section

open Set Filter Topology NormedSpace Metric MeasureTheory MulAction
open scoped NNReal ENNReal

attribute [local instance] TauCeti.normedAlgebraRatOfReal

namespace Ratner

variable {k : ℕ} {G R X : Type*} [Group G] [NormedRing R] [NormedAlgebra ℝ R]
  [FiniteDimensional ℝ R] {ρ : G →* Rˣ} {H : Subgroup G}
  {B : (Fin k → ℝ) →L[ℝ] R} {P : R →L[ℝ] (Fin k → ℝ)}
  [TopologicalSpace G] [IsTopologicalGroup G] [MulAction G X] {x : X}
  [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] [T2Space X]
  [ContinuousSMul G X] [DiscreteTopology (stabilizer G x)] [LocallyCompactSpace X]
  (hρ : IsClosedEmbedding ρ)

omit [LocallyCompactSpace X] in
include hρ in
/-- Every coordinate ball has positive mass, including balls larger
than the domain of local injectivity. -/
theorem IsTangentFrame.measure_expPatch_pos_of_pos (h : IsTangentFrame ρ H B P)
    {μ : Measure X} [IsProbabilityMeasure μ] [SMulInvariantMeasure H X μ]
    (hμ : μ (orbit H x)ᶜ = 0) {r : ℝ} (hr : 0 < r) :
    0 < μ (expPatch ρ B x (closedBall 0 r)) := by
  obtain ⟨V, hv, hi⟩ := exists_injOn_orbit (y := x) (1 : G)
  let N := max 1 (max ‖B‖₊ ‖P‖₊)
  have hn : 1 ≤ N := le_max_left ..
  obtain ⟨s, K, hs, hk, hK⟩ := exists_uniform_chart_bounds (k := k) hρ hv hn
  obtain ⟨_, hmv, hiv⟩ := hK h (by simp [N]) (by simp [N]) s hs le_rfl
  have hi' : InjOn (fun z ↦ linearExp ρ (B z) • x) (closedBall 0 (K * (K * s))) :=
    hi.comp hiv hmv
  have hk' : (1 : ℝ) ≤ K := by exact_mod_cast hk
  have hsub := closedBall_subset_closedBall (α := Fin k → ℝ) (x := 0)
    ((min_le_left s r).trans ((le_mul_of_one_le_left hs.le hk').trans
      (le_mul_of_one_le_left (by positivity) hk')))
  exact (h.measure_expPatch_pos hρ hμ (lt_min hs hr) (hi'.mono hsub)).trans_le
    (measure_mono (image_mono (closedBall_subset_closedBall (min_le_right ..))))

include hρ in
private theorem countable_of_uniform_frame_bounds {N : ℝ≥0} {r : ℝ}
    (hs : IsSeparationRadius ρ k x N r) (P : R →L[ℝ] (Fin k → ℝ))
    {m : ℝ≥0∞} (hm : 0 < m) :
    Set.Countable {H : Subgroup G | HasFiniteVolumeOrbit H x ∧ HasDensePolynomialLine ρ H x ∧
      ∃ B, IsTangentFrame ρ H B P ∧ ‖B‖ ≤ N ∧
        ∃ μ : Measure X, IsProbabilityMeasure μ ∧ SMulInvariantMeasure H X μ ∧
        μ (orbit H x)ᶜ = 0 ∧ m ≤ μ (expPatch ρ B x (closedBall 0 r))} := by
  let S := {B : (Fin k → ℝ) →L[ℝ] R | ∃ H : Subgroup G, HasFiniteVolumeOrbit H x ∧
    HasDensePolynomialLine ρ H x ∧ IsTangentFrame ρ H B P ∧ ‖B‖ ≤ N ∧
    ∃ μ : Measure X, IsProbabilityMeasure μ ∧ SMulInvariantMeasure H X μ ∧
      μ (orbit H x)ᶜ = 0 ∧ m ≤ μ (expPatch ρ B x (closedBall 0 r))}
  choose L hv hd hf hn μ hp hi hμ hb using fun i : S ↦ i.property
  have hiso : IsDiscrete S := by
    refine IsDiscrete.of_nhdsWithin fun B hB ↦ ?_
    let j : S := ⟨B, hB⟩
    have ht : Tendsto (fun i : S ↦ i.val) (𝓝 j) (𝓝 B) := continuous_subtypeVal.tendsto j
    have he := eventually_eq_tangentFrame hρ (hf j) hf hμ hs
      (Eventually.of_forall hn) hm (Eventually.of_forall hb) ht (hv j).orbit_closed (hd j)
    change 𝓝[S] j.val ≤ pure j.val
    rw [← map_nhds_subtypeVal j]
    exact le_pure_iff.mpr he
  have : Countable S := countable_coe_iff.mpr (IsLindelof.of_coe.countable_of_isDiscrete hiso)
  apply (countable_range L).mono
  rintro H ⟨hH, hline, B, h, hb', hσ⟩
  let j : S := ⟨B, H, hH, hline, h, hb', hσ⟩
  refine ⟨j, ?_⟩
  have : ConnectedSpace H := hH.connected
  have : ConnectedSpace (L j) := (hv j).connected
  have he : linearTangent ρ (L j) = linearTangent ρ H := (hf j).range_eq.symm.trans h.range_eq
  exact le_antisymm (le_of_linearTangent_le hρ (hv j).closed hH.closed he.le)
    (le_of_linearTangent_le hρ hH.closed (hv j).closed he.ge)

include hρ in
/-- At a fixed point with discrete stabilizer there are countably many
connected closed subgroups with finite-volume orbit and a dense line
whose conjugation action is polynomial. -/
theorem countable_subgroups_of_dense_polynomial_line :
    Set.Countable {H : Subgroup G | HasFiniteVolumeOrbit H x ∧
      HasDensePolynomialLine ρ H x} := by
  let N (k : ℕ) := (k : ℝ≥0) * ‖(ambientCoordinates R).symm.toContinuousLinearMap‖₊
  choose r hr hs using fun k ↦ exists_separation_radius hρ k x (N k)
  have hc (k : ℕ) (p : RowSelection R k) (n : ℕ) :=
    countable_of_uniform_frame_bounds hρ (hs k) (selectedRows p)
      (show 0 < (n : ℝ≥0∞)⁻¹ from ENNReal.inv_pos.mpr (by finiteness))
  refine (countable_iUnion fun k ↦ countable_iUnion fun p ↦
    countable_iUnion fun n ↦ hc k p n).mono ?_
  rintro H ⟨hH, hline⟩
  let k := Module.finrank ℝ (linearTangent ρ H)
  obtain ⟨B, P, h⟩ := exists_tangentFrame (ρ := ρ) (k := k) hH.closed rfl
  obtain ⟨p, D, hl, he, _, _, hd⟩ := exists_normalized_frame h.left_inv.injective
  have hf : IsTangentFrame ρ H D (selectedRows p) := ⟨hH.closed, he.trans h.range_eq, hl⟩
  have hn : ‖D‖ ≤ (N k : ℝ) := by simpa [N] using norm_le_of_normalized_frame hl hd
  obtain ⟨σ, hσ, hi, hσ'⟩ := hH.probability
  obtain ⟨n, hn'⟩ := ENNReal.exists_inv_nat_lt
    (hf.measure_expPatch_pos_of_pos hρ hσ' (hr k)).ne'
  exact mem_iUnion.mpr ⟨k, mem_iUnion.mpr ⟨p, mem_iUnion.mpr
    ⟨n, hH, hline, D, hf, hn, σ, hσ, hi, hσ', hn'.le⟩⟩⟩

end Ratner
