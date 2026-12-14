module

public import Math.Dynamics.Ergodic.Nondivergence.Logarithms
public import Math.Dynamics.Ergodic.Action.ThickPart

/-!
# Quantitative nondivergence for discrete stabilizers

Assume that conjugation acts by polynomials of bounded degree in a
faithful closed representation. If a trajectory meets a fixed thick part,
then the time it spends in a sufficiently thin part is small.
-/

public section

open Set Filter Topology MeasureTheory Module Polynomial
open scoped ENNReal

namespace Ratner

variable {G R : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T1Space G]
  [NormedRing R] [NormedAlgebra ℝ R] [FiniteDimensional ℝ R] [NormOneClass R]
  {ρ : G →* Rˣ} {ε : ℝ}

/-- A path with polynomial conjugation has a uniform time bound in the thin part.
Only discreteness of the stabilizers is needed for the action. -/
theorem exists_volume_thinPart_bound_of_polynomial_conjugation (hρ : IsClosedEmbedding ρ)
    (d : ℕ) {V : Set G} (hV : V ∈ 𝓝 1) (hε : 0 < ε) :
    ∃ W : Set G, IsOpen W ∧ 1 ∈ W ∧ ∀ {X : Type*} [MulAction G X],
      (∀ y : X, DiscreteTopology (MulAction.stabilizer G y)) →
      ∀ (y : X) (u : ℝ → G),
      (∀ (z : R) (ℓ : R →ₗ[ℝ] ℝ), ∃ p : ℝ[X], p.natDegree ≤ d ∧
        ∀ t, p.eval t = ℓ (conjLinear (ρ (u t)) z)) →
      ∀ {a b : ℝ}, a < b → (∃ s ∈ Icc a b, u s • y ∉ thinPart X V) →
      volume {t ∈ Icc a b | u t • y ∈ thinPart X W} ≤ ENNReal.ofReal (ε * (b - a)) := by
  let e := (Module.finBasis ℝ R).equivFun
  have he : Continuous e := e.toLinearMap.continuous_of_finiteDimensional
  have he' : Continuous e.symm := e.symm.toLinearMap.continuous_of_finiteDimensional
  have h0 := he.tendsto 0
  have h0' := he'.tendsto 0
  rw [map_zero] at h0 h0'
  obtain ⟨U, hu, hU⟩ := exists_logSet_isolating_nhds hρ.isEmbedding hV
  obtain ⟨D, hd, hD⟩ := exists_small_commuting_log hρ
  obtain ⟨r, hr, hr'⟩ := Metric.mem_nhds_iff.mp (h0' hu)
  obtain ⟨r', hrp, hrp'⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (h0' hd)
  obtain ⟨α, ha, hh⟩ := LocalLattice.Family.exists_central_bound
    (Fin (finrank ℝ R)) d hε hr hrp
  obtain ⟨B, hb, hB⟩ := hD _ (h0 (Metric.ball_mem_nhds 0 ha))
  obtain ⟨W, hw, ho, h1⟩ := mem_nhds_iff.mp hb
  refine ⟨W, ho, h1, ?_⟩
  intro X inst hdis y u hp a b hab hs
  let A := logFamily ρ (MulAction.stabilizer G y) e
  let Q (t : ℝ) := logConj ρ e (u t)
  have hQ (x) : IsPolynomialPath d (fun t ↦ Q t x) := by
    intro i
    exact hp (e.symm x) (LinearMap.proj i ∘ₗ e.toLinearMap)
  have hinit : ∃ s ∈ Icc a b, ∀ x ∈ A.vectors, x ≠ 0 → r ≤ ‖Q s x‖ := by
    obtain ⟨s, hs, hthick⟩ := hs
    refine ⟨s, hs, ?_⟩
    intro x hx hne
    by_contra! hsmall
    have hstab (g) (hg : g ∈ MulAction.stabilizer G (u s • y)) (hgv : g ∈ V) : g = 1 :=
      by_contradiction fun hn ↦ hthick ⟨g, hgv, hn, hg⟩
    have hm : e.symm (Q s x) ∈ logSet ρ (MulAction.stabilizer G (u s • y)) :=
      logConj_mem_vectors ρ e (u s) y hx
    have hz := hU _ hstab _ hm (hr' (mem_ball_zero_iff.mpr hsmall))
    apply hne
    apply logConj_injective ρ e (u s)
    rw [map_zero]
    exact e.symm.injective (hz.trans (map_zero e.symm).symm)
  apply (measure_mono _).trans (hh A Q (fun t ↦ logConj_injective ρ e (u t)) hQ hab hinit)
  rintro t ⟨ht, g, hg, hne, hfix⟩
  obtain ⟨x, hx, hn, hs, hc⟩ := hB (MulAction.stabilizer G (u t • y)) g hfix hne (hw hg)
  refine ⟨ht, exists_short_central_vector ρ e (u t) y hx hn (mem_ball_zero_iff.mp hs) ?_⟩
  intro z hz hz'
  apply hc z hz
  have hmem : e.symm (e z) ∈ D := hrp' (mem_closedBall_zero_iff.mpr hz')
  rwa [LinearEquiv.symm_apply_apply] at hmem

end Ratner
