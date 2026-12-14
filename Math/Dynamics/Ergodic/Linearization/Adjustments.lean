module

public import Math.Dynamics.Ergodic.Linearization.Transverse
public import Math.Dynamics.Ergodic.Linearization.ChartVisits
public import Math.Dynamics.Ergodic.Linearization.AnalyticNull
public import Math.Dynamics.Ergodic.AlgebraicSupport.Returns
import Math.Topology.Algebra.Group.LinearComponents

/-!
# Transverse returns outside an algebraic set

Take a large measurable set. First choose a small return outside the
exceptional algebraic set. Correct this return on the left and right
by elements of the invariant subgroup. Simultaneous visits preserve
the return property. Analyticity preserves avoidance for almost all
left parameters.
-/

public section

open Set Filter Topology Metric NormedSpace MeasureTheory MulAction
open scoped NNReal ENNReal Matrix.Norms.Operator

attribute [local instance] TauCeti.normedAlgebraRatOfReal

namespace Ratner

variable {k : ℕ} {G R X ι : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [NormedRing R] [NormedAlgebra ℝ R] [FiniteDimensional ℝ R] {N : Subgroup G}

section Chart

variable {ρ : G →* Rˣ} (hρ : IsClosedEmbedding ρ)
  {B : (Fin k → ℝ) →L[ℝ] R} {P : R →L[ℝ] (Fin k → ℝ)}
  (h : IsTangentFrame ρ N B P)

include hρ h in
/-- For all small displacements the transverse correction is defined
on a common ball and has a uniform inverse Lipschitz bound. -/
theorem IsTangentFrame.exists_correction :
    ∃ r : ℝ, 0 < r ∧ ∀ V ∈ 𝓝 (1 : G), ∀ᶠ g in 𝓝 (1 : G),
      ∃ θ : (Fin k → ℝ) → Fin k → ℝ,
        MapsTo θ (closedBall 0 r) (closedBall 0 1) ∧
        (∀ u ∈ closedBall (0 : Fin k → ℝ) r, ∀ w ∈ closedBall (0 : Fin k → ℝ) r,
          ‖u - w‖ ≤ 2 * ‖θ u - θ w‖) ∧
        ∀ u ∈ closedBall (0 : Fin k → ℝ) r,
          linearExp ρ (B u) * g * (linearExp ρ (B (θ u)))⁻¹ ∈ V ∧
          P ((ρ (linearExp ρ (B u) * g * (linearExp ρ (B (θ u)))⁻¹)).val - 1) = 0 := by
  obtain ⟨φ, r, hr, he, hs⟩ := exists_right_correction h.left_inv
  let D := closedBall (0 : Fin k → ℝ) r
  let f (u) := linearExp ρ (B u)
  let θ (g : G) (u) := φ (u, (ρ g).val)
  let F (p : (Fin k → ℝ) × G) := f p.1 * p.2 * (f (θ p.2 p.1))⁻¹
  have hf : Continuous f := h.continuous_exp hρ
  have hc : Continuous (fun g ↦ (ρ g).val) := Units.continuous_val.comp hρ.continuous
  refine ⟨r, hr, fun V hv ↦ ?_⟩
  have hD : D ×ˢ {(1 : G)} ⊆ interior (F ⁻¹' V) := by
    rintro ⟨u, g⟩ ⟨hu, hg⟩
    obtain rfl := mem_singleton_iff.mp hg
    have ht : ContinuousAt (fun p : (Fin k → ℝ) × G ↦ θ p.2 p.1) (u, 1) :=
      (he u hu).2.comp_of_eq
        (continuous_fst.prodMk (hc.comp continuous_snd)).continuousAt (by simp)
    have hh : ContinuousAt F (u, 1) :=
      ((hf.comp continuous_fst).continuousAt.mul continuous_snd.continuousAt).mul
        (hf.continuousAt.comp ht).inv
    apply mem_interior_iff_mem_nhds.mpr
    exact hh (by simpa [F, θ, (he u hu).1] using hv)
  obtain ⟨Z, W, _, hw, hz, h₁, hsub⟩ :=
    generalized_tube_lemma (isCompact_closedBall _ _) isCompact_singleton isOpen_interior hD
  have ht := hc.tendsto 1
  simp only [map_one, Units.val_one] at ht
  filter_upwards [ht.eventually hs, hw.mem_nhds (h₁ rfl)] with g hg hw'
  refine ⟨θ g, fun _ hu ↦ (hg.1 _ hu).1, hg.2, fun u hu ↦ ?_⟩
  have hh := interior_subset (hsub (show (u, g) ∈ Z ×ˢ W from ⟨hz hu, hw'⟩))
  refine ⟨hh, ?_⟩
  rw [← h.exp_neg hρ, map_mul, map_mul, h.map_exp hρ, h.map_exp hρ,
    Units.val_mul, Units.val_mul, TauCeti.expUnit_coe, TauCeti.expUnit_coe]
  exact (hg.1 u hu).2

end Chart

variable [Fintype ι] [DecidableEq ι] [TopologicalSpace X] [MeasurableSpace X]
  [BorelSpace X] [SecondCountableTopology X] [MulAction G X] [ContinuousSMul G X]
  [IsPretransitive G X] {ρ : G →* Matrix.GeneralLinearGroup ι ℝ}
  (hρ : IsClosedEmbedding ρ) (hN : IsClosed (N : Set G))
  (π : Matrix ι ι ℝ →ₗ[ℝ] linearTangent ρ N)
  (hπ : π.comp (linearTangent ρ N).subtype = LinearMap.id)
  (μ : Measure X) [IsProbabilityMeasure μ] [SMulInvariantMeasure N X μ]
  (x : X) (hmin : MinimalSupport (matrixCoordinates ρ) x μ univ)

include hρ hN hπ hmin in
/-- Every sufficiently large measurable set has small returns whose
displacements are transverse to the invariant subgroup and avoid the
specified proper right-invariant algebraic set. -/
theorem exists_adjusted_returns :
    ∃ ε : ℝ≥0∞, 0 < ε ∧ ∀ Q : Set X, MeasurableSet Q → μ Qᶜ < ε →
      ∀ S : Set G, AlgebraicSet (matrixCoordinates ρ) S → S ≠ univ →
      (∀ g ∈ S, ∀ n ∈ N, g * n ∈ S) →
      ∃ g : ℕ → G, Tendsto g atTop (𝓝 1) ∧
        ∀ i, g i ∉ S ∧ π ((ρ (g i)).val - 1) = 0 ∧ ∃ y ∈ Q, g i • y ∈ Q := by
  have := secondCountableTopology_of_closed_linear hρ
  obtain ⟨k, B, P, h, hp⟩ := exists_frame_of_projection hN π hπ
  let f (u) := linearExp ρ (B u)
  have hμ (u) : MeasurePreserving (f u • ·) μ μ :=
    measurePreserving_smul (⟨_, h.exp_mem hρ u⟩ : N) μ
  obtain ⟨r, hr, hcorr⟩ := h.exists_correction hρ
  obtain ⟨ε, hε, hpair⟩ := exists_chart_pairs (h.continuous_exp hρ) hμ hr
  refine ⟨ε, hε, fun Q hQ hq S hS hs hn ↦ ?_⟩
  obtain ⟨A, ha, hA⟩ := hpair Q hQ hq
  have horb : orbit (⊤ : Subgroup G) x = univ := by
    apply eq_univ_of_forall
    intro y
    obtain ⟨g, rfl⟩ := exists_smul_eq G x y
    exact ⟨⟨g, trivial⟩, rfl⟩
  obtain ⟨z, ⟨hz, _⟩, hret⟩ := exists_dense_returns (H := ⊤) hmin
    (algebraicTranslations_matrixCoordinates ρ) (by simp [horb]) ha
  have hsmall (V : Set G) (hv : V ∈ 𝓝 (1 : G)) :
      ∃ b ∈ V, b ∉ S ∧ π ((ρ b).val - 1) = 0 ∧ ∃ y ∈ Q, b • y ∈ Q := by
    obtain ⟨a, _, ⟨θ, ht, hb, hc⟩, hnot, haz⟩ := hret _ (hcorr V hv) S hS
      (fun he ↦ hs (eq_univ_of_forall fun g ↦ he (Subgroup.mem_top g)))
    obtain ⟨u, hu, hgood, hx, hy⟩ := hA _ haz _ hz θ ht hb _
      (h.ae_mul_notMem_algebraic hρ hS hnot)
    obtain ⟨hv', he⟩ := hc u hu
    refine ⟨_, hv', ?_, (hp _).mp he, _, hy, ?_⟩
    · intro hbad
      have hh := hn _ hbad _ (h.exp_mem hρ (θ u))
      rw [inv_mul_cancel_right] at hh
      exact hgood hh
    rw [mul_smul, inv_smul_smul, mul_smul]
    exact hx
  obtain ⟨V, hV⟩ := (𝓝 (1 : G)).exists_antitone_basis
  choose g hg hg' using fun i ↦ hsmall (V i) (hV.mem i)
  exact ⟨g, hV.tendsto hg, hg'⟩

end Ratner
