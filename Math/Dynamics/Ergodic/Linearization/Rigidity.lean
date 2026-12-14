module

public import Math.Dynamics.Ergodic.Linearization.ExpDiff
public import Math.Dynamics.Ergodic.Linearization.Separation
public import Math.Dynamics.Ergodic.Linearization.Returns

/-!
# Rigidity from first-order return displacements

The displacement along the flow is polynomial in time. Its transverse
projection is bounded along late returns, so that projection vanishes.
Density of returns then forces the transverse variation of the chart
itself to vanish.
-/

@[expose] public section

open Set Filter Topology NormedSpace Metric MulAction Polynomial

attribute [local instance] TauCeti.normedAlgebraRatOfReal

namespace Ratner

variable {k : ℕ} {G R X : Type*} [Group G] [NormedRing R] [NormedAlgebra ℝ R]
  [FiniteDimensional ℝ R] {ρ : G →* Rˣ} {H : Subgroup G}
  {B A : (Fin k → ℝ) →L[ℝ] R} {P : R →L[ℝ] (Fin k → ℝ)}
  [TopologicalSpace G] [MulAction G X] {x : X}

/-- Conjugation by the exponential line has polynomial coordinates. -/
def HasPolynomialConjugation (v : R) : Prop :=
  ∀ (w : R) (L : R →ₗ[ℝ] ℝ), ∃ p : ℝ[X],
    ∀ t, p.eval t = L (conjLinear (TauCeti.expUnit (t • v)) w)

/-- A perturbation of a return from time `t` to coordinate `z`.
Both the flow generator and the coordinate map vary with the frame. -/
noncomputable def returnDisplacement (B A : (Fin k → ℝ) →L[ℝ] R) (c : Fin k → ℝ)
    (t : ℝ) (z : Fin k → ℝ) : R :=
  conjLinear (TauCeti.expUnit (B z))⁻¹
    (expDiff (t • B c) (t • A c) - expDiff (B z) (A z))

omit [FiniteDimensional ℝ R] in
/-- Joint continuity of conjugation in the unit and the vector. -/
theorem continuous_conjLinear :
    Continuous (fun p : Rˣ × R ↦ conjLinear p.1 p.2) :=
  ((Units.continuous_val.comp continuous_fst).mul continuous_snd).mul
    (Units.continuous_val.comp continuous_fst.inv)

theorem continuous_returnDisplacement (B A : (Fin k → ℝ) →L[ℝ] R)
    (c : Fin k → ℝ) (t : ℝ) :
    Continuous (returnDisplacement B A c t) :=
  continuous_conjLinear.comp (((TauCeti.continuous_expUnit.comp B.continuous).inv).prodMk
    (continuous_const.sub (continuous_expDiff.comp (B.continuous.prodMk A.continuous))))

variable (hρ : IsClosedEmbedding ρ) (h : IsTangentFrame ρ H B P)

include hρ h in
theorem IsTangentFrame.projection_conj_exp (z : Fin k → ℝ) (u : R) :
    transverseProjection B P (conjLinear (TauCeti.expUnit (B z)) (transverseProjection B P u)) =
      transverseProjection B P (conjLinear (TauCeti.expUnit (B z)) u) := by
  let J := transverseProjection B P
  change J (conjLinear _ (u - B (P u))) = _
  have hh : conjLinear (TauCeti.expUnit (B z)) (B (P u)) ∈ linearTangent ρ H := by
    rw [← h.map_exp hρ z]
    have hm := h.exp_mem hρ z
    exact conjLinear_mem_linearTangent hρ h.closed h.closed _ (fun _ ha ↦
      H.mul_mem (H.mul_mem hm ha) (H.inv_mem hm)) (h.mem _)
  rw [map_sub, map_sub, show J _ = 0 from
    (h.transverseProjection_eq_zero_iff _).mpr hh, sub_zero]

include hρ h in
theorem IsTangentFrame.projection_flow_displacement (A : (Fin k → ℝ) →L[ℝ] R)
    (c : Fin k → ℝ) (t : ℝ) (z : Fin k → ℝ) :
    transverseProjection B P (expDiff (t • B c) (t • A c)) =
      transverseProjection B P (conjLinear (TauCeti.expUnit (B z))
        (transverseProjection B P (returnDisplacement B A c t z)) +
          expDiff (B z) (A z)) := by
  rw [map_add, h.projection_conj_exp hρ, returnDisplacement,
    ← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one]
  simp

private theorem frequently_bounded_of_finite_returns (B A : (Fin k → ℝ) →L[ℝ] R)
    (c : Fin k → ℝ) (P : R →L[ℝ] (Fin k → ℝ)) (S : Set R) (hs : S.Finite)
    (hr : ∀ T : ℝ, ∃ t ≥ T, ∃ z ∈ closedBall (0 : Fin k → ℝ) 1,
      transverseProjection B P (returnDisplacement B A c t z) ∈ S)
    (he : ∀ t z, transverseProjection B P (expDiff (t • B c) (t • A c)) =
      transverseProjection B P (conjLinear (TauCeti.expUnit (B z))
        (transverseProjection B P (returnDisplacement B A c t z)) +
          expDiff (B z) (A z))) :
    ∃ M : ℝ, ∃ᶠ t : ℝ in atTop, ‖transverseProjection B P (expDiff (t • B c) (t • A c))‖ ≤ M := by
  let f (p : (Fin k → ℝ) × R) :=
    transverseProjection B P (conjLinear (TauCeti.expUnit (B p.1)) p.2 +
      expDiff (B p.1) (A p.1))
  have hc : Continuous f :=
    (transverseProjection B P).continuous.comp
      ((continuous_conjLinear.comp
        ((TauCeti.continuous_expUnit.comp (B.continuous.comp continuous_fst)).prodMk
          continuous_snd)).add
        ((continuous_expDiff.comp (B.continuous.prodMk A.continuous)).comp continuous_fst))
  obtain ⟨M, hM⟩ := ((isCompact_closedBall (0 : Fin k → ℝ) 1).prod hs.isCompact)
    |>.exists_bound_of_continuousOn hc.continuousOn
  refine ⟨M, frequently_atTop.mpr fun T ↦ ?_⟩
  obtain ⟨t, ht, z, hz, hs'⟩ := hr T
  refine ⟨t, ht, ?_⟩
  rw [he t z]
  exact hM (z, transverseProjection B P (returnDisplacement B A c t z)) ⟨hz, hs'⟩

/-- A dense line with polynomial conjugation in a subgroup orbit. -/
def HasDensePolynomialLine (ρ : G →* Rˣ) [TopologicalSpace X] (H : Subgroup G) (x : X) : Prop :=
  ∃ v ∈ linearTangent ρ H, HasPolynomialConjugation v ∧
    HasDenseTails (fun t : ℝ ↦ linearExp ρ (t • v)) H x

include hρ h in
private theorem transverse_return_zero
    (c : Fin k → ℝ)
    (hp : HasPolynomialConjugation (B c))
    {S : Set R} (hs : S.Finite)
    (hd : ∀ᶠ z in 𝓝 (0 : Fin k → ℝ), ∀ T : ℝ,
      z ∈ closure {w | ∃ t ≥ T, transverseProjection B P (returnDisplacement B A c t w) ∈ S}) :
    ∀ᶠ z in 𝓝 (0 : Fin k → ℝ), transverseProjection B P (expDiff (B z) (A z)) = 0 := by
  have hr (T : ℝ) : ∃ t ≥ T, ∃ z ∈ closedBall (0 : Fin k → ℝ) 1,
      transverseProjection B P (returnDisplacement B A c t z) ∈ S := by
    obtain ⟨z, hz, t, ht, he⟩ := mem_closure_iff_nhds.mp
      (hd.self_of_nhds T) _ (closedBall_mem_nhds _ one_pos)
    exact ⟨t, ht, z, hz, he⟩
  obtain ⟨M, hb⟩ := frequently_bounded_of_finite_returns B A c P S hs hr
    (h.projection_flow_displacement hρ A c)
  let J := transverseProjection B P
  have ht := expDiff_eq_zero_of_frequently_bounded (B c) (A c) J (hp (A c)) hb
  let f (z : Fin k → ℝ) := J (returnDisplacement B A c 0 z)
  have hc : Continuous f := J.continuous.comp (continuous_returnDisplacement B A c 0)
  have he (t : ℝ) (z : Fin k → ℝ) :
      J (returnDisplacement B A c t z) = f z := by
    have hp' := h.projection_conj_exp hρ (-z) (expDiff (t • B c) (t • A c))
    rw [map_neg, TauCeti.expUnit_neg, show transverseProjection B P _ = 0 from ht t,
      map_zero, map_zero] at hp'
    change J (returnDisplacement B A c t z) = J (returnDisplacement B A c 0 z)
    simp only [returnDisplacement, zero_smul, expDiff_zero, map_sub, map_zero]
    rw [show J _ = 0 from hp'.symm]
  have hf : ∀ᶠ z in 𝓝 (0 : Fin k → ℝ), f z ∈ S := by
    filter_upwards [hd] with z hz
    apply (hs.isClosed.preimage hc).closure_subset
    refine closure_mono ?_ (hz 0)
    rintro w ⟨t, _, hw⟩
    exact (show f w ∈ S from he t w ▸ hw)
  have hf0 : f 0 = 0 := by simp [f, returnDisplacement]
  have hopen : IsOpen (S \ {0})ᶜ := (hs.sdiff.isClosed).isOpen_compl
  have hmem : f 0 ∈ (S \ {0})ᶜ := by simp [hf0]
  filter_upwards [hf, hc.continuousAt (hopen.mem_nhds hmem)] with z hz hz'
  have hz0 : f z = 0 := by
    by_contra hne
    exact hz' ⟨hz, hne⟩
  have hz' := h.projection_flow_displacement hρ A c 0 z
  rw [show transverseProjection B P (returnDisplacement B A c 0 z) = 0 from hz0,
    map_zero, zero_add, zero_smul, zero_smul, expDiff_zero, map_zero] at hz'
  exact hz'.symm

include hρ h in
/-- If all first-order returns have finitely many transverse
displacements, the frame cannot vary transversely. -/
theorem eq_zero_of_finite_return_displacements
    (c : Fin k → ℝ) (hp : HasPolynomialConjugation (B c))
    (ha : ∀ z, P (A z) = 0) {S : Set R} (hs : S.Finite)
    (hd : ∀ᶠ z in 𝓝 (0 : Fin k → ℝ), ∀ T : ℝ,
      z ∈ closure {w | ∃ t ≥ T, transverseProjection B P (returnDisplacement B A c t w) ∈ S}) :
    A = 0 := by
  ext z
  have ht : Tendsto (fun t : ℝ ↦ t • z) (𝓝 0) (𝓝 0) := by
    simpa using (tendsto_id (x := 𝓝 (0 : ℝ))).smul_const z
  have hh := ht.eventually (transverse_return_zero hρ h c hp hs hd)
  let J := transverseProjection B P
  have he : (fun t : ℝ ↦ J (expDiff (t • B z) (t • A z))) =ᶠ[𝓝 0] 0 := by
    filter_upwards [hh] with t h
    rw [map_smul, map_smul] at h
    exact h
  have hd' : HasDerivAt (fun t : ℝ ↦ J (expDiff (t • B z) (t • A z))) (J (A z)) 0 :=
    J.hasFDerivAt.comp_hasDerivAt _ (hasDerivAt_expDiff_zero _ _)
  have hz := (hd'.congr_of_eventuallyEq he.symm).unique (hasDerivAt_const (0 : ℝ) (0 : R))
  change A z - B (P (A z)) = 0 at hz
  rw [ha, map_zero, sub_zero] at hz
  exact hz

end Ratner
