module

public import Math.Dynamics.Ergodic.Linearization.Coordinates
public import Math.Dynamics.Ergodic.Linearization.OrbitVolume
import Math.Topology.Algebra.Group.DiscreteStabilizer
import Mathlib.Topology.Baire.LocallyCompactRegular
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Volume bounds for conjugate subgroup orbits

After a change of frame the determinant gives a lower bound for
the probability of a fixed coordinate ball over nearby points.
-/

@[expose] public section

open Set Filter Topology NormedSpace Metric MeasureTheory MulAction
open scoped NNReal ENNReal

attribute [local instance] TauCeti.normedAlgebraRatOfReal
attribute [local instance 100] LieRing.ofAssociativeRing

namespace Ratner

variable {k : ℕ} {G R X : Type*} [Group G] [NormedRing R] [NormedAlgebra ℝ R]
  [FiniteDimensional ℝ R] [MulAction G X] {ρ : G →* Rˣ} {H : Subgroup G}
  {B D : (Fin k → ℝ) →L[ℝ] R} {P Q : R →L[ℝ] (Fin k → ℝ)}

/-- The points of an orbit with coordinates in a given set. -/
noncomputable def expPatch (ρ : G →* Rˣ) (B : (Fin k → ℝ) →L[ℝ] R) (x : X)
    (A : Set (Fin k → ℝ)) : Set X :=
  (fun z ↦ linearExp ρ (B z) • x) '' A

/-- The coordinate map for conjugation, in source frame `B` and
target projection `Q`. -/
noncomputable def frameChange (ρ : G →* Rˣ) (B : (Fin k → ℝ) →L[ℝ] R)
    (g : G) (Q : R →L[ℝ] (Fin k → ℝ)) : (Fin k → ℝ) →ₗ[ℝ] (Fin k → ℝ) :=
  Q.toLinearMap ∘ₗ conjLinear (ρ g) ∘ₗ B.toLinearMap

variable [TopologicalSpace G] [IsTopologicalGroup G] (hρ : IsClosedEmbedding ρ)
  (h : IsTangentFrame ρ H B P) {g : G}
  (h' : IsTangentFrame ρ (H.map (MulAut.conj g).toMonoidHom) D Q)
  {x : X}

include hρ h h' in
theorem IsTangentFrame.apply_frameChange (v : Fin k → ℝ) :
    D (frameChange ρ B g Q v) = conjLinear (ρ g) (B v) :=
  h'.right_inv (by
    rw [linearTangent_map_conj hρ h.closed]
    exact ⟨_, h.mem v, rfl⟩)

include hρ h h' in
theorem IsTangentFrame.exp_frameChange (v : Fin k → ℝ) :
    linearExp ρ (D (frameChange ρ B g Q v)) = g * linearExp ρ (B v) * g⁻¹ := by
  apply hρ.injective
  rw [map_mul, map_mul, map_inv, h'.map_exp hρ, h.map_exp hρ, h.apply_frameChange hρ h']
  exact TauCeti.expUnit_units_conj (ρ g) _

include hρ h h' in
theorem IsTangentFrame.expPatch_frameChange (x : X) (A : Set (Fin k → ℝ)) :
    expPatch ρ D (g • x) (frameChange ρ B g Q '' A) =
      (g • ·) '' expPatch ρ B x A := by
  rw [expPatch, expPatch, image_image, image_image]
  simp only [h.exp_frameChange hρ h', mul_smul, inv_smul_smul]

variable [TopologicalSpace X] [ContinuousSMul G X]

omit [IsTopologicalGroup G] in
include hρ h in
theorem IsTangentFrame.isCompact_expPatch {A : Set (Fin k → ℝ)} (ha : IsCompact A) :
    IsCompact (expPatch ρ B x A) :=
  ha.image ((h.continuous_exp hρ).smul continuous_const)

variable [MeasurableSpace X] [BorelSpace X] {μ : Measure X}

omit [IsTopologicalGroup G] in
theorem smulInvariantMeasure_map_conj (g : G) [SMulInvariantMeasure H X μ] :
    SMulInvariantMeasure (H.map (MulAut.conj g).toMonoidHom) X (μ.map (g • ·)) := by
  constructor
  intro k S hS
  obtain ⟨a, ha, he⟩ := k.property
  change g * a * g⁻¹ = k.val at he
  have he' : (g • ·) ⁻¹' ((k • ·) ⁻¹' S) = (a • ·) ⁻¹' ((g • ·) ⁻¹' S) := by
    ext y
    change k.val • (g • y) ∈ S ↔ g • (a • y) ∈ S
    rw [← he, mul_smul, inv_smul_smul, mul_smul]
  rw [Measure.map_apply (measurable_const_smul g) (hS.preimage (measurable_const_smul k)),
    Measure.map_apply (measurable_const_smul g) hS, he']
  exact (measurePreserving_smul (⟨a, ha⟩ : H) μ).measure_preimage
    (hS.preimage (measurable_const_smul g)).nullMeasurableSet

omit [IsTopologicalGroup G] in
theorem map_smul_orbit_compl (g : G) (hμ : μ (orbit H x)ᶜ = 0) :
    μ.map (g • ·) (orbit (H.map (MulAut.conj g).toMonoidHom) (g • x))ᶜ = 0 := by
  refine nonpos_iff_eq_zero.mp (le_trans ((MeasurableEquiv.smul g).map_apply _).le
    ((measure_mono (preimage_compl.trans_subset ?_)).trans_eq hμ))
  apply compl_subset_compl.mpr
  rintro _ ⟨a, rfl⟩
  refine ⟨⟨g * a.val * g⁻¹, a.val, a.property, rfl⟩, ?_⟩
  change (g * a.val * g⁻¹) • (g • x) = g • (a.val • x)
  rw [mul_smul, inv_smul_smul, mul_smul]

omit [IsTopologicalGroup G] in
theorem map_smul_image (g : G) (S : Set X) :
    μ.map (g • ·) ((g • ·) '' S) = μ S := by
  refine ((MeasurableEquiv.smul g).map_apply _).trans ?_
  exact congrArg μ (preimage_image_eq S (MeasurableEquiv.smul g).injective)

variable [LocallyCompactSpace G] [SecondCountableTopology G] [T2Space G]
  [T2Space X] [DiscreteTopology (stabilizer G x)] [IsProbabilityMeasure μ]
  [SMulInvariantMeasure H X μ] (hμ : μ (orbit H x)ᶜ = 0)

include hρ h hμ in
/-- An injective chart at a point on an orbit of finite volume has positive mass. -/
theorem IsTangentFrame.measure_expPatch_pos {r : ℝ} (hr : 0 < r)
    (hi : InjOn (fun z ↦ linearExp ρ (B z) • x) (closedBall 0 r)) :
    0 < μ (expPatch ρ B x (closedBall 0 r)) := by
  have : SecondCountableTopology H := inferInstanceAs (SecondCountableTopology (H : Set G))
  have : LocallyCompactSpace H := h.closed.locallyCompactSpace
  have := discreteTopology_stabilizer_subgroup (y := x) H
  let _ := borel H
  have : BorelSpace H := ⟨rfl⟩
  have : SecondCountableTopology (stabilizer H x) :=
    inferInstanceAs (SecondCountableTopology (stabilizer H x : Set H))
  have : Countable (stabilizer H x) := countable_of_Lindelof_of_discrete
  obtain ⟨σ, hσ, hs⟩ := exists_measurable_orbit_section H x
  let a : OrbitLift H x μ := ⟨σ, hσ, hs, hμ⟩
  have := a.isHaarMeasure
  let V := (fun z ↦ (⟨linearExp ρ (B z), h.exp_mem hρ z⟩ : H)) '' closedBall 0 r
  have hv : IsCompact V :=
    (isCompact_closedBall _ _).image ((h.continuous_exp hρ).subtype_mk _)
  have hi' : InjOn (fun g : H ↦ g • x) V := by
    rintro _ ⟨v, hv, rfl⟩ _ ⟨w, hw, rfl⟩ he
    rw [hi hv hw he]
  have hpos := a.measure.measure_pos_of_mem_nhds (h.image_mem_nhds_one hρ hr)
  rw [a.measure_eq_of_injOn hv.measurableSet
    (hv.image (continuous_id.smul continuous_const)).measurableSet hi'
    (fun _ _ ↦ Iff.rfl)] at hpos
  unfold V at hpos
  rw [image_image] at hpos
  exact hpos

private lemma cancel_chart_volume {a d s m n b t K : ℝ≥0∞}
    (ha : 0 < a) (ha' : a ≠ ∞)
    (hK : 0 < K) (hK' : K ≠ ∞) (he : 0 < s) (he' : s ≠ ∞)
    (hl : a * m ≤ K * (b * s)) (hu : b * d ≤ K * (t * a) * n) :
    (m * d) / (K * K * s) ≤ t * n := by
  rw [ENNReal.div_le_iff (by positivity) (by finiteness),
    ← ENNReal.mul_le_mul_iff_right ha.ne' ha']
  calc
    _ = a * m * d := (mul_assoc ..).symm
    _ ≤ K * (b * s) * d := mul_le_mul_left hl d
    _ = K * (b * d) * s := by ac_rfl
    _ ≤ K * (K * (t * a) * n) * s := by gcongr
    _ = _ := by ac_rfl

variable [SecondCountableTopology X]

omit [LocallyCompactSpace G] [SecondCountableTopology G] [T2Space G]
    [DiscreteTopology (stabilizer G x)] in
include hρ h h' in
private theorem frameChange_estimate {K : ℝ≥0} {r : ℝ}
    {p q : (Fin k → ℝ) → (Fin k → ℝ) → Fin k → ℝ}
    (hc : HasChartBounds (fun z ↦ linearExp ρ (B z)) p K r)
    (hc' : HasChartBounds (fun z ↦ linearExp ρ (D z)) q K r)
    (hi : InjOn (fun z ↦ linearExp ρ (B z) • x) (closedBall 0 (K * (K * r))))
    (hi' : InjOn (fun z ↦ linearExp ρ (D z) • (g • x)) (closedBall 0 (K * (K * r))))
    (μ : Measure X) [IsProbabilityMeasure μ] [SMulInvariantMeasure H X μ] :
    (μ (expPatch ρ B x (closedBall 0 r)) * volume (closedBall (0 : Fin k → ℝ) r)) /
      ((K : ℝ≥0∞) ^ k * (K : ℝ≥0∞) ^ k * volume (closedBall (0 : Fin k → ℝ) (K * r))) ≤
        ENNReal.ofReal |(frameChange ρ B g Q).det| *
          μ.map (g • ·) (expPatch ρ D (g • x) (closedBall 0 (K * r))) := by
  let T := frameChange ρ B g Q
  have ht : T ⁻¹' closedBall 0 r ∈ 𝓝 0 :=
    T.continuous_of_finiteDimensional.continuousAt
      (by rw [map_zero]; exact closedBall_mem_nhds _ hc.pos)
  obtain ⟨s, hs, hs'⟩ := nhds_basis_closedBall.mem_iff.mp
    (inter_mem (closedBall_mem_nhds _ hc.pos) ht)
  let A := closedBall (0 : Fin k → ℝ) s
  have ha : IsCompact A := isCompact_closedBall _ _
  have hp (z) : MeasurePreserving (linearExp ρ (B z) • ·) μ μ :=
    measurePreserving_smul (⟨_, h.exp_mem hρ z⟩ : H) μ
  have := smulInvariantMeasure_map_conj (H := H) (μ := μ) g
  have hp' (z) : MeasurePreserving (linearExp ρ (D z) • ·) (μ.map (g • ·)) (μ.map (g • ·)) :=
    measurePreserving_smul
      (⟨_, h'.exp_mem hρ z⟩ : H.map (MulAut.conj g).toMonoidHom) _
  have hl := hc.lower hp hi ha (fun _ hz ↦ (hs' hz).1)
  have hu := hc'.upper hp' hi' (ha.image T.continuous_of_finiteDimensional)
    (image_subset_iff.mpr (fun _ hz ↦ (hs' hz).2))
  change μ.map _ (expPatch _ _ _ (T '' A)) * _ ≤ _ at hu
  rw [h.expPatch_frameChange hρ h', map_smul_image, Measure.addHaar_image_linearMap] at hu
  have hk := zero_lt_one.trans_le hc.one_le
  have hk' : 0 < (K : ℝ) := by exact_mod_cast hk
  have hpv {u : ℝ} (hu : 0 < u) : 0 < volume (closedBall (0 : Fin k → ℝ) u) :=
    volume.measure_pos_of_mem_nhds (closedBall_mem_nhds _ hu)
  exact cancel_chart_volume (hpv hs) ha.measure_lt_top.ne (by positivity) (by finiteness)
    (hpv (mul_pos hk' hc.pos)) (isCompact_closedBall _ _).measure_lt_top.ne hl hu

variable [LocallyCompactSpace X] [IsPretransitive G X]

include hρ h hμ in
/-- A fixed coordinate ball in a conjugate orbit has mass bounded
below by a constant divided by the absolute determinant. The constant
works for every conjugate through a nearby point and every frame
with the stated norm bounds. -/
theorem IsTangentFrame.exists_local_expPatch_bound (y : X) (N : ℝ≥0)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ c : ℝ≥0∞, 0 < c ∧ ∀ᶠ z in 𝓝 y, ∀ g : G, g • x = z →
      ∀ {D : (Fin k → ℝ) →L[ℝ] R} {Q : R →L[ℝ] (Fin k → ℝ)},
        IsTangentFrame ρ (H.map (MulAut.conj g).toMonoidHom) D Q →
        ‖D‖ ≤ N → ‖Q‖ ≤ N →
        c ≤ ENNReal.ofReal |(frameChange ρ B g Q).det| *
          μ.map (g • ·) (expPatch ρ D z (closedBall 0 δ)) := by
  have := discreteTopology_stabilizer_of_isPretransitive (G := G) x y
  obtain ⟨V, hv, hi⟩ := exists_injOn_orbit (y := x) (1 : G)
  obtain ⟨U, hu, W, hw, hj⟩ := exists_uniform_injOn_orbit (G := G) (y := y)
  let M := max 1 (max N (max ‖B‖₊ ‖P‖₊))
  have hm : 1 ≤ M := le_max_left ..
  obtain ⟨r, K, hr, hk, hK⟩ :=
    exists_uniform_chart_bounds (k := k) hρ (inter_mem hv hu) hm
  have kn : (1 : ℝ) ≤ K := by exact_mod_cast hk
  have kp : 0 < (K : ℝ) := zero_lt_one.trans_le kn
  let s := min r (δ / K)
  have hs : 0 < s := lt_min hr (div_pos hδ kp)
  have hsr : s ≤ r := min_le_left ..
  have hsδ : (K : ℝ) * s ≤ δ := (le_div_iff₀' kp).mp (min_le_right ..)
  have hb : ‖B‖ ≤ (M : ℝ) := by simp [M]
  have hp : ‖P‖ ≤ (M : ℝ) := by simp [M]
  have hn : (N : ℝ) ≤ (M : ℝ) := by simp [M]
  obtain ⟨⟨p, hc⟩, hmv, hiv⟩ := hK h hb hp s hs hsr
  have hi' : InjOn (fun z ↦ linearExp ρ (B z) • x) (closedBall 0 (K * (K * s))) :=
    hi.comp hiv (fun _ hz ↦ (hmv hz).1)
  have hsub := closedBall_subset_closedBall (α := Fin k → ℝ)
    (x := 0) ((le_mul_of_one_le_left hs.le kn).trans
      (le_mul_of_one_le_left (mul_nonneg kp.le hs.le) kn))
  have hpos := h.measure_expPatch_pos hρ hμ hs (hi'.mono hsub)
  refine ⟨(μ (expPatch ρ B x (closedBall 0 s)) * volume (closedBall (0 : Fin k → ℝ) s)) /
    ((K : ℝ≥0∞) ^ k * (K : ℝ≥0∞) ^ k * volume (closedBall (0 : Fin k → ℝ) (K * s))),
    ENNReal.div_pos (mul_ne_zero hpos.ne' (volume.measure_pos_of_mem_nhds
      (closedBall_mem_nhds _ hs)).ne') (ENNReal.mul_ne_top (by finiteness)
        (isCompact_closedBall _ _).measure_lt_top.ne), ?_⟩
  filter_upwards [hw] with z hz
  rintro g rfl D Q hd hd' hq
  obtain ⟨⟨q, hc'⟩, hmu, hiu⟩ := hK hd (hd'.trans hn) (hq.trans hn) s hs hsr
  have hj' : InjOn (fun z ↦ linearExp ρ (D z) • (g • x)) (closedBall 0 (K * (K * s))) :=
    (hj _ hz).comp hiu (fun _ hw ↦ (hmu hw).2)
  exact (frameChange_estimate hρ h hd hc hc' hi' hj' μ).trans
    (mul_le_mul_right (measure_mono (image_mono (closedBall_subset_closedBall hsδ))) _)

end Ratner
