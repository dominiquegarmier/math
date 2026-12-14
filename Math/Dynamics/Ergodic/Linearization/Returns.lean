module

public import Math.Dynamics.Ergodic.Linearization.PatchLimit
import Mathlib.Topology.Algebra.Group.OpenMapping
import Mathlib.Topology.Baire.LocallyCompactRegular

/-!
# Returns to an exponential chart

Density of every forward tail in a closed subgroup orbit gives
arbitrarily late returns in each open part of a small exponential chart.
-/

@[expose] public section

open Set Filter Topology NormedSpace Metric MulAction

attribute [local instance] TauCeti.normedAlgebraRatOfReal

namespace Ratner

variable {G R X : Type*} [Group G] [TopologicalSpace X] [MulAction G X]
  {H : Subgroup G} {x : X} {u : ℝ → G}

/-- Every forward tail of a trajectory is dense in the subgroup orbit. -/
def HasDenseTails (u : ℝ → G) (H : Subgroup G) (x : X) : Prop :=
  ∀ T : ℝ, orbit H x ⊆ closure ((fun t ↦ u t • x) '' Ici T)

variable [TopologicalSpace G] [IsTopologicalGroup G] [ContinuousSMul G X]
  [LocallyCompactSpace G] [SecondCountableTopology G]
  [LocallyCompactSpace X] [T2Space X]

/-- A return to the orbit can be lifted to any open set of subgroup
elements above the target point. -/
theorem HasDenseTails.exists_return (hd : HasDenseTails u H x)
    (hH : IsClosed (H : Set G)) (ho : IsClosed (orbit H x)) (hu : ∀ t, u t ∈ H)
    (a : H) {V : Set H} (hv : V ∈ 𝓝 a) (T : ℝ) :
    ∃ t : ℝ, T ≤ t ∧ ∃ b ∈ V, b • x = u t • x := by
  have : SigmaCompactSpace H := hH.sigmaCompactSpace
  have : LocallyCompactSpace (orbit H x) := ho.locallyCompactSpace
  have : ContinuousSMul H (orbit H x) :=
    ⟨continuous_induced_rng.mpr ((continuous_subtypeVal.comp continuous_fst).smul
      (continuous_subtypeVal.comp continuous_snd))⟩
  let x₀ : orbit H x := ⟨x, mem_orbit_self x⟩
  let q (t : ℝ) : orbit H x := ⟨u t • x, (⟨⟨u t, hu t⟩, rfl⟩ : u t • x ∈ orbit H x)⟩
  have hv' := (isOpenMap_smul_of_sigmaCompact x₀ (G := H)).image_mem_nhds hv
  have hc : a • x₀ ∈ closure (q '' Ici T) := by
    rw [closure_subtype, image_image]
    exact hd T (mem_orbit x a)
  obtain ⟨_, ⟨b, hb, he⟩, t, ht, rfl⟩ := mem_closure_iff_nhds.mp hc _ hv'
  exact ⟨t, ht, b, hb, congrArg Subtype.val he⟩

variable {k : ℕ} [NormedRing R] [NormedAlgebra ℝ R] [FiniteDimensional ℝ R]
  {ρ : G →* Rˣ} (hρ : IsClosedEmbedding ρ)
  {B : (Fin k → ℝ) →L[ℝ] R} {P : R →L[ℝ] (Fin k → ℝ)}
  (h : IsTangentFrame ρ H B P)

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [SecondCountableTopology G] in
include hρ h in
/-- Near zero the frame chart sends every neighborhood to a
neighborhood in the subgroup. -/
theorem IsTangentFrame.eventually_image_mem_nhds :
    ∀ᶠ z in 𝓝 (0 : Fin k → ℝ), ∀ A ∈ 𝓝 z,
      (fun w ↦ (⟨linearExp ρ (B w), h.exp_mem hρ w⟩ : H)) '' A ∈
        𝓝 (⟨linearExp ρ (B z), h.exp_mem hρ z⟩ : H) := by
  let f : (Fin k → ℝ) → H := fun z ↦ ⟨_, h.exp_mem hρ z⟩
  let q (b : H) := (ρ b.val).val
  let p (b : H) := P (log (q b))
  have hf : Tendsto f (𝓝 0) (𝓝 1) := by
    have hc : Continuous f := (h.continuous_exp hρ).subtype_mk _
    simpa only [show f 0 = 1 by apply Subtype.ext; simp [f, linearExp_zero hρ]] using hc.tendsto 0
  have hq : Continuous q := Units.continuous_val.comp (hρ.continuous.comp continuous_subtypeVal)
  have hq' : Tendsto q (𝓝 1) (𝓝 1) := by simpa [q] using hq.tendsto 1
  have he : ∀ᶠ b in 𝓝 (1 : H), f (p b) = b := by
    filter_upwards [eventually_log_mem_linearTangent hρ h.closed,
      hq'.eventually (eventually_exp_log R)] with b hb hb'
    apply Subtype.ext
    change linearExp ρ (B (P (log (ρ b.val).val))) = b.val
    rw [h.right_inv hb]
    apply linearExp_of_eq hρ
    apply Units.ext
    rw [TauCeti.expUnit_coe]
    exact hb'.symm
  have hp : ∀ᶠ b in 𝓝 (1 : H), ContinuousAt p b := by
    filter_upwards [hq'.eventually (analyticAt_log_one ℝ R).eventually_analyticAt] with b hb
    exact P.continuous.continuousAt.comp (hb.continuousAt.comp hq.continuousAt)
  have ht : Tendsto B (𝓝 0) (𝓝 0) := by simpa using B.continuous.tendsto 0
  filter_upwards [hf.eventually (eventually_eventually_nhds.mpr he), hf.eventually hp,
    ht.eventually (eventually_log_exp R)] with z he' hp' hz
  intro A ha
  have hez : p (f z) = z := by
    change P (log (ρ (linearExp ρ (B z))).val) = z
    rw [h.map_exp hρ, TauCeti.expUnit_coe, hz, h.left_inv z]
  have ha' : A ∈ 𝓝 (p (f z)) := hez.symm ▸ ha
  filter_upwards [hp' ha', he'] with b hb hb'
  exact ⟨p b, hb, hb'⟩

include hρ h in
/-- In a neighborhood of zero in the frame, return coordinates from
each forward tail are dense. -/
theorem HasDenseTails.eventually_mem_closure_returns (hd : HasDenseTails u H x)
    (ho : IsClosed (orbit H x)) (hu : ∀ t, u t ∈ H) :
    ∀ᶠ z in 𝓝 (0 : Fin k → ℝ), ∀ T : ℝ,
      z ∈ closure {w | ∃ t : ℝ, T ≤ t ∧ linearExp ρ (B w) • x = u t • x} := by
  filter_upwards [h.eventually_image_mem_nhds hρ] with z hz
  intro T
  apply mem_closure_iff_nhds.mpr
  intro A ha
  obtain ⟨t, ht, _, ⟨w, hw, rfl⟩, he⟩ :=
    hd.exists_return h.closed ho hu _ (hz A ha) T
  exact ⟨w, hw, t, ht, he⟩

end Ratner
