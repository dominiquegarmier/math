module

public import Math.Dynamics.Ergodic.Linearization.NormalizerVolume
public import Math.Dynamics.Ergodic.Linearization.Incidence
import TauCeti.Topology.Algebra.Group.Subgroup
import Mathlib.Topology.Algebra.Group.OpenMapping
import Mathlib.Topology.Baire.LocallyCompactRegular

/-!
# Local rigidity of a normalized orbit

Suppose a polynomial flow has dense tails on a normalized orbit
through a point of the closure. Each nearby lift of the closure
normalizes the same subgroup.
-/

public section

open Set Filter Topology Metric MeasureTheory MulAction

namespace Ratner

variable {k d : ℕ} {G R X : Type*} [Group G] [NormedRing R] [NormedAlgebra ℝ R]
  [FiniteDimensional ℝ R] {ρ : G →* Rˣ} {H U : Subgroup G}
  {B : (Fin k → ℝ) →L[ℝ] R} {P : R →L[ℝ] (Fin k → ℝ)}
  [TopologicalSpace G] [IsTopologicalGroup G] (hρ : IsClosedEmbedding ρ)
  (h : IsTangentFrame ρ H B P) {u : ℝ → G} {v : R}

include hρ h in
/-- Transport the frame and its left inverse by a conjugation. -/
theorem IsTangentFrame.translated (g : G) :
    IsTangentFrame ρ (H.map (MulAut.conj g).toMonoidHom) (translatedFrame ρ g B)
      (P.comp (LinearMap.toContinuousLinearMap (conjLinear (ρ g⁻¹)))) := by
  refine ⟨isClosed_map_conj h.closed _, h.range_translatedFrame hρ g, fun z ↦ ?_⟩
  change P (conjLinear (ρ g⁻¹) (conjLinear (ρ g) (B z))) = z
  rw [← mul_apply_eq_comp, ← map_mul, ← map_mul, inv_mul_cancel, map_one, map_one]
  exact h.left_inv z

include hρ h in
theorem IsTangentFrame.mem_normalizer_of_range_eq [ConnectedSpace H]
    {g : G} (he : LinearMap.range (translatedFrame ρ g B).toLinearMap = linearTangent ρ H) :
    g ∈ Subgroup.normalizer (H : Set G) := by
  rw [h.range_translatedFrame hρ g] at he
  rw [Subgroup.mem_normalizer_iff_map_conj_eq]
  change H.map (MulAut.conj g).toMonoidHom = H
  have ht : Continuous (fun b : G ↦ g * b * g⁻¹) := by fun_prop
  have : ConnectedSpace (H.map (MulAut.conj g).toMonoidHom) :=
    isConnected_iff_connectedSpace.mp
      ((isConnected_iff_connectedSpace.mpr (inferInstanceAs (ConnectedSpace H))).image _
        ht.continuousOn)
  exact le_antisymm (le_of_linearTangent_le hρ (isClosed_map_conj h.closed g) h.closed he.le)
    (le_of_linearTangent_le hρ h.closed (isClosed_map_conj h.closed g) he.ge)

variable {W : G → Prop} (hU : GeneratedByFlows U W)
  (hp : ∀ u : ℝ → G, Continuous u → u 0 = 1 →
    (∀ s t, u (s + t) = u s * u t) → (∀ t, u t ∈ U ∧ W (u t)) →
    ∃ d, HasAdjointDegree ρ u d)
  (hn : U ≤ Subgroup.normalizer (H : Set G))
  [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
  [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MulAction G X]
  [ContinuousSMul G X] [IsPretransitive G X] {x y : X}
  [DiscreteTopology (stabilizer G y)]
  (hv : HasFiniteVolumeOrbit H x) (hvy : HasFiniteVolumeOrbit H y)
  (hu : IsPolynomialLine ρ u v d) (hne : v ≠ 0)
  (hd : (1 : G) ∈ denseLifts u H y)

include hρ hU hp hn hv hvy hu hne hd in
private theorem eventually_mem_normalizer_of_mem_orbit :
    ∀ᶠ b in 𝓝 (1 : G), b • y ∈ orbit U x → b ∈ Subgroup.normalizer (H : Set G) := by
  have : SecondCountableTopology (stabilizer G y) :=
    inferInstanceAs (SecondCountableTopology (stabilizer G y : Set G))
  have : Countable (stabilizer G y) := countable_of_Lindelof_of_discrete
  have : ConnectedSpace H := hv.connected
  obtain ⟨g, hg⟩ := exists_smul_eq G x y
  obtain ⟨B, P, h⟩ := exists_tangentFrame (ρ := ρ) hv.closed rfl
  obtain ⟨L, hL⟩ := exists_line_projection hne
  have hvg : HasFiniteVolumeOrbit (H.map (MulAut.conj g).toMonoidHom) y :=
    hg ▸ hv.conjugate g
  obtain ⟨η, hη, he⟩ := eventually_stabilizer_range_of_incidence hρ (h.translated hρ g)
    hvg 1 ‖frameMinors B‖ hL (· = linearTangent ρ H) (by
      intro J hJ hj hm
      have he' := hu.eq_of_incidence hρ hvy hd hJ hj.le hm
      subst J
      exact ⟨hu.hasDensePolynomialLine hρ hv.closed hd, rfl⟩)
  filter_upwards [he] with b hb
  rintro ⟨a, ha⟩
  let γ := b⁻¹ * a.val * g⁻¹
  have hγ : γ • y = y := by
    have hgy : g⁻¹ • y = x := by rw [← hg, inv_smul_smul]
    rw [show γ = _ from rfl, mul_smul, hgy, mul_smul, show a.val • x = _ from ha,
      inv_smul_smul]
  have he' : translatedFrame ρ (b * γ) (translatedFrame ρ g B) =
      translatedFrame ρ a.val B := by
    rw [← translatedFrame_mul]
    simp [γ, mul_assoc]
  have h₁ : ‖frameMinors (translatedFrame ρ (b * γ) (translatedFrame ρ g B))‖ ≤
      ‖frameMinors B‖ := by
    rw [he', h.translated_minors_normalizer hρ (hn a.property),
      h.det_frameChange_of_generated hρ hU hp hn a.property, one_smul]
  have h₂ : ‖frameMinors (L.comp (translatedFrame ρ (b * γ) (translatedFrame ρ g B)))‖ ≤ η := by
    rw [he']
    have hm := hu.conj_mem_linearTangent hρ hvy.closed hd
    rw [inv_one, map_one, map_one] at hm
    have ha' : H.map (MulAut.conj a.val).toMonoidHom = H :=
      Subgroup.mem_normalizer_iff_map_conj_eq.mp (hn a.property)
    rw [(hL _ (h.translatedFrame_injective _)).mpr (by
      rw [h.range_translatedFrame hρ, ha']; exact hm), norm_zero]
    exact hη.le
  have hr := hb γ hγ h₁ h₂
  rw [← translatedFrame_mul, show γ * g = b⁻¹ * a.val by simp [γ]] at hr
  have hh := h.mem_normalizer_of_range_eq hρ hr
  simpa using (Subgroup.normalizer (H : Set G)).mul_mem (hn a.property)
    ((Subgroup.normalizer (H : Set G)).inv_mem hh)

include hρ hU hp hn hv hvy hu hne hd in
/-- Every connected subgroup whose orbit stays in the closure
normalizes the subgroup of a dense line at that point. -/
theorem le_normalizer_of_orbit_subset_closure {J : Subgroup G} [ConnectedSpace J]
    (hs : orbit J y ⊆ closure (orbit U x)) :
    J ≤ Subgroup.normalizer (H : Set G) := by
  let N := Subgroup.normalizer (H : Set G)
  have hN : IsClosed (N : Set G) := Subgroup.isClosed_normalizer hv.closed
  have he := eventually_mem_normalizer_of_mem_orbit hρ hU hp hn hv hvy hu hne hd
  obtain ⟨V, hV, ho, h₁⟩ := mem_nhds_iff.mp he
  have hp' : (fun b : G ↦ b • y) ⁻¹' closure (orbit U x) =
      closure ((fun b : G ↦ b • y) ⁻¹' orbit U x) :=
    (isOpenMap_smul_of_sigmaCompact y).preimage_closure_eq_closure_preimage
      (continuous_id.smul continuous_const) _
  have hv' : ∀ b ∈ V, b • y ∈ closure (orbit U x) → b ∈ N := by
    intro b hb h
    have hh : b ∈ (fun b : G ↦ b • y) ⁻¹' closure (orbit U x) := h
    rw [hp'] at hh
    by_contra hn'
    obtain ⟨a, ha, ha'⟩ := mem_closure_iff_nhds.mp hh _
      ((ho.inter hN.isOpen_compl).mem_nhds ⟨hb, hn'⟩)
    exact ha.2 (hV ha.1 ha')
  let K := N.subgroupOf J
  have hk : IsOpen (K : Set J) := by
    apply K.isOpen_of_mem_nhds (g := 1)
    filter_upwards [continuous_subtypeVal.continuousAt (ho.mem_nhds h₁)]
      with b hb
    exact hv' b.val hb (hs (mem_orbit y b))
  have hall : (K : Set J) = univ := IsClopen.eq_univ ⟨K.isClosed_of_isOpen hk, hk⟩
    ⟨1, K.one_mem⟩
  intro b hb
  exact show (⟨b, hb⟩ : J) ∈ (K : Set J) from hall.symm ▸ mem_univ _

end Ratner
