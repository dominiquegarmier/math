module

public import Mathlib.MeasureTheory.Group.LIntegral
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Topology.Algebra.MulAction
import Mathlib.Topology.Algebra.Group.OpenMapping
import Mathlib.Topology.Baire.LocallyCompactRegular

/-!
# Volumes of injective orbit charts

Let a unimodular group act transitively and preserve a finite measure.
The volume of an injective chart is proportional to the Haar measure
of its parameter set. We compare two charts by integrating the overlap
of one chart with a translate of the other.
-/

public section

open MeasureTheory Set
open scoped Topology ENNReal Pointwise

namespace Ratner

variable {G X : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [SecondCountableTopology G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X] [MulAction G X] [ContinuousSMul G X]
  [MulAction.IsPretransitive G X] (m : Measure G)
  [SFinite m] [m.IsMulRightInvariant] [m.IsInvInvariant]
  (μ : Measure X) [SFinite μ] [SMulInvariantMeasure G X μ]
  {U W : Set G}

omit [m.IsInvInvariant] [SMulInvariantMeasure G X μ] in
/-- Integrating chart overlaps against right Haar measure gives the product
of the two volumes. Only the chart on the domain must be injective. -/
theorem lintegral_chart_inter (x : X) (hU : IsOpen U) (hW : IsOpen W)
    (hi : InjOn (fun g : G ↦ g • x) U) :
    (∫⁻ g, μ ((fun h : G ↦ h • x) '' (U ∩ (g * ·) ⁻¹' W)) ∂m) =
      m W * μ ((fun h : G ↦ h • x) '' U) := by
  let S := {p : G × X | ∃ u ∈ U, u • x = p.2 ∧ p.1 * u ∈ W}
  have ho : IsOpenMap (fun h : G ↦ h • x) := isOpenMap_smul_of_sigmaCompact x
  have hS : IsOpen S := by
    have he : S = Prod.map id (fun h : G ↦ h • x) ''
        {p : G × G | p.2 ∈ U ∧ p.1 * p.2 ∈ W} := by
      ext ⟨g, y⟩
      constructor
      · rintro ⟨u, hu, rfl, hgu⟩
        exact ⟨(g, u), ⟨hu, hgu⟩, rfl⟩
      · rintro ⟨⟨g', u⟩, ⟨hu, hgu⟩, he⟩
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (show (g', u • x) = (g, y) from he)
        exact ⟨u, hu, rfl, hgu⟩
    rw [he]
    exact IsOpenMap.id.prodMap ho _ ((hU.preimage continuous_snd).inter
      (hW.preimage (continuous_fst.mul continuous_snd)))
  have hsec (g : G) : Prod.mk g ⁻¹' S =
      (fun h : G ↦ h • x) '' (U ∩ (g * ·) ⁻¹' W) := by
    ext y
    exact ⟨fun ⟨u, hu, hux, hgu⟩ ↦ ⟨u, ⟨hu, hgu⟩, hux⟩,
      fun ⟨u, ⟨hu, hgu⟩, hux⟩ ↦ ⟨u, hu, hux, hgu⟩⟩
  simp_rw [← hsec]
  rw [← Measure.prod_apply hS.measurableSet, Measure.prod_apply_symm hS.measurableSet,
    ← setLIntegral_const, ← lintegral_indicator (ho U hU).measurableSet]
  apply lintegral_congr
  intro y
  by_cases hy : y ∈ (fun h : G ↦ h • x) '' U
  · rw [indicator_of_mem hy]
    obtain ⟨u, hu, rfl⟩ := hy
    have he : ((fun g : G ↦ (g, u • x)) ⁻¹' S) = (· * u) ⁻¹' W := by
      ext g
      constructor
      · rintro ⟨v, hv, h, hgv⟩
        exact hi hv hu h ▸ hgv
      · exact fun hg ↦ ⟨u, hu, rfl, hg⟩
    rw [he, measure_preimage_mul_right]
  rw [indicator_of_notMem hy]
  have he : (fun g : G ↦ (g, y)) ⁻¹' S = ∅ := by
    apply eq_empty_of_forall_notMem
    rintro g ⟨u, hu, he, _⟩
    exact hy ⟨u, hu, he⟩
  rw [he, measure_empty]

/-- Two injective orbit charts based at the same point have the same ratio of
invariant volume to Haar volume. -/
theorem measure_chart_mul_eq (x : X) (hU : IsOpen U) (hW : IsOpen W)
    (hi : InjOn (fun g : G ↦ g • x) U) (hj : InjOn (fun g : G ↦ g • x) W) :
    m W * μ ((fun g : G ↦ g • x) '' U) = m U * μ ((fun g : G ↦ g • x) '' W) := by
  rw [← lintegral_chart_inter m μ x hU hW hi, ← lintegral_chart_inter m μ x hW hU hj,
    ← lintegral_inv_eq_self (μ := m)
      (fun g ↦ μ ((fun h : G ↦ h • x) '' (W ∩ (g * ·) ⁻¹' U)))]
  apply lintegral_congr
  intro g
  rw [← measure_smul μ g ((fun h : G ↦ h • x) '' (U ∩ (g * ·) ⁻¹' W))]
  congr 1
  ext y
  constructor
  · rintro ⟨_, ⟨u, ⟨hu, hgu⟩, rfl⟩, rfl⟩
    exact ⟨g * u, ⟨hgu, by simpa⟩, mul_smul ..⟩
  · rintro ⟨w, ⟨hw, hgw⟩, rfl⟩
    exact ⟨_, ⟨g⁻¹ * w, ⟨hgw, by simpa⟩, rfl⟩, by simp [mul_smul]⟩

/-- An open parameter set of positive finite Haar measure has the same volume
at any two points where the corresponding orbit charts are injective. -/
theorem measure_chart_eq_of_injOn {x y : X} (hU : IsOpen U)
    (h0 : m U ≠ 0) (ht : m U ≠ ∞)
    (hx : InjOn (fun g : G ↦ g • x) U) (hy : InjOn (fun g : G ↦ g • y) U) :
    μ ((fun g : G ↦ g • x) '' U) = μ ((fun g : G ↦ g • y) '' U) := by
  obtain ⟨a, rfl⟩ := MulAction.exists_smul_eq G x y
  have hj : InjOn (fun g : G ↦ g • x) ((· * a) '' U) := by
    rintro _ ⟨g, hg, rfl⟩ _ ⟨h, hh, rfl⟩ he
    exact congrArg (· * a) (hy hg hh (by simpa only [mul_smul] using he))
  have he := measure_chart_mul_eq m μ x hU (isOpenMap_mul_right a _ hU) hx hj
  rw [image_image, image_mul_right, measure_preimage_mul_right,
    ENNReal.mul_right_inj h0 ht] at he
  simpa only [mul_smul] using he

end Ratner
