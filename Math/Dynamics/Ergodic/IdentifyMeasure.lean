module

public import Math.Dynamics.Ergodic.GenericPoint
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.Topology.Metrizable.Urysohn

/-!
# Identification of the homogeneous probability

A periodic generic point identifies the measure exactly. At the opposite
extreme, a transitive action of a connected group supplies the homogeneous
orbit for any subgroup if the measure is invariant under the whole group.
-/

public section

open Filter MeasureTheory Set MulAction
open scoped Topology

namespace Ratner

variable {G X : Type*} [Group G] [TopologicalSpace G] [TopologicalSpace X]
  [MulAction G X] [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

/-- The full group is a witness for the homogeneity conclusion on a transitive
space when it is connected and preserves the given probability. -/
theorem hasClosedHomogeneousOrbit_of_isPretransitive [ConnectedSpace G] [IsPretransitive G X]
    (h : ∀ g : G, MeasurePreserving (g • ·) μ μ) (U : Subgroup G) :
    μ.HasClosedHomogeneousOrbit U := by
  obtain ⟨x⟩ := nonempty_of_isProbabilityMeasure μ
  have hc : ConnectedSpace (⊤ : Subgroup G) :=
    isConnected_iff_connectedSpace.mp (show IsConnected ((⊤ : Subgroup G) : Set G) from
      isConnected_univ)
  have he : orbit (⊤ : Subgroup G) x = univ := by
    apply eq_univ_of_forall
    intro y
    obtain ⟨g, hg⟩ := exists_smul_eq G x y
    exact ⟨⟨g, Subgroup.mem_top _⟩, hg⟩
  exact ⟨⊤, x, le_top, isClosed_univ, hc, he.symm ▸ isClosed_univ, by simp [he], fun l ↦ h l⟩

variable [ContinuousSMul G X] [BorelSpace X] [LocallyCompactSpace X]
  [T2Space X] [SecondCountableTopology X] {u : ℝ → G} {x : X}

/-- If a generic point has positive period, its distribution is the normalized
time average over any positive period. -/
theorem IsGeneric.eq_timeAverageMeasure_of_return (hx : IsGeneric u μ x)
    (hu : Continuous u) (hmul : ∀ s t, u (s + t) = u s * u t)
    {p : ℝ} (hp : 0 < p) (h : u p • x = x) :
    μ = timeAverageMeasure (fun t ↦ u t • x) p := by
  have hq : Continuous (fun t ↦ u t • x) := hu.smul continuous_const
  have := isProbabilityMeasure_timeAverageMeasure hq hp
  apply Measure.ext_of_integral_eq_on_compactlySupported
  intro F
  have hf : Continuous (F : X → ℝ) := F.continuous
  rw [integral_timeAverageMeasure hq hp hf]
  have hper : Function.Periodic (fun t ↦ F (u t • x)) p :=
    (periodic_smul_of_return hmul h).comp F
  exact tendsto_nhds_unique (hx F hf F.hasCompactSupport)
    (hper.tendsto_intervalIntegral_div (hf.comp hq) hp)

/-- Positive measure of the set of periodic points identifies an ergodic
probability with one periodic orbit measure. -/
theorem eq_timeAverageMeasure_of_returns (hu : Continuous u) (hu0 : u 0 = 1)
    (hmul : ∀ s t, u (s + t) = u s * u t)
    [ErgodicSMul (Subgroup.oneParameterRange u hu0 hmul) X μ]
    (h : μ {y | ∃ t : ℝ, 0 < t ∧ u t • y = y} ≠ 0) :
    ∃ (x : X) (p : ℝ), 0 < p ∧ u p • x = x ∧
      μ = timeAverageMeasure (fun t ↦ u t • x) p := by
  obtain ⟨x, ⟨p, hp, hx⟩, hg⟩ := ((frequently_ae_mem_iff.mpr h).and_eventually
    (ae_isGeneric (μ := μ) hu hu0 hmul)).exists
  exact ⟨x, p, hp, hx, hg.eq_timeAverageMeasure_of_return hu hmul hp hx⟩

end Ratner
