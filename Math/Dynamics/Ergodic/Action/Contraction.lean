module

public import Math.Dynamics.Ergodic.Action.Transitive
public import Math.Dynamics.Ergodic.Action.Translate
public import Math.Dynamics.Ergodic.HomogeneousMeasure
public import Mathlib.Dynamics.BirkhoffSum.Average
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Topology.Metrizable.Urysohn
import TauCeti.Probability.Ergodic.PointwiseErgodic

/-!
# Uniqueness from a contracting subgroup

Let `a` act ergodically on an invariant probability `μ`. Suppose a second
probability `ν` is invariant under `a`. If the product of the contracting
subgroup of `a` with the stabilizer of `ν` contains an open set, the two
probabilities coincide. The proof compares Birkhoff averages along points
on the same contracting orbit.
-/

public section

open Filter MeasureTheory Set
open scoped Topology

namespace Ratner

variable {G X : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
  {a g : G} {f : X → ℝ}

/-- Birkhoff averages have vanishing difference along a contracting orbit. -/
theorem tendsto_birkhoffAverage_sub_of_tendsto_conj
    (hg : Tendsto (fun n : ℕ ↦ a ^ n * g * (a ^ n)⁻¹) atTop (𝓝 1))
    (hf : Continuous f) (hk : HasCompactSupport f) (x : X) :
    Tendsto (fun n ↦ birkhoffAverage ℝ (a • ·) f n (g • x) -
      birkhoffAverage ℝ (a • ·) f n x) atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℕ ↦ f (a ^ n • g • x) - f (a ^ n • x)) atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    have h1 := Metric.tendstoUniformly_iff.mp
      (tendstoUniformly_smul_of_hasCompactSupport hf hk (1 : G)) ε hε
    filter_upwards [hg.eventually h1] with n hn
    simpa [mul_smul, Real.dist_eq, abs_sub_comm] using hn (a ^ n • x)
  simpa only [birkhoffAverage, birkhoffSum, smul_iterate, Finset.sum_sub_distrib, smul_sub]
    using h.cesaro_smul

variable [MeasurableSpace X] [BorelSpace X] {μ ν : Measure X}
  [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

/-- If a contracting translate of almost every point has the same Birkhoff
limit, that limit equals the integral under the original probability. -/
theorem integral_eq_of_ae_tendsto_contraction
    (ha : MeasurePreserving (a • ·) ν ν)
    (hg : Tendsto (fun n : ℕ ↦ a ^ n * g * (a ^ n)⁻¹) atTop (𝓝 1))
    {b : G} (hb : MeasurePreserving (b • ·) ν ν)
    (hf : Continuous f) (hk : HasCompactSupport f) {m : ℝ}
    (h : ∀ᵐ x ∂ν, Tendsto (fun n ↦ birkhoffAverage ℝ (a • ·) f n (g • b • x)) atTop (𝓝 m)) :
    ∫ x, f x ∂ν = m := by
  let T := (a • · : X → X)
  let F := ν[f | MeasurableSpace.invariants T]
  have hi : Integrable f ν := hf.integrable_of_hasCompactSupport hk
  have hF : (fun x ↦ F (b • x)) =ᵐ[ν] (fun _ ↦ m) := by
    filter_upwards [h, hb.quasiMeasurePreserving.ae (ha.ae_tendsto_birkhoffAverage_condExp hi)]
      with x hx hx'
    have he := tendsto_nhds_unique (hx.sub hx')
      (tendsto_birkhoffAverage_sub_of_tendsto_conj hg hf hk (b • x))
    exact (sub_eq_zero.mp he).symm
  have hFb : ∫ x, F (b • x) ∂ν = ∫ x, f x ∂ν := by
    rw [hb.integral_comp (MeasurableEquiv.smul b).measurableEmbedding F]
    exact integral_condExp (MeasurableSpace.invariants_le T)
  rw [← hFb, integral_congr_ae hF]
  simp

variable [LocallyCompactSpace G] [SecondCountableTopology G]
  [LocallyCompactSpace X] [SecondCountableTopology X] [T2Space X]
  [MulAction.IsPretransitive G X] [SMulInvariantMeasure G X μ]

/-- The product of contracting elements with symmetries of `ν` need only
contain one nonempty open set. Ergodicity of `a` is required only for `μ`. -/
theorem eq_of_open_contraction_mul_stabilizer
    (ha : Ergodic (a • ·) μ) (ha' : MeasurePreserving (a • ·) ν ν)
    {U : Set G} (hU : IsOpen U) (hne : U.Nonempty)
    (h : ∀ g ∈ U, ∃ l b : G, g = l * b ∧
      Tendsto (fun n : ℕ ↦ a ^ n * l * (a ^ n)⁻¹) atTop (𝓝 1) ∧
      MeasurePreserving (b • ·) ν ν) :
    ν = μ := by
  let _ := borel G
  have : BorelSpace G := ⟨rfl⟩
  let mG : Measure G := Measure.haar
  apply Measure.ext_of_integral_eq_on_compactlySupported
  intro F
  have hf : Continuous (F : X → ℝ) := F.continuous
  have hi : Integrable (F : X → ℝ) μ := hf.integrable_of_hasCompactSupport F.hasCompactSupport
  have htyp := ae_ae_smul_of_ae mG ν (ha.ae_tendsto_birkhoffAverage_integral hi)
  obtain ⟨g, hg, hlim⟩ :=
    ((frequently_ae_mem_iff.mpr (hU.measure_pos mG hne).ne').and_eventually htyp).exists
  obtain ⟨l, b, rfl, hl, hb⟩ := h g hg
  apply integral_eq_of_ae_tendsto_contraction ha' hl hb hf F.hasCompactSupport
  simpa only [mul_smul] using hlim

end Ratner
