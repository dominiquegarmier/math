module

public import Math.Dynamics.Ergodic.Horocycle.Basic
public import Math.Dynamics.Ergodic.Action.Mautner
import Math.Dynamics.Ergodic.Action.Transitive
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.Topology.Metrizable.Urysohn
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.RankOne

/-!
# Ergodicity of the geodesic map

Positive powers of a dilation contract the lower horocycle group.
Negative powers contract the upper group. The Mautner argument then
applies to both groups, which generate the special linear group.
-/

public section

open Filter MeasureTheory Set Matrix.SpecialLinearGroup MulAction TauCeti
open scoped Topology MatrixGroups Pointwise

namespace Ratner.Horocycle

/-- Natural powers add the time parameters. -/
theorem dilation_pow (s : ℝ) (n : ℕ) : dilation s ^ n = dilation (n * s) := by
  induction n with
  | zero => simp [dilation_zero]
  | succ n ih => rw [pow_succ, ih, Nat.cast_succ, add_mul, one_mul, dilation_add]

variable {s : ℝ}

/-- The lower subgroup contracts for forward time. -/
theorem tendsto_dilation_conj_lower (hs : 0 < s) (t : ℝ) :
    Tendsto (fun n : ℕ ↦ dilation s ^ n * lower t * (dilation s ^ n)⁻¹) atTop (𝓝 1) := by
  simp only [dilation_pow, dilation_conj_lower]
  have ht := (Real.tendsto_exp_neg_atTop_nhds_zero.comp
    (tendsto_natCast_atTop_atTop.atTop_mul_const hs)).mul_const t
  simpa [Function.comp_def, lower] using (continuous_lower.tendsto _).comp ht

/-- The upper subgroup contracts for backward time. -/
theorem tendsto_dilation_conj_upper (hs : 0 < s) (t : ℝ) :
    Tendsto (fun n : ℕ ↦ (dilation s ^ n)⁻¹ * upper t * ((dilation s ^ n)⁻¹)⁻¹)
      atTop (𝓝 1) := by
  have he (n : ℕ) : (dilation s ^ n)⁻¹ * upper t * ((dilation s ^ n)⁻¹)⁻¹ =
      upper (Real.exp (-(n * s)) * t) := by
    rw [dilation_pow, dilation_inv, dilation_conj_upper]
  simp only [he]
  have ht := (Real.tendsto_exp_neg_atTop_nhds_zero.comp
    (tendsto_natCast_atTop_atTop.atTop_mul_const hs)).mul_const t
  simpa [Function.comp_def, upper] using (continuous_upper.tendsto _).comp ht

/-- The two real horocycle groups generate the full group. -/
theorem eq_top_of_upper_lower_mem {H : Subgroup SL(2, ℝ)}
    (hu : ∀ t, upper t ∈ H) (hl : ∀ t, lower t ∈ H) : H = ⊤ := by
  have h := (MonoidHom.id SL(2, ℝ)).sl2_range_le_of_transvection_mem hu hl
  exact (Subgroup.eq_top_iff' _).mpr fun g ↦ h ⟨g, rfl⟩

/-- The two connected horocycle subgroups lie in the identity component. -/
theorem connectedSpace_sl2 : ConnectedSpace SL(2, ℝ) := by
  have hu : (range upper) ⊆ connectedComponent 1 :=
    (isConnected_range continuous_upper).isPreconnected.subset_connectedComponent
      ⟨0, transvection_coeff_zero _⟩
  have hl : (range lower) ⊆ connectedComponent 1 :=
    (isConnected_range continuous_lower).isPreconnected.subset_connectedComponent
      ⟨0, transvection_coeff_zero _⟩
  have h : Subgroup.connectedComponentOfOne SL(2, ℝ) = ⊤ :=
    eq_top_of_upper_lower_mem (fun t ↦ hu ⟨t, rfl⟩) (fun t ↦ hl ⟨t, rfl⟩)
  rw [connectedSpace_iff_univ, ← Subgroup.coe_top, ← h, Subgroup.coe_connectedComponentOfOne]
  exact isConnected_connectedComponent

variable {X : Type*} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
  [SecondCountableTopology X] [MulAction SL(2, ℝ) X] [ContinuousSMul SL(2, ℝ) X]
  [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [IsFiniteMeasure μ]

/-- A diagonal translation is ergodic whenever the full action is ergodic. -/
theorem ergodic_dilation_of_ergodicSMul [ErgodicSMul SL(2, ℝ) X μ] (hs : 0 < s) :
    Ergodic (dilation s • ·) μ := by
  let A := Subgroup.zpowers (dilation s)
  have : SMulInvariantMeasure A X μ :=
    (measurePreserving_smul (dilation s) μ).smulInvariantMeasure_zpowers
  suffices ErgodicSMul A X μ from ErgodicSMul.ergodic_of_zpowers
  constructor
  intro S hS hi
  have hinv : MeasurableSet[aeSMulInvariants A μ] S :=
    measurableSet_aeSMulInvariants.mpr ⟨hS, hi⟩
  let d : ℕ → A := fun n ↦ ⟨dilation s ^ n, A.pow_mem (Subgroup.mem_zpowers _) n⟩
  apply MulAction.aeconst_of_aestabilizer_eq_top (G := SL(2, ℝ)) hS.nullMeasurableSet
  apply eq_top_of_upper_lower_mem
  · intro t
    have h := preimage_smul_ae_eq_of_tendsto_conj (u := upper (-t)) (fun n ↦ (d n)⁻¹)
      (tendsto_dilation_conj_upper hs _) (measurePreserving_smul _ μ) hinv
    rw [mem_aestabilizer, ← preimage_smul_inv, show (upper t)⁻¹ = upper (-t) from
      transvection_inv _ _]
    exact h
  · intro t
    rw [mem_aestabilizer, ← preimage_smul_inv, show (lower t)⁻¹ = lower (-t) from
      transvection_inv _ _]
    exact preimage_smul_ae_eq_of_tendsto_conj (u := lower (-t)) d
      (tendsto_dilation_conj_lower hs _) (measurePreserving_smul _ μ) hinv

/-- In particular, the geodesic map is ergodic on a finite-volume transitive space. -/
theorem ergodic_dilation [SMulInvariantMeasure SL(2, ℝ) X μ]
    [IsPretransitive SL(2, ℝ) X] (hs : 0 < s) : Ergodic (dilation s • ·) μ := by
  let _ := borel SL(2, ℝ)
  have : BorelSpace SL(2, ℝ) := ⟨rfl⟩
  have : ErgodicSMul SL(2, ℝ) X μ :=
    ergodicSMul_of_isPretransitive (Measure.haar : Measure SL(2, ℝ))
  exact ergodic_dilation_of_ergodicSMul hs

end Ratner.Horocycle
