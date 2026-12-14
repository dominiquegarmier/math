module

public import Math.Dynamics.Ergodic.Horocycle.Basic
import Math.Topology.Algebra.Group.Unipotent

/-!
# Hyperbolic elements are not unipotent in a faithful representation

A matrix in real SL₂ with trace greater than two has an eigenvalue
strictly between zero and one. A change of basis makes the corresponding
eigenline horizontal. The matrix then contracts the upper flow.
-/

public section

open Set Filter Matrix.SpecialLinearGroup
open scoped MatrixGroups Topology

namespace Ratner.Horocycle

variable {g : SL(2, ℝ)}

private theorem exists_first_column (v : Fin 2 → ℝ) (hv : v ≠ 0) :
    ∃ k : SL(2, ℝ), k.val.col 0 = v := by
  by_cases h : v 0 = 0
  · have h' : v 1 ≠ 0 := by
      intro he
      apply hv
      ext i
      fin_cases i <;> simp [h, he]
    refine ⟨⟨!![v 0, -(v 1)⁻¹; v 1, 0], by simp [Matrix.det_fin_two, h']⟩, ?_⟩
    ext i
    fin_cases i <;> simp
  · refine ⟨⟨!![v 0, 0; v 1, (v 0)⁻¹], by simp [Matrix.det_fin_two, h]⟩, ?_⟩
    ext i
    fin_cases i <;> simp

/-- A real matrix of trace greater than two has a contracting eigenline. -/
theorem exists_contracting_column (ht : 2 < g.val.trace) :
    ∃ k : SL(2, ℝ), (k⁻¹ * g * k) 1 0 = 0 ∧ (k⁻¹ * g * k) 0 0 ∈ Ioo (0 : ℝ) 1 := by
  let f : ℝ → ℝ := fun r ↦ r ^ 2 - g.val.trace * r + 1
  have hf : Continuous f := by unfold f; fun_prop
  have h1 : f 1 < 0 := by unfold f; linarith
  have h0 : 0 < f 0 := by simp [f]
  obtain ⟨r, ⟨hl, hr⟩, he⟩ := intermediate_value_Icc' zero_le_one hf.continuousOn
    (show (0 : ℝ) ∈ Icc (f 1) (f 0) from ⟨h1.le, h0.le⟩)
  have hdet : (g.val - r • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det = 0 := by
    have hd := g.property
    rw [Matrix.det_fin_two] at hd
    simp [f, Matrix.trace_fin_two] at he
    simp [Matrix.det_fin_two]
    nlinarith
  obtain ⟨v, hv, heig⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero] at heig
  obtain ⟨k, hk⟩ := exists_first_column v hv
  have hc : (k⁻¹ * g * k).val.col 0 = r • (Pi.single 0 1 : Fin 2 → ℝ) := by
    rw [← Matrix.mulVec_single_one, coe_mul, coe_mul, ← Matrix.mulVec_mulVec,
      Matrix.mulVec_single_one, hk, ← Matrix.mulVec_mulVec, heig, Matrix.mulVec_smul,
      ← hk, ← Matrix.mulVec_single_one, Matrix.mulVec_mulVec, ← coe_mul, inv_mul_cancel,
      coe_one, Matrix.one_mulVec]
  refine ⟨k, ?_, ?_⟩
  · simpa using congrFun hc 1
  have ha : (k⁻¹ * g * k) 0 0 = r := by simpa using congrFun hc 0
  rw [ha]
  exact ⟨hl.lt_of_ne (by rintro rfl; linarith), hr.lt_of_ne (by rintro rfl; linarith)⟩

/-- The action on the upper flow of an upper triangular element. -/
theorem upper_conj_upper (hc : g 1 0 = 0) (t : ℝ) :
    g * upper t * g⁻¹ = upper (g 0 0 ^ 2 * t) := by
  apply mul_inv_eq_iff_eq_mul.mpr
  have hd := g.property
  rw [Matrix.det_fin_two, hc, mul_zero, sub_zero] at hd
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [upper, transvection_coe, Matrix.mul_apply, Fin.sum_univ_two, hc]
  linear_combination -g 0 0 * t * hd

/-- Every matrix with trace greater than two contracts a nonidentity element. -/
theorem exists_contraction_of_two_lt_trace (ht : 2 < g.val.trace) :
    ∃ b : SL(2, ℝ), b ≠ 1 ∧
      Tendsto (fun n : ℕ ↦ g ^ n * b * (g ^ n)⁻¹) atTop (𝓝 1) := by
  obtain ⟨k, hc, ha⟩ := exists_contracting_column ht
  let a := k⁻¹ * g * k
  let q := a 0 0 ^ 2
  have hq : q ∈ Ico (0 : ℝ) 1 :=
    ⟨sq_nonneg _, pow_lt_one₀ ha.1.le ha.2 two_ne_zero⟩
  let b : ℝ → SL(2, ℝ) := fun t ↦ k * upper t * k⁻¹
  have hcb : Continuous b := (continuous_const.mul continuous_upper).mul continuous_const
  have hstep (t : ℝ) : g * b t * g⁻¹ = b (q * t) := by
    change _ = k * upper (a 0 0 ^ 2 * t) * k⁻¹
    rw [← upper_conj_upper hc]
    unfold b
    group
  have hp (n : ℕ) : g ^ n * b 1 * (g ^ n)⁻¹ = b (q ^ n) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', pow_succ', ← hstep, ← ih]
      group
  refine ⟨b 1, ?_, ?_⟩
  · intro he
    simp [b, mul_inv_eq_one] at he
  · simp only [hp]
    simpa [Function.comp_def, b, upper] using
      (hcb.tendsto _).comp (tendsto_pow_atTop_nhds_zero_of_lt_one hq.1 hq.2)

/-- An element with unipotent image has trace at most two. -/
theorem trace_le_two_of_unipotent {A : Type*} [Ring A] [Algebra ℝ A]
    [TopologicalSpace A] [T2Space A] [IsTopologicalRing A]
    {ρ : SL(2, ℝ) →* Aˣ} (hρ : Continuous ρ) (hi : Function.Injective ρ)
    (hu : IsNilpotent ((ρ g).val - 1)) : g.val.trace ≤ 2 := by
  by_contra! ht
  obtain ⟨b, hne, hb⟩ := exists_contraction_of_two_lt_trace ht
  exact hne (eq_one_of_unipotent_of_tendsto_conj hρ hi hu hb)

end Ratner.Horocycle
