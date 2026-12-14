module

public import Math.Dynamics.Ergodic.Horocycle.Basic

/-!
# Normal form of a real unipotent flow on SL₂

The trace of a unipotent matrix is two. A nonidentity matrix of trace two
has a unique fixed line. After a change of basis, all the matrices of
the flow are upper unipotents. Continuity makes the upper entry linear
in time. A further change of coordinates absorbs any nonzero speed.
-/

@[expose] public section

open Matrix.SpecialLinearGroup Set
open scoped MatrixGroups

namespace Ratner.Horocycle

variable {g : SL(2, ℝ)}

/-- In real SL₂ the nilpotence condition from the roadmap implies trace two. -/
theorem trace_two_of_unipotent (h : IsNilpotent (g.val - 1)) : g.val.trace = 2 := by
  obtain ⟨n, hn⟩ := h
  have hd := congrArg Matrix.det hn
  rw [Matrix.det_pow, Matrix.det_zero] at hd
  have hdet := g.property
  have h0 := eq_zero_of_pow_eq_zero hd
  rw [Matrix.det_fin_two] at hdet
  simp [Matrix.det_fin_two, Matrix.trace_fin_two] at h0 ⊢
  nlinarith

/-- A change of basis does not change the trace. -/
theorem trace_conj (k g : SL(2, ℝ)) : (k * g * k⁻¹).val.trace = g.val.trace := by
  rw [coe_mul, coe_mul, Matrix.trace_mul_cycle, ← coe_mul, inv_mul_cancel, coe_one, one_mul]

/-- An upper triangular matrix of determinant one and trace two is upper unipotent. -/
theorem eq_upper_of_trace_two (ht : g.val.trace = 2) (hc : g 1 0 = 0) :
    g = upper (g 0 1) := by
  have hd := g.property
  rw [Matrix.det_fin_two, hc, mul_zero, sub_zero] at hd
  rw [Matrix.trace_fin_two] at ht
  have ha : g 0 0 = 1 := by nlinarith [sq_nonneg (g 0 0 - 1)]
  have hb : g 1 1 = 1 := by linarith
  ext i j
  fin_cases i <;> fin_cases j <;> simp [upper, transvection_coe, hc, ha, hb]

/-- The continuous inner automorphism given by a change of basis. -/
noncomputable def changeBasis (k : SL(2, ℝ)) : SL(2, ℝ) ≃ₜ* SL(2, ℝ) where
  toMulEquiv := MulAut.conj k
  continuous_toFun := by
    change Continuous (fun g ↦ k * g * k⁻¹)
    fun_prop
  continuous_invFun := by
    change Continuous (fun g ↦ k⁻¹ * g * k)
    fun_prop

/-- Scale the two off-diagonal entries by reciprocal factors. -/
noncomputable def scale (c : ℝˣ) (g : SL(2, ℝ)) : SL(2, ℝ) :=
  ⟨!![g 0 0, c.val * g 0 1; c.inv * g 1 0, g 1 1], by
    have h := g.property
    rw [Matrix.det_fin_two] at h ⊢
    change g 0 0 * g 1 1 - c.val * g 0 1 * (c.inv * g 1 0) = 1
    rw [mul_mul_mul_comm, c.val_inv, one_mul]
    exact h⟩

theorem continuous_scale (c : ℝˣ) : Continuous (scale c) := by
  refine Continuous.subtype_mk ?_ _
  apply continuous_matrix
  intro i j
  fin_cases i <;> fin_cases j <;> dsimp <;> fun_prop

theorem scale_inv_scale (c : ℝˣ) (g : SL(2, ℝ)) : scale c⁻¹ (scale c g) = g := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [scale]

/-- Conjugation by a diagonal matrix of determinant `c`. -/
noncomputable def scaleEquiv (c : ℝˣ) : SL(2, ℝ) ≃ₜ* SL(2, ℝ) where
  toFun := scale c
  invFun := scale c⁻¹
  left_inv := scale_inv_scale c
  right_inv := fun g ↦ by simpa using scale_inv_scale c⁻¹ g
  map_mul' := by
    intro a b
    ext i j
    rw [coe_mul]
    fin_cases i <;> fin_cases j <;>
      simp [scale, Matrix.mul_apply, Fin.sum_univ_two] <;>
      field_simp
  continuous_toFun := continuous_scale c
  continuous_invFun := continuous_scale c⁻¹

theorem scaleEquiv_upper (c : ℝˣ) (t : ℝ) : scaleEquiv c (upper t) = upper (c.val * t) := by
  change scale c (upper t) = _
  ext i j
  fin_cases i <;> fin_cases j <;> simp [scale, upper, transvection_coe]

theorem trace_scaleEquiv (c : ℝˣ) (g : SL(2, ℝ)) :
    (scaleEquiv c g).val.trace = g.val.trace := by
  change (scale c g).val.trace = _
  simp [scale, Matrix.trace_fin_two]

/-- A matrix of trace two is conjugate to an upper transvection. -/
theorem exists_conj_upper (ht : g.val.trace = 2) :
    ∃ (k : SL(2, ℝ)) (b : ℝ), k * upper b * k⁻¹ = g := by
  by_cases hc : g 1 0 = 0
  · exact ⟨1, g 0 1, by simpa using (eq_upper_of_trace_two ht hc).symm⟩
  let r := (g 0 0 - 1) / g 1 0
  let k : SL(2, ℝ) := ⟨!![r, -1; 1, 0], by simp [Matrix.det_fin_two]⟩
  refine ⟨k, -g 1 0, mul_inv_eq_iff_eq_mul.mpr ?_⟩
  have hd := g.property
  rw [Matrix.det_fin_two] at hd
  rw [Matrix.trace_fin_two] at ht
  ext i j
  rw [coe_mul, coe_mul]
  fin_cases i <;> fin_cases j <;>
    simp [k, r, upper, transvection_coe, Matrix.mul_apply, Fin.sum_univ_two] <;>
    field_simp <;> nlinarith [congrArg (g 0 0 * ·) ht]

/-- A matrix of trace two that commutes with a nontrivial upper unipotent
lies in the same subgroup. -/
theorem eq_upper_of_commute {b : ℝ} (hb : b ≠ 0) (ht : g.val.trace = 2)
    (he : Commute g (upper b)) : g = upper (g 0 1) := by
  apply eq_upper_of_trace_two ht
  have ha := congrArg (fun a : SL(2, ℝ) ↦ a 0 0) he.eq
  simpa [upper, transvection_coe, Matrix.mul_apply, Fin.sum_univ_two, hb] using ha

private theorem upper_flow_linear {u : ℝ → SL(2, ℝ)} (hu : Continuous u)
    (hu0 : u 0 = 1) (hm : ∀ s t, u (s + t) = u s * u t)
    (he : ∀ t, u t = upper (u t 0 1)) :
    ∃ c : ℝ, ∀ t, u t = upper (c * t) := by
  let a : ℝ →+ ℝ :=
    { toFun := fun t ↦ u t 0 1
      map_zero' := by simp [hu0]
      map_add' := by
        intro s t
        rw [hm, he s, he t]
        simp [upper, transvection_coe, Matrix.mul_apply, Fin.sum_univ_two, add_comm] }
  have ha : Continuous a := (continuous_subtypeVal.comp hu).matrix_elem 0 1
  refine ⟨a 1, fun t ↦ (he t).trans (congrArg upper ?_)⟩
  have h : a (t • (1 : ℝ)) = t • a 1 := map_smul (a.toRealLinearMap ha) t 1
  change a t = a 1 * t
  simpa only [smul_eq_mul, one_mul, mul_comm t] using h

/-- Every nontrivial one-parameter group of trace two is an image of the
standard horocycle. The isomorphism preserves traces on the whole group. -/
theorem exists_equiv_upper {u : ℝ → SL(2, ℝ)} (hu : Continuous u)
    (hu0 : u 0 = 1) (hm : ∀ s t, u (s + t) = u s * u t)
    (ht : ∀ t, (u t).val.trace = 2) (hne : ∃ t, u t ≠ 1) :
    ∃ e : SL(2, ℝ) ≃ₜ* SL(2, ℝ), u = e ∘ upper ∧ ∀ g, (e g).val.trace = g.val.trace := by
  obtain ⟨s, hs⟩ := hne
  obtain ⟨k, b, hb⟩ := exists_conj_upper (ht s)
  have hb0 : b ≠ 0 := by
    rintro rfl
    simp [upper, hs.symm] at hb
  let v := (changeBasis k).symm ∘ u
  have hv : Continuous v := (changeBasis k).symm.continuous.comp hu
  have hv0 : v 0 = 1 := by simp [v, hu0]
  have hvm (s t : ℝ) : v (s + t) = v s * v t := by simp [v, hm]
  have hvs : v s = upper b :=
    (changeBasis k).symm_apply_eq.mpr hb.symm
  have he (t : ℝ) : v t = upper (v t 0 1) := by
    apply eq_upper_of_commute hb0
    · have e : (changeBasis k) (v t) = u t := (changeBasis k).apply_symm_apply _
      rw [← trace_conj k, show k * v t * k⁻¹ = u t from e, ht]
    · rw [← hvs]
      exact show v t * v s = v s * v t by rw [← hvm, add_comm, hvm]
  obtain ⟨c, hc⟩ := upper_flow_linear hv hv0 hvm he
  have hc0 : c ≠ 0 := by
    rintro rfl
    have h : v s = 1 := by simp [hc, upper]
    exact hs ((changeBasis k).symm.injective (h.trans (map_one _).symm))
  let d := Units.mk0 c hc0
  refine ⟨(scaleEquiv d).trans (changeBasis k), funext fun t ↦ ?_, fun g ↦ ?_⟩
  · change u t = changeBasis k (scaleEquiv d (upper t))
    rw [scaleEquiv_upper]
    exact (changeBasis k).symm_apply_eq.mp (hc t)
  · exact (trace_conj k _).trans (trace_scaleEquiv d g)

end Ratner.Horocycle
