module

public import Math.Dynamics.Ergodic.LeafEntropy.Coboundary
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

/-!
# Entropy comparison by the logarithm inequality

Here `p` is the probability of the observed atom and `q` is its comparison
weight. The ratio has mean at most one if the comparison weights have sum
at most one. The comparison is strict unless the weights agree almost
everywhere. The information of a zero probability is infinite.
-/

@[expose] public section

open MeasureTheory Filter
open scoped ENNReal

namespace Ratner.LeafEntropy

/-- Information in natural units for an atom of probability `p`. -/
noncomputable def atomInformation (p : ℝ≥0∞) : ℝ≥0∞ :=
  if p = 0 then ∞ else ENNReal.ofReal (-Real.log p.toReal)

@[simp] theorem atomInformation_zero : atomInformation 0 = ∞ := by
  simp [atomInformation]

@[simp] theorem atomInformation_one : atomInformation 1 = 0 := by
  simp [atomInformation]

@[fun_prop] theorem measurable_atomInformation : Measurable atomInformation :=
  Measurable.ite (measurableSet_singleton 0) measurable_const
    measurable_id.ennreal_toReal.log.neg.ennreal_ofReal

variable {p q : ℝ≥0∞}

theorem atomInformation_of_ne_zero (hp : p ≠ 0) :
    atomInformation p = ENNReal.ofReal (-Real.log p.toReal) := by
  simp [atomInformation, hp]

theorem atomInformation_ne_top (hp : p ≠ 0) : atomInformation p ≠ ∞ := by
  rw [atomInformation_of_ne_zero hp]
  exact ENNReal.ofReal_ne_top

theorem toReal_atomInformation (hp : p ≠ 0) (hp1 : p ≤ 1) :
    (atomInformation p).toReal = -Real.log p.toReal := by
  rw [atomInformation_of_ne_zero hp]
  apply ENNReal.toReal_ofReal
  apply neg_nonneg.mpr
  apply Real.log_nonpos ENNReal.toReal_nonneg
  exact (ENNReal.toReal_mono ENNReal.one_ne_top hp1).trans_eq ENNReal.toReal_one

/-- The tangent bound for the logarithm gives the atom estimate and
its equality case. -/
theorem atomInformation_compare (hp : p ≠ 0) (hp1 : p ≤ 1) (hq : q ≠ 0) (hq1 : q ≤ 1) :
    atomInformation p + 1 ≤ atomInformation q + q / p ∧
    (atomInformation p + 1 = atomInformation q + q / p ↔ p = q) := by
  have hpf := ne_top_of_le_ne_top ENNReal.one_ne_top hp1
  have hqf := ne_top_of_le_ne_top ENNReal.one_ne_top hq1
  have h₁ := ENNReal.add_ne_top.mpr ⟨atomInformation_ne_top hp, ENNReal.one_ne_top⟩
  have h₂ := ENNReal.add_ne_top.mpr
    ⟨atomInformation_ne_top hq, ENNReal.div_ne_top hqf hp⟩
  have hp' := ENNReal.toReal_pos hp hpf
  have hq' := ENNReal.toReal_pos hq hqf
  rw [← ENNReal.toReal_le_toReal h₁ h₂, ← ENNReal.toReal_eq_toReal_iff' h₁ h₂,
    ENNReal.toReal_add (atomInformation_ne_top hp) ENNReal.one_ne_top,
    ENNReal.toReal_add (atomInformation_ne_top hq) (ENNReal.div_ne_top hqf hp),
    ENNReal.toReal_one, ENNReal.toReal_div,
    toReal_atomInformation hp hp1, toReal_atomInformation hq hq1]
  have hlog := Real.log_div hq'.ne' hp'.ne'
  constructor
  · linarith [Real.log_le_sub_one_of_pos (div_pos hq' hp')]
  constructor
  · intro he
    by_contra hne
    have hne' : q.toReal / p.toReal ≠ 1 := fun h ↦
      hne ((ENNReal.toReal_eq_toReal_iff' hpf hqf).mp
        (div_eq_one_iff_eq hp'.ne' |>.mp h).symm)
    linarith [Real.log_lt_sub_one_of_pos (div_pos hq' hp') hne']
  · rintro rfl
    rw [div_self hp'.ne']

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  {P Q : X → ℝ≥0∞}

/-- Integrated logarithm inequality. The comparison weights can leave
some probability unassigned. Equality forces agreement almost everywhere. -/
theorem information_bound_and_equality (hP : Measurable P) (hQ : Measurable Q)
    (hP1 : ∀ᵐ x ∂μ, P x ≤ 1) (hQ0 : ∀ᵐ x ∂μ, Q x ≠ 0) (hQ1 : ∀ᵐ x ∂μ, Q x ≤ 1)
    (hr : ∫⁻ x, Q x / P x ∂μ ≤ 1) (hfin : (∫⁻ x, atomInformation (Q x) ∂μ) ≠ ∞) :
    (∫⁻ x, atomInformation (P x) ∂μ) ≤ (∫⁻ x, atomInformation (Q x) ∂μ) ∧
      ((∫⁻ x, atomInformation (P x) ∂μ) = (∫⁻ x, atomInformation (Q x) ∂μ) ↔ P =ᵐ[μ] Q) := by
  have hm : Measurable (fun x ↦ Q x / P x) := hQ.div hP
  have hP0 : ∀ᵐ x ∂μ, P x ≠ 0 := by
    filter_upwards [hQ0, ae_lt_top hm (ne_top_of_le_ne_top ENNReal.one_ne_top hr)]
      with x hx hrx
    intro hz
    rw [hz, ENNReal.div_zero hx] at hrx
    exact lt_irrefl _ hrx
  have hle : (fun x ↦ atomInformation (P x) + 1) ≤ᵐ[μ]
      (fun x ↦ atomInformation (Q x) + Q x / P x) := by
    filter_upwards [hP0, hP1, hQ0, hQ1] with x hp hp1 hq hq1
    exact (atomInformation_compare hp hp1 hq hq1).1
  have hlo : (∫⁻ x, atomInformation (P x) + 1 ∂μ) = (∫⁻ x, atomInformation (P x) ∂μ) + 1 := by
    rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one]
  have hhi : (∫⁻ x, atomInformation (Q x) + Q x / P x ∂μ) ≤
      (∫⁻ x, atomInformation (Q x) ∂μ) + 1 := by
    rw [lintegral_add_right _ hm]
    exact add_le_add_right hr _
  constructor
  · apply ENNReal.le_of_add_le_add_right ENNReal.one_ne_top
    rw [← hlo]
    exact (lintegral_mono_ae hle).trans hhi
  constructor
  · intro he
    have hgi : Measurable (fun x ↦ atomInformation (Q x) + Q x / P x) :=
      (measurable_atomInformation.comp hQ).add hm
    have hge := ae_eq_of_ae_le_of_lintegral_le hle
      (by rw [hlo, he]; exact ENNReal.add_ne_top.mpr ⟨hfin, ENNReal.one_ne_top⟩)
      hgi.aemeasurable (by rw [hlo, he]; exact hhi)
    filter_upwards [hP0, hP1, hQ0, hQ1, hge] with x hp hp1 hq hq1 hx
    exact (atomInformation_compare hp hp1 hq hq1).2.mp hx
  · exact fun he ↦ lintegral_congr_ae (he.fun_comp atomInformation)

/-- The mean information for normalized Haar weights is the logarithm of the
volume factor. The leaf volume can have a nonintegrable logarithm. -/
theorem information_of_volume_ratio {T : X → X} (hT : MeasurePreserving T μ μ)
    {w : X → ℝ≥0∞} (hw : Measurable w) (hw0 : ∀ᵐ x ∂μ, w x ≠ 0)
    (hwf : ∀ᵐ x ∂μ, w x ≠ ∞) {a : ℝ≥0∞} (ha : 1 ≤ a) (haf : a ≠ ∞)
    (he : ∀ᵐ x ∂μ, Q x = w (T x) / (a * w x)) (hQ1 : ∀ᵐ x ∂μ, Q x ≤ 1) :
    (∀ᵐ x ∂μ, Q x ≠ 0) ∧
      ∫⁻ x, atomInformation (Q x) ∂μ = ENNReal.ofReal (Real.log a.toReal) := by
  have ha0 := zero_lt_one.trans_le ha
  have ha' : 1 ≤ a.toReal := by
    simpa only [ENNReal.toReal_one] using ENNReal.toReal_mono haf ha
  have hQ0 : ∀ᵐ x ∂μ, Q x ≠ 0 := by
    filter_upwards [he, hT.quasiMeasurePreserving.ae hw0, hwf] with x hx hx₁ hx₂
    rw [hx]
    exact (ENNReal.div_pos hx₁ (ENNReal.mul_ne_top haf hx₂)).ne'
  have hl : ∀ᵐ x ∂μ, -Real.log (Q x).toReal =
      Real.log a.toReal + Real.log (w x).toReal - Real.log (w (T x)).toReal := by
    filter_upwards [he, hw0, hwf, hT.quasiMeasurePreserving.ae hw0,
      hT.quasiMeasurePreserving.ae hwf] with x hx hwx hfx ht hft
    have hw' := ENNReal.toReal_pos hwx hfx
    have ht' := ENNReal.toReal_pos ht hft
    have ha'' := ENNReal.toReal_pos ha0.ne' haf
    rw [hx, ENNReal.toReal_div, ENNReal.toReal_mul,
      Real.log_div ht'.ne' (mul_pos ha'' hw').ne', Real.log_mul ha''.ne' hw'.ne', neg_sub]
  refine ⟨hQ0, ?_⟩
  have hp : ∀ᵐ x ∂μ, 0 ≤ Real.log a.toReal + Real.log (w x).toReal -
      Real.log (w (T x)).toReal := by
    filter_upwards [hQ1, hl] with x h₁ h₂
    rw [← h₂]
    exact neg_nonneg.mpr (Real.log_nonpos ENNReal.toReal_nonneg
      ((ENNReal.toReal_mono ENNReal.one_ne_top h₁).trans_eq ENNReal.toReal_one))
  rw [← lintegral_coboundary hT hw.ennreal_toReal.log (Real.log_nonneg ha') hp]
  apply lintegral_congr_ae
  filter_upwards [hQ0, hl] with x hx hlog
  rw [atomInformation_of_ne_zero hx, hlog]

end Ratner.LeafEntropy
