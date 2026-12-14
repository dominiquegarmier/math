module

public import Math.Dynamics.Ergodic.Horocycle.SmallElements
public import Math.MeasureTheory.Polynomial.Family
import Mathlib.Tactic.ComputeDegree
import Math.Dynamics.Ergodic.Horocycle.TransverseReturns

/-!
# Conjugation along a horocycle

A point stabilizer moves by conjugation along the flow. Its trace is
constant and its three remaining coordinates have degree at most two.
An element whose coordinates stay bounded at all positive times would
give a period, unless it is a scalar matrix.
-/

@[expose] public section

open Filter Set Matrix.SpecialLinearGroup
open scoped Topology MatrixGroups

namespace Ratner.Horocycle

/-- Conjugation by the upper flow at time `t`. -/
noncomputable def conjugate (t : ℝ) (g : SL(2, ℝ)) : SL(2, ℝ) :=
  upper t * g * (upper t)⁻¹

theorem conjugate_add (s t : ℝ) (g : SL(2, ℝ)) :
    conjugate (s + t) g = conjugate s (conjugate t g) := by
  simp only [conjugate, upper, transvection_add, mul_inv_rev, mul_assoc]

@[simp] theorem conjugate_zero (g : SL(2, ℝ)) : conjugate 0 g = g := by
  simp [conjugate, upper]

@[simp] theorem conjugate_eq_one (t : ℝ) (g : SL(2, ℝ)) : conjugate t g = 1 ↔ g = 1 := by
  simp [conjugate, mul_inv_eq_one]

@[simp] theorem traceError_conjugate (t : ℝ) (g : SL(2, ℝ)) :
    traceError (conjugate t g) = traceError g := by
  simp [traceError, conjugate, upper, transvection_coe, transvection_inv,
    Matrix.mul_apply, Fin.sum_univ_two]
  ring

/-- The three coordinate polynomials in increasing order of degree. -/
theorem vector_conjugate (t : ℝ) (g : SL(2, ℝ)) :
    vector (conjugate t g) =
      ![vector g 0, vector g 1 + 2 * t * vector g 0,
        vector g 2 - t * vector g 1 - t ^ 2 * vector g 0] := by
  ext i
  fin_cases i <;>
    simp [vector, conjugate, upper, transvection_coe, transvection_inv,
      Matrix.mul_apply, Fin.sum_univ_two] <;> ring

open Polynomial in
/-- The stabilizer coordinates form a polynomial path of degree at most two. -/
theorem isPolynomialPath_vector_conjugate (g : SL(2, ℝ)) :
    IsPolynomialPath 2 (fun t ↦ vector (conjugate t g)) := by
  intro i
  fin_cases i
  · exact ⟨C (vector g 0), by simp, fun t ↦ by simp [vector_conjugate]⟩
  · refine ⟨C (vector g 1) + C 2 * X * C (vector g 0), by compute_degree!, ?_⟩
    intro t
    simp [vector_conjugate]
  · refine ⟨C (vector g 2) - X * C (vector g 1) - X ^ 2 * C (vector g 0),
      by compute_degree!, ?_⟩
    intro t
    simp [vector_conjugate]
    ring

/-- Proportionality of the moving coordinates at a single time propagates
to every other time. -/
theorem vector_conjugate_eq_smul {g h : SL(2, ℝ)} {t c : ℝ}
    (hprop : vector (conjugate t h) = c • vector (conjugate t g)) (s : ℝ) :
    vector (conjugate s h) = c • vector (conjugate s g) := by
  rw [← sub_add_cancel s t, conjugate_add, conjugate_add, vector_conjugate, hprop,
    vector_conjugate (s - t)]
  ext i
  fin_cases i <;> simp <;> ring

/-- A nonconstant affine coordinate takes arbitrarily large absolute values
at positive times. -/
private theorem exists_le_abs_affine (a : ℝ) {b R : ℝ} (hb : b ≠ 0) (hR : 0 < R) :
    ∃ t : ℝ, 0 ≤ t ∧ R ≤ |a + t * b| := by
  let t := (R + |a|) / |b|
  have ht : 0 ≤ t := by unfold t; positivity
  refine ⟨t, ht, ?_⟩
  have he : |t * b| = R + |a| := by
    rw [abs_mul, abs_of_nonneg ht]
    exact div_mul_cancel₀ _ (abs_ne_zero.mpr hb)
  have hu := abs_sub (a + t * b) a
  rw [add_sub_cancel_left, he] at hu
  linarith

variable {X : Type*} [MulAction SL(2, ℝ) X] {x : X}

/-- A nontrivial stabilizer element with trace near two has a nonconstant
coordinate along a nonperiodic orbit. -/
theorem vector_nonconstant_of_no_period (hx : ¬ ∃ t : ℝ, 0 < t ∧ upper t • x = x)
    {g : SL(2, ℝ)} (hfix : g • x = x) (hne : g ≠ 1) (ht : |traceError g| < 1 / 64) :
    vector g 0 ≠ 0 ∨ vector g 1 ≠ 0 := by
  by_contra! h
  have hc : g 1 0 = 0 := h.1
  have ha : g 0 0 = g 1 1 := sub_eq_zero.mp h.2
  have hd := g.property
  rw [Matrix.det_fin_two, hc, ha, mul_zero, sub_zero, ← sq] at hd
  rcases sq_eq_one_iff.mp hd with hd | hd
  · have he : g = upper (g 0 1) := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [upper, transvection_coe, hc, ha, hd]
    have h0 := eq_zero_of_upper_smul_eq hx (t := g 0 1) (by rw [← he, hfix])
    exact hne (he.trans (by rw [h0]; exact transvection_coeff_zero _))
  norm_num [traceError, ha, hd] at ht

/-- No element in the trace range can remain uniformly small along the
positive half of a nonperiodic orbit. -/
theorem exists_le_vector_conjugate (hx : ¬ ∃ t : ℝ, 0 < t ∧ upper t • x = x)
    {g : SL(2, ℝ)} (hfix : g • x = x) (hne : g ≠ 1) (ht : |traceError g| < 1 / 64)
    {R : ℝ} (hR : 0 < R) : ∃ t : ℝ, 0 ≤ t ∧ R ≤ ‖vector (conjugate t g)‖ := by
  by_cases h : vector g 0 ≠ 0
  · obtain ⟨t, ht, ht'⟩ := exists_le_abs_affine (vector g 1)
      (mul_ne_zero two_ne_zero h) hR
    refine ⟨t, ht, le_trans ?_ (norm_le_pi_norm _ 1)⟩
    simpa [vector_conjugate, mul_left_comm, mul_assoc, mul_comm] using ht'
  have hc := not_not.mp h
  have h' := (vector_nonconstant_of_no_period hx hfix hne ht).resolve_left h
  obtain ⟨t, ht, ht'⟩ := exists_le_abs_affine (vector g 2) (neg_ne_zero.mpr h') hR
  refine ⟨t, ht, le_trans ?_ (norm_le_pi_norm _ 2)⟩
  simpa [vector_conjugate, hc, sub_eq_add_neg] using ht'

/-- The nonidentity stabilizer elements in the trace range under consideration. -/
def traceStabilizers (x : X) : Set SL(2, ℝ) :=
  {g | g • x = x ∧ g ≠ 1 ∧ |traceError g| < 1 / 64}

theorem conjugate_mem_traceStabilizers {g : SL(2, ℝ)} (hg : g ∈ traceStabilizers x) (t : ℝ) :
    conjugate t g ∈ traceStabilizers (upper t • x) := by
  refine ⟨?_, mt (conjugate_eq_one t g).mp hg.2.1, by rw [traceError_conjugate]; exact hg.2.2⟩
  simp [conjugate, mul_smul, hg.1]

/-- The same upper time bound works for all nonidentity stabilizer elements
in the prescribed trace range. Only finitely many of them start small. -/
theorem eventually_exists_le_vector_conjugate
    [DiscreteTopology (MulAction.stabilizer SL(2, ℝ) x)]
    (hx : ¬ ∃ t : ℝ, 0 < t ∧ upper t • x = x) :
    ∀ᶠ T : ℝ in atTop, ∀ g ∈ traceStabilizers x,
      ∃ t ∈ Icc 0 T, 1 / 64 ≤ ‖vector (conjugate t g)‖ := by
  let F := traceStabilizers x ∩ smallSet (1 / 64)
  have hf : F.Finite :=
    (finite_inter_smallSet (MulAction.stabilizer SL(2, ℝ) x)).subset
      (fun _ hg ↦ ⟨hg.1.1, hg.2⟩)
  have h : ∀ᶠ T : ℝ in atTop, ∀ g ∈ F,
      ∃ t ∈ Icc 0 T, 1 / 64 ≤ ‖vector (conjugate t g)‖ := by
    rw [hf.eventually_all]
    intro g hg
    obtain ⟨t, ht, hle⟩ := exists_le_vector_conjugate hx hg.1.1 hg.1.2.1 hg.1.2.2
      (show (0 : ℝ) < 1 / 64 by norm_num)
    exact (eventually_ge_atTop t).mono fun _ ht' ↦ ⟨t, ⟨ht, ht'⟩, hle⟩
  filter_upwards [h, eventually_ge_atTop 0] with T hT ht g hg
  by_cases hs : ‖vector g‖ < 1 / 64
  · exact hT g ⟨hg, hg.2.2, hs⟩
  exact ⟨0, ⟨le_rfl, ht⟩, by simpa using le_of_not_gt hs⟩

/-- At each time the small coordinates share one direction. -/
theorem proportionalWhenSmall_vector_conjugate
    [∀ y : X, DiscreteTopology (MulAction.stabilizer SL(2, ℝ) y)] (x : X) :
    ProportionalWhenSmall (fun (i : traceStabilizers x) t ↦ vector (conjugate t i.val))
      (1 / 64) := by
  intro g h t hg hh
  have hxg := conjugate_mem_traceStabilizers g.property t
  have hxh := conjugate_mem_traceStabilizers h.property t
  obtain ⟨c, he⟩ := exists_vector_eq_smul_of_small
    (Γ := MulAction.stabilizer SL(2, ℝ) (upper t • x))
    (g := conjugate t g.val) (h := conjugate t h.val)
    hxg.1 hxg.2.1 ⟨hxg.2.2, hg⟩ hxh.1 ⟨hxh.2.2, hh⟩
  exact ⟨c, vector_conjugate_eq_smul he⟩

end Ratner.Horocycle
