module

public import Math.MeasureTheory.Nondivergence.Bisection
public import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Topology.Algebra.Polynomial

/-!
# Quantitative nondivergence for polynomial norms

A norm of a polynomial path has a scalar polynomial below it that attains
the norm at any prescribed time. Only this property is needed to bound
sublevel sets. Thus the target space, its dimension and its norm may
vary with the candidate.
-/

@[expose] public section

open MeasureTheory Set Polynomial
open scoped ENNReal

namespace Ratner

variable {d e : ℕ} {f g : ℝ → ℝ}

/-- At each time, an absolute polynomial of degree at most `d` attains
the value of `f` and is bounded above by `f` at all times. -/
structure IsPolynomialNorm (d : ℕ) (f : ℝ → ℝ) : Prop where
  continuous : Continuous f
  exists_polynomial : ∀ t, ∃ p : ℝ[X], p.natDegree ≤ d ∧ |p.eval t| = f t ∧
    ∀ u, |p.eval u| ≤ f u

namespace IsPolynomialNorm

theorem nonneg (h : IsPolynomialNorm d f) (t : ℝ) : 0 ≤ f t := by
  obtain ⟨p, _, hp, _⟩ := h.exists_polynomial t
  exact hp ▸ abs_nonneg _

theorem mono (h : IsPolynomialNorm d f) (hde : d ≤ e) : IsPolynomialNorm e f := by
  refine ⟨h.continuous, fun t ↦ ?_⟩
  obtain ⟨p, hd, hp, hb⟩ := h.exists_polynomial t
  exact ⟨p, hd.trans hde, hp, hb⟩

theorem const_mul (h : IsPolynomialNorm d f) {c : ℝ} (hc : 0 ≤ c) :
    IsPolynomialNorm d (fun t ↦ c * f t) := by
  refine ⟨continuous_const.mul h.continuous, fun t ↦ ?_⟩
  obtain ⟨p, hd, hp, hb⟩ := h.exists_polynomial t
  refine ⟨C c * p, (natDegree_C_mul_le _ _).trans hd, ?_, fun u ↦ ?_⟩
  · rw [eval_mul, eval_C, abs_mul, abs_of_nonneg hc, hp]
  rw [eval_mul, eval_C, abs_mul, abs_of_nonneg hc]
  exact mul_le_mul_of_nonneg_left (hb u) hc

theorem mul (hf : IsPolynomialNorm d f) (hg : IsPolynomialNorm e g) :
    IsPolynomialNorm (d + e) (fun t ↦ f t * g t) := by
  refine ⟨hf.continuous.mul hg.continuous, fun t ↦ ?_⟩
  obtain ⟨p, hd, hp, hb⟩ := hf.exists_polynomial t
  obtain ⟨q, he, hq, hc⟩ := hg.exists_polynomial t
  refine ⟨p * q, natDegree_mul_le.trans (Nat.add_le_add hd he), ?_, fun u ↦ ?_⟩
  · rw [eval_mul, abs_mul, hp, hq]
  rw [eval_mul, abs_mul]
  exact mul_le_mul (hb u) (hc u) (abs_nonneg _) (hf.nonneg u)

/-- A scalar polynomial on a real interval gives such a function directly. -/
theorem abs_eval {p : ℝ[X]} (hp : p.natDegree ≤ d) :
    IsPolynomialNorm d (fun t ↦ |p.eval t|) :=
  ⟨p.continuous.abs, fun _ ↦ ⟨p, hp, rfl, fun _ ↦ le_rfl⟩⟩

variable {V : Type*} [SeminormedAddCommGroup V] [NormedSpace ℝ V]

/-- Apply a norming functional at the selected time. The same degree
bound works for any real seminormed target space. -/
theorem of_linear_functionals {Q : ℝ → V} (hc : Continuous Q)
    (h : ∀ ℓ : V →L[ℝ] ℝ, ∃ p : ℝ[X], p.natDegree ≤ d ∧ ∀ t, p.eval t = ℓ (Q t)) :
    IsPolynomialNorm d (fun t ↦ ‖Q t‖) := by
  refine ⟨hc.norm, fun t ↦ ?_⟩
  obtain ⟨ℓ, hℓ, he⟩ := exists_dual_vector'' ℝ (Q t)
  obtain ⟨p, hd, hp⟩ := h ℓ
  refine ⟨p, hd, ?_, fun u ↦ ?_⟩
  · simp [hp, he]
  rw [hp, ← Real.norm_eq_abs]
  exact (ℓ.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) hℓ)

/-- A finite sum of polynomial multiples of fixed vectors has a polynomial norm. -/
theorem norm_sum {ι : Type*} (I : Finset ι) (p : ι → ℝ[X]) (v : ι → V)
    (hd : ∀ i ∈ I, (p i).natDegree ≤ d) :
    IsPolynomialNorm d (fun t ↦ ‖∑ i ∈ I, (p i).eval t • v i‖) := by
  apply of_linear_functionals
  · exact continuous_finsetSum _ (fun i _ ↦ (p i).continuous.smul continuous_const)
  intro ℓ
  refine ⟨∑ i ∈ I, p i * C (ℓ (v i)), ?_, ?_⟩
  · exact natDegree_sum_le_of_forall_le _ _ (fun i hi ↦
      (natDegree_mul_C_le _ _).trans (hd i hi))
  intro t
  simp [eval_finsetSum, map_sum, map_smul, smul_eq_mul]

end IsPolynomialNorm

/-- A path with polynomial coordinates in the maximum norm. -/
theorem IsPolynomialPath.isPolynomialNorm {ι : Type*} [Fintype ι] {Q : ℝ → ι → ℝ}
    (h : IsPolynomialPath d Q) : IsPolynomialNorm d (fun t ↦ ‖Q t‖) := by
  refine ⟨h.continuous.norm, fun t ↦ ?_⟩
  by_cases hz : ‖Q t‖ = 0
  · exact ⟨0, by simp, by simp [hz], fun u ↦ by simp⟩
  have hex : ∃ i, ‖Q t‖ ≤ ‖Q t i‖ := by
    by_contra! hsmall
    exact lt_irrefl _ ((pi_norm_lt_iff (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz))).mpr hsmall)
  obtain ⟨i, hi⟩ := hex
  obtain ⟨p, hp, he⟩ := h i
  refine ⟨p, hp, ?_, fun u ↦ ?_⟩
  · rw [he, ← Real.norm_eq_abs]
    exact le_antisymm (norm_le_pi_norm _ _) hi
  rw [he, ← Real.norm_eq_abs]
  exact norm_le_pi_norm _ _

/-- Scalar interpolation bounds every polynomial norm, with thresholds
that depend only on degree, the upper threshold and the desired proportion. -/
theorem uniformSublevelBounds_polynomialNorm (d : ℕ) :
    UniformSublevelBounds (IsPolynomialNorm d) := by
  refine ⟨fun _ h ↦ h.continuous, ?_⟩
  intro ε ρ hε hρ
  obtain ⟨δ, hδ, hb⟩ := exists_polynomial_sublevel_bound Unit d hε hρ
  refine ⟨δ, hδ, ?_⟩
  rintro f hf a b hab ⟨t, ht, hbig⟩
  obtain ⟨p, hd, hp, hsmall⟩ := hf.exists_polynomial t
  let Q := fun u : ℝ ↦ fun _ : Unit ↦ p.eval u
  have hQ : IsPolynomialPath d Q := fun _ ↦ ⟨p, hd, fun _ ↦ rfl⟩
  have he (u : ℝ) : ‖Q u‖ = |p.eval u| := by simp [Q, pi_norm_const]
  apply (measure_mono _).trans (hb hab Q hQ ⟨t, ht, by rwa [he, hp]⟩)
  exact fun u hu ↦ ⟨hu.1, by rw [he]; exact (hsmall u).trans_lt hu.2⟩

/-- Outside a prescribed fraction of the interval, polynomial norms on a
partially ordered family admit a flag. There is no bound on family size
or on the number of coordinates of any candidate. -/
theorem exists_polynomial_unmarked_bound (k d : ℕ) {ε ρ : ℝ} (hε : 0 < ε) (hρ : 0 < ρ) :
    ∃ δ ∈ Ioo 0 ρ, ∀ {J : Type*} [Preorder J] (S : Set J) (F : J → ℝ → ℝ),
      HasFlagBound S k → (∀ i ∈ S, IsPolynomialNorm d (F i)) → ∀ {a b : ℝ}, a < b →
      (∀ i ∈ S, ∃ t ∈ Icc a b, ρ ≤ F i t) →
      volume {t ∈ Icc a b | ¬IsMarked S F δ ρ t} ≤ ENNReal.ofReal (ε * (b - a)) :=
  (uniformSublevelBounds_polynomialNorm d).exists_unmarked_bound k hε hρ

/-- Short candidates occupy a small fraction of an interval if no member
of the poset stays small there and the join estimate holds. -/
theorem exists_polynomial_short_bound (k d : ℕ) {ε ρ : ℝ} (hε : 0 < ε) (hρ : 0 < ρ) :
    ∃ α ∈ Ioo 0 ρ, ∀ {J : Type*} [SemilatticeSup J] (S D : Set J) (F : J → ℝ → ℝ),
      D ⊆ S → HasFlagBound S k → (∀ i ∈ S, IsPolynomialNorm d (F i)) →
      ∀ {a b : ℝ}, a < b → (∀ i ∈ S, ∃ t ∈ Icc a b, ρ ≤ F i t) →
      (∀ t ∈ Icc a b, ∀ j ∈ D, F j t ≤ ρ → ∀ i ∈ S, F i t ≤ ρ → ¬j ≤ i →
        i ⊔ j ∈ S ∧ F (i ⊔ j) t ≤ F i t * F j t) →
      volume {t ∈ Icc a b | ∃ j ∈ D, F j t < α} ≤ ENNReal.ofReal (ε * (b - a)) :=
  (uniformSublevelBounds_polynomialNorm d).exists_short_bound k hε hρ

end Ratner
