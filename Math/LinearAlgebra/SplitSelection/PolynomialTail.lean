module

public import Math.LinearAlgebra.SplitSelection.Trace

/-!
# Polynomial matrix paths on a half-line

Determinants of fixed matrix products and traces are polynomials on
the same half-line as the entries. A polynomial starting at one has
absolute value at least one for all sufficiently large arguments.
A nonconstant polynomial matrix path from the identity cannot have
relatively compact powers at every sufficiently large time.
-/

@[expose] public section

open Matrix Set Filter Polynomial

namespace Ratner.SplitSelection

variable {ι κ σ : Type*} {T : ℝ}

/-- A polynomial formula valid from `T` onwards. -/
def OnTail (T : ℝ) (f : ℝ → ℝ) : Prop := ∃ p : ℝ[X], ∀ t ≥ T, f t = p.eval t

namespace OnTail

variable {f g : ℝ → ℝ} (hf : OnTail T f)

theorem const (T c : ℝ) : OnTail T (fun _ ↦ c) := ⟨C c, fun _ _ ↦ eval_C.symm⟩

include hf

theorem mul (hg : OnTail T g) : OnTail T (fun t ↦ f t * g t) := by
  obtain ⟨p, hp⟩ := hf
  obtain ⟨q, hq⟩ := hg
  exact ⟨p * q, fun t ht ↦ by simp only [hp _ ht, hq _ ht, eval_mul]⟩

/-- An often bounded polynomial is constant on the whole half-line. -/
theorem eq_of_frequently_bounded {C : ℝ} (hb : ∃ᶠ t in atTop, |f t| ≤ C)
    (t : ℝ) (ht : T ≤ t) : f t = f T := by
  obtain ⟨p, hp⟩ := hf
  rw [hp _ ht, hp _ le_rfl]
  by_cases hd : p.degree ≤ 0
  · rw [eq_C_of_degree_le_zero hd, eval_C, eval_C]
  have hl := p.tendsto_norm_atTop (lt_of_not_ge hd) (z := id) tendsto_norm_atTop_atTop
  obtain ⟨s, hs, hs', hs''⟩ := (hb.and_eventually
    ((eventually_ge_atTop T).and (hl.eventually_gt_atTop C))).exists
  rw [hp _ hs'] at hs
  exact (hs.not_gt hs'').elim

theorem eventually_abs_ge_one (h : f T = 1) : ∀ᶠ t in atTop, 1 ≤ |f t| := by
  by_contra! hb
  obtain ⟨t, ht, ht'⟩ := (hb.and_eventually (eventually_ge_atTop T)).exists
  have he := hf.eq_of_frequently_bounded (hb.mono fun _ hx ↦ hx.le) t ht'
  rw [he, h, abs_one] at ht
  exact lt_irrefl _ ht

omit hf

theorem sum [Fintype ι] {f : ι → ℝ → ℝ} (h : ∀ i, OnTail T (f i)) :
    OnTail T (fun t ↦ ∑ i, f i t) := by
  choose p hp using h
  refine ⟨∑ i, p i, fun t ht ↦ ?_⟩
  simp only [hp _ t ht, eval_finsetSum]

theorem matrix_mul [Fintype κ] {A : ℝ → Matrix ι κ ℝ} {B : ℝ → Matrix κ σ ℝ}
    (hA : ∀ i j, OnTail T (fun t ↦ A t i j)) (hB : ∀ i j, OnTail T (fun t ↦ B t i j))
    (i : ι) (j : σ) : OnTail T (fun t ↦ (A t * B t) i j) := by
  simp only [Matrix.mul_apply]
  exact sum fun k ↦ (hA i k).mul (hB k j)

theorem det [Fintype ι] [DecidableEq ι] {A : ℝ → Matrix ι ι ℝ}
    (hA : ∀ i j, OnTail T (fun t ↦ A t i j)) : OnTail T (fun t ↦ (A t).det) := by
  choose p hp using hA
  let P := Matrix.of p
  refine ⟨P.det, fun t ht ↦ ?_⟩
  have he : (evalRingHom t).mapMatrix P = A t :=
    Matrix.ext fun i j ↦ (hp i j _ ht).symm
  exact ((evalRingHom t).map_det P |>.trans (congrArg Matrix.det he)).symm

theorem trace [Fintype ι] {A : ℝ → Matrix ι ι ℝ}
    (hA : ∀ i j, OnTail T (fun t ↦ A t i j)) : OnTail T (fun t ↦ (A t).trace) :=
  sum fun i ↦ hA i i

end OnTail

variable [Fintype ι] [DecidableEq ι] {R : ℝ → GeneralLinearGroup ι ℝ}

/-- Far enough along a nonconstant polynomial path starting at the
identity, no compact set contains all the natural powers of a value. -/
theorem eventually_not_compact (hp : ∀ i j, OnTail T (fun t ↦ (R t).val i j))
    (h0 : R T = 1) (hne : ∃ t ≥ T, R t ≠ 1) :
    ∀ᶠ t in atTop, ¬∃ K : Set (GeneralLinearGroup ι ℝ), IsCompact K ∧
      ∀ n : ℕ, R t ^ n ∈ K := by
  by_contra! hb
  have ht := OnTail.trace (A := fun t ↦ (R t).val) hp
  have htrace : ∃ᶠ t in atTop, |(R t).val.trace| ≤ (Fintype.card ι : ℝ) := by
    refine hb.mono ?_
    rintro t ⟨K, hk, hK⟩
    exact abs_trace_le hk hK
  have hfreq : ∃ᶠ t in atTop, R t = 1 := by
    refine (hb.and_eventually (eventually_ge_atTop T)).mono ?_
    rintro t ⟨⟨K, hk, hK⟩, hT⟩
    apply eq_one_of_trace hk hK
    simpa [h0] using ht.eq_of_frequently_bounded htrace t hT
  obtain ⟨s, hs, hs'⟩ := hne
  apply hs'
  rw [← h0]
  apply Units.ext
  ext i j
  refine (hp i j).eq_of_frequently_bounded (C := |(1 : Matrix ι ι ℝ) i j|) ?_ s hs
  exact hfreq.mono fun t h ↦ by rw [h, Units.val_one]

end Ratner.SplitSelection
