module

public import Math.Dynamics.Ergodic.Nondivergence.Mahler
public import Math.LinearAlgebra.Unipotent.Matrix
import Math.MeasureTheory.Nondivergence.Integral

/-!
# Dani–Margulis nondivergence on the space of unimodular lattices

A compact set and a degree bound suffice to control all polynomial paths
that meet this set. Conjugate the path so that it starts at the identity.
Apply the estimate for integral vectors and use Mahler's compactness criterion.
-/

public section

open MeasureTheory Set Matrix
open scoped Pointwise ENNReal

namespace Ratner

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {ε : ℝ}

/-- A bound on the time outside a set gives a lower bound on the time inside. -/
theorem volume_real_inside_of_volume_outside {a b : ℝ} (hab : a < b) (hε : 0 < ε)
    (p : ℝ → Prop)
    (h : volume {t ∈ Icc a b | ¬p t} ≤ ENNReal.ofReal (ε * (b - a))) :
    (1 - ε) * (b - a) ≤ volume.real {t ∈ Icc a b | p t} := by
  let S := {t ∈ Icc a b | p t}
  let R := {t ∈ Icc a b | ¬p t}
  have hs : volume S ≠ ⊤ := measure_ne_top_of_subset (s := Icc a b)
    (fun _ hx ↦ hx.1) isCompact_Icc.measure_lt_top.ne
  have hsub : Icc a b ⊆ S ∪ R := by
    intro t ht
    by_cases hp : p t
    · exact Or.inl ⟨ht, hp⟩
    · exact Or.inr ⟨ht, hp⟩
  have hv : volume (Icc a b) ≤ volume S + ENNReal.ofReal (ε * (b - a)) :=
    (measure_mono hsub).trans ((measure_union_le S R).trans (add_le_add le_rfl h))
  have h' := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hs, ENNReal.ofReal_ne_top⟩) hv
  rw [Real.volume_Icc, ENNReal.toReal_add hs ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hab.le),
    ENNReal.toReal_ofReal (mul_nonneg hε.le (sub_nonneg.mpr hab.le))] at h'
  change _ ≤ (volume S).toReal
  linarith

namespace Lattice

variable (Γ : Subgroup (SpecialLinearGroup ι ℝ))
  (hΓ : ∀ g : SpecialLinearGroup ι ℝ, g ∈ Γ ↔ ∀ i j, ∃ z : ℤ, (z : ℝ) = g.val i j)

include hΓ

/-- A compact set controls all polynomial paths of bounded degree
on every interval on which the trajectory meets the starting set. -/
theorem exists_compact_polynomial_bound (d : ℕ) {S : Set (SpecialLinearGroup ι ℝ ⧸ Γ)}
    (hS : IsCompact S) (hε : 0 < ε) :
    ∃ C : Set (SpecialLinearGroup ι ℝ ⧸ Γ), IsCompact C ∧
      ∀ (x : SpecialLinearGroup ι ℝ ⧸ Γ) (u : ℝ → SpecialLinearGroup ι ℝ),
      IsPolynomialPath d (fun t ↦ Function.uncurry (u t).val) →
      ∀ {a b : ℝ}, a < b → (∃ q ∈ Icc a b, u q • x ∈ S) →
      volume {t ∈ Icc a b | u t • x ∉ C} ≤ ENNReal.ofReal (ε * (b - a)) := by
  obtain ⟨K, hK, hk⟩ := exists_compact_quotient_cover Γ hΓ hS
  obtain ⟨α, hα, hh⟩ := exists_integral_bound ι d hε
  obtain ⟨D, hD, hd⟩ := exists_compact_cover_of_lower_bound Γ hΓ hα
  refine ⟨(fun p ↦ p.1 • p.2) '' (K ×ˢ D),
    (hK.prod hD).image (continuous_fst.smul continuous_snd), ?_⟩
  rintro x u hu a b hab ⟨q, hq, hmem⟩
  obtain ⟨g, hg, he⟩ := hk hmem
  let c := (u q)⁻¹ * g
  let F (t : ℝ) := g⁻¹ * u t * c
  let Q (t : ℝ) := (F t).val.mulVecLin
  have hid : Q q = LinearMap.id := by
    have h : F q = 1 := by unfold F c; group
    unfold Q
    rw [h, SpecialLinearGroup.coe_one, Matrix.mulVecLin_one]
  have hp : ∀ v, IsPolynomialPath d (fun t ↦ Q t v) := by
    have hl : IsPolynomialPath 0 (fun _ : ℝ ↦ Function.uncurry g⁻¹.val) :=
      isPolynomialPath_const _
    have hr : IsPolynomialPath 0 (fun _ : ℝ ↦ Function.uncurry c.val) :=
      isPolynomialPath_const _
    have h := (hl.matrix_mul hu).matrix_mul hr
    rw [zero_add, add_zero] at h
    intro v
    exact h.mulVec v
  apply (measure_mono _).trans (hh Q hp hab ⟨q, hq, hid⟩)
  rintro t ⟨ht, hbad⟩
  refine ⟨ht, ?_⟩
  by_contra! h
  have hd' : QuotientGroup.mk (F t) ∈ D := hd (F t) h
  apply hbad
  refine ⟨(g, QuotientGroup.mk (F t)), ⟨hg, hd'⟩, ?_⟩
  change QuotientGroup.mk (g * F t) = u t • x
  rw [show g * F t = u t * (u q)⁻¹ * g by unfold F c; group]
  change (u t * (u q)⁻¹) • (QuotientGroup.mk g : SpecialLinearGroup ι ℝ ⧸ Γ) = u t • x
  rw [he, mul_smul, inv_smul_smul]

/-- Uniform nondivergence for unipotent flows on unimodular lattices.
One compact set controls all flows and all intervals that meet a fixed compact set. -/
theorem exists_compact_unipotent_bound {S : Set (SpecialLinearGroup ι ℝ ⧸ Γ)}
    (hS : IsCompact S) (hε : 0 < ε) :
    ∃ C : Set (SpecialLinearGroup ι ℝ ⧸ Γ), IsCompact C ∧
      ∀ (x : SpecialLinearGroup ι ℝ ⧸ Γ) (u : ℝ → SpecialLinearGroup ι ℝ),
      Continuous u → u 0 = 1 → (∀ s t, u (s + t) = u s * u t) →
      (∀ t, IsNilpotent ((u t).val - 1)) →
      ∀ {a b : ℝ}, a < b → (∃ q ∈ Icc a b, u q • x ∈ S) →
      (1 - ε) * (b - a) ≤ volume.real {t ∈ Icc a b | u t • x ∈ C} := by
  obtain ⟨C, hC, h⟩ := exists_compact_polynomial_bound Γ hΓ (Fintype.card ι - 1) hS hε
  refine ⟨C, hC, ?_⟩
  intro x u hu h0 hm hn a b hab hh
  have hp := isPolynomialPath_unipotent_matrix (u := fun t ↦ (u t).val) hu.subtypeVal
    (by rw [h0, SpecialLinearGroup.coe_one])
    (fun s t ↦ by rw [hm, SpecialLinearGroup.coe_mul]) hn
  exact volume_real_inside_of_volume_outside hab hε _ (h x u hp hab hh)

end Lattice

/-- Dani–Margulis nondivergence. Each unipotent trajectory spends
a proportion of at least `1 - ε` of every initial time interval in one compact set. -/
theorem dani_margulis_nondivergence {n : ℕ} (Γ : Subgroup (SpecialLinearGroup (Fin n) ℝ))
    (hΓ : ∀ g : SpecialLinearGroup (Fin n) ℝ,
      g ∈ Γ ↔ ∀ i j, ∃ z : ℤ, (z : ℝ) = g.val i j)
    (_hn : 2 ≤ n) (u : ℝ → SpecialLinearGroup (Fin n) ℝ) (hu : Continuous u) (hu0 : u 0 = 1)
    (humul : ∀ s t, u (s + t) = u s * u t)
    (hunip : ∀ t, IsNilpotent ((u t).val - 1))
    (x : SpecialLinearGroup (Fin n) ℝ ⧸ Γ) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : Set (SpecialLinearGroup (Fin n) ℝ ⧸ Γ), IsCompact C ∧
      ∀ T : ℝ, 0 < T → (1 - ε) * T ≤ volume.real {t ∈ Icc 0 T | u t • x ∈ C} := by
  obtain ⟨C, hC, h⟩ := Lattice.exists_compact_unipotent_bound Γ hΓ
    (isCompact_singleton (x := x)) hε
  refine ⟨C, hC, ?_⟩
  intro T hT
  simpa only [sub_zero] using
    h x u hu hu0 humul hunip hT ⟨0, left_mem_Icc.mpr hT.le, by simp [hu0]⟩

end Ratner
