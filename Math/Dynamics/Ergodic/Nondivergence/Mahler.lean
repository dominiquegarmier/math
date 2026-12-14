module

public import Math.MeasureTheory.Nondivergence.Representatives
public import Mathlib.Topology.Algebra.Group.Quotient
import Mathlib.Topology.Algebra.OpenSubgroup
import Mathlib.Topology.Algebra.ProperAction.Basic
import Math.Dynamics.Ergodic.Nondivergence.Conjugation

/-!
# Mahler's compactness criterion for unimodular lattices
-/

public section

open Set Matrix
open scoped MatrixGroups Matrix.Norms.Elementwise

namespace Ratner

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

namespace Lattice

omit [DecidableEq ι] in
/-- Every nonzero integral vector has norm at least one. -/
theorem IsIntegralVector.one_le_norm {v : ι → ℝ} (hv : IsIntegralVector v) (hne : v ≠ 0) :
    1 ≤ ‖v‖ := by
  obtain ⟨n, hn⟩ := hv.exists_nat_norm
  have hpos : 0 < (n : ℝ) := hn ▸ norm_pos_iff.mpr hne
  have hn' : 0 < n := by exact_mod_cast hpos
  rw [hn]
  exact_mod_cast hn'

/-- Integral matrices send integral vectors to integral vectors. -/
theorem IsIntegralVector.mulVec {v : ι → ℝ} (hv : IsIntegralVector v)
    {g : SpecialLinearGroup ι ℝ} (hg : ∀ i j, ∃ z : ℤ, (z : ℝ) = g.val i j) :
    IsIntegralVector (g.val *ᵥ v) := by
  choose A hA using hg
  choose w hw using hv
  intro i
  refine ⟨∑ j, A i j * w j, ?_⟩
  simp [Matrix.mulVec, dotProduct, hA, hw]

/-- Special linear matrices send nonzero vectors to nonzero vectors. -/
theorem mulVec_ne_zero {v : ι → ℝ} (hne : v ≠ 0) (g : SpecialLinearGroup ι ℝ) :
    g.val *ᵥ v ≠ 0 := by
  intro hz
  apply hne
  simpa only [Matrix.mulVec_mulVec, ← SpecialLinearGroup.coe_mul, inv_mul_cancel,
    SpecialLinearGroup.coe_one, one_mulVec, Matrix.mulVec_zero] using
    congrArg (fun w ↦ g⁻¹.val *ᵥ w) hz

/-- On a compact family of special linear matrices, one positive
lower bound works for the lengths of all nonzero integral vectors. -/
theorem exists_uniform_lower_bound {K : Set (SpecialLinearGroup ι ℝ)} (hK : IsCompact K) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ g ∈ K, ∀ v : ι → ℝ, IsIntegralVector v → v ≠ 0 →
      δ ≤ ‖g.val *ᵥ v‖ := by
  let f (p : SpecialLinearGroup ι ℝ × (ι → ℝ)) := ‖p.1⁻¹.val *ᵥ p.2‖
  have hi : Continuous (fun p : SpecialLinearGroup ι ℝ × (ι → ℝ) ↦ p.1⁻¹) :=
    continuous_inv.comp continuous_fst
  have hc : Continuous f := (hi.subtypeVal.matrix_mulVec continuous_snd).norm
  have hs : K ×ˢ {(0 : ι → ℝ)} ⊆ {p | f p < 1} := by
    intro p hp
    have he : p.2 = 0 := hp.2
    simp [f, he]
  obtain ⟨D, U, _, hU, hd, hu, hh⟩ :=
    generalized_tube_lemma hK isCompact_singleton (isOpen_lt hc continuous_const) hs
  obtain ⟨δ, hδ, h⟩ := Metric.isOpen_iff.mp hU 0 (hu (mem_singleton _))
  refine ⟨δ, hδ, ?_⟩
  intro g hg v hv hne
  by_contra! hsmall
  have hmem : g.val *ᵥ v ∈ U := h (mem_ball_zero_iff.mpr hsmall)
  have hx : f (g, g.val *ᵥ v) < 1 := hh ⟨hd hg, hmem⟩
  apply (hv.one_le_norm hne).not_gt
  simpa only [f, Matrix.mulVec_mulVec, ← SpecialLinearGroup.coe_mul, inv_mul_cancel,
    SpecialLinearGroup.coe_one, one_mulVec] using hx

variable (Γ : Subgroup (SpecialLinearGroup ι ℝ))
  (hΓ : ∀ g : SpecialLinearGroup ι ℝ, g ∈ Γ ↔ ∀ i j, ∃ z : ℤ, (z : ℝ) = g.val i j)

include hΓ

/-- The integral special linear group is discrete in the real group. -/
theorem discreteTopology_integral : DiscreteTopology Γ := by
  apply discreteTopology_of_isOpen_singleton_one
  have h : ({1} : Set Γ) = {g : Γ | ‖g.val.val - 1‖ < 1} := by
    ext g
    constructor
    · rintro (rfl : g = 1)
      simp
    intro hg
    apply Subtype.ext
    apply Subtype.ext
    change g.val.val = 1
    apply sub_eq_zero.mp
    ext i j
    let r : ι → ℝ := (g.val.val - 1) i
    have hr : IsIntegralVector r := by
      intro k
      obtain ⟨z, hz⟩ := (hΓ g.val).mp g.property i k
      exact ⟨z - (1 : Matrix ι ι ℤ) i k, by simp [Matrix.one_apply, r, hz]⟩
    have hl : ‖r‖ < 1 := (pi_norm_lt_iff zero_lt_one).mpr
      (Matrix.norm_lt_iff zero_lt_one |>.mp hg i)
    have he : r = 0 := by_contradiction (fun hne ↦ hl.not_ge (hr.one_le_norm hne))
    exact congrFun he j
  rw [h]
  have hg : Continuous (fun g : Γ ↦ g.val) := continuous_subtypeVal
  exact isOpen_lt ((hg.subtypeVal.sub continuous_const).norm) continuous_const

/-- Every quotient point with a representative that has a uniform
lower bound on lengths lies in a fixed compact set. -/
theorem exists_compact_cover_of_lower_bound {δ : ℝ} (hδ : 0 < δ) :
    ∃ K : Set (SpecialLinearGroup ι ℝ ⧸ Γ), IsCompact K ∧
      ∀ g : SpecialLinearGroup ι ℝ,
        (∀ v : ι → ℝ, IsIntegralVector v → v ≠ 0 → δ ≤ ‖g.val *ᵥ v‖) →
        QuotientGroup.mk g ∈ K := by
  obtain ⟨D, hd, hD⟩ := exists_compact_representatives ι hδ
  refine ⟨QuotientGroup.mk '' D, hd.image QuotientGroup.continuous_mk, ?_⟩
  intro g hg
  obtain ⟨u, hu, h⟩ := hD g hg
  exact ⟨g * u, h, QuotientGroup.mk_mul_of_mem g ((hΓ u).mpr hu)⟩

/-- A compact family of unimodular lattices has a compact set of representatives. -/
theorem exists_compact_quotient_cover {S : Set (SpecialLinearGroup ι ℝ ⧸ Γ)}
    (hs : IsCompact S) :
    ∃ K : Set (SpecialLinearGroup ι ℝ), IsCompact K ∧ S ⊆ QuotientGroup.mk '' K := by
  let _ := discreteTopology_integral Γ hΓ
  obtain ⟨K, hK, h⟩ := exists_compact_smul_cover (G := SpecialLinearGroup ι ℝ)
    (QuotientGroup.mk 1) hs
  refine ⟨K, hK, fun x hx ↦ ?_⟩
  obtain ⟨g, hg, he⟩ := h hx
  change QuotientGroup.mk (g * 1) = x at he
  rw [mul_one] at he
  exact ⟨g, hg, he⟩

/-- Uniform length bounds on compact sets hold for every representative. -/
theorem exists_quotient_lower_bound {S : Set (SpecialLinearGroup ι ℝ ⧸ Γ)}
    (hs : IsCompact S) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ g : SpecialLinearGroup ι ℝ, QuotientGroup.mk g ∈ S →
      ∀ v : ι → ℝ, IsIntegralVector v → v ≠ 0 → δ ≤ ‖g.val *ᵥ v‖ := by
  obtain ⟨K, hK, h⟩ := exists_compact_quotient_cover Γ hΓ hs
  obtain ⟨δ, hδ, hd⟩ := exists_uniform_lower_bound hK
  refine ⟨δ, hδ, ?_⟩
  intro g hg v hv hne
  obtain ⟨a, ha, he⟩ := h hg
  let u := a⁻¹ * g
  have hu : u ∈ Γ := QuotientGroup.eq.mp he
  have hb := hd a ha _ (hv.mulVec ((hΓ u).mp hu)) (mulVec_ne_zero hne u)
  rwa [Matrix.mulVec_mulVec, ← SpecialLinearGroup.coe_mul, show a * u = g by
    exact mul_inv_cancel_left a g] at hb

end Lattice

open Ratner.Lattice

/-- Mahler's compactness criterion in the max norm. A set of unimodular
lattices has compact closure if and only if the nonzero lattice vectors
have a common positive lower bound on their lengths. -/
theorem mahler_relativelyCompact_iff {n : ℕ} (Γ : Subgroup (SpecialLinearGroup (Fin n) ℝ))
    (hΓ : ∀ g : SpecialLinearGroup (Fin n) ℝ,
      g ∈ Γ ↔ ∀ i j, ∃ z : ℤ, (z : ℝ) = g.val i j)
    (A : Set (SpecialLinearGroup (Fin n) ℝ ⧸ Γ)) :
    IsCompact (closure A) ↔ ∃ ε : ℝ, 0 < ε ∧ ∀ x ∈ A, ∀ z : Fin n → ℤ, z ≠ 0 →
      ε ≤ ‖fun i ↦ ∑ j, x.out.val i j * (z j : ℝ)‖ := by
  constructor
  · intro hA
    obtain ⟨δ, hδ, h⟩ := exists_quotient_lower_bound Γ hΓ hA
    refine ⟨δ, hδ, ?_⟩
    intro x hx z hz
    have hx' : QuotientGroup.mk x.out ∈ closure A := by
      rw [show QuotientGroup.mk x.out = x from x.out_eq]
      exact subset_closure hx
    apply h x.out hx' (fun j ↦ (z j : ℝ)) (fun j ↦ ⟨z j, rfl⟩)
    intro he
    apply hz
    ext j
    exact Int.cast_eq_zero.mp (show (z j : ℝ) = 0 from congrFun he j)
  rintro ⟨δ, hδ, h⟩
  let _ := discreteTopology_integral Γ hΓ
  obtain ⟨K, hK, hk⟩ := exists_compact_cover_of_lower_bound Γ hΓ hδ
  apply hK.closure_of_subset
  intro x hx
  refine (show QuotientGroup.mk x.out = x from x.out_eq) ▸ hk x.out ?_
  intro v hv hne
  choose z hz using hv
  have he : v = (fun j ↦ (z j : ℝ)) := funext fun j ↦ (hz j).symm
  rw [he]
  apply h x hx z
  rintro rfl
  exact hne (he.trans (by ext; simp))

end Ratner
