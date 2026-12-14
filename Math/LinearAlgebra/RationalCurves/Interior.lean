module

public import Math.LinearAlgebra.RationalCurves.Hull
public import TauCeti.Geometry.RealAlgebraic.Semialgebraic.Basic
public import Mathlib.Topology.Algebra.OpenSubgroup

/-!
# Relative interior of an irreducible semialgebraic set

An irreducible set has a point at which each of finitely many polynomials
is nonzero or vanishes on the entire set. Apply this fact to the sign
conditions defining a semialgebraic set. Its algebraic hull has a
nonempty relatively open subset in the original set.
-/

public section

open Set MvPolynomial Topology Filter TauCeti
open scoped Pointwise

namespace Ratner

variable {G ι κ : Type*} {c : G → ι → ℝ} {S : Set G}

open AlgebraicSet

/-- At some point of an irreducible set, every test polynomial that
vanishes there also vanishes on the whole set. -/
theorem AlgebraicallyIrreducible.exists_generic_point (hi : AlgebraicallyIrreducible c S)
    [Finite κ] (p : κ → MvPolynomial ι ℝ) :
    ∃ x ∈ S, ∀ i, eval (c x) (p i) = 0 → p i ∈ equations c S := by
  classical
  let := Fintype.ofFinite κ
  have := hi.isPrime
  let s := Finset.univ.filter fun i ↦ p i ∉ equations c S
  have hp : ∏ i ∈ s, p i ∉ equations c S := by
    rw [Ideal.IsPrime.prod_mem_iff]
    rintro ⟨i, hi, hpi⟩
    exact (Finset.mem_filter.mp hi).2 hpi
  rw [mem_equations] at hp
  push Not at hp
  obtain ⟨x, hx, h⟩ := hp
  rw [map_prod] at h
  refine ⟨x, hx, fun i he ↦ by_contra fun hi ↦ h ?_⟩
  exact Finset.prod_eq_zero (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩) he

variable [TopologicalSpace G] (hc : Continuous c) (hi : Function.Injective c)

include hc

private theorem eventually_sign_eq {x : G} (p : MvPolynomial ι ℝ)
    (hp : eval (c x) p = 0 → p ∈ equations c S) :
    ∀ᶠ y in 𝓝 x, y ∈ algebraicHull c S →
      SignType.sign (eval (c y) p) = SignType.sign (eval (c x) p) := by
  have ht : Tendsto (fun y ↦ eval (c y) p) (𝓝 x) (𝓝 (eval (c x) p)) :=
    (p.continuous_eval.comp hc).continuousAt
  rcases lt_trichotomy (eval (c x) p) 0 with h | h | h
  · filter_upwards [ht.eventually_lt_const h] with y hy _
    rw [sign_neg hy, sign_neg h]
  · exact Eventually.of_forall fun _ hy ↦ by rw [h, hy p (mem_equations.mp (hp h))]
  · filter_upwards [ht.eventually_const_lt h] with y hy _
    rw [sign_pos hy, sign_pos h]

include hi

/-- An irreducible semialgebraic set has nonempty interior in its hull. -/
theorem AlgebraicallyIrreducible.exists_mem_interior_hull
    (h : AlgebraicallyIrreducible c S) (hs : IsSemialgebraic (c '' S)) :
    ∃ x ∈ S, ∀ᶠ y in 𝓝 x, y ∈ algebraicHull c S → y ∈ S := by
  obtain ⟨m, p, Φ, he⟩ := hs.exists_eq_setOf_sign_eval
  obtain ⟨x, hx, ht⟩ := h.exists_generic_point p
  refine ⟨x, hx, ?_⟩
  filter_upwards [eventually_all.mpr (fun i ↦ eventually_sign_eq hc (p i) (ht i))]
    with y hy hy'
  have hx' := mem_image_of_mem c hx
  rw [← hi.mem_set_image, he, mem_ofPred_eq]
  rw [show (fun i ↦ SignType.sign (eval (c y) (p i))) = _ from funext fun i ↦ hy i hy']
  rwa [he] at hx'

variable [Group G] [IsTopologicalGroup G] {F H : Subgroup G}

/-- If a subgroup contains an irreducible semialgebraic set whose hull
is a subgroup `H`, then the intersection is open in `H`. -/
theorem AlgebraicallyIrreducible.isOpen_subgroupOf
    (h : AlgebraicallyIrreducible c S) (hs : IsSemialgebraic (c '' S))
    (hf : S ⊆ F) (he : (H : Set G) = algebraicHull c S) :
    IsOpen (F.subgroupOf H : Set H) := by
  obtain ⟨x, hx, ht⟩ := h.exists_mem_interior_hull hc hi hs
  have hxH : x ∈ H := by rw [← SetLike.mem_coe, he]; exact subset_algebraicHull c S hx
  apply (F.subgroupOf H).isOpen_of_mem_nhds (g := ⟨x, hxH⟩)
  have hl : Tendsto (Subtype.val : H → G) (𝓝 ⟨x, hxH⟩) (𝓝 x) := continuous_subtypeVal.continuousAt
  filter_upwards [hl.eventually ht] with y hy
  exact hf (hy (he ▸ y.property))

/-- A subgroup that contains the set also contains the identity
component of its hull when that hull is a subgroup. -/
theorem AlgebraicallyIrreducible.connectedComponent_subset
    (h : AlgebraicallyIrreducible c S) (hs : IsSemialgebraic (c '' S))
    (hf : S ⊆ F) (he : (H : Set G) = algebraicHull c S) :
    ∀ x : H, x ∈ connectedComponent 1 → x.val ∈ F := by
  have ho := h.isOpen_subgroupOf hc hi hs hf he
  have hcl : IsClopen (F.subgroupOf H : Set H) :=
    ⟨(F.subgroupOf H).isClosed_of_isOpen ho, ho⟩
  exact fun _ hx ↦ hcl.connectedComponent_subset (F.subgroupOf H).one_mem hx

end Ratner
