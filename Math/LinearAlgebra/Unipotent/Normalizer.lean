module

public import Math.LinearAlgebra.Unipotent.WordPaths
import Math.Analysis.Polynomial.Compactness

/-!
# Recognizing the normalizer from coset coordinates

A conjugate contained in an algebraic subgroup is equal to it. This
follows from the descending chain condition. Thus a fixed point of the
left action on cosets is represented by a normalizing element. Bounded
polynomial orbits also give fixed points.
-/

public section

open Set MvPolynomial

namespace Ratner

variable {G ι : Type*} [Group G] {U : Subgroup G} {g : G}

/-- The forward inclusion under conjugation suffices for an algebraic subgroup. -/
theorem AlgebraicSet.mem_normalizer [Finite ι] {c : G → ι → ℝ}
    (hU : AlgebraicSet c (U : Set G)) (ht : AlgebraicTranslations c)
    (hg : ∀ u ∈ U, g⁻¹ * u * g ∈ U) : g ∈ Subgroup.normalizer (U : Set G) := by
  let S : ℕ → Set G := fun n ↦ (fun x ↦ g ^ n * x * (g ^ n)⁻¹) ⁻¹' (U : Set G)
  have ha (n : ℕ) : AlgebraicSet c (S n) := ht _ hU _ _
  have hs (n : ℕ) : S (n + 1) ⊆ S n := by
    intro x hx
    change g ^ (n + 1) * x * (g ^ (n + 1))⁻¹ ∈ U at hx
    change g ^ n * x * (g ^ n)⁻¹ ∈ U
    rw [pow_succ', mul_inv_rev, mul_assoc g, ← mul_assoc _ _ g⁻¹] at hx
    simpa [mul_assoc] using hg _ hx
  obtain ⟨M, _, _, ⟨n, rfl⟩, hm⟩ := (ha 0).exists_minimal
    (P := fun T ↦ ∃ n, S n = T) ⟨0, rfl⟩
  have he := hm _ (hs n) (ha (n + 1)) ⟨n + 1, rfl⟩
  apply Subgroup.mem_normalizer_iff.mpr
  intro u
  constructor
  · intro hu
    have h : (g ^ n)⁻¹ * u * g ^ n ∈ S (n + 1) := by
      rw [he]
      simp [S, mul_assoc, hu]
    simpa [S, pow_succ', mul_assoc] using h
  · exact fun hu ↦ by simpa [mul_assoc] using hg _ hu

variable [Fintype ι] [DecidableEq ι] {ρ : G →* Matrix.GeneralLinearGroup ι ℝ}
  (hU : AlgebraicSet (matrixCoordinates ρ) (U : Set G))
  (hn : ∀ u ∈ U, IsNilpotent ((ρ u).val - 1))

include hU hn in
/-- The normalizer is itself an algebraic obstruction to transverse recurrence. -/
theorem algebraicSet_normalizer_unipotent :
    AlgebraicSet (matrixCoordinates ρ) (Subgroup.normalizer (U : Set G) : Set G) := by
  obtain ⟨s, _, hs⟩ := exists_finite_separating_invariant_polynomials hU hn
  intro g hg
  apply hU.mem_normalizer (algebraicTranslations_matrixCoordinates ρ)
  intro u hu
  rw [mul_assoc, ← hs]
  intro p hp
  obtain ⟨q, hq⟩ := exists_polynomial_translate ρ p u 1
  simp only [mul_one] at hq
  rw [← hq, ← sub_eq_zero, ← map_sub]
  apply hg
  intro x hx
  rw [map_sub, hq, sub_eq_zero]
  refine (hs _ _).mpr ?_ p hp
  rw [← mul_assoc]
  simpa using (Subgroup.mem_normalizer_iff.mp (Subgroup.inv_mem _ hx) u).mp hu

variable {J : Type*} [Finite J] {q : G → J → ℝ}

omit [Finite J] in
theorem mem_normalizer_of_fixed_coset {ι : Type*} [Finite ι] {c : G → ι → ℝ}
    (ha : AlgebraicSet c (U : Set G)) (ht : AlgebraicTranslations c)
    (hs : ∀ x y : G, q x = q y ↔ x⁻¹ * y ∈ U)
    (he : ∀ u : U, q (u.val * g) = q g) : g ∈ Subgroup.normalizer (U : Set G) := by
  apply ha.mem_normalizer ht
  intro u hu
  rw [mul_assoc, ← hs]
  exact (he ⟨u, hu⟩).symm

/-- A bounded left orbit of a coset is a fixed point. Here bounded
means that the polynomial coordinates lie in a compact set. -/
theorem PolynomialWordPaths.fixed_coset_of_bounded (hq : PolynomialWordPaths U q)
    {K : Set (J → ℝ)} (hk : IsCompact K) (hb : ∀ u : U, q (u.val * g) ∈ K) (u : U) :
    q (u.val * g) = q g := by
  obtain ⟨d, hd⟩ := hq 1
  obtain ⟨P, hp, he⟩ := hd (fun _ ↦ u) g
  simp only [List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one] at he
  let := Fintype.ofFinite J
  by_contra hne
  have h := dist_pos.mpr hne
  obtain ⟨N, hn, hm⟩ := IsPolynomialPath.exists_inv_scale d hk h
  have hsmall := hm _ (hp.rescale N) (fun j _ ↦ by
    simp only [← Nat.cast_mul, he]
    exact hb _)
  have h0 := he 0
  have h1 := he 1
  simp only [Nat.cast_zero, pow_zero, Subgroup.coe_one, one_mul] at h0
  simp only [Nat.cast_one, pow_one] at h1
  rw [mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hn.ne'), mul_zero, h0, h1] at hsmall
  exact lt_irrefl _ hsmall

end Ratner
