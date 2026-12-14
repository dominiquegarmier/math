module

public import Math.LinearAlgebra.SplitSelection.Weights

/-!
# Selecting a noncontracting split factor

Suppose a nonconstant polynomial matrix path starts at the identity.
At each time write the matrix as a factor with compact powers times a
positive split factor. If these split factors commute with each other
and with the entire path, then every sufficiently late split factor is
nontrivial and all its eigenvalues are at least one.
-/

public section

open Matrix Module Set Filter

namespace Ratner

variable {κ : Type*} [Fintype κ] [DecidableEq κ]
  (T₀ : ℝ) (R a s : ℝ → GeneralLinearGroup κ ℝ)
  (hp : ∀ i j, ∃ p : Polynomial ℝ, ∀ t ≥ T₀, (R t).val i j = p.eval t)
  (h0 : R T₀ = 1) (hne : ∃ t ≥ T₀, R t ≠ 1)
  (hprod : ∀ t ≥ T₀, R t = a t * s t)
  (hc : ∀ t ≥ T₀, ∃ K : Set (GeneralLinearGroup κ ℝ), IsCompact K ∧
    ∀ n : ℤ, a t ^ n ∈ K)
  (hd : ∀ t ≥ T₀, ∃ (b : Basis κ ℝ (κ → ℝ)) (d : κ → ℝ), (∀ i, 0 < d i) ∧
    ∀ i, (s t).val *ᵥ b i = d i • b i)
  (hs : ∀ t ≥ T₀, ∀ u ≥ T₀, Commute (s t) (s u))
  (hr : ∀ t ≥ T₀, ∀ u ≥ T₀, Commute (s t) (R u))

include hp h0 hne hprod hc hd hs hr

/-- Every sufficiently late split factor has the required properties. -/
theorem eventually_noncontracting_split :
    ∀ᶠ t in atTop, s t ≠ 1 ∧
      ∀ (r : ℝ) (v : κ → ℝ), v ≠ 0 → (s t).val *ᵥ v = r • v → 1 ≤ r := by
  have he := SplitSelection.eventually_eigenvalue_ge_one hp h0 hprod hc hd hs hr
  have hn := SplitSelection.eventually_not_compact hp h0 hne
  filter_upwards [eventually_ge_atTop T₀, he, hn] with t ht h h'
  refine ⟨fun hst ↦ h' ?_, h⟩
  obtain ⟨K, hk, hK⟩ := hc t ht
  refine ⟨K, hk, fun n ↦ ?_⟩
  rw [hprod t ht, hst, mul_one]
  simpa using hK n

/-- Choose a time with a nontrivial positive split factor and no
eigenvalue below one. -/
theorem exists_noncontracting_split :
    ∃ t ≥ T₀, s t ≠ 1 ∧
      ∀ (r : ℝ) (v : κ → ℝ), v ≠ 0 → (s t).val *ᵥ v = r • v → 1 ≤ r :=
  ((eventually_ge_atTop T₀).and
    (eventually_noncontracting_split T₀ R a s hp h0 hne hprod hc hd hs hr)).exists

end Ratner
