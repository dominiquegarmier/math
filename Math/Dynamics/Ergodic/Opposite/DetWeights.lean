module

public import Math.Dynamics.Ergodic.LeafEntropy.DiagonalGrowth

/-!
# Equality of the determinants forces all expanding weights

Suppose an invariant subspace contains all contracting vectors in a
larger invariant subspace. Extend it by one weight vector at a time.
Every step multiplies the determinant by a number at least one. If
equality holds, no expanding direction was missing.
-/

public section

open Set Filter Module Ratner.LeafEntropy
open scoped Topology

namespace Ratner.Opposite

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {F : Module.End ℝ V} {A D : Submodule ℝ V}

private theorem det_adjoin_weight [FiniteDimensional ℝ V] (hd : ∀ x ∈ D, F x ∈ D)
    {x : V} {r : ℝ} (hx : x ∉ D) (he : F x = r • x) :
    ∃ h : ∀ y ∈ D ⊔ ℝ ∙ x, F y ∈ D ⊔ ℝ ∙ x,
      LinearMap.det (F.restrict h) = LinearMap.det (F.restrict hd) * r := by
  have h0 : x ≠ 0 := by rintro rfl; exact hx D.zero_mem
  have hm (y) (hy : y ∈ ℝ ∙ x) : F y = r • y := by
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hy
    rw [map_smul, he, smul_comm]
  have h₁ (y) (hy : y ∈ ℝ ∙ x) : F y ∈ ℝ ∙ x := by
    rw [hm y hy]
    exact Submodule.smul_mem _ _ hy
  have h₂ (y) (hy : y ∈ D ⊔ ℝ ∙ x) : F y ∈ D ⊔ ℝ ∙ x := by
    obtain ⟨v, hv, w, hw, rfl⟩ := Submodule.mem_sup.mp hy
    rw [map_add]
    exact Submodule.mem_sup.mpr ⟨_, hd v hv, _, h₁ w hw, rfl⟩
  have h₃ : F.restrict h₁ = r • (1 : Module.End ℝ (ℝ ∙ x)) :=
    LinearMap.ext fun y ↦ Subtype.ext (hm _ y.property)
  refine ⟨h₂, ?_⟩
  rw [det_restrict_eq_mul hd h₁ h₂ ((Submodule.disjoint_span_singleton' h0).mpr hx) rfl,
    h₃, LinearMap.det_smul, map_one, finrank_span_singleton h0, pow_one, mul_one]

variable {ι : Type*} [Fintype ι] (C : DiagonalAction F ι)

theorem apply_weight {r : ℝ} {x : V} (h : ∀ i, C.scale i ≠ r → C.e x i = 0) : F x = r • x := by
  apply C.e.injective
  ext i
  rw [C.diagonal, map_smul, Pi.smul_apply, smul_eq_mul]
  by_cases hi : C.scale i = r
  · rw [hi]
  · rw [h i hi, mul_zero, mul_zero]

variable [FiniteDimensional ℝ V] (ha : ∀ x ∈ A, F x ∈ A) (hd : ∀ x ∈ D, F x ∈ D)
  (hda : D ≤ A) (hn : ∀ x ∈ A, Tendsto (fun n ↦ F^[n] x) atTop (𝓝 0) → x ∈ D)

include C hda hn in
/-- Adding only fixed and expanding directions cannot decrease the determinant. -/
theorem det_le_of_contracting_le :
    LinearMap.det (F.restrict hd) ≤ LinearMap.det (F.restrict ha) := by
  suffices ∀ n : ℕ, finrank ℝ A ≤ finrank ℝ D + n →
      LinearMap.det (F.restrict hd) ≤ LinearMap.det (F.restrict ha) from
    this (finrank ℝ A) (Nat.le_add_left _ _)
  intro n
  induction n generalizing D with
  | zero =>
    intro h
    have he := Submodule.eq_of_le_of_finrank_le hda (by simpa using h)
    exact (det_restrict_congr hd ha he).le
  | succ n ih =>
    intro h
    by_cases he : A ≤ D
    · exact (det_restrict_congr hd ha (le_antisymm hda he)).le
    by_contra! hlt
    apply he
    apply C.le_of_weight_vectors ha
    intro r x hx hw
    by_contra hx'
    have hr : 1 ≤ r := by
      by_contra! hr
      apply hx' (hn x hx ((C.tendsto_iff x).mpr ?_))
      exact fun i hi ↦ hw i (fun hi' ↦ hi (hi'.symm ▸ hr))
    obtain ⟨hb, heq⟩ := det_adjoin_weight hd hx' (apply_weight C hw)
    have hdb : D < D ⊔ ℝ ∙ x := lt_of_le_of_ne le_sup_left fun he' ↦
      hx' ((Submodule.span_singleton_le_iff_mem x D).mp (he' ▸ le_sup_right))
    have hdim := Submodule.finrank_lt_finrank_of_lt hdb
    have hba := sup_le hda ((Submodule.span_singleton_le_iff_mem x A).mpr hx)
    have hn' : ∀ y ∈ A, Tendsto (fun n ↦ F^[n] y) atTop (𝓝 0) → y ∈ D ⊔ ℝ ∙ x :=
      fun y hy ht ↦ Submodule.mem_sup_left (hn y hy ht)
    have hl := ih hb hba hn' (by omega)
    rw [heq] at hl
    exact hlt.not_ge ((le_mul_of_one_le_right (C.det_nonneg hd) hr).trans hl)

include hda hn in
/-- If the two determinants are one, the smaller subspace contains every expanding vector. -/
theorem expanding_le_of_det_eq_one (ha1 : LinearMap.det (F.restrict ha) = 1)
    (hd1 : LinearMap.det (F.restrict hd) = 1) : C.part A (1 < ·) ≤ D := by
  apply C.le_of_weight_vectors (C.part_invariant ha _)
  intro r x hx hw
  by_contra hx'
  have hr : 1 < r := by
    by_contra hr
    have he : x = 0 := by
      apply C.e.injective
      rw [map_zero]
      ext i
      by_cases hi : C.scale i = r
      · exact hx.2 i (hi.symm ▸ hr)
      · exact hw i hi
    exact hx' (he.symm ▸ D.zero_mem)
  obtain ⟨hb, heq⟩ := det_adjoin_weight hd hx' (apply_weight C hw)
  have hba := sup_le hda ((Submodule.span_singleton_le_iff_mem x A).mpr hx.1)
  have hn' : ∀ y ∈ A, Tendsto (fun n ↦ F^[n] y) atTop (𝓝 0) → y ∈ D ⊔ ℝ ∙ x :=
    fun y hy ht ↦ Submodule.mem_sup_left (hn y hy ht)
  have hl := det_le_of_contracting_le C ha hb hba hn'
  rw [heq, hd1, ha1, one_mul] at hl
  exact hr.not_ge hl

end Ratner.Opposite
