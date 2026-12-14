module

public import Math.Dynamics.Ergodic.Shearing.PolynomialLimit

/-!
# Limits in the normalizer

Deep inside a ball of controlled representatives, a bounded left
translation has vanishing effect on the coset coordinates. Thus each
limit represents a coset fixed by the acting group.
-/

@[expose] public section

open Filter Set
open scoped Topology Pointwise

namespace Ratner.Shearing

variable {G J : Type*} [Group G] {U : Subgroup G} {B : Set U} {W : Set G}
  {q : G → J → ℝ} {c d : ℕ}

/-- Displacements between two orbits when the left parameter lies in `A`. -/
def displacements (A : Set U) (g : G) : Set G :=
  {b | ∃ u ∈ A, ∃ v : U, b = u.val * g * v.val⁻¹}

theorem right_invariant (hs : ∀ x y : G, q x = q y ↔ x⁻¹ * y ∈ U)
    (a : G) (v : U) : q (a * v.val⁻¹) = q a := by
  symm
  rw [hs, inv_mul_cancel_left]
  exact U.inv_mem v.property

variable [Fintype J] [TopologicalSpace G] [IsTopologicalGroup G] [ConnectedSpace U]

omit [IsTopologicalGroup G] [ConnectedSpace U] in
/-- The estimate is uniform in the right parameter. -/
theorem exists_inner_oscillation (h : WordInterpolation B q c d) (hq : Continuous q)
    (hs : ∀ x y : G, q x = q y ↔ x⁻¹ * y ∈ U) (h1 : 1 ∈ B) (hw : IsCompact W)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ L : ℕ, 0 < L ∧ ∀ (R : ℕ) (g : G), (∀ u ∈ B ^ (4 * R), u.val * g ∈ W * (U : Set G)) →
      ∀ n : ℕ, 0 < n → L * n ≤ R → ∀ a ∈ displacements (B ^ (2 * R)) g,
      ∀ u ∈ B ^ n, dist (q (u.val * a)) (q a) < ε := by
  obtain ⟨L, hl, hL⟩ := h.exists_oscillation_bound h1 (hw.image hq) hε
  refine ⟨L, hl, ?_⟩
  rintro R g hg n hn hle _ ⟨z, hz, v, rfl⟩ u hu
  rw [← mul_assoc, right_invariant hs, right_invariant hs]
  apply hL n hn _ _ u hu
  intro w hw
  rw [← mul_assoc, ← Subgroup.coe_mul]
  refine mem_image_of_mem_mul hs (hg _ ?_)
  exact pow_subset_pow_right h1 (show L * n + 2 * R ≤ 4 * R by omega)
    (by rw [pow_add]; exact mul_mem_mul hw hz)

omit [Fintype J] in
/-- Any convergent sequence of corrected displacements tends to a
normalizing element, provided fixed cosets come from the normalizer. -/
theorem limit_normalizes [Finite J] (h : WordInterpolation B q c d) (hq : Continuous q)
    (hs : ∀ x y : G, q x = q y ↔ x⁻¹ * y ∈ U)
    (hfix : ∀ b : G, (∀ u : U, q (u.val * b) = q b) → b ∈ Subgroup.normalizer (U : Set G))
    (hb : B ∈ 𝓝 1) (hw : IsCompact W) {R : ℕ → ℕ} {g f : ℕ → G} {b : G}
    (hr : Tendsto R atTop atTop)
    (hsmall : ∀ᶠ i in atTop, ∀ u ∈ B ^ (4 * R i), u.val * g i ∈ W * (U : Set G))
    (hf : ∀ᶠ i in atTop, f i ∈ displacements (B ^ (2 * R i)) (g i))
    (ht : Tendsto f atTop (𝓝 b)) : b ∈ Subgroup.normalizer (U : Set G) := by
  let := Fintype.ofFinite J
  apply hfix
  intro u
  obtain ⟨n, hn, hu⟩ := exists_subset_pow hb (isCompact_singleton (x := u))
  by_contra hne
  have hdist := dist_pos.mpr hne
  obtain ⟨L, _, hl⟩ := exists_inner_oscillation h hq hs (mem_of_mem_nhds hb) hw
    (half_pos hdist)
  have ht' := (hq.continuousAt.tendsto.comp (tendsto_const_nhds (x := u.val) |>.mul ht)).dist
    (hq.continuousAt.tendsto.comp ht)
  apply (half_lt_self hdist).not_ge
  apply le_of_tendsto ht'
  filter_upwards [hr.eventually (eventually_ge_atTop (L * n)), hsmall, hf] with i hi hi' hi''
  exact (hl (R i) (g i) hi' n hn hi _ hi'' u (hu rfl)).le

end Ratner.Shearing
