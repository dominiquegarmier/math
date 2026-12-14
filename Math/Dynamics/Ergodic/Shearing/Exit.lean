module

public import Math.LinearAlgebra.Unipotent.Normalizer
public import Math.Topology.Algebra.Group.WordLength
import Math.LinearAlgebra.Unipotent.Growth.Packing

/-!
# First exit of a nearby coset

Move a nearby coset by longer and longer words until it leaves a fixed
neighborhood of the identity coset. The exit step has bounded length.
Consequently the polynomial coordinates of the exiting coset differ
from the identity coordinates by a uniform positive amount.
-/

public section

open Filter Set
open scoped Topology Pointwise

namespace Ratner.Shearing

variable {G Y : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {U : Subgroup G} {B : Set U} {W : Set G} {g : ℕ → G}

/-- On each fixed compact set of parameters, the nearby cosets remain
in the specified neighborhood for all sufficiently large indices. -/
theorem eventually_mul_mem (hg : Tendsto g atTop (𝓝 1)) (hw : W ∈ 𝓝 1)
    {K : Set U} (hk : IsCompact K) :
    ∀ᶠ i in atTop, ∀ u ∈ K, u.val * g i ∈ W * (U : Set G) := by
  let V := interior W * (U : Set G)
  have ho : IsOpen V := isOpen_interior.mul_right
  have hc : Continuous (fun p : U × G ↦ p.1.val * p.2) := by fun_prop
  have hs : K ×ˢ ({1} : Set G) ⊆ (fun p : U × G ↦ p.1.val * p.2) ⁻¹' V := by
    rintro ⟨u, y⟩ ⟨_, rfl : y = 1⟩
    exact ⟨1, mem_interior_iff_mem_nhds.mpr hw, u.val, u.property, by simp⟩
  obtain ⟨S, T, _, ht, hs, h1, h⟩ :=
    generalized_tube_lemma hk isCompact_singleton (ho.preimage hc) hs
  filter_upwards [hg.eventually (ht.mem_nhds (h1 (mem_singleton 1)))] with i hi
  exact fun u hu ↦ mul_subset_mul interior_subset Subset.rfl (h (show (u, g i) ∈ S ×ˢ T from
    ⟨hs hu, hi⟩))

variable [MetricSpace Y] {q : G → Y}

/-- The bound depends only on the compact set of possible exit steps. -/
theorem exists_exit_distance (hq : Continuous q)
    (hsep : ∀ x y : G, q x = q y ↔ x⁻¹ * y ∈ U) (hb : IsCompact B)
    (hw : IsCompact W) (h1 : W ∈ 𝓝 1) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ u ∈ B, ∀ z ∈ W * (U : Set G), u.val * z ∉ W * (U : Set G) →
      δ ≤ dist (q 1) (q (u.val * z)) := by
  let K := (Subtype.val '' B * W) \ (interior W * (U : Set G))
  have hk : IsCompact K := ((hb.image continuous_subtypeVal).mul hw).diff isOpen_interior.mul_right
  have h : q 1 ∉ q '' K := by
    rintro ⟨y, hy, he⟩
    have hyU : y ∈ U := by simpa using (hsep 1 y).mp he.symm
    exact hy.2 ⟨1, mem_interior_iff_mem_nhds.mpr h1, y, hyU, one_mul _⟩
  obtain ⟨δ, hd, hs⟩ := Metric.mem_nhds_iff.mp ((hk.image hq).isClosed.isOpen_compl.mem_nhds h)
  refine ⟨δ, hd, ?_⟩
  rintro u hu _ ⟨w, hw, v, hv, rfl⟩ he
  rw [← mul_assoc] at he ⊢
  have hm : u.val * w ∈ K := by
    refine ⟨mul_mem_mul (mem_image_of_mem _ hu) hw, ?_⟩
    rintro ⟨a, ha, b, hb, hab⟩
    exact he ⟨a, interior_subset ha, b * v, U.mul_mem hb hv,
      (mul_assoc a b v).symm.trans (congrArg (· * v) hab)⟩
  have hv' : q (u.val * w) = q (u.val * w * v) :=
    (hsep _ _).mpr (by rw [inv_mul_cancel_left]; exact hv)
  rw [← hv', dist_comm]
  exact le_of_not_gt fun hdist ↦ hs (Metric.mem_ball.mpr hdist) (mem_image_of_mem _ hm)

/-- Choose a scale `T i` so all words of length at most `k * T i` stay
in the neighborhood. At twice this length some word is a fixed distance
away in coset coordinates. -/
theorem exists_exit_scale (hq : Continuous q)
    (hsep : ∀ x y : G, q x = q y ↔ x⁻¹ * y ∈ U)
    (hb : IsCompact B) (hb1 : 1 ∈ B)
    (hw : IsCompact W) (hw1 : W ∈ 𝓝 1) (hg : Tendsto g atTop (𝓝 1)) {k : ℕ}
    (he : ∀ i, ∃ n, ∃ u ∈ B ^ (k * n), u.val * g i ∉ W * (U : Set G)) :
    ∃ (T : ℕ → ℕ) (δ : ℝ), Tendsto T atTop atTop ∧ 0 < δ ∧ ∀ᶠ i in atTop,
      (∀ u ∈ B ^ (k * T i), u.val * g i ∈ W * (U : Set G)) ∧
      ∃ u ∈ B ^ (2 * k * T i), δ ≤ dist (q 1) (q (u.val * g i)) := by
  classical
  let N := fun i ↦ Nat.find (he i)
  have hn : Tendsto N atTop atTop := by
    apply tendsto_atTop.2
    intro n
    filter_upwards [eventually_mul_mem hg hw1 (Growth.isCompact_pow hb (k * n))] with i hi
    by_contra! h
    obtain ⟨u, hu, hx⟩ := Nat.find_spec (he i)
    exact hx (hi _ (pow_subset_pow_right hb1 (Nat.mul_le_mul_left k h.le) hu))
  obtain ⟨δ, hd, hsep'⟩ := exists_exit_distance hq hsep (Growth.isCompact_pow hb k) hw hw1
  let T := fun i ↦ N i - 1
  have ht : Tendsto T atTop atTop := by
    apply tendsto_atTop.2
    intro n
    filter_upwards [hn.eventually (eventually_ge_atTop (n + 1))] with i hi
    exact Nat.le_sub_one_of_lt hi
  refine ⟨T, δ, ht, hd, ?_⟩
  filter_upwards [hn.eventually (eventually_ge_atTop 2)] with i hi
  have hN : N i = T i + 1 := by unfold T; omega
  have hlow (u : U) (hu : u ∈ B ^ (k * T i)) : u.val * g i ∈ W * (U : Set G) := by
    by_contra hx
    have h' : N i ≤ T i := Nat.find_min' (he i) ⟨u, hu, hx⟩
    omega
  refine ⟨hlow, ?_⟩
  obtain ⟨u, hu, hx⟩ := Nat.find_spec (he i)
  change u ∈ B ^ (k * N i) at hu
  have hle : k * N i ≤ 2 * k * T i := by
    rw [mul_comm 2 k, mul_assoc]
    exact Nat.mul_le_mul_left k (by omega)
  refine ⟨u, pow_subset_pow_right hb1 hle hu, ?_⟩
  rw [hN, Nat.mul_succ, add_comm, pow_add] at hu
  obtain ⟨v, hv, w, hw, rfl⟩ := hu
  simp only [Subgroup.coe_mul, mul_assoc] at hx ⊢
  exact hsep' v hv _ (hlow w hw) hx

/-- Outside the normalizer, no compact set of representatives can
contain a whole left orbit in the coset space. -/
theorem exists_exit [ConnectedSpace U] {J : Type*} [Finite J] {q : G → J → ℝ}
    (hp : PolynomialWordPaths U q) (hq : Continuous q)
    (hsep : ∀ x y : G, q x = q y ↔ x⁻¹ * y ∈ U)
    (hb : B ∈ 𝓝 1) (hw : IsCompact W) {a : G}
    (hne : ¬ ∀ u : U, q (u.val * a) = q a) {k : ℕ} (hk : 0 < k) :
    ∃ n, ∃ u ∈ B ^ (k * n), u.val * a ∉ W * (U : Set G) := by
  by_contra! h
  apply hne
  apply hp.fixed_coset_of_bounded (hw.image hq)
  intro u
  obtain ⟨n, hu⟩ := mem_iUnion.mp (show u ∈ ⋃ n : ℕ, B ^ n by rw [iUnion_pow_eq_univ hb]; simp)
  obtain ⟨w, hw', v, hv, he⟩ := h n u
    (pow_subset_pow_right (mem_of_mem_nhds hb) (Nat.le_mul_of_pos_left n hk) hu)
  refine ⟨w, hw', (hsep _ _).mpr ?_⟩
  change w * v = u.val * a at he
  rw [← he, inv_mul_cancel_left]
  exact hv

end Ratner.Shearing
