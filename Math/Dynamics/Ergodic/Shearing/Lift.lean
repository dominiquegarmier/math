module

public import Math.Topology.Algebra.Group.WordLength
import Mathlib.Topology.Algebra.Group.Subgroup

/-!
# Bounding a change of orbit parameter

Suppose all cosets along a word have representatives in a compact set.
Representatives at successive steps differ by a bounded change of the
right parameter. The final right parameter therefore has length at most
a fixed multiple of the original word length.
-/

public section

open Filter Set
open scoped Topology Pointwise

namespace Ratner.Shearing

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {U : Subgroup G} [ConnectedSpace U] {B : Set U} {W : Set G}

/-- A compact bound on coset representatives gives a linear bound on
the word length of a correcting element in the subgroup. -/
theorem exists_lift_length (hu : IsClosed (U : Set G)) (hb : IsCompact B)
    (h1 : B ∈ 𝓝 1) (hw : IsCompact W) :
    ∃ L : ℕ, 0 < L ∧ ∀ (g : G), g ∈ W → ∀ n : ℕ,
      (∀ u ∈ B ^ n, u.val * g ∈ W * (U : Set G)) →
      ∀ u ∈ B ^ n, ∃ v ∈ B ^ (L * n), u.val * g * v.val⁻¹ ∈ W := by
  have hk := hu.isClosedEmbedding_subtypeVal.isCompact_preimage
    ((hw.inv.mul (hb.image continuous_subtypeVal)).mul hw)
  obtain ⟨L, hl, hL⟩ := exists_subset_pow h1 hk
  refine ⟨L, hl, fun g hg n ↦ ?_⟩
  induction n with
  | zero =>
    intro _ u hu
    rw [pow_zero, Set.mem_one] at hu
    exact ⟨1, by simp, by simpa [hu] using hg⟩
  | succ n ih =>
    intro ht u hu
    have hu' := hu
    rw [pow_succ'] at hu'
    obtain ⟨a, ha, w, hw', heu⟩ := hu'
    change a * w = u at heu
    obtain ⟨v, hv, hrep⟩ := ih (fun u hu ↦ ht u
      (pow_subset_pow_right (mem_of_mem_nhds h1) n.le_succ hu)) w hw'
    obtain ⟨z, hz, b, hb', he⟩ := ht u hu
    let v' : U := ⟨b, hb'⟩
    have he' : u.val * g = z * v'.val := he.symm
    refine ⟨v', ?_, by rw [he', mul_inv_cancel_right]; exact hz⟩
    have hstep : v' * v⁻¹ ∈ B ^ L := by
      apply hL
      have hh : z⁻¹ * a.val * (w.val * g * v.val⁻¹) = (v' * v⁻¹).val := by
        rw [← heu, Subgroup.coe_mul] at he'
        rw [← mul_assoc, ← mul_assoc, mul_assoc z⁻¹, mul_assoc z⁻¹, he']
        simp
      exact ⟨_, mul_mem_mul (inv_mem_inv.mpr hz) (mem_image_of_mem _ ha), _, hrep, hh⟩
    rw [Nat.mul_succ, add_comm, pow_add]
    exact ⟨_, hstep, _, hv, inv_mul_cancel_right v' v⟩

end Ratner.Shearing
