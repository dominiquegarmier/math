module

public import Mathlib.Analysis.Normed.Ring.Basic
public import Mathlib.Topology.Algebra.OpenSubgroup
public import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Data.Set.Finite.Lemmas
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Linarith

/-!
# Small elements of discrete linear groups

A commutator of two sufficiently small elements is closer to the identity
than either nonidentity factor. An element of least positive distance in a
discrete subgroup therefore commutes with every sufficiently small element.
-/

public section

open Set Topology Metric

namespace Ratner

variable {G R : Type*} [Group G] [NormedRing R] [NormOneClass R]
  (ρ : G →* R)

private theorem norm_inv_le_two {g : G} (hg : ‖ρ g - 1‖ < 1 / 16) :
    ‖ρ g⁻¹‖ ≤ 2 := by
  have he : 1 - (ρ g - 1) * ρ g⁻¹ = ρ g⁻¹ := by
    rw [sub_mul, ← map_mul, mul_inv_cancel, map_one, one_mul, sub_sub_cancel]
  have h := (norm_sub_le (1 : R) ((ρ g - 1) * ρ g⁻¹)).trans
    (add_le_add le_rfl (norm_mul_le _ _))
  rw [he, norm_one] at h
  nlinarith [norm_nonneg (ρ g⁻¹)]

/-- A bound for the distance of a commutator from the identity in a normed ring. -/
theorem norm_commutator_sub_one_le {g h : G} (hg : ‖ρ g - 1‖ < 1 / 16)
    (hh : ‖ρ h - 1‖ < 1 / 16) :
    ‖ρ (g * h * g⁻¹ * h⁻¹) - 1‖ ≤ ‖ρ h - 1‖ / 2 := by
  let D := (ρ g - 1) * (ρ h - 1) - (ρ h - 1) * (ρ g - 1)
  have hD : ‖D‖ ≤ ‖ρ g - 1‖ * ‖ρ h - 1‖ + ‖ρ h - 1‖ * ‖ρ g - 1‖ :=
    (norm_sub_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
  have he : ρ (g * h * g⁻¹ * h⁻¹) - 1 = D * ρ g⁻¹ * ρ h⁻¹ := by
    have hd : D = ρ g * ρ h - ρ h * ρ g := by unfold D; noncomm_ring
    rw [hd, sub_mul, sub_mul]
    simp only [← map_mul, mul_inv_cancel_right, mul_inv_cancel, map_one]
  rw [he]
  refine (norm_mul_le _ _).trans ((mul_le_mul (norm_mul_le _ _) (norm_inv_le_two ρ hh)
    (norm_nonneg _) (by positivity)).trans ?_)
  have hd' := mul_le_mul hD (norm_inv_le_two ρ hg) (norm_nonneg _) (by positivity)
  nlinarith [mul_le_mul_of_nonneg_right hg.le (norm_nonneg (ρ h - 1))]

variable [TopologicalSpace G] [IsTopologicalGroup G] [T1Space G] [ProperSpace R]
  {ρ} (hρ : IsClosedEmbedding ρ) (Γ : Subgroup G) [DiscreteTopology Γ]

include hρ in
omit [NormOneClass R] in
/-- Only finitely many elements of a discrete subgroup lie in a bounded matrix ball. -/
theorem finite_subgroup_norm_le (r : ℝ) : {g ∈ Γ | ‖ρ g - 1‖ ≤ r}.Finite := by
  have h := (hρ.isCompact_preimage (isCompact_closedBall 1 r)).inter_left
    (Subgroup.isClosed_of_discreteTopology (U := Γ))
  have hd : IsDiscrete (Γ : Set G) := isDiscrete_iff_discreteTopology.mpr inferInstance
  exact (h.finite (hd.mono inter_subset_left)).subset fun _ hg ↦
    ⟨hg.1, mem_closedBall.mpr (by rw [dist_eq_norm]; exact hg.2)⟩

include hρ in
/-- If a discrete subgroup contains a small nonidentity element, one such
element commutes with all the small elements of the subgroup. -/
theorem exists_commute_of_discrete {g : G} (hg : g ∈ Γ) (hne : g ≠ 1)
    (hsmall : ‖ρ g - 1‖ < 1 / 16) :
    ∃ k ∈ Γ, k ≠ 1 ∧ ‖ρ k - 1‖ ≤ ‖ρ g - 1‖ ∧
      ∀ h ∈ Γ, ‖ρ h - 1‖ < 1 / 16 → Commute h k := by
  let A := {k ∈ Γ | k ≠ 1 ∧ ‖ρ k - 1‖ ≤ ‖ρ g - 1‖}
  have hf : A.Finite := (finite_subgroup_norm_le hρ Γ ‖ρ g - 1‖).subset
    (fun _ hk ↦ ⟨hk.1, hk.2.2⟩)
  obtain ⟨k, ⟨hk, hk1, hkg⟩, hmin⟩ :=
    Set.exists_min_image A (fun k ↦ ‖ρ k - 1‖) hf ⟨g, hg, hne, le_rfl⟩
  refine ⟨k, hk, hk1, hkg, fun h hh hs ↦ ?_⟩
  have hp : 0 < ‖ρ k - 1‖ := norm_pos_iff.mpr
    (sub_ne_zero.mpr (fun he ↦ hk1 (hρ.injective (he.trans (map_one ρ).symm))))
  have hlt := (norm_commutator_sub_one_le ρ hs (hkg.trans_lt hsmall)).trans_lt
    (half_lt_self hp)
  have he : h * k * h⁻¹ * k⁻¹ = 1 := by
    by_contra hn
    exact hlt.not_ge (hmin _ ⟨Γ.mul_mem (Γ.mul_mem (Γ.mul_mem hh hk)
      (Γ.inv_mem hh)) (Γ.inv_mem hk), hn, hlt.le.trans hkg⟩)
  exact mul_inv_eq_iff_eq_mul.mp (mul_inv_eq_one.mp he)

end Ratner
