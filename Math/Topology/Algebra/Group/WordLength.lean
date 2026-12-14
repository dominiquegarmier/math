module

public import Mathlib.Topology.Algebra.Group.Pointwise

/-!
# Products of a neighborhood in a connected group

The positive powers of any identity neighborhood cover the group.
Their interiors form an increasing cover, so a compact set admits a
uniform bound on the word length.
-/

public section

open Filter Set
open scoped Pointwise Topology

namespace Ratner

variable {H : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  [PreconnectedSpace H] {B K : Set H}

omit [PreconnectedSpace H] in
theorem mem_interior_pow_succ {n : ℕ} (hb : B ∈ 𝓝 1) {x : H} (hx : x ∈ B ^ n) :
    x ∈ interior (B ^ (n + 1)) := by
  rw [pow_succ]
  exact (isOpen_interior.mul_left (s := B ^ n) (t := interior B)).subset_interior_iff.mpr
    (mul_subset_mul Subset.rfl interior_subset)
    ⟨x, hx, 1, mem_interior_iff_mem_nhds.mpr hb, mul_one x⟩

/-- The positive powers of an identity neighborhood cover a connected group. -/
theorem iUnion_pow_eq_univ (hb : B ∈ 𝓝 1) : (⋃ n : ℕ, B ^ n) = univ := by
  have ho : IsOpen (⋃ n : ℕ, B ^ n) := by
    apply isOpen_iff_mem_nhds.mpr
    intro x hx
    obtain ⟨n, hn⟩ := mem_iUnion.mp hx
    exact mem_of_superset (mem_interior_iff_mem_nhds.mp (mem_interior_pow_succ hb hn))
      (subset_iUnion _ _)
  have hc : IsClosed (⋃ n : ℕ, B ^ n) := by
    rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
    intro x hx
    have h : ∀ᶠ y in 𝓝 x, y⁻¹ * x ∈ B :=
      (continuous_inv.mul continuous_const).continuousAt (by simpa using hb)
    filter_upwards [h] with y hy
    intro he
    obtain ⟨n, hn⟩ := mem_iUnion.mp he
    apply hx
    refine mem_iUnion.mpr ⟨n + 1, ?_⟩
    rw [pow_succ]
    exact ⟨y, hn, y⁻¹ * x, hy, mul_inv_cancel_left y x⟩
  exact IsClopen.eq_univ ⟨hc, ho⟩ ⟨1, mem_iUnion.mpr ⟨0, by simp⟩⟩

/-- Every compact set has bounded word length. -/
theorem exists_subset_pow (hb : B ∈ 𝓝 1) (hk : IsCompact K) :
    ∃ n : ℕ, 0 < n ∧ K ⊆ B ^ n := by
  have hmono : Monotone fun n : ℕ ↦ interior (B ^ n) :=
    fun _ _ h ↦ interior_mono (pow_subset_pow_right (mem_of_mem_nhds hb) h)
  have hall : K ⊆ ⋃ n : ℕ, interior (B ^ n) := by
    intro x _
    obtain ⟨n, hn⟩ := mem_iUnion.mp (show x ∈ ⋃ n : ℕ, B ^ n by rw [iUnion_pow_eq_univ hb]; simp)
    exact mem_iUnion.mpr ⟨n + 1, mem_interior_pow_succ hb hn⟩
  obtain ⟨n, hn⟩ := hk.elim_directed_cover _ (fun _ ↦ isOpen_interior) hall hmono.directed_le
  exact ⟨n + 1, Nat.succ_pos _, (hn.trans (hmono n.le_succ)).trans interior_subset⟩

omit [TopologicalSpace H] [IsTopologicalGroup H] [PreconnectedSpace H] in
/-- A product of bounded words raised to the same power has length
at most the product of the three bounds. -/
theorem prod_ofFn_pow_mem_pow {k p : ℕ} {x : Fin k → H} (hx : ∀ i, x i ∈ B ^ p) (n : ℕ) :
    (List.ofFn fun i ↦ x i ^ n).prod ∈ B ^ (k * p * n) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.ofFn_succ, List.prod_cons, Nat.succ_mul, add_mul, add_comm, pow_add, pow_mul B p n]
    exact mul_mem_mul (pow_mem_pow (hx 0)) (ih (x := fun i ↦ x i.succ) (fun i ↦ hx i.succ))

end Ratner
