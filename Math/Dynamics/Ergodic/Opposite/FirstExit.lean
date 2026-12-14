module

public import Math.Dynamics.Ergodic.LeafEntropy.ContractingGroup

/-!
# First exits near a fixed point

Take a sequence converging to a fixed point of a continuous map.
If each orbit leaves every compact set, the first exit times from
a small neighborhood tend to infinity. The exit points have a
subsequence converging inside a prescribed neighborhood and away
from the fixed point.
-/

public section

open Filter Set
open scoped Topology

namespace Ratner.Opposite

variable {Y : Type*} [TopologicalSpace Y] [FirstCountableTopology Y] [LocallyCompactSpace Y]

/-- A sequence of first exits with a nontrivial limit in the chosen neighborhood. -/
theorem exists_first_exit_limit {T : Y → Y} {a : Y} {g : ℕ → Y} {U : Set Y}
    (ht : Continuous T) (ha : T a = a) (hg : Tendsto g atTop (𝓝 a)) (hu : U ∈ 𝓝 a)
    (h : ∀ i, ∀ K : Set Y, IsCompact K → ∃ n : ℕ, T^[n] (g i) ∉ K) :
    ∃ (φ j : ℕ → ℕ) (w : Y), StrictMono φ ∧ Tendsto j atTop atTop ∧
      w ∈ U ∧ w ≠ a ∧ Tendsto (fun n ↦ T^[j n] (g (φ n))) atTop (𝓝 w) := by
  classical
  obtain ⟨K, hk, hak, hku⟩ :=
    exists_compact_subset isOpen_interior (mem_interior_iff_mem_nhds.mpr hu)
  let V := interior K ∩ T ⁻¹' interior K
  have hv : IsOpen V := isOpen_interior.inter (isOpen_interior.preimage ht)
  have hav : a ∈ V := ⟨hak, by simpa only [mem_preimage, ha] using hak⟩
  have hvk : V ⊆ K := inter_subset_left.trans interior_subset
  have hex (i : ℕ) : ∃ n : ℕ, T^[n] (g i) ∉ V := by
    obtain ⟨n, hn⟩ := h i K hk
    exact ⟨n, fun h ↦ hn (hvk h)⟩
  let m (i : ℕ) := Nat.find (hex i)
  have hm : Tendsto m atTop atTop := by
    refine tendsto_atTop.mpr fun b ↦ ?_
    have he : ∀ᶠ i in atTop, ∀ j ∈ Finset.range b, T^[j] (g i) ∈ V := by
      apply (Finset.range b).eventually_all.mpr
      intro j _
      have hh : T^[j] a = a := Function.iterate_fixed ha j
      have ht' := (ht.iterate j).continuousAt.tendsto.comp hg
      rw [hh] at ht'
      exact ht'.eventually (eventually_mem_set.mpr (hv.mem_nhds hav))
    filter_upwards [he] with i hi
    exact le_of_not_gt fun hn ↦ Nat.find_spec (hex i) (hi _ (Finset.mem_range.mpr hn))
  have hr : ∀ᶠ i in atTop, T^[m i] (g i) ∈ K ∩ Vᶜ := by
    filter_upwards [hm.eventually (eventually_gt_atTop 0)] with i hi
    refine ⟨?_, Nat.find_spec (hex i)⟩
    have hb : T^[m i - 1] (g i) ∈ V :=
      of_not_not (Nat.find_min (hex i) (Nat.sub_lt hi one_pos))
    rw [← Nat.sub_add_cancel hi, Function.iterate_succ_apply']
    exact interior_subset hb.2
  obtain ⟨w, hw, φ, hφ, hlim⟩ := (hk.inter_right hv.isClosed_compl).tendsto_subseq' hr.frequently
  exact ⟨φ, m ∘ φ, w, hφ, hm.comp hφ.tendsto_atTop, interior_subset (hku hw.1),
    fun he ↦ hw.2 (he ▸ hav), hlim⟩

end Ratner.Opposite
