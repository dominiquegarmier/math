module

public import Math.Dynamics.Ergodic.Shearing.Exit
public import Math.MeasureTheory.Doubling.Dilation

/-!
# First exit under successive dilations

Connectedness gives a lower bound on the change of the coset coordinates
at the exit scale. If escape occurs before each fixed distance from the
last scale, the gap after the exit tends to infinity.
-/

public section

open Filter Set
open scoped Pointwise Topology

namespace Ratner.Shearing

variable {G Y : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {P : Subgroup G} {B : Set P} {W : Set G} {g : ℕ → G}
  {D : P ≃ₜ* P} {j : ℕ → ℕ} [MetricSpace Y] {q : G → Y}

/-- On a connected parameter set the first exit cannot be invisible in
coset coordinates. Near each parameter that stays in the set of
representatives we can use the same compact set of short steps. -/
theorem connected_exit (hp : IsClosed (P : Set G)) (hq : Continuous q)
    (hsep : ∀ x y : G, q x = q y ↔ x⁻¹ * y ∈ P)
    (hb : IsCompact B) (hb1 : B ∈ 𝓝 1) (hw : IsCompact W) (hw1 : W ∈ 𝓝 1) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (C : Set P), IsPreconnected C → 1 ∈ C → ∀ a ∈ W,
      (∃ u ∈ C, u.val * a ∉ W * (P : Set G)) →
      ∃ u ∈ C, δ ≤ dist (q 1) (q (u.val * a)) := by
  obtain ⟨δ, hd, he⟩ := exists_exit_distance hq hsep hb hw hw1
  refine ⟨δ, hd, fun C hc h1 a ha hex ↦ ?_⟩
  by_contra! h
  let S := {u : P | u.val * a ∈ W * (P : Set G)}
  have hs : IsClosed S := (hp.mul_left_of_isCompact hw).preimage
    (continuous_subtypeVal.mul continuous_const)
  have hin {u : P} (hu : u ∈ C) (hu' : u ∈ S) : u ∈ interior S := by
    apply mem_interior_iff_mem_nhds.mpr
    have ht : ∀ᶠ v in 𝓝 u, v * u⁻¹ ∈ B :=
      (continuous_mul_const u⁻¹).continuousAt (by simpa using hb1)
    have hdv : ∀ᶠ v : P in 𝓝 u, dist (q 1) (q (v.val * a)) < δ :=
      (continuous_const.dist (hq.comp (continuous_subtypeVal.mul
        continuous_const))).continuousAt (gt_mem_nhds (h u hu))
    filter_upwards [ht, hdv] with v hv hd'
    change v.val * a ∈ W * (P : Set G)
    by_contra hh
    have hve : (v * u⁻¹).val * (u.val * a) = v.val * a := by
      simp [mul_assoc]
    apply hd'.not_ge
    rw [← hve] at hh ⊢
    exact he _ hv _ hu' hh
  have hsub : C ⊆ interior S := hc.subset_of_closure_inter_subset isOpen_interior
    ⟨1, h1, hin h1 (by
      change (1 : P).val * a ∈ W * (P : Set G)
      simpa using mul_mem_mul ha (show (1 : G) ∈ (P : Set G) from P.one_mem))⟩
    fun _ hy ↦ hin hy.2 (closure_minimal interior_subset hs hy.1)
  obtain ⟨u, hu, he'⟩ := hex
  exact he' (interior_subset (s := S) (hsub hu))

/-- The first exit scale grows, and it stays far below the last scale. -/
theorem exists_dilation_exit (hp : IsClosed (P : Set G)) (hq : Continuous q)
    (hsep : ∀ x y : G, q x = q y ↔ x⁻¹ * y ∈ P) (hb : DilationBase D B)
    (hw : IsCompact W) (hw1 : W ∈ 𝓝 1) (hg : Tendsto g atTop (𝓝 1))
    (he : ∀ m : ℕ, ∀ᶠ i in atTop, ∃ u ∈ D^[j i - m] '' B, u.val * g i ∉ W * (P : Set G)) :
    ∃ (T : ℕ → ℕ) (δ : ℝ), Tendsto T atTop atTop ∧
      Tendsto (fun i ↦ j i - T i) atTop atTop ∧ 0 < δ ∧ ∀ᶠ i in atTop,
      (∀ u ∈ D^[T i] '' B, u.val * g i ∈ W * (P : Set G)) ∧
      ∃ z ∈ B, δ ≤ dist (q 1) (q ((D^[T i] (D z)).val * g i)) := by
  classical
  let E (i n : ℕ) := ∃ u ∈ D^[n] '' B, u.val * g i ∉ W * (P : Set G)
  let N := fun i ↦ if hi : ∃ n, E i n then Nat.find hi else 0
  have hmin (i n) (hi : E i n) : E i (N i) ∧ N i ≤ n := by
    have hh : ∃ n, E i n := ⟨n, hi⟩
    simp only [N, dite_eq_left hh]
    exact ⟨Nat.find_spec hh, Nat.find_min' hh hi⟩
  have hen : ∀ᶠ i in atTop, E i (N i) := (he 0).mono fun i hi ↦ (hmin _ _ hi).1
  have hn : Tendsto N atTop atTop := by
    refine tendsto_atTop.2 fun n ↦ ?_
    have hk : IsCompact (D^[n] '' B) := hb.compact.image (D.continuous.iterate n)
    filter_upwards [hen, eventually_mul_mem hg hw1 hk] with i hi hi'
    by_contra! h
    obtain ⟨u, hu, hx⟩ := hi
    exact hx (hi' _ (hb.monotone h.le hu))
  let T := fun i ↦ N i - 1
  have ht : Tendsto T atTop atTop := by
    refine tendsto_atTop.2 fun n ↦ ?_
    filter_upwards [hn.eventually (eventually_ge_atTop (n + 1))] with i hi
    exact Nat.le_sub_one_of_lt hi
  obtain ⟨δ, hd, hsep'⟩ := connected_exit hp hq hsep hb.compact hb.nhds hw hw1
  refine ⟨T, δ, ht, ?_, hd, ?_⟩
  · refine tendsto_atTop.2 fun m ↦ ?_
    filter_upwards [he m, hn.eventually (eventually_gt_atTop 0)] with i hi hi'
    have hm : N i ≤ j i - m := (hmin _ _ hi).2
    dsimp [T]
    omega
  · filter_upwards [hen, hn.eventually (eventually_gt_atTop 0),
      hg.eventually (eventually_mem_set.mpr hw1)] with i hi hi' hgi
    have hN : N i = T i + 1 := by dsimp [T]; omega
    refine ⟨fun u hu ↦ ?_, ?_⟩
    · by_contra hx
      have hle := (hmin i (T i) ⟨u, hu, hx⟩).2
      omega
    · have h1 : 1 ∈ D^[N i] '' B :=
        ⟨1, mem_of_mem_nhds hb.nhds, DilationBase.iterate_one D _⟩
      obtain ⟨_, ⟨z, hz, rfl⟩, hdist⟩ := hsep' _
        (hb.connected.image _ (D.continuous.iterate _).continuousOn) h1 _ hgi hi
      rw [hN, Function.iterate_succ_apply] at hdist
      exact ⟨z, hz, hdist⟩

end Ratner.Shearing
