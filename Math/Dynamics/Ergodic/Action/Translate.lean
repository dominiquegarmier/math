module

public import Mathlib.Topology.Algebra.MulAction
public import Mathlib.Topology.Algebra.Support
public import Mathlib.Analysis.Normed.Group.Bounded
public import Mathlib.Analysis.Normed.Field.Basic

/-!
# Uniform control of translates

Compact support permits uniform estimates over the whole space, including
the part of a trajectory that leaves a fixed compact set.
-/

public section

open Filter Set
open scoped Topology

namespace Ratner

variable {G X : Type*} [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X] {f : X → ℝ}

/-- Translates of a compactly supported continuous function converge uniformly
as the translating element varies. -/
theorem tendstoUniformly_smul_of_hasCompactSupport (hf : Continuous f)
    (hk : HasCompactSupport f) (g : G) :
    TendstoUniformly (fun h : G ↦ fun x ↦ f (h • x)) (fun x ↦ f (g • x)) (𝓝 g) := by
  apply Metric.tendstoUniformly_iff.mpr
  intro ε hε
  have ho : IsOpen {p : G × X | dist (f p.2) (f (p.1 • p.2)) < ε} :=
    isOpen_lt ((hf.comp continuous_snd).dist
      (hf.comp (continuous_fst.smul continuous_snd))) continuous_const
  have hs : {(1 : G)} ×ˢ tsupport f ⊆ {p : G × X | dist (f p.2) (f (p.1 • p.2)) < ε} := by
    rintro ⟨h, x⟩ ⟨rfl : h = 1, _⟩
    simpa
  obtain ⟨U, V, hu, _, h1, hv, huv⟩ :=
    generalized_tube_lemma isCompact_singleton hk.isCompact ho hs
  have hu' : U ∈ 𝓝 (1 : G) := hu.mem_nhds (h1 rfl)
  have hL : Tendsto (fun h ↦ h * g⁻¹) (𝓝 g) (𝓝 1) := by
    simpa using (tendsto_id (x := 𝓝 g)).mul_const g⁻¹
  have hR : Tendsto (fun h ↦ g * h⁻¹) (𝓝 g) (𝓝 1) := by
    simpa using (tendsto_id (x := 𝓝 g)).inv.const_mul g
  filter_upwards [hL hu', hR hu'] with h hL' hR' x
  by_cases hx : g • x ∈ tsupport f
  · simpa [mul_smul] using show dist (f (g • x)) (f ((h * g⁻¹) • g • x)) < ε from
      huv (a := (_, _)) ⟨hL', hv hx⟩
  by_cases hy : h • x ∈ tsupport f
  · rw [dist_comm]
    simpa [mul_smul] using show dist (f (h • x)) (f ((g * h⁻¹) • h • x)) < ε from
      huv (a := (_, _)) ⟨hR', hv hy⟩
  simpa [image_eq_zero_of_notMem_tsupport hx, image_eq_zero_of_notMem_tsupport hy]

/-- A positive bound on a continuous test with compact support. -/
theorem exists_pos_bound_of_hasCompactSupport (hf : Continuous f) (hk : HasCompactSupport f) :
    ∃ C : ℝ, 0 < C ∧ ∀ x, ‖f x‖ ≤ C := by
  obtain ⟨C, hC⟩ := hk.isCompact.exists_bound_of_continuousOn hf.continuousOn
  refine ⟨max 1 C, lt_of_lt_of_le zero_lt_one (le_max_left ..), fun x ↦ ?_⟩
  by_cases hx : x ∈ tsupport f
  · exact (hC _ hx).trans (le_max_right ..)
  rw [image_eq_zero_of_notMem_tsupport hx, norm_zero]
  exact zero_le_one.trans (le_max_left ..)

/-- Uniform comparison with a fixed translate whose coefficient tends to one. -/
theorem eventually_dist_smul_le_of_hasCompactSupport (hf : Continuous f)
    (hk : HasCompactSupport f) {ι : Type*} {l : Filter ι} {g : G} {h : ι → G} {w : ι → ℝ}
    (hh : Tendsto h l (𝓝 g)) (hw : Tendsto w l (𝓝 1)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in l, ∀ x, dist (f (h i • x)) (w i * f (g • x)) ≤ ε := by
  obtain ⟨C, _, hb⟩ := exists_pos_bound_of_hasCompactSupport hf hk
  have hlim := tendstoUniformly_smul_of_hasCompactSupport hf hk g
  have h' : Tendsto (fun i ↦ |1 - w i| * C) l (𝓝 0) := by
    simpa using ((hw.const_sub 1).abs.mul_const C)
  filter_upwards [hh.eventually (Metric.tendstoUniformly_iff.mp hlim _ (half_pos hε)),
    h'.eventually (gt_mem_nhds (half_pos hε))] with i hi hi' x
  apply (dist_triangle _ (f (g • x)) _).trans
  have hw' : dist (f (g • x)) (w i * f (g • x)) ≤ ε / 2 := by
    rw [Real.dist_eq, ← one_sub_mul, abs_mul]
    exact (mul_le_mul_of_nonneg_left (hb (g • x)) (abs_nonneg _)).trans hi'.le
  rw [dist_comm (f (h i • x))]
  exact (add_le_add (hi x).le hw').trans (add_halves ε).le

end Ratner
