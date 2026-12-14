module

public import Math.Dynamics.Ergodic.Shearing.Basic
public import Math.Dynamics.Ergodic.Shearing.Normalizer
import Math.Dynamics.Ergodic.Shearing.Lift
import Math.LinearAlgebra.Unipotent.Growth.Packing

/-!
# Shearing on word balls

Thicken each parameter that approaches the desired value by a smaller
word ball. Uniform oscillation bounds keep all of these parameters close
to the target. Volume doubling gives a positive fraction independent of
the index. The linear length estimate places the correcting parameters
in the same enlarged ball.
-/

public section

open Filter Set MeasureTheory
open scoped Topology Pointwise ENNReal

namespace Ratner.Shearing

variable {G J : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  {U : Subgroup G} [ConnectedSpace U] [MeasurableSpace U] [BorelSpace U]
  {B : Set U} {W : Set G} {q : G → J → ℝ} {c d : ℕ}
  {m : Measure U} [m.IsHaarMeasure] [m.IsMulRightInvariant]

private theorem div_estimate {R L : ℕ} (h : L ≤ R) (hL : 0 < L) :
    R ≤ 2 * L * (R / L) := by
  have h1 := Nat.mul_le_mul_left L (Nat.div_pos h hL)
  have h2 := Nat.lt_mul_div_succ R hL
  rw [Nat.mul_succ] at h2
  rw [Nat.mul_one] at h1
  rw [mul_assoc]
  omega

omit [ConnectedSpace U] in
private theorem thickening_volume (hb : IsCompact B) (h1 : B ∈ 𝓝 1)
    (hd : ∀ a : ℕ, ∃ N : ℕ, ∀ n : ℕ, 0 < n → m (B ^ (a * n)) ≤ N * m (B ^ n))
    {L : ℕ} (hl : 0 < L) (C : ℕ) :
    ∃ N : ℕ, ∀ R : ℕ, L ≤ R → ∀ u : U,
      let S := (· * u) '' (B ^ (R / L))
      MeasurableSet S ∧ m S ≠ 0 ∧ m S ≠ ∞ ∧ m (B ^ (C * R)) ≤ N * m S := by
  obtain ⟨N, hn⟩ := hd (C * (2 * L))
  refine ⟨N, fun R hr u ↦ ?_⟩
  have hk := Growth.isCompact_pow hb (R / L)
  have hpos := Nat.div_pos hr hl
  dsimp only
  rw [DoublingFamily.measure_right_translate]
  have hnh : B ^ (R / L) ∈ 𝓝 1 := mem_of_superset h1
    (Set.subset_pow (mem_of_mem_nhds h1) hpos.ne')
  refine ⟨(hk.image (continuous_mul_const _)).measurableSet,
    (m.measure_pos_of_mem_nhds hnh).ne', hk.measure_lt_top.ne, ?_⟩
  apply le_trans _ (hn _ hpos)
  apply measure_mono
  rw [mul_assoc C]
  exact pow_subset_pow_right (mem_of_mem_nhds h1) (Nat.mul_le_mul_left C (div_estimate hr hl))

variable [Fintype J] {g : ℕ → G} {R : ℕ → ℕ} {y : J → ℝ}

/-- Every limit approached on the inner balls satisfies the geometric
hypotheses of the measure argument. -/
theorem shearingLimit_of_inner_balls (h : WordInterpolation B q c d) (hq : Continuous q)
    (hs : ∀ x y : G, q x = q y ↔ x⁻¹ * y ∈ U)
    (hfix : ∀ b : G, (∀ u : U, q (u.val * b) = q b) → b ∈ Subgroup.normalizer (U : Set G))
    (hU : IsClosed (U : Set G)) (hb : IsCompact B) (h1 : B ∈ 𝓝 1)
    (hd : ∀ a : ℕ, ∃ N : ℕ, ∀ n : ℕ, 0 < n → m (B ^ (a * n)) ≤ N * m (B ^ n))
    (hw : IsCompact W) (hg : ∀ᶠ i in atTop, g i ∈ W)
    (hr : Tendsto R atTop atTop)
    (hsmall : ∀ᶠ i in atTop, ∀ u ∈ B ^ (4 * R i), u.val * g i ∈ W * (U : Set G))
    {z : ℕ → U} (hz : ∀ᶠ i in atTop, z i ∈ B ^ R i)
    (ht : Tendsto (fun i ↦ q ((z i).val * g i)) atTop (𝓝 y)) :
    ShearingLimit U m (fun n ↦ B ^ n) g q y := by
  let A : ℕ → Set G := fun i ↦ displacements (B ^ (2 * R i)) (g i)
  refine ⟨B, W, A, hb, h1, hw, ?_, ?_⟩
  · intro φ hφ f b hf ht
    exact limit_normalizes h hq hs hfix h1 hw (hr.comp hφ.tendsto_atTop)
      (g := g ∘ φ) (hφ.tendsto_atTop.eventually hsmall) hf ht
  intro ε hε
  have hb1 := mem_of_mem_nhds h1
  obtain ⟨L, hl, hosc⟩ := exists_inner_oscillation h hq hs hb1 hw (half_pos hε)
  obtain ⟨M, hm, hM⟩ := exists_lift_length hU hb h1 hw
  let C := M * 4 + 1
  obtain ⟨N, hN⟩ := thickening_volume hb h1 hd hl C
  refine ⟨N, ENNReal.natCast_ne_top _, ?_⟩
  filter_upwards [hg, hsmall, hz, hr.eventually (eventually_ge_atTop L),
    ht.eventually (Metric.ball_mem_nhds _ (half_pos hε))] with i hgi hi hzi hri hti
  have hrpos := hl.trans_le hri
  let S := (· * z i) '' (B ^ (R i / L))
  have hsub : S ⊆ B ^ (2 * R i) := by
    rintro _ ⟨u, hu, rfl⟩
    rw [two_mul, pow_add]
    exact mul_mem_mul (pow_subset_pow_right hb1 (Nat.div_le_self _ _) hu) hzi
  have hle : 2 * R i ≤ C * R i := Nat.mul_le_mul_right _ (by unfold C; omega)
  obtain ⟨hsm, hs0, hs', hratio⟩ := hN _ hri (z i)
  refine ⟨C * R i, Nat.mul_pos (Nat.succ_pos _) hrpos, S,
    hsub.trans (pow_subset_pow_right hb1 hle), hsm, hs0, hs', hratio, ?_, ?_⟩
  · intro u hu
    obtain ⟨v, hv, he⟩ := hM _ hgi _ hi u
      (pow_subset_pow_right hb1 (show 2 * R i ≤ 4 * R i by omega) (hsub hu))
    refine ⟨v, he, fun w hw ↦ ?_⟩
    have hml : 1 + M * (4 * R i) ≤ C * R i := by
      unfold C
      rw [add_mul, one_mul, mul_assoc]
      omega
    exact pow_subset_pow_right hb1 hml (by rw [pow_add, pow_one]; exact mul_mem_mul hw hv)
  · intro u hu v
    refine ⟨⟨u, hsub hu, v, rfl⟩, ?_⟩
    obtain ⟨w, hw, rfl⟩ := hu
    have ha : (z i).val * g i ∈ A i := by
      refine ⟨z i, pow_subset_pow_right hb1 (by omega) hzi, 1, ?_⟩
      simp
    have he := hosc _ _ hi _ (Nat.div_pos hri hl) (Nat.mul_div_le _ _) _ ha w hw
    rw [right_invariant hs, Subgroup.coe_mul, mul_assoc, dist_comm]
    exact (dist_triangle _ _ _).trans ((add_le_add he.le (Metric.mem_ball.mp hti).le).trans_eq
      (add_halves ε))

end Ratner.Shearing
