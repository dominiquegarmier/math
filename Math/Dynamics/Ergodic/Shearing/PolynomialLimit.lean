module

public import Math.Dynamics.Ergodic.Shearing.Interpolation
public import Math.Dynamics.Ergodic.Shearing.Exit
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Nonconstant polynomial limits of nearby coset orbits

Choose the word scale by first exit. Interpolate the exiting word
and rescale its parameter. Compactness of a fixed number of samples
gives a limit path. The separation at the exit prevents a constant
limit. For small times every value of this path is approached by
words deep inside the controlled ball.
-/

public section

open Filter Set
open scoped Topology Pointwise

namespace Ratner.Shearing

variable {G J : Type*} [Group G] [Fintype J] {U : Subgroup G}
  {B : Set U} {W : Set G} {q : G → J → ℝ} {c d : ℕ}

omit [Fintype J] in
/-- All coordinates on a controlled ball lie in the image of the
compact set of representatives. -/
theorem mem_image_of_mem_mul (hsep : ∀ x y : G, q x = q y ↔ x⁻¹ * y ∈ U)
    {a : G} (ha : a ∈ W * (U : Set G)) : q a ∈ q '' W := by
  obtain ⟨w, hw, v, hv, rfl⟩ := ha
  exact ⟨w, hw, (hsep _ _).mpr (by rw [inv_mul_cancel_left]; exact hv)⟩

private theorem exists_rescaled_path (h : WordInterpolation B q c d) (h1 : 1 ∈ B)
    (hsep : ∀ x y : G, q x = q y ↔ x⁻¹ * y ∈ U)
    {T k : ℕ} (ht : 0 < T) (hk : 0 < k) (hc : c * (d + 1) ≤ k)
    {g : G} {δ : ℝ} (hsmall : ∀ u ∈ B ^ (4 * k * T), u.val * g ∈ W * (U : Set G))
    (hexit : ∃ u ∈ B ^ (2 * (4 * k) * T), δ ≤ dist (q 1) (q (u.val * g))) :
    ∃ P : ℝ → J → ℝ, IsPolynomialPath d P ∧ P 0 = q g ∧
      δ ≤ dist (q 1) (P (2 * (4 * k) : ℕ)) ∧ (∀ j : ℕ, j ≤ d → P j ∈ q '' W) ∧
      ∀ j : ℕ, j ≤ T → ∃ u ∈ B ^ (k * T), P ((j : ℝ) / T) = q (u.val * g) := by
  obtain ⟨u, hu, he⟩ := hexit
  obtain ⟨P, hp, h0, he', hs⟩ := h _ (by positivity) u hu g
  refine ⟨_, hp.rescale T, by simp [h0], ?_, ?_, ?_⟩
  · rw [← he'] at he
    simpa only [Nat.cast_mul, mul_comm (T : ℝ)] using he
  · intro j hj
    obtain ⟨v, hv, hval⟩ := hs (T * j)
    have hle : c * (T * j) ≤ 4 * k * T := by
      rw [mul_comm T, ← mul_assoc]
      apply Nat.mul_le_mul_right
      exact (Nat.mul_le_mul_left c (Nat.le_succ_of_le hj)).trans
        (hc.trans (Nat.le_mul_of_pos_left k (by decide)))
    rw [← Nat.cast_mul, hval]
    exact mem_image_of_mem_mul hsep (hsmall v (pow_subset_pow_right h1 hle hv))
  · intro j hj
    obtain ⟨v, hv, hval⟩ := hs j
    have hck := (Nat.le_mul_of_pos_right c (Nat.succ_pos d)).trans hc
    refine ⟨v, pow_subset_pow_right h1 (Nat.mul_le_mul hck hj) hv, ?_⟩
    rwa [mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr ht.ne')]

variable [TopologicalSpace G] [IsTopologicalGroup G] [ConnectedSpace U] {g : ℕ → G}

omit [Fintype J] in
/-- An escaping sequence gives a polynomial limit on a subsequence.
The ball of controlled representatives has four times the radius used
to approximate the limit path. -/
theorem exists_polynomial_drift [Finite J] (h : WordInterpolation B q c d)
    (hp : PolynomialWordPaths U q) (hq : Continuous q)
    (hsep : ∀ x y : G, q x = q y ↔ x⁻¹ * y ∈ U)
    (hb : IsCompact B) (hb1 : B ∈ 𝓝 1) (hw : IsCompact W) (hw1 : W ∈ 𝓝 1)
    (hg : Tendsto g atTop (𝓝 1)) (he : ∀ i, ¬ ∀ u : U, q (u.val * g i) = q (g i)) :
    ∃ (φ R : ℕ → ℕ) (P : ℝ → J → ℝ), StrictMono φ ∧ Tendsto R atTop atTop ∧
      IsPolynomialPath d P ∧ P 0 = q 1 ∧ (∃ t, P t ≠ q 1) ∧
      (∀ᶠ i in atTop, ∀ u ∈ B ^ (4 * R i), u.val * g (φ i) ∈ W * (U : Set G)) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, ∃ u : ℕ → U, (∀ᶠ i in atTop, u i ∈ B ^ R i) ∧
        Tendsto (fun i ↦ q ((u i).val * g (φ i))) atTop (𝓝 (P t)) := by
  let := Fintype.ofFinite J
  let k := c * (d + 1) + 1
  have hk : 0 < k := Nat.succ_pos _
  have h1 := mem_of_mem_nhds hb1
  obtain ⟨T, δ, hT, hd, hsmall⟩ := exists_exit_scale hq hsep hb h1 hw hw1 hg
    (k := 4 * k) (fun i ↦ exists_exit hp hq hsep hb1 hw (he i) (by positivity))
  obtain ⟨N, hn⟩ := eventually_atTop.mp (hsmall.and (hT.eventually (eventually_gt_atTop 0)))
  choose! Q hQ h0 he' hs ha using fun i hi ↦
    exists_rescaled_path h h1 hsep (hn i hi).2 hk (Nat.le_succ _)
      (hn i hi).1.1 (hn i hi).1.2
  have hge := eventually_ge_atTop N
  obtain ⟨φ, P, hφ, hp', ht⟩ := IsPolynomialPath.exists_tendsto_subseq
    (P := Q) (d := d) (hge.mono hQ) (hw.image hq) (hge.mono hs)
  have hφ' := hφ.tendsto_atTop
  have hT' := hT.comp hφ'
  have hN := hφ'.eventually hge
  refine ⟨φ, fun i ↦ k * T (φ i), P, hφ,
    tendsto_atTop_mono (fun _ ↦ Nat.le_mul_of_pos_left _ hk) hT', hp', ?_, ?_, ?_, ?_⟩
  · exact tendsto_nhds_unique ((ht (u := 0) tendsto_const_nhds).congr'
      (hN.mono fun i hi ↦ h0 _ hi)) (hq.continuousAt.tendsto.comp (hg.comp hφ'))
  · let r : ℝ := (2 * (4 * k) : ℕ)
    have hd' : δ ≤ dist (q 1) (P r) :=
      ge_of_tendsto (tendsto_const_nhds.dist (ht (u := r) tendsto_const_nhds))
        (hN.mono fun i hi ↦ he' _ hi)
    exact ⟨r, (dist_pos.mp (hd.trans_le hd')).symm⟩
  · filter_upwards [hφ'.eventually hsmall] with i hi
    rw [← mul_assoc]
    exact hi.1
  · intro t ht'
    let j := fun i ↦ ⌊t * (T (φ i) : ℝ)⌋₊
    have hj (i) : j i ≤ T (φ i) := Nat.floor_le_of_le
      (mul_le_of_le_one_left (by positivity) ht'.2)
    choose! u hu heq using fun i hi ↦ ha (φ i) hi (j i) (hj i)
    refine ⟨u, hN.mono fun i hi ↦ hu _ hi, ?_⟩
    have hj' : Tendsto (fun i ↦ (j i : ℝ) / T (φ i)) atTop (𝓝 t) :=
      (tendsto_nat_floor_mul_div_atTop ht'.1).comp (tendsto_natCast_atTop_atTop.comp hT')
    exact (ht hj').congr' (hN.mono fun i hi ↦ heq _ hi)

end Ratner.Shearing
