module

public import Math.Dynamics.Ergodic.Opposite.PositiveElimination

/-!
# Limits of corrections under conjugation

Between two separated scales, the rescaled displacement tends to the
identity. After rescaling the corrected displacement, the remaining
expanding factor solves a linear equation with coefficients that tend
to the identity. This determines the limit of the correction.
-/

public section

open Set Filter Ratner.LeafEntropy Ratner.Opposite TauCeti.ContinuousAut
open scoped Topology

namespace Ratner.Shearing

variable {G E ι : Type*} [Group G] [TopologicalSpace G] [NormedRing E] [NormedAlgebra ℝ E]
  [Fintype ι] {s b w : G} {j T : ℕ → ℕ} {g d : ℕ → G}

section

variable {D : G ≃ₜ* G} (A : SplitCoordinates D E ι)

include A

/-- Suppose a displacement tends to the identity and its rescaling
converges. At every intermediate scale with an unbounded gap to the
final scale, the rescaled displacement tends to the identity. -/
theorem tendsto_intermediate_scale (hg : Tendsto g atTop (𝓝 1))
    (hj : Tendsto (fun i ↦ j i - T i) atTop atTop)
    (hw : Tendsto (fun i ↦ D^[j i] (g i)) atTop (𝓝 w)) :
    Tendsto (fun i ↦ D^[T i] (g i)) atTop (𝓝 1) := by
  rw [A.isEmbedding_coord.tendsto_nhds_iff, A.coord_one, tendsto_pi_nhds]
  intro k
  have ha := A.positive k
  change Tendsto (fun i ↦ A.coord (D^[T i] (g i)) k) atTop (𝓝 0)
  rcases le_or_gt (A.scale k) 1 with h | h
  · have ht := ((continuous_apply k).comp A.continuous_coord).continuousAt.tendsto.comp hg
    simp only [Function.comp_def, A.coord_one, Pi.zero_apply] at ht
    refine squeeze_zero_norm (fun i ↦ ?_) (tendsto_zero_iff_norm_tendsto_zero.mp ht)
    rw [A.coord_iterate, norm_mul, Real.norm_of_nonneg (pow_nonneg ha.le _)]
    exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ ha.le h)
  · have ht := ((continuous_apply k).comp A.continuous_coord).continuousAt.tendsto.comp hw
    have hp := (tendsto_pow_atTop_nhds_zero_of_lt_one (inv_pos.mpr ha).le
      ((inv_lt_one₀ ha).mpr h)).comp hj
    have hlim := hp.mul ht
    rw [zero_mul] at hlim
    refine hlim.congr' ?_
    filter_upwards [hj.eventually (eventually_gt_atTop 0)] with i hi
    simp only [Function.comp_apply, A.coord_iterate]
    rw [inv_pow, pow_sub₀ _ ha.ne' (by omega : T i ≤ j i), mul_inv_rev, inv_inv,
      mul_assoc, inv_mul_cancel_left₀ (pow_ne_zero _ ha.ne')]

/-- If a second rescaling tends to the identity, the first limit
belongs to the contraction group. -/
theorem mem_contracting_of_tendsto_rescale (hd : Tendsto d atTop (𝓝 b))
    (ht : Tendsto (fun i ↦ D^[T i] (d i)) atTop (𝓝 1)) :
    Tendsto (fun n ↦ D^[n] b) atTop (𝓝 1) := by
  apply (A.contracting_iff b).mpr
  intro k hk
  have hb := ((continuous_apply k).comp A.continuous_coord).continuousAt.tendsto.comp hd
  have ht' := ((continuous_apply k).comp A.continuous_coord).continuousAt.tendsto.comp ht
  simp only [Function.comp_def, A.coord_one, Pi.zero_apply] at ht'
  apply tendsto_nhds_unique hb
  refine squeeze_zero_norm (fun i ↦ ?_) (tendsto_zero_iff_norm_tendsto_zero.mp ht')
  rw [A.coord_iterate, norm_mul, Real.norm_of_nonneg (pow_nonneg (A.positive _).le _)]
  exact le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ hk)

end

variable [IsTopologicalGroup G] [FiniteDimensional ℝ E] {ρ : G →* Eˣ}
  (C : DiagonalAction (conjLinear (ρ s)) ι) (hρ : Topology.IsClosedEmbedding ρ)

include C hρ

/-- Rescale a convergent sequence backwards. If it is a product of
a factor that tends to the identity and an expanding factor, then
the expanding factor itself tends to the identity. -/
theorem tendsto_scaled_expanding {a q : ℕ → G}
    (hT : Tendsto T atTop atTop) (hd : Tendsto d atTop (𝓝 b))
    (ha : Tendsto a atTop (𝓝 1)) (hq : ∀ i, q i ∈ contractingSubgroup s⁻¹)
    (he : ∀ i, a i * q i = (s ^ T i)⁻¹ * d i * s ^ T i) :
    Tendsto q atTop (𝓝 1) := by
  have hp := tendsto_positiveProjection_conj C hT (hρ.continuous.continuousAt.tendsto.comp hd)
  have hp' : Tendsto (fun i ↦ positiveProjection C ((ρ (a i)).val * (ρ (q i)).val))
      atTop (𝓝 0) := by
    refine hp.congr fun i ↦ ?_
    rw [← Units.val_mul, ← map_mul, he, map_mul, map_mul, map_inv, map_pow]
    rfl
  have hq' (i : ℕ) : ρ (q i) ∈ contractingSubgroup (ρ s)⁻¹ := by
    have ht := hρ.continuous.continuousAt.tendsto.comp
      ((mem_contractingSubgroup_iff _ _).mp (hq i))
    rw [mem_contractingSubgroup_iff]
    simpa only [Function.comp_def, map_mul, map_pow, map_inv, map_one] using ht
  have ha' := (Units.continuous_val.comp hρ.continuous).continuousAt.tendsto.comp ha
  simp only [Function.comp_def, map_one, Units.val_one] at ha'
  have hx : IsUnit (elimination C 1) := by rw [elimination_one]; exact isUnit_one
  have ht := tendsto_expanding_factor C hx ha' hq' hp'
  rw [positiveFactor_one] at ht
  have := FiniteDimensional.completeSpace ℝ E
  rw [hρ.isEmbedding.tendsto_nhds_iff, Units.isOpenEmbedding_val.isEmbedding.tendsto_nhds_iff,
    map_one]
  exact ht

/-- At the intermediate scale the corrected displacement has an
expanding limit. Rescaling the right correction recovers the limit
of the original expanding parameters. -/
theorem scaled_corrections {P : Subgroup G} {z v : ℕ → P} {z₀ : P}
    (hp : P ≤ contractingSubgroup s⁻¹) (hg : Tendsto g atTop (𝓝 1))
    (hj : Tendsto (fun i ↦ j i - T i) atTop atTop) (hT : Tendsto T atTop atTop)
    (hw : Tendsto (fun i ↦ (s ^ j i)⁻¹ * g i * s ^ j i) atTop (𝓝 w))
    (hz : Tendsto z atTop (𝓝 z₀))
    (hd : Tendsto (fun i ↦ (s ^ T i * (z i).val * (s ^ T i)⁻¹) * g i * (v i).val⁻¹)
      atTop (𝓝 b)) :
    b ∈ contractingSubgroup s⁻¹ ∧
      Tendsto (fun i ↦ (s ^ T i)⁻¹ * (v i).val * s ^ T i) atTop (𝓝 z₀.val) := by
  let A := (C.splitCoordinates hρ).inverse
  let d := fun i ↦ (s ^ T i * (z i).val * (s ^ T i)⁻¹) * g i * (v i).val⁻¹
  let a := fun i ↦ (z i).val * ((s ^ T i)⁻¹ * g i * s ^ T i) * (z i).val⁻¹
  let q := fun i ↦ (z i).val * ((s ^ T i)⁻¹ * (v i).val * s ^ T i)⁻¹
  have hg' : Tendsto (fun i ↦ (s ^ T i)⁻¹ * g i * s ^ T i) atTop (𝓝 1) := by
    simpa only [iterate_conj, inv_pow, inv_inv] using
      tendsto_intermediate_scale A hg hj (w := w)
        (by simpa only [iterate_conj, inv_pow, inv_inv] using hw)
  have hz' : Tendsto (fun i ↦ (z i).val) atTop (𝓝 z₀.val) :=
    continuous_subtypeVal.continuousAt.tendsto.comp hz
  have ha : Tendsto a atTop (𝓝 1) := by simpa using (hz'.mul hg').mul hz'.inv
  have hq (i : ℕ) : q i ∈ contractingSubgroup s⁻¹ := by
    apply mul_mem (hp (z i).property)
    apply inv_mem
    have hnorm := Subgroup.pow_mem _ (mem_normalizer_contractingSubgroup s⁻¹) (T i)
    simpa only [inv_pow, inv_inv] using
      (Subgroup.mem_normalizer_iff.mp hnorm (v i).val).mp (hp (v i).property)
  have he (i : ℕ) : a i * q i = (s ^ T i)⁻¹ * d i * s ^ T i := by
    simp only [a, q, d]
    group
  have ht := tendsto_scaled_expanding C hρ hT hd ha hq he
  constructor
  · exact mem_contracting_of_tendsto_rescale A hd (T := T)
      (by simpa only [iterate_conj, inv_pow, inv_inv, he, one_mul] using ha.mul ht)
  · simpa [q, mul_assoc] using ht.inv.mul hz'

end Ratner.Shearing
