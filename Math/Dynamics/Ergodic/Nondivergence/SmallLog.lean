module

public import Math.Dynamics.Ergodic.Nondivergence.Exponential
public import Math.Topology.Algebra.Group.SmallElements
import Mathlib.Topology.Algebra.Group.Units
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Small logarithms of discrete groups
-/

public section

open Set Filter Topology NormedSpace

namespace Ratner

variable {G R : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T1Space G]
  [NormedRing R] [NormedAlgebra ℝ R] [FiniteDimensional ℝ R] [NormOneClass R]
  {ρ : G →* Rˣ}

/-- All logarithms of matrices of subgroup elements. -/
@[expose] def logSet (ρ : G →* Rˣ) (Γ : Subgroup G) : Set R :=
  {x | ∃ g ∈ Γ, (ρ g : R) = exp x}

omit [IsTopologicalGroup G] [T1Space G] [NormOneClass R] in
/-- Uniform isolation of the identity gives uniform isolation of the zero logarithm. -/
theorem exists_logSet_isolating_nhds (hρ : IsEmbedding ρ) {V : Set G} (hv : V ∈ 𝓝 1) :
    ∃ U ∈ 𝓝 (0 : R), ∀ Γ : Subgroup G, (∀ g ∈ Γ, g ∈ V → g = 1) →
      ∀ x ∈ logSet ρ Γ, x ∈ U → x = 0 := by
  obtain ⟨D, hd, hi, _⟩ := exists_exp_neighborhood R
  obtain ⟨E, he, hE⟩ := exists_exp_preimage_nhds hρ hv
  refine ⟨D ∩ E, inter_mem hd he, ?_⟩
  rintro Γ h x ⟨g, hg, heq⟩ ⟨hxd, hxe⟩
  apply hi hxd (mem_of_mem_nhds hd)
  rw [← heq, h g hg (hE x hxe g heq), map_one, Units.val_one, exp_zero]

/-- A shortest nonidentity element of a discrete subgroup has a short logarithm
which commutes with all logarithms in a fixed neighborhood of zero. -/
theorem exists_small_commuting_log (hρ : IsClosedEmbedding ρ) :
    ∃ U ∈ 𝓝 (0 : R), ∀ V ∈ 𝓝 (0 : R), ∃ W ∈ 𝓝 (1 : G),
      ∀ (Γ : Subgroup G) [DiscreteTopology Γ], ∀ g ∈ Γ, g ≠ 1 → g ∈ W →
      ∃ x ∈ logSet ρ Γ, x ≠ 0 ∧ x ∈ V ∧ ∀ y ∈ logSet ρ Γ, y ∈ U → Commute y x := by
  let σ : G →* R × Rᵐᵒᵖ := (Units.embedProduct R).comp ρ
  have hσ : IsClosedEmbedding σ := Units.isClosedEmbedding_embedProduct.comp hρ
  have hn : {g | ‖σ g - 1‖ < 1 / 16} ∈ 𝓝 (1 : G) :=
    (isOpen_lt (hσ.continuous.sub continuous_const).norm continuous_const).mem_nhds
      (by simp)
  obtain ⟨D, hd, _, hc⟩ := exists_exp_neighborhood R
  obtain ⟨E, he, hE⟩ := exists_exp_preimage_nhds hρ.isEmbedding hn
  refine ⟨D ∩ E, inter_mem hd he, ?_⟩
  intro V hv
  have hl := exp_lift_mem_nhds hρ.continuous (inter_mem hd hv)
  rw [hσ.isInducing.nhds_eq_comap, map_one] at hl
  obtain ⟨K, hk, hs⟩ := mem_comap.mp hl
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hk
  have ho : {g | ‖σ g - 1‖ < r} ∈ 𝓝 (1 : G) :=
    (isOpen_lt (hσ.continuous.sub continuous_const).norm continuous_const).mem_nhds (by simpa)
  refine ⟨_, inter_mem hn ho, ?_⟩
  rintro Γ hΓ g hg hne ⟨h1, h2⟩
  obtain ⟨k, hkΓ, hk1, hkg, hcc⟩ := exists_commute_of_discrete hσ Γ hg hne h1
  have hkm : σ k ∈ K := hball (Metric.mem_ball.mpr (by rw [dist_eq_norm]; exact hkg.trans_lt h2))
  obtain ⟨x, ⟨hxd, hxv⟩, hx⟩ := hs hkm
  refine ⟨x, ⟨k, hkΓ, hx.symm⟩, ?_, hxv, ?_⟩
  · intro hz
    apply hk1
    apply hρ.injective
    apply Units.ext
    rw [← hx, hz, exp_zero, map_one, Units.val_one]
  rintro y ⟨a, ha, hay⟩ ⟨hyd, hye⟩
  have hcomm := ((hcc a ha (hE y hye a hay)).map ρ).map (Units.coeHom R)
  change Commute (ρ a : R) (ρ k : R) at hcomm
  rw [hay, ← hx] at hcomm
  exact hc y hyd x (hc x hxd _ hcomm.symm).symm

omit [TopologicalSpace G] [IsTopologicalGroup G] [T1Space G] [NormOneClass R]

variable {Γ : Subgroup G} {x y : R}

omit [NormedAlgebra ℝ R] [FiniteDimensional ℝ R] in
/-- Zero is a logarithm of the identity. -/
theorem zero_mem_logSet : 0 ∈ logSet ρ Γ :=
  ⟨1, Γ.one_mem, by simp⟩

/-- Commuting logarithms have a sum in the same set. -/
theorem add_mem_logSet (hx : x ∈ logSet ρ Γ) (hy : y ∈ logSet ρ Γ) (hc : Commute x y) :
    x + y ∈ logSet ρ Γ := by
  let _ := NormedAlgebra.restrictScalars ℚ ℝ R
  obtain ⟨a, ha, ha'⟩ := hx
  obtain ⟨b, hb, hb'⟩ := hy
  refine ⟨a * b, Γ.mul_mem ha hb, ?_⟩
  rw [map_mul, Units.val_mul, ha', hb', exp_add_of_commute hc]

/-- Negation preserves the set of logarithms. -/
theorem neg_mem_logSet (hx : x ∈ logSet ρ Γ) : -x ∈ logSet ρ Γ := by
  let _ := NormedAlgebra.restrictScalars ℚ ℝ R
  obtain ⟨a, ha, ha'⟩ := hx
  refine ⟨a⁻¹, Γ.inv_mem ha, ?_⟩
  rw [map_inv]
  symm
  apply Units.eq_inv_of_mul_eq_one_right
  rw [ha', ← exp_add_of_commute (Commute.refl x).neg_left, neg_add_cancel, exp_zero]

/-- Conjugation carries logarithms to logarithms of the conjugated group. -/
theorem conj_mem_logSet {Γ' : Subgroup G} (g : G) (h : ∀ a ∈ Γ, g * a * g⁻¹ ∈ Γ')
    (hx : x ∈ logSet ρ Γ) :
    (ρ g : R) * x * ↑(ρ g)⁻¹ ∈ logSet ρ Γ' := by
  let _ := NormedAlgebra.restrictScalars ℚ ℝ R
  obtain ⟨a, ha, ha'⟩ := hx
  refine ⟨g * a * g⁻¹, h a ha, ?_⟩
  rw [map_mul, map_mul, map_inv, Units.val_mul, Units.val_mul, ha', exp_units_conj]

end Ratner
