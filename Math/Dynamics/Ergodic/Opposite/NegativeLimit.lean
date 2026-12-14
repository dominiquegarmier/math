module

public import Math.Dynamics.Ergodic.Opposite.FirstExit
public import Math.Dynamics.Ergodic.Opposite.Weights

/-!
# Rescaling to a nontrivial contracting displacement

A group element with a nonzero negative coordinate leaves every compact
set under backward conjugation. The first exits for a sequence near one
have a nontrivial limit in a chosen neighborhood. All nonnegative
coordinates vanish in that limit.
-/

public section

open Set Filter Ratner.LeafEntropy TauCeti.ContinuousAut
open scoped Topology

namespace Ratner.Opposite

variable {E : Type*} [NormedRing E] [NormedAlgebra ℝ E] [FiniteDimensional ℝ E]
  {G ι : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [Fintype ι] {ρ : G →* Eˣ} {s : G} (C : DiagonalAction (conjLinear (ρ s)) ι)
  (hρ : Topology.IsClosedEmbedding ρ)

include hρ C

/-- If all backward conjugates stay in a compact set, the matrix has no negative weight. -/
theorem nonpositive_inverse_of_compact {K : Set G} (hk : IsCompact K) {g : G}
    (h : ∀ n : ℕ, (conj s⁻¹)^[n] g ∈ K) :
    (ρ g).val ∈ nonpositive C.inverse := by
  obtain ⟨b, hb⟩ := (C.inverse.splitCoordinates hρ).tendsto_of_compact hk g h
  rw [mem_nonpositive_iff_tendsto]
  refine ⟨(ρ b).val, ((Units.continuous_val.comp hρ.continuous).continuousAt.tendsto.comp
    hb).congr' ?_⟩
  apply Eventually.of_forall
  intro n
  simp only [Function.comp_apply, iterate_conj]
  simp only [map_mul, map_inv, ← FunLike.coe_pow_eq_iterate, ← map_pow, conjLinear_apply]
  rw [map_pow, map_inv]
  rfl

/-- A limit of rescaled small displacements lies in the contracting subgroup. -/
theorem contracting_of_backward_limit {g : ℕ → G} {j : ℕ → ℕ} {w : G}
    (hg : Tendsto g atTop (𝓝 1))
    (hw : Tendsto (fun n ↦ (conj s⁻¹)^[j n] (g n)) atTop (𝓝 w)) :
    w ∈ contractingSubgroup s := by
  let B := C.inverse.splitCoordinates hρ
  rw [C.mem_contracting_iff hρ]
  intro i hi
  have ht : Tendsto (fun n ↦ ‖B.coord (g n) i‖) atTop (𝓝 0) := by
    simpa only [Function.comp_apply, SplitCoordinates.coord_one, Pi.zero_apply, norm_zero] using
      (((continuous_apply i).comp B.continuous_coord).continuousAt.tendsto.comp hg).norm
  have hlim := (((continuous_apply i).comp B.continuous_coord).continuousAt.tendsto.comp hw).norm
  apply norm_eq_zero.mp
  apply le_antisymm _ (norm_nonneg _)
  refine le_of_tendsto_of_tendsto' hlim ht fun n ↦ ?_
  simp only [Function.comp_apply, B.norm_coord_iterate]
  have hscale : B.scale i ≤ 1 := inv_le_one_of_one_le₀ hi
  exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (B.positive i).le hscale)

/-- First exits can be chosen with a contracting limit in any identity neighborhood. -/
theorem exists_contracting_limit [LocallyCompactSpace G] [FirstCountableTopology G]
    {g : ℕ → G} (hg : Tendsto g atTop (𝓝 1))
    (hn : ∀ n, (ρ (g n)).val ∉ nonpositive C.inverse) {U : Set G} (hu : U ∈ 𝓝 1) :
    ∃ (φ j : ℕ → ℕ) (w : G), StrictMono φ ∧ Tendsto j atTop atTop ∧
      w ∈ U ∧ w ≠ 1 ∧ w ∈ contractingSubgroup s ∧
      Tendsto (fun n ↦ (s ^ j n)⁻¹ * g (φ n) * s ^ j n) atTop (𝓝 w) := by
  have h (i : ℕ) (K : Set G) (hk : IsCompact K) : ∃ n : ℕ, (conj s⁻¹)^[n] (g i) ∉ K := by
    by_contra! hm
    exact hn i (nonpositive_inverse_of_compact C hρ hk hm)
  obtain ⟨φ, j, w, hφ, hj, hw, hne, ht⟩ := exists_first_exit_limit (T := conj s⁻¹)
    (conj s⁻¹).continuous (map_one (conj s⁻¹)) hg hu h
  refine ⟨φ, j, w, hφ, hj, hw, hne,
    contracting_of_backward_limit C hρ (hg.comp hφ.tendsto_atTop) ht, ?_⟩
  simpa only [iterate_conj, inv_pow, inv_inv] using ht

end Ratner.Opposite
