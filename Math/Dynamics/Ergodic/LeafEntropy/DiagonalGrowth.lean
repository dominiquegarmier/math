module

public import Math.Dynamics.Ergodic.LeafEntropy.Diagonal
public import Math.Dynamics.Ergodic.LeafEntropy.MatrixChart
public import Math.Dynamics.Ergodic.LeafEntropy.ContractingGroup

/-!
# Contracting vectors and contraction groups

A vector tends to zero under iteration exactly when all its nonzero
coordinates have scale less than one. The conjugation action on the
matrix algebra gives the same coordinates for group displacements.
-/

@[expose] public section

open Set Filter TauCeti.ContinuousAut
open scoped Topology

namespace Ratner.LeafEntropy.DiagonalAction

variable {V ι : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
  {F : Module.End ℝ V} {D : Submodule ℝ V}
  (C : DiagonalAction F ι)

theorem iterate (x : V) (i : ι) (n : ℕ) :
    C.e (F^[n] x) i = C.scale i ^ n * C.e x i := by
  induction n with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply', C.diagonal, ih, pow_succ', mul_assoc]

/-- The contracting vectors lie in the sum of the weight spaces of scales below one. -/
theorem tendsto_iff (x : V) :
    Tendsto (fun n ↦ F^[n] x) atTop (𝓝 0) ↔
      ∀ i, ¬C.scale i < 1 → C.e x i = 0 := by
  rw [C.e.toHomeomorph.isEmbedding.tendsto_nhds_iff]
  change Tendsto (fun n ↦ C.e (F^[n] x)) atTop (𝓝 (C.e 0)) ↔ _
  rw [map_zero, tendsto_pi_nhds]
  constructor
  · intro h i hi
    have ht : Tendsto (fun n ↦ ‖C.e (F^[n] x) i‖) atTop (𝓝 0) := by simpa using (h i).norm
    apply norm_le_zero_iff.mp
    apply ge_of_tendsto ht
    exact Eventually.of_forall fun n ↦ by
      rw [C.iterate, norm_mul, Real.norm_of_nonneg (pow_nonneg (C.positive i).le _)]
      exact le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ (le_of_not_gt hi))
  · intro h i
    simp only [Pi.zero_apply, C.iterate]
    by_cases hi : C.scale i < 1
    · simpa using
        (tendsto_pow_atTop_nhds_zero_of_lt_one (C.positive i).le hi).mul_const (C.e x i)
    · simp [h i hi]

/-- The inverse action has reciprocal scales. -/
noncomputable def reversed {F' : Module.End ℝ V} (hi : F * F' = 1) :
    DiagonalAction F' ι where
  e := C.e
  scale i := (C.scale i)⁻¹
  positive i := inv_pos.mpr (C.positive i)
  diagonal x i := by
    have he : C.e x i = C.scale i * C.e (F' x) i := by
      rw [← C.diagonal]
      change C.e x i = C.e ((F * F') x) i
      rw [hi]
      rfl
    rw [he, inv_mul_cancel_left₀ (C.positive i).ne']

theorem tendsto_inv_iff {F' : Module.End ℝ V} (hi : F * F' = 1) (x : V) :
    Tendsto (fun n ↦ F'^[n] x) atTop (𝓝 0) ↔
      ∀ i, ¬1 < C.scale i → C.e x i = 0 := by
  simpa only [reversed, inv_lt_one₀ (C.positive _)] using (C.reversed hi).tendsto_iff x

variable {E G : Type*} [NormedRing E] [NormedAlgebra ℝ E] [FiniteDimensional ℝ E]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {ρ : G →* Eˣ} {s : G}
  (A : DiagonalAction (conjLinear (ρ s)) ι)

/-- A diagonal adjoint action supplies the split coordinates of the entropy theorem. -/
noncomputable def splitCoordinates (hρ : Topology.IsClosedEmbedding ρ) :
    SplitCoordinates (conj s) E ι where
  ρ := (Units.coeHom E).comp ρ
  embedding := by
    have := FiniteDimensional.completeSpace ℝ E
    exact Units.isOpenEmbedding_val.isEmbedding.comp hρ.isEmbedding
  e := A.e
  scale := A.scale
  positive := A.positive
  diagonal g i := by
    rw [← A.diagonal, map_sub (conjLinear (ρ s))]
    simp [conj_apply, conjLinear_apply, mul_assoc]

/-- Read the contraction condition directly from the displacement coordinates. -/
theorem mem_contracting_iff (hρ : Topology.IsClosedEmbedding ρ) (g : G) :
    g ∈ contractingSubgroup s ↔ ∀ i, 1 ≤ A.scale i → A.e ((ρ g : E) - 1) i = 0 :=
  (A.splitCoordinates hρ).contracting_iff g

/-- Conjugation by the inverse element has reciprocal scales. -/
noncomputable def inverse :
    DiagonalAction (conjLinear (ρ s⁻¹)) ι :=
  A.reversed (by rw [← map_mul, ← map_mul, mul_inv_cancel, map_one, map_one])

end Ratner.LeafEntropy.DiagonalAction
