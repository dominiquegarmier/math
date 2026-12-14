module

public import Math.Dynamics.Ergodic.Opposite.PositiveProjection
public import Mathlib.Analysis.Normed.Operator.Mul
public import Mathlib.Analysis.Normed.Operator.Completeness
import Mathlib.Analysis.Normed.Ring.Units

/-!
# Elimination of positive coordinates near the identity

Write π for the positive projection. The equation π(xq) = 0 for an
expanding factor q is a linear equation in q because π(q) = q − 1.
Its coefficient operator equals the identity at x = 1. Inversion
therefore recovers the factor continuously near the identity.
-/

@[expose] public section

open Set Filter Ratner.LeafEntropy
open scoped Topology

namespace Ratner.Opposite

variable {E : Type*} [NormedRing E] [NormedAlgebra ℝ E] [FiniteDimensional ℝ E]
  {ι : Type*} [Fintype ι] {s : Eˣ} {P : Subgroup Eˣ}
  (C : DiagonalAction (conjLinear s) ι)

local instance completeEliminationAlgebra : CompleteSpace E :=
  FiniteDimensional.completeSpace ℝ E

/-- The linear operator for eliminating the positive coordinates. -/
noncomputable def elimination (x : E) : E →L[ℝ] E :=
  1 + (positiveProjection C).comp (ContinuousLinearMap.mul ℝ E (x - 1))

theorem elimination_apply (x y : E) :
    elimination C x y = y + positiveProjection C ((x - 1) * y) := rfl

theorem elimination_one : elimination C 1 = 1 := by
  ext x
  simp [elimination_apply]

theorem continuous_elimination : Continuous (elimination C) := by
  change Continuous fun x ↦ (1 : E →L[ℝ] E) +
    ContinuousLinearMap.compL ℝ E E E (positiveProjection C) (ContinuousLinearMap.mul ℝ E (x - 1))
  fun_prop

/-- The only possible expanding factor that eliminates the positive coordinates. -/
noncomputable def positiveFactor (x : E) : E :=
  Ring.inverse (elimination C x) 1

theorem positiveFactor_one : positiveFactor C 1 = 1 := by
  rw [positiveFactor, elimination_one, Ring.inverse_one]
  rfl

theorem elimination_expanding (x : E) {q : Eˣ} (hq : q ∈ contractingSubgroup s⁻¹) :
    elimination C x (q : E) = 1 + positiveProjection C (x * q) := by
  rw [elimination_apply, sub_mul, one_mul, map_sub, positiveProjection_of_expanding C hq]
  abel

theorem elimination_inv_apply {x : E} (hx : IsUnit (elimination C x)) (y : E) :
    Ring.inverse (elimination C x) (elimination C x y) = y := by
  change (Ring.inverse (elimination C x) * elimination C x) y = y
  rw [Ring.inverse_mul_cancel _ hx]
  rfl

theorem elimination_unit {x : E} (hx : IsUnit (elimination C x)) :
    ∀ᶠ y in 𝓝 x, IsUnit (elimination C y) :=
  (continuous_elimination C).continuousAt.tendsto (Units.nhds hx.unit)

theorem continuousAt_elimination_inv {x : E} (hx : IsUnit (elimination C x)) :
    ContinuousAt (fun y ↦ Ring.inverse (elimination C y)) x := by
  have hi : ContinuousAt Ring.inverse (elimination C x) := NormedRing.inverse_continuousAt hx.unit
  exact hi.comp (continuous_elimination C).continuousAt

theorem continuousAt_positiveFactor {x : E} (hx : IsUnit (elimination C x)) :
    ContinuousAt (positiveFactor C) x :=
  (continuousAt_elimination_inv C hx).clm_apply continuousAt_const

theorem eventually_unit_elimination :
    ∀ᶠ x in 𝓝 (1 : E), IsUnit (elimination C x) ∧ IsUnit (positiveFactor C x) := by
  have h : IsUnit (elimination C 1) := by rw [elimination_one]; exact isUnit_one
  refine (elimination_unit C h).and ?_
  refine (continuousAt_positiveFactor C h).tendsto.eventually (p := IsUnit) ?_
  rw [positiveFactor_one]
  exact Units.nhds (1 : Eˣ)

/-- If only the positive part converges, the expanding factor still has a limit. -/
theorem tendsto_expanding_factor {x : E} (hx : IsUnit (elimination C x))
    {a : ℕ → E} (ha : Tendsto a atTop (𝓝 x)) {q : ℕ → Eˣ}
    (hq : ∀ n, q n ∈ contractingSubgroup s⁻¹)
    (ht : Tendsto (fun n ↦ positiveProjection C (a n * (q n : E))) atTop (𝓝 0)) :
    Tendsto (fun n ↦ (q n : E)) atTop (𝓝 (positiveFactor C x)) := by
  have hi := (continuousAt_elimination_inv C hx).tendsto.comp ha
  have he := ht.const_add 1
  rw [add_zero] at he
  have hcont : Continuous (fun p : (E →L[ℝ] E) × E ↦ p.1 p.2) :=
    continuous_fst.clm_apply continuous_snd
  refine (hcont.continuousAt.tendsto.comp (hi.prodMk_nhds he)).congr' ?_
  filter_upwards [ha.eventually (elimination_unit C hx)] with n hn
  simp only [Function.comp_apply]
  rw [← elimination_expanding C _ (hq n), elimination_inv_apply C hn]

/-- The positive coordinates of `x` can be eliminated by an element of `P`. -/
def HasNonpositiveFactor (P : Subgroup Eˣ) (x : E) : Prop :=
  ∃ q ∈ P, x * (q : E) ∈ nonpositive C

theorem positiveFactor_eq_of_mem {x : E} (hx : IsUnit (elimination C x))
    {q : Eˣ} (hq : q ∈ contractingSubgroup s⁻¹) (hm : x * (q : E) ∈ nonpositive C) :
    positiveFactor C x = (q : E) := by
  have he := elimination_expanding C x hq
  rw [(positiveProjection_eq_zero C).mpr hm, add_zero] at he
  rw [positiveFactor, ← he, elimination_inv_apply C hx]

/-- Near one, the limit of approximate factorizations is a factorization. -/
theorem hasNonpositiveFactor_of_tendsto (hc : IsClosed (P : Set Eˣ))
    (hp : P ≤ contractingSubgroup s⁻¹) {x : E}
    (hx : IsUnit (elimination C x)) (hf : IsUnit (positiveFactor C x))
    {a : ℕ → E} (ha : Tendsto a atTop (𝓝 x)) {q : ℕ → Eˣ} (hq : ∀ n, q n ∈ P)
    (ht : Tendsto (fun n ↦ positiveProjection C (a n * (q n : E))) atTop (𝓝 0)) :
    HasNonpositiveFactor C P x := by
  have h := tendsto_expanding_factor C hx ha (fun n ↦ hp (hq n)) ht
  have hq' : Tendsto q atTop (𝓝 hf.unit) :=
    Units.isOpenEmbedding_val.isEmbedding.tendsto_nhds_iff.mpr h
  refine ⟨hf.unit, hc.mem_of_tendsto hq' (Eventually.of_forall hq), ?_⟩
  rw [← positiveProjection_eq_zero]
  exact tendsto_nhds_unique ((positiveProjection C).continuous.continuousAt.tendsto.comp
    (ha.mul h)) ht

end Ratner.Opposite
