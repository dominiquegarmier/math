module

public import Math.Dynamics.Ergodic.Opposite.PolynomialDiagonal
public import Math.Dynamics.Ergodic.LeafEntropy.ContractingGroup

/-!
# Polynomial tests along conjugation orbits

Bounded degree is preserved under conjugation. A polynomial test
whose values converge along backward conjugation takes its identity
value at every such point in the forward contraction group.
-/

@[expose] public section

open Set Filter Matrix Ratner.LeafEntropy
open scoped Topology

namespace Ratner.Opposite

variable {G ι : Type*} [Group G] [Fintype ι] [DecidableEq ι]
  {ρ : G →* GeneralLinearGroup ι ℝ} {d : ℕ} {f : G → ℝ} {s : G}

/-- Points at which a test converges under backward conjugation. -/
def backwardLimits (s : G) (f : G → ℝ) : Set G :=
  {x | ∃ a, Tendsto (fun n : ℕ ↦ f ((s ^ n)⁻¹ * x * s ^ n)) atTop (𝓝 a)}

theorem boundedPolynomial_conj (hf : BoundedPolynomial (matrixCoordinates ρ) d f) (a : G) :
    BoundedPolynomial (matrixCoordinates ρ) d (fun x ↦ f (a⁻¹ * x * a)) :=
  (hf.rightTranslate a).leftTranslate a⁻¹

/-- The backward limit condition is algebraic. -/
theorem algebraicSet_backwardLimits (hf : BoundedPolynomial (matrixCoordinates ρ) d f) (s : G) :
    AlgebraicSet (matrixCoordinates ρ) (backwardLimits s f) :=
  algebraicSet_of_convergence fun n ↦ boundedPolynomial_conj hf (s ^ n)

/-- Backward convergence and forward contraction force the identity value. -/
theorem eq_one_value_of_backwardLimits [TopologicalSpace G] [IsTopologicalGroup G]
    (hρ : Continuous ρ) (hf : BoundedPolynomial (matrixCoordinates ρ) d f)
    {w : G} (hw : w ∈ contractingSubgroup s) (hl : w ∈ backwardLimits s f) :
    f w = f 1 := by
  let u (n : ℕ) := s ^ n * w * (s ^ n)⁻¹
  let F (m : ℕ) (x : G) := f ((s ^ m)⁻¹ * x * s ^ m)
  have hu : Tendsto u atTop (𝓝 1) := (mem_contractingSubgroup_iff s w).mp hw
  have he (m : ℕ) : BoundedPolynomial (matrixCoordinates ρ) d (F m) :=
    boundedPolynomial_conj hf _
  have hm (m : ℕ) : BoundedPolynomial (matrixCoordinates ρ ∘ u) d (fun n ↦ F m (u n)) :=
    (he m).comp u fun i ↦ BoundedPolynomial.coord (c := matrixCoordinates ρ ∘ u) i
  have hr (m : ℕ) : Tendsto (fun n ↦ F m (u n)) atTop (𝓝 (f 1)) := by
    obtain ⟨p, _, hp⟩ := (he m).exists_polynomial
    have hcont : Continuous (F m) :=
      ((MvPolynomial.continuous_eval p).comp (continuous_matrixCoordinates hρ)).congr
        fun x ↦ (hp x).symm
    have hh : F m 1 = f 1 := by simp [F]
    rw [← hh]
    exact hcont.continuousAt.tendsto.comp hu
  have ht (n : ℕ) : ∃ b, Tendsto (fun m ↦ F m (u n)) atTop (𝓝 b) := by
    obtain ⟨b, hb⟩ := hl
    refine ⟨b, (tendsto_add_atTop_iff_nat n).mp (hb.congr' ?_)⟩
    apply Eventually.of_forall
    intro m
    change f ((s ^ m)⁻¹ * w * s ^ m) = F (m + n) (u n)
    unfold F u
    congr 1
    group
  have h := tendsto_diagonal_of_boundedPolynomial hm
    ((continuous_matrixCoordinates hρ).continuousAt.tendsto.comp hu) hr ht
  have hid (n : ℕ) : F n (u n) = f w := by simp [F, u, mul_assoc]
  simp_rw [hid] at h
  exact sub_eq_zero.mp (tendsto_nhds_unique tendsto_const_nhds h)

end Ratner.Opposite
