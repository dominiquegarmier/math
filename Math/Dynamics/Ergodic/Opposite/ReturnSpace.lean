module

public import Math.Dynamics.Ergodic.Opposite.DetWeights

/-!
# Recurrence of subspaces under a split action

Assume that every convergent sequence of vectors in the iterated
subspaces has its limit in the original subspace. Under a positive
diagonal action this forces invariance. Normalize by the largest
active scale, pass to the limit and subtract the top weight.
-/

@[expose] public section

open Set Filter Ratner.LeafEntropy
open scoped Topology

namespace Ratner.Opposite

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {D : Submodule ℝ E} {F : Module.End ℝ E}

/-- A limit of vectors in the successive images must lie in the initial subspace. -/
def ReturnsToSpace (F : Module.End ℝ E) (D : Submodule ℝ E) : Prop :=
  ∀ (f : ℕ → E) (x : E), (∀ n : ℕ, f n ∈ D.map (F ^ n)) →
    Tendsto f atTop (𝓝 x) → x ∈ D

variable {ι : Type*} [Fintype ι] (C : DiagonalAction F ι)

private theorem top_weight_mem (h : ReturnsToSpace F D) {x : E} (hx : x ∈ D)
    {a : ℝ} (ha : 0 < a) (hmax : ∀ i, a < C.scale i → C.e x i = 0) :
    C.e.symm (fun i ↦ if C.scale i = a then C.e x i else 0) ∈ D := by
  let f : ℕ → E := fun n ↦ (a ^ n)⁻¹ • (F ^ n) x
  refine h f _ (fun n ↦ (D.map (F ^ n)).smul_mem _ ⟨x, hx, rfl⟩) ?_
  apply C.e.toHomeomorph.isEmbedding.tendsto_nhds_iff.mpr
  change Tendsto (fun n ↦ C.e (f n)) atTop (𝓝 (C.e (C.e.symm _)))
  rw [C.e.apply_symm_apply, tendsto_pi_nhds]
  intro i
  have he (n : ℕ) : C.e (f n) i = (C.scale i / a) ^ n * C.e x i := by
    simp only [f, map_smul, Pi.smul_apply, smul_eq_mul, FunLike.coe_pow_eq_iterate,
      C.iterate, div_eq_mul_inv]
    ring
  simp_rw [he]
  rcases lt_trichotomy (C.scale i) a with hi | hi | hi
  · simpa only [ite_eq_right hi.ne, zero_mul] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (div_pos (C.positive i) ha).le
        ((div_lt_one ha).mpr hi)).mul_const (C.e x i)
  · simp [hi, ha.ne']
  · simp [hmax i hi]

include C in
/-- A recurrent subspace of a split action is invariant. -/
theorem ReturnsToSpace.invariant_diagonal (h : ReturnsToSpace F D) :
    ∀ x ∈ D, F x ∈ D := by
  classical
  suffices ∀ S : Finset ι, ∀ x ∈ D, (∀ i ∉ S, C.e x i = 0) → F x ∈ D from
    fun x hx ↦ this Finset.univ x hx (by simp)
  intro S
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    intro x hx hS
    by_cases hs : S.Nonempty
    · obtain ⟨j, hj, hm⟩ := Finset.exists_max_image S C.scale hs
      let y := C.e.symm (fun i ↦ if C.scale i = C.scale j then C.e x i else 0)
      have hy : y ∈ D := top_weight_mem C h hx (C.positive j) fun i hi ↦
        hS i (fun h' ↦ hi.not_ge (hm i h'))
      have he : F y = C.scale j • y := by
        apply apply_weight C
        intro i hi
        simp [y, hi]
      have hd : F (x - y) ∈ D := by
        apply ih (S.erase j) (Finset.erase_ssubset hj) (x - y) (D.sub_mem hx hy)
        intro i hi
        by_cases hij : i = j
        · subst i
          simp [y]
        · have hz := hS i (fun hv ↦ hi (Finset.mem_erase.mpr ⟨hij, hv⟩))
          simp [y, hz]
      have hf : F y ∈ D := he.symm ▸ D.smul_mem _ hy
      simpa only [map_sub, sub_add_cancel] using D.add_mem hd hf
    · have hz : x = 0 := by
        apply C.e.injective
        rw [map_zero]
        ext i
        exact hS i (fun hi ↦ hs ⟨i, hi⟩)
      simp [hz]

end Ratner.Opposite
