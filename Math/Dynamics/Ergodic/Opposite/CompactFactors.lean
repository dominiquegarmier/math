module

public import Math.Dynamics.Ergodic.Opposite.CompactTests

/-!
# Local factorization from compact returns

Let the backward conjugates of displacements converge to `w`.
For each expanding translate `p`, a compact return produces an
approximate factorization of `p w p⁻¹`. The positive coordinates
of the conjugated compact representatives tend to zero. If the limit
is near the identity, elimination gives an exact factorization.
-/

public section

open Set Filter Ratner.LeafEntropy
open scoped Topology

namespace Ratner.Opposite

variable {E : Type*} [NormedRing E] [NormedAlgebra ℝ E] [FiniteDimensional ℝ E]
  {ι : Type*} [Fintype ι] {s : Eˣ} {P : Subgroup Eˣ}
  (C : DiagonalAction (conjLinear s) ι)
  {j : ℕ → ℕ} {g : ℕ → Eˣ} {w : Eˣ} (hc : IsClosed (P : Set Eˣ))
  (hn : s ∈ Subgroup.normalizer (P : Set Eˣ)) (hp : P ≤ contractingSubgroup s⁻¹)
  (hj : Tendsto j atTop atTop)
  (hg : Tendsto (fun n ↦ (s ^ j n)⁻¹ * g n * s ^ j n) atTop (𝓝 w))
  (h : CompactTests P s j g)

include hc hn hp hj hg h

theorem CompactTests.factor {p : Eˣ} (hpp : p ∈ P)
    (he : IsUnit (elimination C ((p * w * p⁻¹ : Eˣ) : E)))
    (hf : IsUnit (positiveFactor C ((p * w * p⁻¹ : Eˣ) : E))) :
    HasNonpositiveFactor C P ((p * w : Eˣ) : E) := by
  have := FiniteDimensional.completeSpace ℝ E
  have : FirstCountableTopology Eˣ := Units.isOpenEmbedding_val.isEmbedding.firstCountableTopology
  obtain ⟨φ, q, a, hφ, hq, ht⟩ := h.subseq hpp
  let r (n : ℕ) := p * ((s ^ j (φ n))⁻¹ * q n * s ^ j (φ n))
  have hr (n : ℕ) : r n ∈ P :=
    P.mul_mem hpp ((Subgroup.mem_normalizer_iff''.mp (pow_mem hn _) _).mp (hq n))
  let v (n : ℕ) := p * ((s ^ j (φ n))⁻¹ * g (φ n) * s ^ j (φ n)) * p⁻¹
  have hv : Tendsto (fun n ↦ (v n : E)) atTop (𝓝 ((p * w * p⁻¹ : Eˣ) : E)) :=
    Units.continuous_val.continuousAt.tendsto.comp
      (((hg.comp hφ.tendsto_atTop).const_mul p).mul_const p⁻¹)
  have hz : Tendsto (fun n ↦ positiveProjection C ((v n : E) * (r n : E))) atTop (𝓝 0) := by
    refine (tendsto_positiveProjection_conj C (hj.comp hφ.tendsto_atTop) ht).congr' ?_
    apply Eventually.of_forall
    intro n
    simp only [Function.comp_apply]
    rw [← Units.val_mul]
    congr 2
    unfold v r
    group
  obtain ⟨t, htp, htm⟩ := hasNonpositiveFactor_of_tendsto C hc hp he hf hv hr hz
  refine ⟨p⁻¹ * t, P.mul_mem (P.inv_mem hpp) htp, ?_⟩
  rw [← Units.val_mul, ← mul_assoc, Units.val_mul _ t]
  exact htm

/-- Once `w` is contracted, a neighborhood of each translate admits factorizations. -/
theorem CompactTests.eventually_factor (hw : w ∈ contractingSubgroup s) (p : Eˣ) (hpp : p ∈ P) :
    ∀ᶠ m : ℕ in atTop, ∀ᶠ r in 𝓝 (1 : Eˣ), r ∈ P →
      HasNonpositiveFactor C P ((r * (p * (s ^ m * w * (s ^ m)⁻¹)) : Eˣ) : E) := by
  let f (z : Eˣ × Eˣ) := (((z.2 * p) * z.1 * (z.2 * p)⁻¹ : Eˣ) : E)
  have ht : Tendsto f (𝓝 ((1 : Eˣ), (1 : Eˣ))) (𝓝 1) := by
    have hcont : Continuous f := by unfold f; fun_prop
    simpa only [f, one_mul, mul_one, mul_inv_cancel, Units.val_one] using hcont.tendsto (1, 1)
  rw [nhds_prod_eq] at ht
  filter_upwards [((mem_contractingSubgroup_iff s w).mp hw).eventually
    (ht.eventually (eventually_unit_elimination C)).curry] with m hm
  filter_upwards [hm] with r hr hrp
  have hg' : Tendsto (fun n ↦ (s ^ j n)⁻¹ * (s ^ m * g n * (s ^ m)⁻¹) * s ^ j n)
      atTop (𝓝 (s ^ m * w * (s ^ m)⁻¹)) := by
    refine ((hg.const_mul (s ^ m)).mul_const (s ^ m)⁻¹).congr' ?_
    exact Eventually.of_forall fun n ↦ by group
  rw [← mul_assoc]
  exact CompactTests.factor C hc hn hp hj hg' (h.conj hn m) (P.mul_mem hrp hpp) hr.1 hr.2

end Ratner.Opposite
