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

include hc hn hp hj hg

theorem CompactTest.factor {p : Eˣ} (h : CompactTest P s j g p) (hpp : p ∈ P)
    (he : IsUnit (elimination C ((p * w * p⁻¹ : Eˣ) : E)))
    (hf : IsUnit (positiveFactor C ((p * w * p⁻¹ : Eˣ) : E))) :
    HasNonpositiveFactor C P ((p * w : Eˣ) : E) := by
  have := FiniteDimensional.completeSpace ℝ E
  have : FirstCountableTopology Eˣ := Units.isOpenEmbedding_val.isEmbedding.firstCountableTopology
  obtain ⟨φ, q, a, hφ, hq, ht⟩ := h.subseq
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
theorem eventually_factor_of_small_tests
    (h : ∀ᶠ q in 𝓝 (1 : Eˣ), q ∈ P → CompactTest P s j g q)
    (hw : w ∈ contractingSubgroup s) (p : Eˣ) (hpp : p ∈ P) :
    ∀ᶠ m : ℕ in atTop, ∀ᶠ r in 𝓝 (1 : Eˣ), r ∈ P →
      HasNonpositiveFactor C P ((r * (p * (s ^ m * w * (s ^ m)⁻¹)) : Eˣ) : E) := by
  let f (z : Eˣ × Eˣ) := (((z.2 * p) * z.1 * (z.2 * p)⁻¹ : Eˣ) : E)
  have ht : Tendsto f (𝓝 ((1 : Eˣ), (1 : Eˣ))) (𝓝 1) := by
    have hcont : Continuous f := by unfold f; fun_prop
    simpa only [f, one_mul, mul_one, mul_inv_cancel, Units.val_one] using hcont.tendsto (1, 1)
  rw [nhds_prod_eq] at ht
  have ht' : Tendsto (fun m : ℕ ↦ (s ^ m)⁻¹ * p * s ^ m) atTop (𝓝 1) := by
    simpa only [inv_pow, inv_inv] using (mem_contractingSubgroup_iff _ p).mp (hp hpp)
  obtain ⟨U, hu, hh, htest⟩ := mem_nhds_iff.mp h
  filter_upwards [((mem_contractingSubgroup_iff s w).mp hw).eventually
    (ht.eventually (eventually_unit_elimination C)).curry,
    ht'.eventually (eventually_mem_set.mpr (hh.mem_nhds htest))] with m hm hup
  have hv : ∀ᶠ r in 𝓝 (1 : Eˣ), (s ^ m)⁻¹ * (r * p) * s ^ m ∈ U := by
    have hcont : Continuous fun r ↦ (s ^ m)⁻¹ * (r * p) * s ^ m := by fun_prop
    exact hcont.continuousAt (hh.mem_nhds (by simpa only [one_mul] using hup))
  filter_upwards [hm, hv] with r hr hur hrp
  have test : CompactTest P s j g ((s ^ m)⁻¹ * (r * p) * s ^ m) :=
    hu hur ((Subgroup.mem_normalizer_iff''.mp (pow_mem hn m) _).mp (P.mul_mem hrp hpp))
  have hg' : Tendsto (fun n ↦ (s ^ j n)⁻¹ * (s ^ m * g n * (s ^ m)⁻¹) * s ^ j n)
      atTop (𝓝 (s ^ m * w * (s ^ m)⁻¹)) := by
    refine ((hg.const_mul (s ^ m)).mul_const (s ^ m)⁻¹).congr' ?_
    exact Eventually.of_forall fun n ↦ by group
  rw [← mul_assoc]
  exact CompactTest.factor C hc hn hp hj hg' (test.conj hn) (P.mul_mem hrp hpp) hr.1 hr.2

theorem CompactTests.eventually_factor (h : CompactTests P s j g)
    (hw : w ∈ contractingSubgroup s) (p : Eˣ) (hpp : p ∈ P) :
    ∀ᶠ m : ℕ in atTop, ∀ᶠ r in 𝓝 (1 : Eˣ), r ∈ P →
      HasNonpositiveFactor C P ((r * (p * (s ^ m * w * (s ^ m)⁻¹)) : Eˣ) : E) :=
  eventually_factor_of_small_tests C hc hn hp hj hg (Eventually.of_forall h) hw p hpp

end Ratner.Opposite
