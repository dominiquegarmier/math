module

public import Math.Dynamics.Ergodic.LeafEntropy.Bridge

/-!
# Approximating entropy by finite observations

The first `n` bits of a measurable injection into Cantor space give
finite observations. Their atoms decrease to the exact observed atom.
Fatou's lemma transfers any common upper bound to the full entropy.
-/

public section

open MeasureTheory MeasurableSpace Set Filter
open scoped ENNReal Topology

namespace Ratner.LeafEntropy

variable {X Y Z : Type*} [MeasurableSpace X] [StandardBorelSpace X] [Nonempty X]
  [MeasurableSpace Y] [MeasurableSpace Z] [StandardBorelSpace Z]
  {μ : Measure X} [IsFiniteMeasure μ] {a : X → Y} {b : X → Z}

/-- The information tends to infinity if the atom mass tends to zero. -/
theorem tendsto_atomInformation {p : ℕ → ℝ≥0∞} {q : ℝ≥0∞}
    (h : Tendsto p atTop (𝓝 q)) (hp : ∀ n, p n ≠ ∞) (hq : q ≠ ∞) :
    Tendsto (fun n ↦ atomInformation (p n)) atTop (𝓝 (atomInformation q)) := by
  have ht := (TauCeti.continuous_atomInformation_ofReal.tendsto q.toReal).comp
    ((ENNReal.tendsto_toReal hq).comp h)
  simpa only [Function.comp_def, ENNReal.ofReal_toReal hq, ENNReal.ofReal_toReal (hp _),
    atomInformation_eq_tauCeti] using ht

/-- To bound a conditional entropy it suffices to bound the entropy
of every finite observation of the target label. -/
theorem conditionalLabelEntropy_le_of_finite (hb : Measurable b) (ha : Measurable a)
    {c : ℝ≥0∞}
    (h : ∀ (n : ℕ) (p : Z → Fin n → Bool), Measurable p →
      conditionalLabelEntropy μ (p ∘ b) a ≤ c) :
    conditionalLabelEntropy μ b a ≤ c := by
  let p (n : ℕ) (z : Z) (i : Fin n) := mapNatBool Z z i
  have hp (n : ℕ) : Measurable (p n) := measurable_pi_iff.mpr fun i ↦
    (measurable_pi_apply (i : ℕ)).comp (measurable_mapNatBool Z)
  let f (n : ℕ) (x : X) := atomInformation (conditionalMass μ (p n ∘ b) a x)
  have hf (n : ℕ) : Measurable (f n) :=
    measurable_atomInformation.comp (measurable_conditionalMass ((hp n).comp hb) ha)
  have ht (x : X) : Tendsto (fun n ↦ f n x) atTop
      (𝓝 (atomInformation (conditionalMass μ b a x))) := by
    let s (n : ℕ) := atom (p n ∘ b) x
    have hm : Antitone s := by
      intro i j hij y hy
      apply funext
      intro k
      exact congrFun (mem_atom.mp hy) ⟨k, k.isLt.trans_le hij⟩
    have he : ⋂ n, s n = atom b x := by
      ext y
      rw [mem_iInter, mem_atom]
      constructor
      · intro hy
        apply injective_mapNatBool Z
        exact funext fun k ↦ congrFun (mem_atom.mp (hy (k + 1))) ⟨k, Nat.lt_succ_self k⟩
      · intro hy n
        exact congrArg (p n) hy
    apply tendsto_atomInformation _ (fun _ ↦ measure_ne_top _ _) (measure_ne_top _ _)
    rw [← he]
    exact tendsto_measure_iInter_atTop
      (fun n ↦ (measurableSet_atom ((hp n).comp hb) x).nullMeasurableSet)
      hm ⟨0, measure_ne_top _ _⟩
  calc
    _ = ∫⁻ x, liminf (fun n ↦ f n x) atTop ∂μ :=
      lintegral_congr fun x ↦ (ht x).liminf_eq.symm
    _ ≤ liminf (fun n ↦ ∫⁻ x, f n x ∂μ) atTop := lintegral_liminf_le hf
    _ ≤ c := liminf_le_of_frequently_le <|
      (Eventually.of_forall fun n ↦ h n (p n) (hp n)).frequently

end Ratner.LeafEntropy
