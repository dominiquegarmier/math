module

public import Math.Dynamics.Ergodic.Shearing.Symmetries
public import Math.Dynamics.Ergodic.Opposite.Normal
import Mathlib.MeasureTheory.Measure.ContinuousPreimage
import TauCeti.MeasureTheory.Group.AEStabilizer

/-!
# Double cosets of an event stabilizer

The stabilizer of an event up to a null set contains limits of double
cosets of elements that tend to the identity. In particular, it contains
both contraction subgroups of each of its elements.
-/

public section

open Set Filter MeasureTheory MulAction Ratner.LeafEntropy
open scoped Topology symmDiff

namespace Ratner

variable {G X : Type*} [Group G] [TopologicalSpace G]
  [TopologicalSpace X] [R1Space X] [MeasurableSpace X] [BorelSpace X]
  [MulAction G X] [ContinuousSMul G X] {μ : Measure X} [SMulInvariantMeasure G X μ]
  [IsFiniteMeasure μ] [μ.InnerRegularCompactLTTop] {A : Set X}

omit [R1Space X] [IsFiniteMeasure μ] [μ.InnerRegularCompactLTTop] in
private theorem measure_symmDiff_double_coset (hA : MeasurableSet A) {u v : G}
    (hu : u ∈ aestabilizer G μ A) (hv : v ∈ aestabilizer G μ A) (g : G) :
    μ ((((u * g * v) • ·) ⁻¹' A) ∆ A) = μ (((g • ·) ⁻¹' A) ∆ A) := by
  have hpre (x : G) (hx : x ∈ aestabilizer G μ A) : (x • ·) ⁻¹' A =ᵐ[μ] A := by
    rw [preimage_smul]
    exact mem_aestabilizer.mp (Subgroup.inv_mem _ hx)
  have hm := measurePreserving_smul (g * v) μ
  have h := hm.quasiMeasurePreserving.preimage_ae_eq (hpre u hu)
  rw [← (measurePreserving_smul v μ).measure_preimage
    ((hA.preimage (measurePreserving_smul g μ).measurable).symmDiff hA).nullMeasurableSet,
    preimage_symmDiff]
  have he (x y : G) : ((x * y) • ·) ⁻¹' A = (y • ·) ⁻¹' ((x • ·) ⁻¹' A) := by
    ext z
    simp only [mem_preimage, mul_smul]
  rw [mul_assoc, he, ← he g v]
  exact measure_congr (ae_eq_set_symmDiff h (hpre v hv).symm)

private theorem tendsto_symmDiff_preimage (hA : MeasurableSet A) {g : ℕ → G} {b : G}
    (hg : Tendsto g atTop (𝓝 b)) :
    Tendsto (fun i ↦ μ (((g i • ·) ⁻¹' A) ∆ ((b • ·) ⁻¹' A))) atTop (𝓝 0) := by
  let F : C(G, C(X, X)) := (⟨fun p : G × X ↦ p.1 • p.2, continuous_smul⟩ : C(G × X, X)).curry
  exact tendsto_measure_symmDiff_preimage_nhds_zero ((F.continuous.tendsto b).comp hg)
    (.of_forall fun i ↦ measurePreserving_smul (g i) μ) (measurePreserving_smul b μ)
    hA.nullMeasurableSet (measure_ne_top μ A)

/-- A limit of displacements preserves the event when the left and right
corrections preserve it and the original elements tend to the identity. -/
theorem DoubleCosetLimit.mem_aestabilizer {V : Subgroup G} {g : ℕ → G} {b : G}
    (h : DoubleCosetLimit V g b) (hA : MeasurableSet A) (hv : V ≤ aestabilizer G μ A)
    (hg : Tendsto g atTop (𝓝 1)) : b ∈ aestabilizer G μ A := by
  obtain ⟨φ, u, v, hφ, ht⟩ := h
  have h₁ := tendsto_symmDiff_preimage (μ := μ) hA ht
  have h₂ := tendsto_symmDiff_preimage (μ := μ) hA (hg.comp hφ.tendsto_atTop)
  simp only [one_smul, Function.comp_apply, show (fun x : X ↦ x) ⁻¹' A = A from rfl] at h₂
  have hsum := h₁.add h₂
  rw [add_zero] at hsum
  apply (Subgroup.inv_mem_iff _).mp
  rw [MulAction.mem_aestabilizer, ← preimage_smul, ← measure_symmDiff_eq_zero_iff]
  apply nonpos_iff_eq_zero.mp
  apply ge_of_tendsto hsum
  filter_upwards with i
  rw [← measure_symmDiff_double_coset hA (hv (u i).property) (hv (v i).property) (g (φ i)),
    symmDiff_comm _ ((b • ·) ⁻¹' A)]
  exact measure_symmDiff_le _ _ _

/-- The Mautner phenomenon for a single event, in terms of the
closed join of the forward and backward contraction groups. -/
theorem splitKernel_le_aestabilizer [IsTopologicalGroup G] (hA : MeasurableSet A) {s : G}
    (hs : s ∈ aestabilizer G μ A) : Opposite.splitKernel s ≤ aestabilizer G μ A := by
  let P := aestabilizer G μ A
  have h (a : G) (ha : a ∈ P) : contractingSubgroup a ≤ P := by
    intro g hg
    have ht := (mem_contractingSubgroup_iff a g).mp hg
    apply DoubleCosetLimit.mem_aestabilizer _ hA (le_refl P) ht
    let u : ℕ → P := fun n ↦ ⟨a ^ n, P.pow_mem ha n⟩
    refine ⟨id, fun n ↦ (u n)⁻¹, u, strictMono_id, ?_⟩
    simpa [u, mul_assoc] using (tendsto_const_nhds (x := g) (f := atTop (α := ℕ)))
  exact Subgroup.topologicalClosure_minimal _ (sup_le (h s hs) (h s⁻¹ (P.inv_mem hs)))
    (TauCeti.isClosed_aestabilizer hA.nullMeasurableSet)

end Ratner
