module

public import Math.Dynamics.Ergodic.LeafEntropy.FullStable

/-!
# Total entropy from coordinates on one return box

A bump selects a recurrent box. Local coordinates give the precision
needed between returns, and stable translations preserve the itinerary
near almost every point. This gives one increasing subordinate partition
of full entropy. No finite generator is assumed.
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace Ratner.LeafEntropy

/-- The itinerary and the countable code for the normalized leaf law. -/
abbrev StableLabel := (ℕ → ℕ) × (Finset ℕ → ℝ≥0∞)

variable {X V G ι : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X] [StandardBorelSpace X] [Nonempty X]
  [Group V] [TopologicalSpace V] [IsTopologicalGroup V] [LocallyCompactSpace V]
  [SecondCountableTopology V] [MeasurableSpace V] [BorelSpace V]
  [MulAction V X] [ContinuousSMul V X] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [MulAction G X] [ContinuousSMul G X]
  {μ : Measure X} [IsProbabilityMeasure μ] {A : ExpandingAction μ V} (F : FullStableAction A G)
  [Finite ι] {L : LocalBox G X} {a : ℝ} {q : ℕ} {f : ι → X → ℝ} {u : X → ℝ}

/-- The return-box criterion for an increasing subordinate partition
of full entropy. The last condition controls the displacement of points
whose local coordinates differ by less than the mesh at depth `k`. -/
theorem FullStableAction.exists_subordinate_of_coordinates (hT : Ergodic A.T.symm μ)
    (hq : 1 < q) (ha : 0 < a) (ha1 : a < 1)
    (hconv : ∀ g : G, (∀ n : ℕ, F.D^[n] g ∈ L.U) →
      ∃ c, Tendsto (fun n ↦ F.D^[n] g) atTop (𝓝 c))
    (hum : Measurable u) (hu : ∀ x, u x ∈ Icc (0 : ℝ) 1)
    (hureg : StableCoordinateOn A a univ u) (hpos : μ {x | u x = 1} ≠ 0)
    (hsub : {x | 0 < u x} ⊆ L.domain)
    (hm : ∀ i, Measurable (f i)) (hf : ∀ i x, f i x ∈ Icc (0 : ℝ) 1)
    (hreg : ∀ i, StableCoordinateOn A a L.domain (f i))
    (hmesh : ∀ x ∈ L.domain, ∀ y ∈ L.domain, ∀ k : ℕ,
      (∀ i, |f i y - f i x| < ((q : ℝ) ^ k)⁻¹) →
      ∀ j < k, F.D^[j] (L.lift y / L.lift x) ∈ L.U) :
    ∃ η : SubordinatePartition μ V StableLabel, η.Increasing A.T ∧
      conditionalLabelEntropy μ (η.label ∘ A.T) η.label = TauCeti.measureEntropy μ A.T.symm := by
  obtain ⟨B, hB, hp, hBsub, hstay⟩ := exists_stable_return_box A ha ha1 hum hu hureg hpos
  have hBL := hBsub.trans hsub
  have hregB (i : ι) : StableCoordinateOn A a B (f i) := by
    intro ε hε
    filter_upwards [hreg i ε hε] with v hv
    exact fun j x hx hy ↦ hv j x (hBL hx) (hBL hy)
  obtain ⟨p, hpm, hfin, hclose, hleaf⟩ := exists_return_observation A hT hq ha ha1
    hB hp hstay hm hf hregB
  obtain ⟨e, he⟩ := Countable.exists_injective_nat (MeshLabel q ι)
  have := discreteMeasurableSpace_meshLabel q ι
  have hem := (measurable_of_countable e).comp hpm
  have hef : TauCeti.countablePartitionEntropy μ (e ∘ p) ≠ ∞ := by
    rw [TauCeti.countablePartitionEntropy_comp_of_injective p he]
    exact hfin
  apply F.exists_subordinate_of_tracking hT hB hp hBL hconv hem hef
  · intro x y h hx
    obtain ⟨hxy, hnear⟩ := hclose x y (he h)
    exact ⟨hxy.mpr hx, hmesh x (hBL hx) y (hBL (hxy.mpr hx)) _ (hnear hx)⟩
  · filter_upwards [hleaf] with x hx
    apply Filter.mem_of_superset hx
    intro v hv
    change futureLabel A.T.symm p (v • x) = futureLabel A.T.symm p x at hv
    exact funext fun j ↦ congrArg e (congrFun hv j)

end Ratner.LeafEntropy
