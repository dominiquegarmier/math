module

public import Math.Dynamics.Ergodic.Opposite.SharedVisits
public import Math.Dynamics.Ergodic.Opposite.Escape

/-!
# The contracting orbit condition of MT94, §8.4

Two points on a contracting orbit approach each other under the split
element. At simultaneous visits to a test set, rescaling their displacement
recovers the original group element exactly. Compact returns modulo the
expanding group therefore imply the orbit condition for the entropy theorem.
-/

@[expose] public section

open Set Filter MeasureTheory MulAction Ratner.LeafEntropy
open scoped ENNReal Topology

namespace Ratner.Opposite

variable {G X : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MulAction G X] {s w : G} {P : Subgroup G}

/-- Return sequences with a contracting limit pass all compact tests. -/
def ControlledReturns (P : Subgroup G) (s : G) (M : Set X) : Prop :=
  ∀ (j : ℕ → ℕ) (g : ℕ → G) (w : G), Tendsto j atTop atTop → Tendsto g atTop (𝓝 1) →
    Tendsto (fun n ↦ (s ^ j n)⁻¹ * g n * s ^ j n) atTop (𝓝 w) →
    w ∈ contractingSubgroup s → (∀ n, ∃ x ∈ M, g n • x ∈ M) → CompactTests P s j g

variable {E : Type*} [NormedRing E] [NormedAlgebra ℝ E] [FiniteDimensional ℝ E]
  {ι : Type*} [Fintype ι] {ρ : G →* Eˣ}
  (C : DiagonalAction (conjLinear (ρ s)) ι) (hρ : Topology.IsClosedEmbedding ρ)
  (hc : IsClosed (P : Set G)) (hn : s ∈ Subgroup.normalizer (P : Set G))
  (hp : P ≤ contractingSubgroup s⁻¹)

include C hρ hc hn hp

/-- Simultaneous visits force a contracting displacement into the opposite subgroup. -/
theorem mem_restrictedGroup_of_shared_visits {M : Set X} (hm : ControlledReturns P s M)
    {x : X} (hw : w ∈ contractingSubgroup s)
    (h : ∃ᶠ n : ℕ in atTop, s ^ n • x ∈ M ∧ s ^ n • (w • x) ∈ M) :
    w ∈ restrictedGroup C P := by
  obtain ⟨j, hj, hmem⟩ := extraction_of_frequently_atTop h
  let g (n : ℕ) := s ^ j n * w * (s ^ j n)⁻¹
  have hg : Tendsto g atTop (𝓝 1) := ((mem_contractingSubgroup_iff s w).mp hw).comp
    hj.tendsto_atTop
  have hr : Tendsto (fun n ↦ (s ^ j n)⁻¹ * g n * s ^ j n) atTop (𝓝 w) := by
    simpa [g, mul_assoc] using (tendsto_const_nhds (x := w) (f := (atTop : Filter ℕ)))
  refine CompactTests.mem_restrictedGroup C hρ hc hn hp hj.tendsto_atTop hr hw
    (hm j g w hj.tendsto_atTop hg hr hw ?_)
  intro n
  refine ⟨_, (hmem n).1, ?_⟩
  simpa only [g, mul_smul, inv_smul_smul] using (hmem n).2

variable [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]

/-- Large sets with controlled returns give a single conull set for all contracting leaves. -/
theorem exists_conull_contracting_orbits (hs : MeasurePreserving (s • ·) μ μ)
    (h : ∀ ε : ℝ≥0∞, 0 < ε → ∃ M : Set X, MeasurableSet M ∧ μ Mᶜ ≤ ε ∧
      ControlledReturns P s M) :
    ∃ Z : Set X, (∀ᵐ x ∂μ, x ∈ Z) ∧ ∀ x ∈ Z, ∀ y ∈ Z,
      y ∈ orbit (contractingSubgroup s) x → y ∈ orbit (restrictedGroup C P) x := by
  have hpos : 0 < (2 : ℝ≥0∞)⁻¹ := ENNReal.inv_pos.mpr (by norm_num)
  choose M hm ha hb using fun k : ℕ ↦ h ((2 : ℝ≥0∞)⁻¹ ^ k)
    (pos_iff_ne_zero.mpr (pow_ne_zero k hpos.ne'))
  have ht : (∑' k, μ (M k)ᶜ) ≠ ∞ := by
    refine ne_of_lt ((tsum_le_tsum (g := fun k : ℕ ↦ (2 : ℝ≥0∞)⁻¹ ^ k) ha).trans_lt ?_)
    rw [ENNReal.tsum_geometric]
    exact ENNReal.inv_lt_top.mpr (tsub_pos_of_lt (by norm_num))
  obtain ⟨Z, hZ, hz⟩ := exists_conull_shared_visits hs hm ht
  refine ⟨Z, hZ, ?_⟩
  rintro x hx _ hy ⟨w, rfl⟩
  obtain ⟨k, hk⟩ := (hz x hx _ hy).exists
  simp only [smul_iterate] at hk
  have hw := mem_restrictedGroup_of_shared_visits C hρ hc hn hp (hb k) w.property hk
  exact ⟨⟨w, hw⟩, rfl⟩

end Ratner.Opposite
