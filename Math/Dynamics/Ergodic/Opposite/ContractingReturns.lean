module

public import Math.Dynamics.Ergodic.Opposite.SharedVisits
public import Math.Dynamics.Ergodic.Opposite.RestrictionGL

/-!
# The contracting orbit condition of MT94, §8.4

Two points on a contracting orbit approach each other under the split
element. At simultaneous visits to a test set, rescaling their displacement
recovers the original group element exactly. Compact returns modulo the
expanding group therefore imply the orbit condition for the entropy theorem.
-/

public section

open Set Filter MeasureTheory MulAction Ratner.LeafEntropy
open scoped ENNReal Topology

namespace Ratner.Opposite

variable {G X : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MulAction G X] {s w : G} {P : Subgroup G}

variable {E : Type*} [NormedRing E] [NormedAlgebra ℝ E] [FiniteDimensional ℝ E]
  {ι : Type*} [Fintype ι] {ρ : G →* Eˣ}
  (C : DiagonalAction (conjLinear (ρ s)) ι)

/-- Simultaneous visits force a contracting displacement into the opposite subgroup. -/
theorem mem_restrictedGroup_of_shared_visits {M : Set X}
    (hm : ∀ {g : ℕ → G} {j : ℕ → ℕ} {w : G}, Tendsto g atTop (𝓝 1) → Tendsto j atTop atTop →
      Tendsto (fun i ↦ (s ^ j i)⁻¹ * g i * s ^ j i) atTop (𝓝 w) →
      w ∈ contractingSubgroup s → (∀ i, ∃ x ∈ M, g i • x ∈ M) → w ∈ restrictedGroup C P)
    {x : X} (hw : w ∈ contractingSubgroup s)
    (h : ∃ᶠ n : ℕ in atTop, s ^ n • x ∈ M ∧ s ^ n • (w • x) ∈ M) :
    w ∈ restrictedGroup C P := by
  obtain ⟨j, hj, hmem⟩ := extraction_of_frequently_atTop h
  let g (n : ℕ) := s ^ j n * w * (s ^ j n)⁻¹
  have hg : Tendsto g atTop (𝓝 1) := ((mem_contractingSubgroup_iff s w).mp hw).comp
    hj.tendsto_atTop
  have hr : Tendsto (fun n ↦ (s ^ j n)⁻¹ * g n * s ^ j n) atTop (𝓝 w) := by
    simpa [g, mul_assoc] using (tendsto_const_nhds (x := w) (f := (atTop : Filter ℕ)))
  refine hm hg hj.tendsto_atTop hr hw ?_
  intro n
  refine ⟨_, (hmem n).1, ?_⟩
  simpa only [g, mul_smul, inv_smul_smul] using (hmem n).2

variable [TopologicalSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
  {μ : Measure X} [IsFiniteMeasure μ]

/-- Large test sets give a conull set for all contracting leaves. -/
theorem exists_conull_orbits_of_returns (hs : MeasurePreserving (s • ·) μ μ)
    (h : ∀ ε : ℝ≥0∞, 0 < ε → ∃ Q : Set X, IsCompact Q ∧ μ Qᶜ < ε ∧
      ∀ {g : ℕ → G} {j : ℕ → ℕ} {w : G}, Tendsto g atTop (𝓝 1) → Tendsto j atTop atTop →
        Tendsto (fun i ↦ (s ^ j i)⁻¹ * g i * s ^ j i) atTop (𝓝 w) →
        w ∈ contractingSubgroup s → (∀ i, ∃ x ∈ Q, g i • x ∈ Q) → w ∈ restrictedGroup C P) :
    ∃ Z : Set X, (∀ᵐ x ∂μ, x ∈ Z) ∧ ∀ x ∈ Z, ∀ y ∈ Z,
      y ∈ orbit (contractingSubgroup s) x → y ∈ orbit (restrictedGroup C P) x := by
  have hpos : 0 < (2 : ℝ≥0∞)⁻¹ := ENNReal.inv_pos.mpr (by norm_num)
  choose M hm ha hb using fun k : ℕ ↦ h ((2 : ℝ≥0∞)⁻¹ ^ k)
    (pos_iff_ne_zero.mpr (pow_ne_zero k hpos.ne'))
  have ht : (∑' k, μ (M k)ᶜ) ≠ ∞ := by
    refine ne_of_lt ((tsum_le_tsum (g := fun k : ℕ ↦ (2 : ℝ≥0∞)⁻¹ ^ k)
      (fun k ↦ (ha k).le)).trans_lt ?_)
    rw [ENNReal.tsum_geometric]
    exact ENNReal.inv_lt_top.mpr (tsub_pos_of_lt (by norm_num))
  obtain ⟨Z, hZ, hz⟩ := exists_conull_shared_visits hs
    (fun k ↦ (hm k).measurableSet) ht
  refine ⟨Z, hZ, ?_⟩
  rintro x hx _ hy ⟨w, rfl⟩
  obtain ⟨k, hk⟩ := (hz x hx _ hy).exists
  simp only [smul_iterate] at hk
  have hw := mem_restrictedGroup_of_shared_visits C (hb k) w.property hk
  exact ⟨⟨w, hw⟩, rfl⟩

end Ratner.Opposite
