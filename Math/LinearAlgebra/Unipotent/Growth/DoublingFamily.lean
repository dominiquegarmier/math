module

public import Math.LinearAlgebra.Unipotent.Growth
public import Math.MeasureTheory.Doubling.Covering

/-!
# Doubling families in a unipotent group

The powers of a compact symmetric identity neighborhood satisfy the
assumptions of the maximal inequality.
-/

public section

open MeasureTheory Set Topology
open scoped Pointwise

namespace Ratner

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {G : Type*} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {ρ : G →* Matrix.GeneralLinearGroup ι ℝ}
  {U : Subgroup G} [ConnectedSpace U] [MeasurableSpace U] [BorelSpace U]
  (hρ : IsClosedEmbedding ρ) (hU : IsClosed (U : Set G))
  (hn : ∀ u ∈ U, IsNilpotent ((ρ u).val - 1))

include hρ hU hn

/-- The powers of a compact symmetric neighborhood in a closed connected
unipotent subgroup form a doubling family. -/
theorem exists_doublingFamily_pow_of_unipotent (m : Measure U) [m.IsHaarMeasure]
    {B : Set U} (hB : IsCompact B) (hB₁ : B ∈ 𝓝 1) (hs : B⁻¹ = B) :
    ∃ D, DoublingFamily m (fun n ↦ B ^ n) D := by
  obtain ⟨D, hd, he⟩ := doubling_word_ball_of_unipotent hρ hU hn m hB hB₁
  have h1 := mem_of_mem_nhds hB₁
  refine ⟨D, fun _ _ h ↦ pow_subset_pow_right h1 h, fun n _ ↦ Growth.isCompact_pow hB n,
    fun n hn ↦ Filter.mem_of_superset hB₁ (Set.subset_pow h1 hn.ne'), ?_, ?_, hd⟩
  · intro n _ x hx
    rw [← Set.mem_inv, ← inv_pow, hs]
    exact hx
  · intro n hp
    simpa only [two_mul, pow_add] using he n hp

end Ratner
