module

public import Math.LinearAlgebra.Unipotent.Growth.Packing
public import Mathlib.MeasureTheory.Group.Measure
import Math.Topology.Algebra.Group.LinearComponents
import TauCeti.MeasureTheory.Group.ModularCharacter

/-!
# Doubling of word balls in a unipotent group

A compact identity neighborhood in a closed connected unipotent group
has uniformly doubling word balls. The covering argument works for any
fixed enlargement factor. Applying doubling to a neighborhood containing
a prescribed element also proves that the modular character is trivial.
-/

public section

open MeasureTheory Set Topology
open scoped Pointwise ENNReal NNReal Matrix.Norms.Operator

namespace Ratner

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {G : Type*} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {ρ : G →* Matrix.GeneralLinearGroup ι ℝ}
  {U : Subgroup G} [ConnectedSpace U]
  (hρ : IsClosedEmbedding ρ) (hU : IsClosed (U : Set G))
  (hn : ∀ u ∈ U, IsNilpotent ((ρ u).val - 1))

include hρ hU hn

/-- A word ball of any fixed multiple of the radius can be covered by
a bounded number of left translates of the original ball. -/
theorem exists_cover_pow_of_unipotent {B : Set U} (hB : IsCompact B)
    (hB₁ : B ∈ 𝓝 1) (a : ℕ) :
    ∃ N : ℕ, ∀ n : ℕ, 0 < n →
      ∃ s : Finset U, s.card ≤ N ∧ B ^ (a * n) ⊆ ⋃ x ∈ s, x • B ^ n := by
  obtain ⟨c⟩ := Growth.nonempty_expCoordinates hρ hU hn
  exact c.exists_cover_pow hB hB₁ a

variable [MeasurableSpace U] [BorelSpace U]

/-- Uniform volume growth for any fixed enlargement factor. -/
theorem measure_pow_le_of_unipotent (m : Measure U) [m.IsMulLeftInvariant]
    {B : Set U} (hB : IsCompact B) (hB₁ : B ∈ 𝓝 1) (a : ℕ) :
    ∃ N : ℕ, ∀ n : ℕ, 0 < n → m (B ^ (a * n)) ≤ N * m (B ^ n) := by
  obtain ⟨N, hN⟩ := exists_cover_pow_of_unipotent hρ hU hn hB hB₁ a
  refine ⟨N, fun n hn ↦ ?_⟩
  obtain ⟨s, hs, he⟩ := hN n hn
  refine (measure_mono he).trans ((measure_biUnion_finset_le _ _).trans ?_)
  simp only [measure_smul, Finset.sum_const, nsmul_eq_mul]
  exact mul_le_mul_left (Nat.cast_le.mpr hs) _

/-- Doubling of Haar volume for word balls of a compact identity
neighborhood. The neighborhood need not be symmetric. -/
theorem doubling_word_ball_of_unipotent (m : Measure U) [m.IsHaarMeasure]
    {B : Set U} (hB : IsCompact B) (hB₁ : B ∈ 𝓝 1) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ n : ℕ, 0 < n → m (B ^ (2 * n)) ≤ C * m (B ^ n) := by
  obtain ⟨N, hN⟩ := measure_pow_le_of_unipotent hρ hU hn m hB hB₁ 2
  exact ⟨N, ENNReal.natCast_ne_top _, hN⟩

/-- Haar measure on a closed connected real unipotent subgroup is also
right invariant. A nontrivial modular character would force exponential
growth in a word ball containing the inverse of a suitable element. -/
theorem isMulRightInvariant_of_unipotent (m : Measure U) [m.IsHaarMeasure] :
    m.IsMulRightInvariant := by
  have := secondCountableTopology_of_closed_linear hρ
  have := locallyCompactSpace_of_closed_linear hρ
  have : T2Space G := hρ.isEmbedding.t2Space
  have : SecondCountableTopology U := inferInstanceAs (SecondCountableTopology (U : Set G))
  have : LocallyCompactSpace U := hU.locallyCompactSpace
  have hle (g : U) : Measure.modularCharacter g ≤ 1 := by
    obtain ⟨K, hK, hk⟩ := exists_compact_mem_nhds (1 : U)
    let B := insert g⁻¹ K
    have hc : IsCompact B := hK.insert _
    have hb : B ∈ 𝓝 1 := Filter.mem_of_superset hk (subset_insert _ _)
    have h1 : 1 ∈ B := mem_of_mem_nhds hb
    obtain ⟨N, hN⟩ := measure_pow_le_of_unipotent hρ hU hn m hc hb 2
    have hpow (n : ℕ) (hn : 0 < n) : Measure.modularCharacter g ^ n ≤ N := by
      have hp : 0 < m (B ^ n) :=
        (isOpen_interior.measure_pos m ⟨1, mem_interior_iff_mem_nhds.mpr hb⟩).trans_le
          (measure_mono (interior_subset.trans (Set.subset_pow h1 hn.ne')))
      have hf : m (B ^ n) ≠ ∞ := (Growth.isCompact_pow hc n).measure_lt_top.ne
      have hs : (· * g ^ n) ⁻¹' B ^ n ⊆ B ^ (2 * n) := by
        intro x hx
        rw [two_mul, pow_add]
        have hg : (g ^ n)⁻¹ ∈ B ^ n := by
          rw [← inv_pow]
          exact Set.pow_mem_pow (mem_insert _ _)
        simpa only [mul_inv_cancel_right] using Set.mul_mem_mul
          (show x * g ^ n ∈ B ^ n from hx) hg
      have h := (measure_mono hs).trans (hN n hn)
      rw [Measure.measure_preimage_mul_right_eq_modularCharacter_mul_of_regular, map_pow,
        ENNReal.mul_le_mul_iff_left hp.ne' hf, ← ENNReal.coe_natCast, ENNReal.coe_le_coe] at h
      exact h
    by_contra! h
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (max 1 (N : ℝ≥0)) h
    have hn' : 0 < n := Nat.pos_of_ne_zero fun he ↦ by
      rw [he, pow_zero] at hn
      exact hn.not_ge (le_max_left _ _)
    exact hn.not_ge ((hpow n hn').trans (le_max_right _ _))
  constructor
  intro g
  have hg : Measure.modularCharacter g = 1 := by
    refine le_antisymm (hle g) ?_
    calc
      1 = Measure.modularCharacter g * Measure.modularCharacter g⁻¹ := by
        rw [← map_mul, mul_inv_cancel, map_one]
      _ ≤ _ := mul_le_of_le_one_right zero_le (hle g⁻¹)
  rw [Measure.map_right_mul_eq_modularCharacter_smul_of_regular m, hg, one_smul]

end Ratner
