module

public import Math.Dynamics.Ergodic.Shearing.Symmetries
public import Math.Dynamics.Ergodic.Shearing.Slice
import Math.LinearAlgebra.Unipotent.Algebraicity
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Topology.Algebra.Group.ClosedSubgroup

/-!
# Polynomial drift for a subgroup

An element outside the normalizer of a connected unipotent subgroup
moves the identity coset. For a sequence of such elements that tends
to the identity, polynomial drift gives an arc of double coset limits.
The normal core gives a choice of sequence in the radical slice.
-/

public section

open Filter Set Matrix Topology
open scoped Pointwise Matrix.Norms.Operator

namespace Ratner

variable {G ι : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [Fintype ι] [DecidableEq ι] {ρ : G →* GeneralLinearGroup ι ℝ}
  {U P : Subgroup G} {g : ℕ → G} {J : Type*} [Finite J] {q : G → J → ℝ}

/-- If the subgroup contains all the limits of the corrected sequence,
it contains representatives of a nonconstant polynomial arc of cosets. -/
theorem polynomialSymmetries_of_doubleCosetLimit [ConnectedSpace U]
    (hρ : IsClosedEmbedding ρ) (hU : IsClosed (U : Set G))
    (hn : ∀ u ∈ U, IsNilpotent ((ρ u).val - 1))
    (hq : Continuous q) (hs : ∀ x y : G, q x = q y ↔ x⁻¹ * y ∈ U)
    (hp : PolynomialWordPaths U q) (hg : Tendsto g atTop (𝓝 1))
    (he : ∀ i, g i ∉ Subgroup.normalizer (U : Set G))
    (hm : ∀ b, DoubleCosetLimit U g b → b ∈ P) : PolynomialSymmetries U P g q := by
  have := secondCountableTopology_of_closed_linear hρ
  have := locallyCompactSpace_of_closed_linear hρ
  have : LocallyCompactSpace U := hU.locallyCompactSpace
  have hfix (b : G) (h : ∀ u : U, q (u.val * b) = q b) : b ∈ Subgroup.normalizer (U : Set G) :=
    mem_normalizer_of_fixed_coset (algebraicSet_of_closed_unipotent hρ hU hn)
      (algebraicTranslations_matrixCoordinates ρ) hs h
  obtain ⟨B, hb, hb1⟩ := exists_compact_mem_nhds (1 : U)
  obtain ⟨W, hw, hw1⟩ := exists_compact_mem_nhds (1 : G)
  obtain ⟨c, d, _, hc⟩ := hp.exists_wordInterpolation hb1 (exists_compact_power_factors hρ hU hn hb)
  obtain ⟨φ, R, Q, hφ, hr, hQ, h0, hne, hsmall, ht⟩ :=
    Shearing.exists_polynomial_drift hc hp hq hs hb hb1 hw hw1 hg (fun i h ↦ he i (hfix _ h))
  refine ⟨d, Q, W, hQ, hw, h0, hne, fun t h ↦ ?_⟩
  obtain ⟨u, hu, htu⟩ := ht t h
  have hev : ∀ᶠ i in atTop, ∃ v : U, (u i).val * g (φ i) * v.val⁻¹ ∈ W := by
    filter_upwards [hsmall, hu] with i hi hi'
    obtain ⟨w, hw, v, hv, h⟩ := hi _ (pow_subset_pow_right (mem_of_mem_nhds hb1)
      (show R i ≤ 4 * R i by omega) hi')
    change w * v = _ at h
    exact ⟨⟨v, hv⟩, by rw [← h]; simpa using hw⟩
  obtain ⟨N, hN⟩ := eventually_atTop.mp hev
  choose! v hv using hN
  let f := fun i ↦ (u i).val * g (φ i) * (v i).val⁻¹
  obtain ⟨b, hbw, ψ, hψ, htf⟩ := hw.tendsto_subseq' (x := f)
    ((eventually_ge_atTop N).mono hv).frequently
  have hlim : DoubleCosetLimit U g b :=
    ⟨φ ∘ ψ, u ∘ ψ, (fun i ↦ (v (ψ i))⁻¹), hφ.comp hψ, htf⟩
  refine ⟨b, hbw, ?_, hm b hlim, ?_, hlim⟩
  · refine Shearing.limit_normalizes hc hq hs hfix hb1 hw (hr.comp hψ.tendsto_atTop)
      (hψ.tendsto_atTop.eventually hsmall) ?_ htf
    filter_upwards [hψ.tendsto_atTop.eventually hu] with i hi
    exact ⟨_, pow_subset_pow_right (mem_of_mem_nhds hb1)
      (show R (ψ i) ≤ 2 * R (ψ i) by omega) hi, v (ψ i), rfl⟩
  · exact tendsto_nhds_unique (hq.continuousAt.tendsto.comp htf)
      ((htu.comp hψ.tendsto_atTop).congr fun i ↦ (Shearing.right_invariant hs _ (v (ψ i))).symm)

/-- If a conjugate of the subgroup leaves the stabilizer, there are
elements arbitrarily close to the identity in the slice of the normal
core that fail to normalize the subgroup. -/
theorem exists_transverse_in_slice [ConnectedSpace G]
    (hρ : IsClosedEmbedding ρ) (hP : IsClosed (P : Set G)) (hu : U ≤ P)
    (he : ¬∀ a : G, ∀ u ∈ U, a * u * a⁻¹ ∈ P) :
    ∃ a : ℕ → G, Tendsto a atTop (𝓝 1) ∧
      (∀ i, ρ (a i) ∈ radicalSlice ρ.range (P.normalCore.map ρ)) ∧
      ∀ i, a i ∉ Subgroup.normalizer (U : Set G) := by
  have := secondCountableTopology_of_closed_linear hρ
  let N := P.normalCore
  let L := N ⊔ U
  let D := Subgroup.normalizer (L : Set G)
  obtain ⟨f, hf, hs, hm⟩ := exists_slice_factor hρ (P.normalCore_isClosed hP)
  have h : (1 : G) ∈ closure {g : G | f g ∉ Subgroup.normalizer (U : Set G)} := by
    rw [mem_closure_iff_frequently]
    apply not_eventually.mp
    intro h
    apply he
    have hd : (D : Set G) ∈ 𝓝 1 := by
      filter_upwards [hm, h] with g hn hg
      have h' : f g ∈ D := Subgroup.inf_normalizer_le_normalizer_sup N U
        (show f g ∈ _ ⊓ _ from ⟨Subgroup.le_normalizer_of_normal (Subgroup.mem_top _), hg⟩)
      have hh : f g * g⁻¹ ∈ L := (le_sup_left : N ≤ L) hn
      simpa using D.mul_mem (D.inv_mem (Subgroup.le_normalizer hh)) h'
    have htop : D = ⊤ := by simpa using Subgroup.closure_eq_top_of_mem_nhds_one hd
    intro a u hU
    have ha : a ∈ D := htop.symm ▸ Subgroup.mem_top _
    apply (show L ≤ P from sup_le P.normalCore_le hu)
    exact (Subgroup.mem_normalizer_iff.mp ha u).mp ((le_sup_right : U ≤ L) hU)
  obtain ⟨g, hg, ht⟩ := mem_closure_iff_seq_limit.mp h
  exact ⟨f ∘ g, hf.comp ht, fun i ↦ hs _, hg⟩

end Ratner
