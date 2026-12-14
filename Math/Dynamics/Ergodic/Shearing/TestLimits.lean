module

public import Math.Dynamics.Ergodic.Shearing.Symmetries
public import Math.LinearAlgebra.InvariantTests.Central
public import Math.LinearAlgebra.Unipotent.Maximal
import Mathlib.Analysis.Matrix.Normed

/-!
# Split elements from limits of double cosets

Apply the polynomial tests to the image of a closed linear group.
All limits retain membership in any closed subgroup containing the
return sequence and the unipotent group.
-/

public section

open Matrix Filter Set Topology
open scoped Matrix.Norms.Operator

namespace Ratner

variable {G ι : Type*} [Group G] [TopologicalSpace G] [Fintype ι] [DecidableEq ι]
  {ρ : G →* GeneralLinearGroup ι ℝ} {U L : Subgroup G} {a : ℕ → G} {b : G}
  {W : Subgroup (GeneralLinearGroup ι ℝ)} {d k : ℕ}

theorem DoubleCosetLimit.mem_invariantLevel (h : DoubleCosetLimit U a b) (hρ : Continuous ρ)
    (ha : Tendsto a atTop (𝓝 1)) : ρ b ∈ invariantLevel (U.map ρ) ρ.range := by
  obtain ⟨φ, u, v, hφ, ht⟩ := h
  intro f hf hi hl
  have h₁ := (hf.comp hρ).continuousAt.tendsto.comp ht
  have h₂ := (hf.comp hρ).continuousAt.tendsto.comp (ha.comp hφ.tendsto_atTop)
  rw [← map_one ρ]
  exact tendsto_nhds_unique h₁ (h₂.congr fun i ↦ by
    simp only [Function.comp_apply, map_mul, hi _ _ (Subgroup.mem_map_of_mem ρ (v i).property),
      hl (ρ (a (φ i))) ⟨_, rfl⟩ _ (Subgroup.mem_map_of_mem ρ (u i).property)])

theorem DoubleCosetLimit.mem_of_closed (h : DoubleCosetLimit U a b) (hρ : Continuous ρ)
    (hw : IsClosed (W : Set (GeneralLinearGroup ι ℝ))) (hu : U.map ρ ≤ W)
    (ha : ∀ i, ρ (a i) ∈ W) : ρ b ∈ W := by
  obtain ⟨φ, u, v, -, ht⟩ := h
  apply hw.mem_of_tendsto (hρ.continuousAt.tendsto.comp ht)
  refine Eventually.of_forall fun i ↦ ?_
  simp only [Function.comp_apply, map_mul]
  exact W.mul_mem (W.mul_mem (hu (Subgroup.mem_map_of_mem ρ (u i).property))
    (ha _)) (hu (Subgroup.mem_map_of_mem ρ (v i).property))

variable (T : InvariantTests (MonoidHom.id (GeneralLinearGroup ι ℝ)) (U.map ρ) d k)

omit [TopologicalSpace G] in
theorem InvariantTests.comp_eq_iff (hi : Function.Injective ρ) (x y : G) :
    (T.q ∘ ρ) x = (T.q ∘ ρ) y ↔ x⁻¹ * y ∈ U := by
  rw [Function.comp_apply, Function.comp_apply, T.eq_iff, ← map_inv, ← map_mul,
    Subgroup.mem_map_iff_mem hi]

omit [TopologicalSpace G] in
theorem InvariantTests.comp_paths (hn : ∀ u ∈ U, IsNilpotent ((ρ u).val - 1)) :
    PolynomialWordPaths U (T.q ∘ ρ) := by
  choose p hp using T.polynomial
  have he : T.q ∘ ρ = fun g i ↦ MvPolynomial.eval (matrixCoordinates ρ g) (p i) :=
    funext fun g ↦ funext fun i ↦ hp i (ρ g)
  rw [he]
  exact (polynomialWordPaths_matrixCoordinates hn).eval p

/-- The split element and its ratio are in the stabilizer and the
normalizer. They also belong to a prescribed closed subgroup `W` if
the unipotent subgroup and the original returns lie in `W`. -/
theorem PolynomialSymmetries.exists_split (hρ : IsClosedEmbedding ρ)
    (hL : IsClosed (L : Set G)) (hv : MaximalUnipotent ρ L U)
    (hw : IsClosed (W : Set (GeneralLinearGroup ι ℝ))) (huw : U.map ρ ≤ W)
    (ha : Tendsto a atTop (𝓝 1)) (haw : ∀ i, ρ (a i) ∈ W)
    (h : PolynomialSymmetries U L a (T.q ∘ ρ)) :
    ∃ g s, SplitTests (U.map ρ) ((L ⊓ Subgroup.normalizer (U : Set G)).map ρ ⊓ W)
      (invariantLevel (U.map ρ) ρ.range) d g s := by
  obtain ⟨n, p, B, hp, hb, h0, hne, he⟩ := h
  let F := (L ⊓ Subgroup.normalizer (U : Set G)).map ρ ⊓ W
  have huf : U.map ρ ≤ F :=
    le_inf (Subgroup.map_mono (le_inf hv.le Subgroup.le_normalizer)) huw
  have hf : F ≤ L.map ρ ⊓ Subgroup.normalizer (U.map ρ : Set (GeneralLinearGroup ι ℝ)) :=
    inf_le_left.trans (le_inf (Subgroup.map_mono inf_le_left)
      ((Subgroup.map_mono inf_le_right).trans (Subgroup.le_normalizer_map ρ)))
  simp only [Function.comp_apply, map_one] at h0 hne
  refine T.exists_splitTests (hv.map hρ).closed huf (hf.trans inf_le_right)
    (fun H hH hh x hx hn ↦ hv.mem_of_unipotent hρ hL hH (hh.trans hf) hx hn)
    hp (hb.image hρ.continuous) h0 hne ?_
  intro t ht
  obtain ⟨b, hb, hn, hl, hq, hd⟩ := he t ht
  exact ⟨ρ b, mem_image_of_mem ρ hb,
    ⟨Subgroup.mem_map_of_mem ρ ⟨hl, hn⟩, hd.mem_of_closed hρ.continuous hw huw haw⟩,
    hq, hd.mem_invariantLevel hρ.continuous ha⟩

end Ratner
