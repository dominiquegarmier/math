module

public import Math.LinearAlgebra.InvariantTests.Semialgebraic
public import Math.Topology.Algebra.Group.LinearComponents
import Math.MeasureTheory.Polynomial.Family
import Mathlib.Analysis.Matrix.Normed

/-!
# Lifting a polynomial arc near the identity

A compact set of representatives gives representatives near the identity
for all sufficiently small parameters. A semialgebraic inverse image then
puts these representatives in the identity component of an algebraic
subgroup.
-/

public section

open Matrix Set Filter Topology TauCeti
open scoped Pointwise Matrix.Norms.Operator

namespace Ratner

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {F H : Subgroup (GeneralLinearGroup ι ℝ)}

private theorem eventually_component
    (hH : IsClosed (H : Set (GeneralLinearGroup ι ℝ))) :
    ∀ᶠ g in 𝓝 (1 : GeneralLinearGroup ι ℝ), g ∈ H → g ∈ H.ambientConnectedComponentOfOne := by
  have h : ∀ᶠ x in 𝓝 (1 : H), x ∈ Subgroup.connectedComponentOfOne H :=
    (isOpen_connectedComponentOfOne_of_closed_linear (ρ := MonoidHom.id _)
      IsClosedEmbedding.id hH).mem_nhds (Subgroup.one_mem _)
  rw [show 𝓝 (1 : H) = comap Subtype.val (𝓝 (1 : GeneralLinearGroup ι ℝ)) from
    nhds_subtype _ _, eventually_comap] at h
  exact h.mono fun g hg h' ↦ Subgroup.mem_ambientConnectedComponentOfOne.mpr
    ⟨⟨g, h'⟩, hg _ rfl, rfl⟩

/-- The part of a semialgebraic subset near the identity lies in the
identity component of an algebraic subgroup. This component lies in `F`. -/
theorem exists_component_of_semialgebraic {S : Set (GeneralLinearGroup ι ℝ)}
    (hf : S ⊆ F) (hs : IsSemialgebraic (matrixCoordinates (MonoidHom.id _) '' S)) :
    ∃ H : Subgroup (GeneralLinearGroup ι ℝ),
      AlgebraicSet (matrixCoordinates (MonoidHom.id _)) (H : Set (GeneralLinearGroup ι ℝ)) ∧
      H.ambientConnectedComponentOfOne ≤ F ∧
      ∀ᶠ g in 𝓝 (1 : GeneralLinearGroup ι ℝ),
        g ∈ S → g ∈ H.ambientConnectedComponentOfOne := by
  obtain ⟨H, ha, hc, he⟩ := exists_algebraic_subgroup_of_semialgebraic
    (ρ := MonoidHom.id _) IsClosedEmbedding.id F
  refine ⟨H, ha, ?_, ?_⟩
  · intro y hy
    obtain ⟨g, hg, rfl⟩ := Subgroup.mem_ambientConnectedComponentOfOne.mp hy
    exact hc g hg
  · filter_upwards [he _ hs (image_mono hf),
      eventually_component (ha.isClosed (continuous_matrixCoordinates continuous_id))] with g hg hg'
    exact fun h ↦ hg' (hg (mem_image_of_mem _ h))

private theorem exists_short_interval {p : ℝ → Prop} (h : ∀ᶠ t in 𝓝 0, p t) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t ∈ Icc 0 δ, p t := by
  obtain ⟨ε, hε, h⟩ := Metric.eventually_nhds_iff.mp h
  refine ⟨ε / 2, half_pos hε, fun t ht ↦ h ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
  exact ht.2.trans_lt (half_lt_self hε)

section Compact

variable {G J : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {U : Subgroup G} {q : G → J → ℝ} {W : Set G} {P : ℝ → J → ℝ}

/-- A compact set of representatives prevents the arc from escaping
a neighborhood of the identity coset at time zero. -/
theorem eventually_lift_near_one (hq : Continuous q)
    (hs : ∀ x y, q x = q y ↔ x⁻¹ * y ∈ U) (hw : IsCompact W)
    (hp : Continuous P) (h0 : P 0 = q 1) {p : G → Prop}
    (he : ∀ᶠ x in 𝓝 (1 : G), q x ∈ P '' Icc (0 : ℝ) 1 → p x)
    (h : ∀ t ∈ Icc (0 : ℝ) 1, ∃ g ∈ W, q g = P t) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t ∈ Icc 0 δ, ∃ g, p g ∧ q g = P t := by
  obtain ⟨V, hv, ho, hv1⟩ := eventually_nhds_iff.mp he
  have hx : P 0 ∉ q '' (W \ (V * (U : Set G))) := by
    rintro ⟨g, ⟨_, hg⟩, hg'⟩
    have hu := (hs 1 g).mp (h0.symm.trans hg'.symm)
    simp only [inv_one, one_mul] at hu
    exact hg ⟨1, hv1, g, hu, one_mul _⟩
  have hz : ∀ᶠ t in 𝓝 0, P t ∉ q '' (W \ (V * (U : Set G))) :=
    (((hw.diff ho.mul_right).image hq).isClosed.isOpen_compl.preimage hp).mem_nhds hx
  have ht : ∀ᶠ t in 𝓝 0, t ≤ (1 : ℝ) ∧ P t ∉ q '' (W \ (V * (U : Set G))) :=
    (eventually_le_nhds zero_lt_one).and hz
  obtain ⟨δ, hd, he⟩ := exists_short_interval ht
  refine ⟨δ, hd, fun t ht ↦ ?_⟩
  have ht' : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1, (he t ht).1⟩
  obtain ⟨g, hg, heq⟩ := h t ht'
  have hg' : g ∈ V * (U : Set G) := by
    by_contra hn
    exact (he t ht).2 ⟨g, ⟨hg, hn⟩, heq⟩
  obtain ⟨v, hv', u, hu, rfl⟩ := hg'
  have hvq : q v = P t := ((hs _ _).mpr (by simpa using hu : v⁻¹ * (v * u) ∈ U)).trans heq
  exact ⟨v, hv v hv' ⟨t, ht', hvq.symm⟩, hvq⟩

end Compact

variable {U : Subgroup (GeneralLinearGroup ι ℝ)} {k d n : ℕ}
  (T : InvariantTests (MonoidHom.id (GeneralLinearGroup ι ℝ)) U d k)
  {P : ℝ → Fin k × Fin k → ℝ} {W : Set (GeneralLinearGroup ι ℝ)}

/-- Near zero the arc lifts into the identity component of an algebraic
group. Every element of the component belongs to `F`. -/
theorem InvariantTests.exists_algebraic_lift (hu : U ≤ F)
    (hw : IsCompact W) (hp : IsPolynomialPath n P) (h0 : P 0 = T.q 1)
    (h : ∀ t ∈ Icc (0 : ℝ) 1, ∃ g ∈ W, g ∈ F ∧ T.q g = P t) :
    ∃ H : Subgroup (GeneralLinearGroup ι ℝ),
      AlgebraicSet (matrixCoordinates (MonoidHom.id _)) (H : Set (GeneralLinearGroup ι ℝ)) ∧
      H.ambientConnectedComponentOfOne ≤ F ∧
      ∃ δ : ℝ, 0 < δ ∧ ∀ t ∈ Icc 0 δ,
        ∃ g ∈ H.ambientConnectedComponentOfOne, T.q g = P t := by
  have hs : T.q ⁻¹' (P '' Icc (0 : ℝ) 1) ⊆ F := by
    rintro y ⟨t, ht, he⟩
    obtain ⟨g, -, hg, he'⟩ := h t ht
    change y ∈ F
    simpa only [mul_inv_cancel_left] using
      F.mul_mem hg (hu ((T.eq_iff _ _).mp (he'.trans he)))
  obtain ⟨H, ha, hf, he⟩ := exists_component_of_semialgebraic hs
    (T.isSemialgebraic_preimage (hp.isSemialgebraic_image_Icc _ _))
  refine ⟨H, ha, hf, eventually_lift_near_one (T.continuous continuous_id)
    T.eq_iff hw hp.continuous h0 he ?_⟩
  intro t ht
  obtain ⟨g, hg, -, heq⟩ := h t ht
  exact ⟨g, hg, heq⟩

end Ratner
