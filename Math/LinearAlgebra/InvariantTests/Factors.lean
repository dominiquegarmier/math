module

public import Math.LinearAlgebra.InvariantTests.Representation
public import Math.LinearAlgebra.Jordan
public import TauCeti.Topology.Algebra.Group.Connected
import Math.LinearAlgebra.Jordan.PolynomialImage
import Math.LinearAlgebra.Jordan.Central
import Mathlib.Analysis.Matrix.Normed

/-!
# Jordan decomposition in the matrix of invariant tests

Assume the unipotent elements of the identity component lie in the
kernel. Its positive split factors act centrally on all tests. The
other factors have relatively compact powers in the representation.
-/

public section

open Matrix Set Module
open scoped Matrix.Norms.Operator

namespace Ratner

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {H U K : Subgroup (GeneralLinearGroup ι ℝ)} {d k : ℕ}

theorem mem_component_of_preconnected {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {S : Subgroup G} (h : IsPreconnected (S : Set G)) (g : S) :
    g.val ∈ S.ambientConnectedComponentOfOne := by
  change g.val ∈ (S.ambientConnectedComponentOfOne : Set G)
  rw [Subgroup.coe_ambientConnectedComponentOfOne]
  exact h.subset_connectedComponentIn S.one_mem (subset_refl _) g.property

namespace InvariantTests

variable (T : InvariantTests (MonoidHom.id (GeneralLinearGroup ι ℝ)) U d k)
  (hk : K ≤ Subgroup.normalizer (U : Set (GeneralLinearGroup ι ℝ)))

theorem rep_eq_one_iff (g : K) : T.rep hk g = 1 ↔ g.val ∈ U := by
  rw [← T.mat_eq_one_iff, ← T.rep_val hk g]
  exact Units.val_injective.eq_iff.symm

theorem compact_rep (hc : IsClosed (K : Set (GeneralLinearGroup ι ℝ))) (g : K)
    (he : ∃ S : Set (GeneralLinearGroup ι ℝ), IsCompact S ∧ ∀ n : ℤ, g.val ^ n ∈ S) :
    ∃ S : Set (GeneralLinearGroup (Fin k) ℝ), IsCompact S ∧ ∀ n : ℤ, T.rep hk g ^ n ∈ S := by
  obtain ⟨S, hs, he⟩ := he
  refine ⟨_, (hc.isClosedEmbedding_subtypeVal.isCompact_preimage hs).image
    (T.rep_continuous continuous_id hk), fun n ↦ ⟨g ^ n, ?_, map_zpow _ _ _⟩⟩
  rw [mem_preimage, Subgroup.coe_zpow]
  exact he n

variable (hc : IsClosed (K : Set (GeneralLinearGroup ι ℝ)))
  (hu : IsClosed (U : Set (GeneralLinearGroup ι ℝ)))
  (hn : ∀ g ∈ K, IsNilpotent (g.val - 1) → g ∈ U)
  {s : K} (b : Basis ι ℝ (ι → ℝ)) {r : ι → ℝ}
  (hr : ∀ i, 0 < r i) (hb : ∀ i, s.val.val *ᵥ b i = r i • b i)

include b hr hb

theorem positive_rep :
    ∃ (a : Basis (Fin k) ℝ (Fin k → ℝ)) (e : Fin k → ℝ),
      (∀ i, 0 < e i) ∧ ∀ i, (T.rep hk s).val *ᵥ a i = e i • a i := by
  apply exists_positive_basis_of_polynomial_powers (s := s.val) b hr hb
  intro i j
  obtain ⟨p, hp⟩ := T.polynomial (i, j)
  refine ⟨p, fun n ↦ ?_⟩
  rw [← map_pow, T.rep_val, Subgroup.coe_pow]
  exact hp _

include hc hu hn in
theorem central_rep (hconn : IsPreconnected (K : Set (GeneralLinearGroup ι ℝ))) (g : K) :
    Commute (T.rep hk s) (T.rep hk g) := by
  have hm := commute_modulo_of_positive_split hc hu hk hn s.property b hr hb
    (mem_component_of_preconnected hconn g)
  have he := (T.rep_eq_one_iff hk (s * g * s⁻¹ * g⁻¹)).mpr hm
  rw [map_mul, map_mul, map_mul, map_inv, map_inv, mul_inv_eq_one, mul_inv_eq_iff_eq_mul] at he
  exact he

end InvariantTests

namespace RealJordanDecomposition

variable {g : H.ambientConnectedComponentOfOne} (D : RealJordanDecomposition g.val)
  (hH : AlgebraicSet (matrixCoordinates (MonoidHom.id _)) (H : Set (GeneralLinearGroup ι ℝ)))

/-- The hyperbolic factor as a member of the connected subgroup. -/
@[expose] noncomputable def splitPart : H.ambientConnectedComponentOfOne :=
  ⟨D.hyperbolic 1, Subgroup.mem_ambientConnectedComponentOfOne.mpr
    ⟨_, D.hyperbolic_mem_connectedComponent hH (H.ambientConnectedComponentOfOne_le g.property) 1,
      rfl⟩⟩

theorem splitPart_mulVec (i : ι) :
    (D.splitPart hH).val.val *ᵥ D.basis i = D.eigenvalue i • D.basis i := by
  simpa only [splitPart, Real.rpow_one] using D.mulVec_basis 1 i

theorem commute_splitPart_of_centralizes
    (hn : ∀ x ∈ H.ambientConnectedComponentOfOne, IsNilpotent (x.val - 1) → x ∈ U)
    (hc : ∀ u ∈ U, Commute (D.splitPart hH).val u) : Commute (D.splitPart hH).val g.val := by
  have hh := Subgroup.isClosed_ambientConnectedComponentOfOne
    (hH.isClosed (continuous_matrixCoordinates continuous_id))
  exact commute_of_positive_split hh hn (D.splitPart hH).property D.basis D.eigenvalue_pos
    (D.splitPart_mulVec hH) hc
    (mem_component_of_preconnected H.isPreconnected_ambientConnectedComponentOfOne g)

theorem compact_quotient
    (T : InvariantTests (MonoidHom.id (GeneralLinearGroup ι ℝ)) U d k)
    (hk : H.ambientConnectedComponentOfOne ≤
      Subgroup.normalizer (U : Set (GeneralLinearGroup ι ℝ)))
    (hn : ∀ x ∈ H.ambientConnectedComponentOfOne, IsNilpotent (x.val - 1) → x ∈ U) :
    ∃ S : Set (GeneralLinearGroup (Fin k) ℝ), IsCompact S ∧
      ∀ n : ℤ, (T.rep hk g * (T.rep hk (D.splitPart hH))⁻¹) ^ n ∈ S := by
  let u : H.ambientConnectedComponentOfOne :=
    ⟨D.unipotent 1, Subgroup.mem_ambientConnectedComponentOfOne.mpr
      ⟨_, D.unipotent_mem_connectedComponent hH (H.ambientConnectedComponentOfOne_le g.property) 1,
        rfl⟩⟩
  have hu := (T.rep_eq_one_iff hk u).mpr (hn _ u.property (D.nilpotent _))
  let a := g * (D.splitPart hH * u)⁻¹
  have ha : a.val = D.elliptic := by
    change g.val * (D.hyperbolic 1 * D.unipotent 1)⁻¹ = _
    exact mul_inv_eq_iff_eq_mul.mpr D.eq_mul
  have he : T.rep hk a = T.rep hk g * (T.rep hk (D.splitPart hH))⁻¹ := by
    simp only [a, map_mul, map_inv, hu, mul_one]
  rw [← he]
  exact T.compact_rep hk (Subgroup.isClosed_ambientConnectedComponentOfOne
    (hH.isClosed (continuous_matrixCoordinates continuous_id))) a (ha.symm ▸ D.compact)

end RealJordanDecomposition

end Ratner
