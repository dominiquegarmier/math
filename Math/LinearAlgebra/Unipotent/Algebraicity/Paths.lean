module

public import Math.LinearAlgebra.Unipotent.AlgebraicSet
import Math.LinearAlgebra.Unipotent.Algebraicity.Exponential
import Mathlib.Analysis.Matrix.Normed
import TauCeti.Topology.Algebra.Group.Connected

/-!
# Polynomial paths in a connected unipotent subgroup

Near the identity the exponential gives polynomial paths in the subgroup.
The endpoints of products of such paths form a submonoid. Connectedness
makes this submonoid the entire group.
-/

public section

open Filter Set Topology MvPolynomial
open scoped Matrix.Norms.Operator

attribute [local instance] TauCeti.normedAlgebraRatOfReal

namespace Ratner

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {K : Subgroup (Matrix.GeneralLinearGroup ι ℝ)}

/-- In a connected closed unipotent group, every element is the endpoint
of a polynomial path in the group that starts at the identity. -/
theorem exists_polynomial_path_unipotent_subgroup [ConnectedSpace K]
    (hK : IsClosed (K : Set (Matrix.GeneralLinearGroup ι ℝ)))
    (hn : ∀ u ∈ K, IsNilpotent (u.val - 1)) (u : K) :
    ∃ (f : ℝ → K) (d : ℕ), Continuous f ∧ f 0 = 1 ∧ f 1 = u ∧
      IsPolynomialPath d (fun t ↦ matrixCoordinates K.subtype (f t)) := by
  let S : Submonoid K := {
    carrier := {a | ∃ (f : ℝ → K) (d : ℕ), Continuous f ∧ f 0 = 1 ∧ f 1 = a ∧
      IsPolynomialPath d (fun t ↦ matrixCoordinates K.subtype (f t))}
    one_mem' := ⟨fun _ ↦ 1, 0, continuous_const, rfl, rfl, isPolynomialPath_const _⟩
    mul_mem' := by
      rintro _ _ ⟨f, d, hf, hf₀, hf₁, hp⟩ ⟨g, e, hg, hg₀, hg₁, hq⟩
      exact ⟨fun t ↦ f t * g t, d + e, hf.mul hg, by simp only [hf₀, hg₀, one_mul],
        by simp only [hf₁, hg₁], IsPolynomialPath.matrix_mul
          (M := fun t ↦ (f t).val.val) (N := fun t ↦ (g t).val.val) hp hq⟩ }
  suffices S = ⊤ from show u ∈ S by rw [this]; exact Submonoid.mem_top _
  apply Submonoid.eq_top_of_mem_nhds_one
  filter_upwards [eventually_exists_expUnit_of_isClosed hK] with a ha
  obtain ⟨X, hx, he⟩ := ha
  let f : ℝ → K := fun t ↦ ⟨TauCeti.expUnit (t • X), Subgroup.mem_linearLieAlgebra_iff.mp hx t⟩
  have hf : Continuous f :=
    (TauCeti.continuous_expUnit.comp (continuous_id.smul continuous_const)).subtype_mk _
  have hf₀ : f 0 = 1 := by
    apply Subtype.ext
    change TauCeti.expUnit ((0 : ℝ) • X) = 1
    rw [zero_smul, TauCeti.expUnit_zero]
  have hf₁ : f 1 = a := by
    apply Subtype.ext
    change TauCeti.expUnit ((1 : ℝ) • X) = a.val
    rw [one_smul, he]
  have hm (s t : ℝ) : f (s + t) = f s * f t := by
    apply Subtype.ext
    change TauCeti.expUnit ((s + t) • X) = TauCeti.expUnit (s • X) * TauCeti.expUnit (t • X)
    rw [add_smul, TauCeti.expUnit_add_of_commute (((Commute.refl X).smul_left s).smul_right t)]
  exact ⟨f, _, hf, hf₀, hf₁, isPolynomialPath_unipotent (ρ := K.subtype)
    continuous_subtypeVal hf hf₀ hm (fun t ↦ hn _ (f t).property)⟩

/-- A polynomial path in an algebraic set near zero stays in the set
at every real time. -/
theorem AlgebraicSet.mem_of_polynomial_path {A B : Type*} {c : A → B → ℝ} {S : Set A}
    (hS : AlgebraicSet c S) {f : ℝ → A} {d : ℕ}
    (hp : IsPolynomialPath d (fun t ↦ c (f t))) (hs : ∀ᶠ t in 𝓝 0, f t ∈ S)
    (t : ℝ) : f t ∈ S := by
  apply hS
  intro p h
  obtain ⟨_, he⟩ := exists_degree_bound_eval d p
  obtain ⟨q, _, hq⟩ := he _ hp
  have hz : q = 0 := by
    apply Polynomial.eq_of_infinite_eval_eq
    apply infinite_of_mem_nhds (0 : ℝ)
    filter_upwards [hs] with s hs
    change q.eval s = Polynomial.eval s 0
    rw [hq, h _ hs, Polynomial.eval_zero]
  rw [← hq, hz, Polynomial.eval_zero]

/-- An algebraic set containing a neighborhood of the identity in a
connected closed unipotent subgroup contains the entire subgroup. -/
theorem AlgebraicSet.subset_of_eventually_mem_unipotent [ConnectedSpace K]
    (hK : IsClosed (K : Set (Matrix.GeneralLinearGroup ι ℝ)))
    (hn : ∀ u ∈ K, IsNilpotent (u.val - 1)) {S : Set (Matrix.GeneralLinearGroup ι ℝ)}
    (hS : AlgebraicSet (matrixCoordinates (MonoidHom.id _)) S)
    (hs : ∀ᶠ u : K in 𝓝 1, u.val ∈ S) : (K : Set (Matrix.GeneralLinearGroup ι ℝ)) ⊆ S := by
  intro u hu
  obtain ⟨f, _, hf, hf₀, hf₁, hp⟩ :=
    exists_polynomial_path_unipotent_subgroup hK hn ⟨u, hu⟩
  have ht : Tendsto f (𝓝 0) (𝓝 1) := hf₀ ▸ hf.continuousAt
  have he := hS.mem_of_polynomial_path (f := fun t ↦ (f t).val) hp (ht.eventually hs) 1
  rwa [hf₁] at he

end Ratner
