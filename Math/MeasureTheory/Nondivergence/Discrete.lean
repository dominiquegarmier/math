module

public import Math.MeasureTheory.Nondivergence.Integral
public import Mathlib.Algebra.Module.ZLattice.Basic

/-!
# Nondivergence for discrete additive subgroups

Take lattice coordinates in the span of the discrete subgroup and extend
the coordinate functionals to the ambient space. The resulting polynomial
path through the identity need not stay invertible.
-/

public section

open Set Module Submodule MeasureTheory Polynomial
open scoped ENNReal

namespace Ratner.Lattice

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  (L : Submodule ℤ E) [DiscreteTopology L]

/-- Lattice coordinates on the real span extend linearly to the ambient
space, also for discrete subgroups of less than full rank. -/
theorem exists_integral_coordinates :
    ∃ (k : ℕ) (B : (Fin k → ℝ) →ₗ[ℝ] E) (D : E →ₗ[ℝ] (Fin k → ℝ)),
      D ∘ₗ B = LinearMap.id ∧ ∀ x ∈ L, ∃ v, IsIntegralVector v ∧ B v = x := by
  let W := span ℝ (L : Set E)
  let M := L.comap (W.subtype.restrictScalars ℤ)
  have : DiscreteTopology M := DiscreteTopology.preimage_of_continuous_injective
    (L : Set E) W.subtype.continuous_of_finiteDimensional W.subtype_injective
  have : IsZLattice ℝ M := by
    constructor
    change span ℝ (W.subtype ⁻¹' (L : Set E)) = ⊤
    rw [span_preimage_eq L.nonempty]
    · exact top_unique fun x _ ↦ x.property
    rw [range_subtype]
    exact subset_span
  let b := Module.finBasis ℤ M
  let e := (b.ofZLatticeBasis ℝ M).equivFun
  let B := W.subtype ∘ₗ e.symm.toLinearMap
  have hinj : Function.Injective B := W.subtype_injective.comp e.symm.injective
  obtain ⟨D, he⟩ := B.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hinj)
  refine ⟨_, B, D, he, fun x hx ↦ ?_⟩
  let y : M := ⟨⟨x, subset_span hx⟩, hx⟩
  refine ⟨e y, fun i ↦ ⟨b.repr y i, ?_⟩, ?_⟩
  · exact (b.ofZLatticeBasis_repr_apply ℝ M y i).symm
  change W.subtype (e.symm (e y)) = x
  rw [e.symm_apply_apply]
  rfl

/-- A discrete subgroup of a finite dimensional vector space has a
uniform nondivergence bound for polynomial paths through the identity. -/
theorem exists_discrete_bound (d : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ ∀ Q : ℝ → E →ₗ[ℝ] E,
      (∀ (x : E) (ℓ : E →ₗ[ℝ] ℝ), ∃ p : ℝ[X], p.natDegree ≤ d ∧
        ∀ t, p.eval t = ℓ (Q t x)) → ∀ {a b : ℝ}, a < b →
      (∃ t ∈ Icc a b, Q t = LinearMap.id) →
      volume {t ∈ Icc a b | ∃ x ∈ L, x ≠ 0 ∧ ‖Q t x‖ < r} ≤
        ENNReal.ofReal (ε * (b - a)) := by
  obtain ⟨k, B, D, hD, hB⟩ := exists_integral_coordinates L
  obtain ⟨α, hα, hh⟩ := exists_integral_bound (Fin k) d hε
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp
    (isOpen_lt D.continuous_of_finiteDimensional.norm (continuous_const (y := α)))
    0 (by simpa)
  refine ⟨r, hr, ?_⟩
  rintro Q hQ a b hab ⟨u, hu, he⟩
  let T (t : ℝ) := D ∘ₗ Q t ∘ₗ B
  have hT (x) : IsPolynomialPath d (fun t ↦ T t x) :=
    fun i ↦ hQ (B x) (LinearMap.proj i ∘ₗ D)
  have hTu : T u = LinearMap.id := by simp [T, he, hD]
  apply (measure_mono _).trans (hh T hT hab ⟨u, hu, hTu⟩)
  rintro t ⟨ht, x, hx, hne, hs⟩
  obtain ⟨v, hv, rfl⟩ := hB x hx
  exact ⟨ht, v, hv, fun he ↦ hne (by rw [he, map_zero]), hball (mem_ball_zero_iff.mpr hs)⟩

end Ratner.Lattice

namespace Ratner.IsPolynomialPath

variable {ι : Type*} [Finite ι] {d : ℕ}

/-- Every linear functional preserves the degree bound on coordinates. -/
theorem exists_polynomial_linearMap {f : ℝ → ι → ℝ} (h : IsPolynomialPath d f)
    (ℓ : (ι → ℝ) →ₗ[ℝ] ℝ) : ∃ p : ℝ[X], p.natDegree ≤ d ∧ ∀ t, p.eval t = ℓ (f t) := by
  let _ := Fintype.ofFinite ι
  choose p hd he using h
  let b := Pi.basisFun ℝ ι
  refine ⟨∑ i, p i * C (ℓ (b i)), natDegree_sum_le_of_forall_le _ _
    (fun i _ ↦ (natDegree_mul_C_le _ _).trans (hd i)), ?_⟩
  intro t
  have hsum : ∑ i, f t i • b i = f t := by simpa [b] using b.sum_repr (f t)
  simpa [eval_finsetSum, he, map_sum, map_smul] using congrArg ℓ hsum

/-- The same bound holds for linear functionals on matrices. -/
theorem exists_polynomial_matrix {κ : Type*} [Finite κ] {M : ℝ → Matrix ι κ ℝ}
    (h : IsPolynomialPath d (fun t ↦ Function.uncurry (M t)))
    (ℓ : Matrix ι κ ℝ →ₗ[ℝ] ℝ) :
    ∃ p : ℝ[X], p.natDegree ≤ d ∧ ∀ t, p.eval t = ℓ (M t) :=
  h.exists_polynomial_linearMap
    (ℓ ∘ₗ (Matrix.ofLinearEquiv ℝ).toLinearMap ∘ₗ (LinearEquiv.curry ℝ ℝ ι κ).toLinearMap)

end Ratner.IsPolynomialPath
