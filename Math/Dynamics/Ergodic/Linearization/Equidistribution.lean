module

public import Math.Dynamics.Ergodic.Linearization.Components
public import Math.Dynamics.Ergodic.Nondivergence.Uniform
import TauCeti.Geometry.Lie.Exponential.Classification
import TauCeti.Geometry.Lie.Exponential.Units.Compatibility
import Math.Topology.Algebra.Group.LinearComponents

/-!
# Equidistribution from measure classification

Apply singular avoidance and the tightness estimate to a one-parameter
unipotent group. Only measure classification for the image of that
one-parameter group is needed.
-/

public section

open Set Filter Topology Metric MeasureTheory MulAction
open scoped Matrix.Norms.Operator Manifold ContDiff

attribute [local instance] TauCeti.normedAlgebraRatOfReal
attribute [local instance 100] LieRing.ofAssociativeRing

namespace Ratner

variable {G R X ι : Type*} [Group G] [TopologicalSpace G]
  [NormedRing R] [NormedAlgebra ℝ R] [FiniteDimensional ℝ R]
  {u : ℝ → G} (hc : Continuous u) (h₀ : u 0 = 1) (hm : ∀ s t, u (s + t) = u s * u t)

include hc h₀ hm in
/-- Each continuous one-parameter action in a linear group has a generator. -/
theorem exists_generator_of_continuous_oneParameter {ρ : G →* Rˣ} (hρ : Continuous ρ) :
    ∃ v : R, ∀ t : ℝ, ρ (u t) = TauCeti.expUnit (t • v) := by
  let φ : ContinuousMonoidHom (Multiplicative ℝ) Rˣ := {
    toFun := fun a ↦ ρ (u a.toAdd)
    map_one' := by change ρ (u 0) = _; rw [h₀, map_one]
    map_mul' := by intro a b; change ρ (u (a.toAdd + b.toAdd)) = _; rw [hm, map_mul]
    continuous_toFun := hρ.comp (hc.comp continuous_toAdd) }
  obtain ⟨A, he⟩ := oneParameterSubgroup_surjective (I := 𝓘(ℝ, R)) φ
  rw [oneParameterSubgroup_eq_expUnitHom] at he
  refine ⟨unitsLieAlgebraEquiv A, fun t ↦ ?_⟩
  rw [← TauCeti.expUnitHom_apply, he]
  rfl

variable [Fintype ι] [DecidableEq ι] {ρ : G →* Matrix.GeneralLinearGroup ι ℝ}
  (hρ : IsClosedEmbedding ρ)
  (hn : ∀ t, IsNilpotent ((ρ (u t) : Matrix ι ι ℝ) - 1))

include hc h₀ hm hρ hn in
/-- The adjoint action of a unipotent flow is polynomial. -/
theorem exists_isPolynomialLine_of_unipotent :
    ∃ v : Matrix ι ι ℝ, IsPolynomialLine ρ u v (2 * (Fintype.card ι - 1)) := by
  obtain ⟨v, hv⟩ := exists_generator_of_continuous_oneParameter hc h₀ hm hρ.continuous
  exact ⟨v, hv, fun z A ↦
    (isPolynomialPath_conjLinear hρ.continuous hc h₀ hm hn z).apply_matrix_linear A⟩

variable [ConnectedSpace G] [TopologicalSpace X] [MeasurableSpace X]
  [MulAction G X] [IsPretransitive G X]
  (μ : Measure X) [IsProbabilityMeasure μ] [SMulInvariantMeasure G X μ]
  (x : X)

include μ in
/-- The ambient homogeneous probability gives a finite-volume orbit. -/
theorem hasFiniteVolumeOrbit_top : HasFiniteVolumeOrbit (⊤ : Subgroup G) x := by
  have he : orbit (⊤ : Subgroup G) x = univ := by
    apply eq_univ_of_forall
    intro y
    obtain ⟨g, rfl⟩ := exists_smul_eq G x y
    exact ⟨⟨g, trivial⟩, rfl⟩
  exact ⟨isClosed_univ, isConnected_iff_connectedSpace.mp isConnected_univ,
    he.symm ▸ isClosed_univ, μ, inferInstance, inferInstance, by simp [he]⟩

variable [IsTopologicalGroup G] [T2Space G] [T2Space X] [LocallyCompactSpace X]
  [SecondCountableTopology X] [BorelSpace X] [ContinuousSMul G X]
  [DiscreteTopology (stabilizer G x)]

include hc hρ hn μ in
/-- Measure classification for a unipotent flow implies equidistribution
of every trajectory of the flow. -/
theorem equidistributes_of_measure_classification
    (hclass : ∀ η : Measure X, IsProbabilityMeasure η →
      ErgodicSMul (Subgroup.oneParameterRange u h₀ hm) X η →
      η.HasClosedHomogeneousOrbit (Subgroup.oneParameterRange u h₀ hm)) :
    Equidistributes u x := by
  have := locallyCompactSpace_of_closed_linear hρ
  have := secondCountableTopology_of_closed_linear hρ
  obtain ⟨v, hu⟩ := exists_isPolynomialLine_of_unipotent hc h₀ hm hρ hn
  exact equidistributes_of_measure_classification_of_tight h₀ hm hρ hc hu hclass
    (eventually_timeAverageMeasure_bound_of_unipotent μ hρ x u hc h₀ hm hn x)
    ⟨⊤, hasFiniteVolumeOrbit_top μ x, fun _ ↦ trivial⟩

end Ratner
