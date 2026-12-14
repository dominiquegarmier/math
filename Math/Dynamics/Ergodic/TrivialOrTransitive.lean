module

public import Math.Dynamics.Ergodic.PeriodicOrbit

/-!
# Homogeneity for the trivial group and the whole group
-/

public section

open MeasureTheory Set MulAction

namespace Ratner

variable {G X : Type*} [Group G] [TopologicalSpace G] [TopologicalSpace X]
  [MulAction G X] [MeasurableSpace X]

omit [TopologicalSpace G] in
/-- The trivial flow has the trivial image subgroup. -/
theorem oneParameterRange_one :
    Subgroup.oneParameterRange (fun _ ↦ (1 : G)) rfl (by simp) = ⊥ := by
  ext g
  change (∃ _ : ℝ, 1 = g) ↔ g = 1
  simp [eq_comm]

/-- The orbit of the whole group through any point of a transitive space
is the entire space. -/
theorem hasHomogeneousOrbitClosure_top [ConnectedSpace G] [IsPretransitive G X]
    {μ : Measure X} [IsProbabilityMeasure μ]
    (hμ : ∀ g : G, MeasurePreserving (fun x : X ↦ g • x) μ μ) (x : X) :
    HasHomogeneousOrbitClosure (⊤ : Subgroup G) x := by
  have ho : orbit (⊤ : Subgroup G) x = univ := by
    apply eq_univ_of_forall
    intro y
    obtain ⟨g, hg⟩ := exists_smul_eq G x y
    exact ⟨⟨g, trivial⟩, hg⟩
  have hc : ConnectedSpace (⊤ : Subgroup G) :=
    isConnected_iff_connectedSpace.mp isConnected_univ
  refine ⟨⊤, le_rfl, isClosed_univ, hc, ?_, μ, inferInstance, ?_, fun g ↦ hμ g.val⟩ <;>
    simp [ho]

variable [HasOuterApproxClosed X] [FirstCountableTopology G]
  [IsTopologicalGroup G] [BorelSpace X] [T2Space X] [ContinuousSMul G X]

/-- Each orbit for the trivial group is periodic. -/
theorem hasHomogeneousOrbitClosure_bot (x : X) :
    HasHomogeneousOrbitClosure (⊥ : Subgroup G) x := by
  rw [← oneParameterRange_one]
  exact (equidistributes_of_return continuous_const rfl (by simp) zero_lt_one
    (one_smul G x)).hasHomogeneousOrbitClosure rfl (by simp)

/-- Every probability ergodic for the trivial group has homogeneous support. -/
theorem hasClosedHomogeneousOrbit_bot [SecondCountableTopology X]
    {ν : Measure X}
    [IsProbabilityMeasure ν] [ErgodicSMul (⊥ : Subgroup G) X ν] :
    ν.HasClosedHomogeneousOrbit (⊥ : Subgroup G) := by
  rw [← oneParameterRange_one] at *
  apply hasClosedHomogeneousOrbit_of_returns continuous_const
  have he : {y : X | ∃ t : ℝ, 0 < t ∧ (1 : G) • y = y} = univ :=
    eq_univ_of_forall fun y ↦ ⟨1, zero_lt_one, one_smul G y⟩
  rw [he, measure_univ]
  exact one_ne_zero

end Ratner
