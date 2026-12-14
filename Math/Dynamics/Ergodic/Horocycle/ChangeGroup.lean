module

public import Math.Dynamics.Ergodic.Action.ChangeGroup
public import Math.Dynamics.Ergodic.Horocycle.Equidistribution

/-!
# Real horocycles in different coordinates

A continuous group isomorphism can change the fixed line, the speed,
and the direction of time of the flow.
-/

public section

open MeasureTheory Set Matrix.SpecialLinearGroup
open scoped MatrixGroups

namespace Ratner.Horocycle

variable {G X : Type*} [Group G] [TopologicalSpace G] [TopologicalSpace X]
  [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
  [MulAction G X] [ContinuousSMul G X] [MulAction.IsPretransitive G X]
  [MeasurableSpace X] [BorelSpace X]
  (μ : Measure X) [IsProbabilityMeasure μ] [SMulInvariantMeasure G X μ]
  (e : SL(2, ℝ) ≃ₜ* G)

include μ

/-- Classification for the image of the upper flow under an isomorphism. -/
theorem classification_image {ν : Measure X} [IsProbabilityMeasure ν]
    [ErgodicSMul (upperSubgroup.map e.toMulEquiv.toMonoidHom) X ν] :
    ν.HasClosedHomogeneousOrbit (upperSubgroup.map e.toMulEquiv.toMonoidHom) := by
  let φ := e.toMulEquiv.toMonoidHom
  let _ := MulAction.compHom X φ
  have : ContinuousSMul SL(2, ℝ) X := MulAction.continuousSMul_compHom (f := φ) e.continuous
  have : MulAction.IsPretransitive SL(2, ℝ) X :=
    MulAction.isPretransitive_compHom (f := φ) e.surjective
  have := smulInvariantMeasure_compHom φ μ
  have : ErgodicSMul upperSubgroup X ν :=
    ergodicSMul_of_map φ (fun _ _ ↦ rfl) upperSubgroup
  exact hasClosedHomogeneousOrbit_map φ (fun _ _ ↦ rfl) e.continuous
    e.toHomeomorph.isClosedMap (ratner_measure_classification μ)

variable [∀ y : X, DiscreteTopology (MulAction.stabilizer G y)]

/-- Equidistribution for either orientation and any nonzero speed. -/
theorem equidistribution_image (x : X) : Equidistributes (e ∘ upper) x := by
  let φ := e.toMulEquiv.toMonoidHom
  let _ := MulAction.compHom X φ
  have : ContinuousSMul SL(2, ℝ) X := MulAction.continuousSMul_compHom (f := φ) e.continuous
  have : MulAction.IsPretransitive SL(2, ℝ) X :=
    MulAction.isPretransitive_compHom (f := φ) e.surjective
  have := smulInvariantMeasure_compHom φ μ
  have := fun x : X ↦ discreteTopology_stabilizer_compHom φ e.continuous e.injective x
  exact equidistributes_map φ (fun _ _ ↦ rfl) e.continuous e.toHomeomorph.isClosedMap
    (ratner_equidistribution μ x)

/-- Orbit closure for the image of the upper subgroup. -/
theorem orbit_closure_image (x : X) :
    HasHomogeneousOrbitClosure (upperSubgroup.map e.toMulEquiv.toMonoidHom) x := by
  have h0 : (e ∘ upper) 0 = 1 := by simp [upper]
  have hm : ∀ s t, (e ∘ upper) (s + t) = (e ∘ upper) s * (e ∘ upper) t :=
    fun s t ↦ by simp [upper, transvection_add]
  have he : upperSubgroup.map e.toMulEquiv.toMonoidHom =
      Subgroup.oneParameterRange (e ∘ upper) h0 hm := by
    ext g
    constructor
    · rintro ⟨_, ⟨t, rfl⟩, rfl⟩
      exact ⟨t, rfl⟩
    · rintro ⟨t, rfl⟩
      exact ⟨_, ⟨t, rfl⟩, rfl⟩
  rw [he]
  exact (equidistribution_image μ e x).hasHomogeneousOrbitClosure h0 hm

end Ratner.Horocycle
