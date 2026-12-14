module

public import Math.LinearAlgebra.Unipotent.Maximum.Selection
public import Math.LinearAlgebra.Unipotent.Maximal
public import Math.Topology.Algebra.Group.Unipotent
public import TauCeti.Geometry.Lie.Subgroup.Units

/-!
# Limits of conjugates of a unipotent subgroup

Take limits of convergent paths whose values lie in the successive
conjugate subgroups. The limits form a subgroup. Translation of the
parameter shows that the conjugating flow normalizes this subgroup.
Limits of tangent vectors give tangent vectors of the closed identity
component by continuity of the exponential.
-/

@[expose] public section

open Filter Topology Set Module
open Matrix (GeneralLinearGroup)
open scoped Matrix.Norms.Operator

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] TauCeti.normedAlgebraRatOfReal

namespace Ratner

section Group

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {V : Subgroup G} {w : ℝ → G}

/-- Limits of convergent choices from the subgroups `w(t) V w(t)⁻¹`. -/
def conjugateLimit (V : Subgroup G) (w : ℝ → G) : Subgroup G where
  carrier := {x | ∃ f : ℝ → G, (∀ᶠ t in atTop, f t ∈ V) ∧
    Tendsto (fun t ↦ w t * f t * (w t)⁻¹) atTop (𝓝 x)}
  one_mem' := ⟨fun _ ↦ 1, Eventually.of_forall fun _ ↦ V.one_mem, by simpa using
    (tendsto_const_nhds (x := (1 : G)) (f := (atTop : Filter ℝ)))⟩
  mul_mem' := by
    rintro x y ⟨f, hf, hx⟩ ⟨g, hg, hy⟩
    refine ⟨fun t ↦ f t * g t, (hf.and hg).mono fun _ h ↦ V.mul_mem h.1 h.2, ?_⟩
    simpa only [mul_assoc, inv_mul_cancel_left] using hx.mul hy
  inv_mem' := by
    rintro x ⟨f, hf, hx⟩
    refine ⟨fun t ↦ (f t)⁻¹, hf.mono fun _ h ↦ V.inv_mem h, ?_⟩
    simpa only [mul_inv_rev, inv_inv, mul_assoc] using hx.inv

/-- Conjugation by the flow preserves its limit subgroup. -/
theorem mem_normalizer_conjugateLimit
    (h0 : w 0 = 1) (hm : ∀ a b, w (a + b) = w a * w b) (s : ℝ) :
    w s ∈ Subgroup.normalizer (conjugateLimit V w : Set G) := by
  have hc (a : ℝ) {x : G} (hx : x ∈ conjugateLimit V w) :
      w a * x * (w a)⁻¹ ∈ conjugateLimit V w := by
    obtain ⟨f, hf, hx⟩ := hx
    have ht : Tendsto (fun t : ℝ ↦ t - a) atTop atTop := by
      apply tendsto_atTop.2
      intro b
      filter_upwards [eventually_ge_atTop (b + a)] with t ht
      exact le_sub_iff_add_le.mpr ht
    refine ⟨fun t ↦ f (t - a), ht.eventually hf, ?_⟩
    apply (((hx.comp ht).const_mul (w a)).mul_const (w a)⁻¹).congr
    intro t
    have he : w a * w (t - a) = w t := by rw [← hm, add_sub_cancel]
    simp only [Function.comp_apply]
    rw [← mul_assoc, ← mul_assoc, he, mul_assoc, ← mul_inv_rev, he]
  apply Subgroup.mem_normalizer_iff.mpr
  intro x
  refine ⟨hc s, fun h ↦ ?_⟩
  have he : w (-s) = (w s)⁻¹ := eq_inv_of_mul_eq_one_left (by rw [← hm, neg_add_cancel, h0])
  simpa only [he, inv_inv, mul_assoc, inv_mul_cancel_left, inv_mul_cancel, mul_one] using hc (-s) h

/-- The identity component of the closure of the limit subgroup. -/
noncomputable def connectedConjugateLimit (V : Subgroup G) (w : ℝ → G) : Subgroup G :=
  (conjugateLimit V w).topologicalClosure.ambientConnectedComponentOfOne

theorem isClosed_connectedConjugateLimit (V : Subgroup G) (w : ℝ → G) :
    IsClosed (connectedConjugateLimit V w : Set G) :=
  Subgroup.isClosed_ambientConnectedComponentOfOne (Subgroup.isClosed_topologicalClosure _)

theorem connectedSpace_connectedConjugateLimit (V : Subgroup G) (w : ℝ → G) :
    ConnectedSpace (connectedConjugateLimit V w) :=
  isConnected_iff_connectedSpace.mp ⟨⟨1, Subgroup.one_mem _⟩,
    Subgroup.isPreconnected_ambientConnectedComponentOfOne _⟩

/-- Every closed condition on all conjugates passes to the limit. -/
theorem connectedConjugateLimit_subset {S : Set G} (hs : IsClosed S)
    (h : ∀ t, ∀ v ∈ V, w t * v * (w t)⁻¹ ∈ S) :
    (connectedConjugateLimit V w : Set G) ⊆ S := by
  apply Set.Subset.trans (Subgroup.ambientConnectedComponentOfOne_le
    (conjugateLimit V w).topologicalClosure)
  apply closure_minimal _ hs
  rintro x ⟨f, hf, hx⟩
  exact hs.mem_of_tendsto hx (hf.mono fun t ht ↦ h _ _ ht)

/-- The flow also normalizes the closed connected limit. -/
theorem mem_normalizer_connectedConjugateLimit
    (h0 : w 0 = 1) (hm : ∀ a b, w (a + b) = w a * w b) (s : ℝ) :
    w s ∈ Subgroup.normalizer (connectedConjugateLimit V w : Set G) := by
  suffices Subgroup.normalizer (conjugateLimit V w : Set G) ≤
      Subgroup.normalizer (connectedConjugateLimit V w : Set G) from
    this (mem_normalizer_conjugateLimit h0 hm s)
  rw [Subgroup.le_normalizer_iff]
  intro g hg
  let f := fun x ↦ g * x * g⁻¹
  have hc : Continuous f := by unfold f; fun_prop
  have hd : MapsTo f (conjugateLimit V w) (conjugateLimit V w) :=
    fun _ h ↦ (Subgroup.mem_normalizer_iff.mp hg _).mp h
  exact Subgroup.mapsTo_ambientConnectedComponentOfOne hc (hd.closure hc) (by simp)

end Group

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A]
  {V : Subgroup Aˣ} {w : ℝ → Aˣ}

private theorem expUnit_mem_conjugateLimit (hV : IsClosed (V : Set Aˣ))
    {x : A} (hx : x ∈ selectionLimit
      (fun t ↦ V.linearLieSubalgebra.toSubmodule.map (conjLinear (w t)))) :
    TauCeti.expUnit x ∈ conjugateLimit V w := by
  have := FiniteDimensional.completeSpace ℝ A
  obtain ⟨f, hf, ht⟩ := hx
  let u := fun t ↦ TauCeti.expUnit (conjLinear (w t)⁻¹ (f t))
  refine ⟨u, ?_, ?_⟩
  · filter_upwards [hf] with t h
    obtain ⟨y, hy, he⟩ := h
    have hm := Subgroup.mem_linearLieAlgebra_iff.mp
      ((Subgroup.mem_linearLieSubalgebra_iff hV).mp hy) 1
    unfold u
    rwa [← he, ← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one, one_apply_eq_self,
      ← one_smul ℝ y]
  · apply (TauCeti.continuous_expUnit.continuousAt.tendsto.comp ht).congr
    intro t
    apply Units.ext
    rw [Function.comp_apply, Units.val_mul, Units.val_mul]
    unfold u
    rw [TauCeti.expUnit_coe, TauCeti.expUnit_coe, ← NormedSpace.exp_units_conj]
    change NormedSpace.exp (f t) =
      NormedSpace.exp (conjLinear (w t) (conjLinear (w t)⁻¹ (f t)))
    rw [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one, one_apply_eq_self]

/-- The limits of tangent vectors are tangent to the closed connected
limit of the conjugate subgroups. -/
theorem selectionLimit_le_lie_conjugateLimit (hV : IsClosed (V : Set Aˣ)) (w : ℝ → Aˣ) :
    selectionLimit (fun t ↦ V.linearLieSubalgebra.toSubmodule.map (conjLinear (w t))) ≤
      (connectedConjugateLimit V w).linearLieSubalgebra.toSubmodule := by
  have := FiniteDimensional.completeSpace ℝ A
  intro x hx
  rw [LieSubalgebra.mem_toSubmodule,
    Subgroup.mem_linearLieSubalgebra_iff (isClosed_connectedConjugateLimit V w),
    Subgroup.mem_linearLieAlgebra_iff]
  let f := fun t : ℝ ↦ TauCeti.expUnit (t • x)
  have hf : Continuous f := TauCeti.continuous_expUnit.comp (continuous_id.smul continuous_const)
  have hs : range f ⊆ ((conjugateLimit V w).topologicalClosure : Set Aˣ) :=
    range_subset_iff.mpr fun t ↦ Subgroup.le_topologicalClosure _ <|
      expUnit_mem_conjugateLimit hV (Submodule.smul_mem _ t hx)
  apply range_subset_iff.mp
  unfold connectedConjugateLimit
  rw [Subgroup.coe_ambientConnectedComponentOfOne]
  exact (isPreconnected_range hf).subset_connectedComponentIn ⟨0, by simp [f]⟩ hs

/-- Conjugation by a real unipotent flow cannot decrease the Lie
dimension of the closed connected limit. -/
theorem finrank_le_lie_connectedConjugateLimit {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U : Subgroup (GeneralLinearGroup ι ℝ)} {u : ℝ → GeneralLinearGroup ι ℝ}
    (hU : IsClosed (U : Set (GeneralLinearGroup ι ℝ))) (hu : Continuous u) (h0 : u 0 = 1)
    (hm : ∀ s t, u (s + t) = u s * u t) (hn : ∀ t, IsNilpotent ((u t).val - 1)) :
    finrank ℝ U.linearLieSubalgebra.toSubmodule ≤
      finrank ℝ (connectedConjugateLimit U u).linearLieSubalgebra.toSubmodule := by
  let W := U.linearLieSubalgebra.toSubmodule
  let b := finBasis ℝ W
  let f := fun t k ↦ conjLinear (u t) (b k).val
  apply le_trans _ (Submodule.finrank_mono (selectionLimit_le_lie_conjugateLimit hU u))
  apply le_finrank_selectionLimit_of_polynomial (f := f)
  · intro k i j
    obtain ⟨p, _, hp⟩ := isPolynomialPath_unipotent_conj_matrix (ρ := MonoidHom.id _)
      continuous_id hu h0 hm hn (b k).val (i, j)
    refine ⟨p, fun t ↦ ?_⟩
    have hi : u (-t) = (u t)⁻¹ := eq_inv_of_mul_eq_one_left (by rw [← hm, neg_add_cancel, h0])
    rw [hp]
    change ((u t).val * (b k).val * (u (-t)).val) i j = _
    rw [hi]
    rfl
  · apply Eventually.of_forall
    intro t
    apply (b.linearIndependent.map' W.subtype W.ker_subtype).map' (conjLinear (u t))
    apply LinearMap.ker_eq_bot.mpr
    have he : Function.LeftInverse (conjLinear (u t)⁻¹) (conjLinear (u t)) := fun x ↦ by
      rw [← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one, one_apply_eq_self]
    exact he.injective
  exact Eventually.of_forall fun t k ↦ ⟨_, (b k).property, rfl⟩

end Ratner
