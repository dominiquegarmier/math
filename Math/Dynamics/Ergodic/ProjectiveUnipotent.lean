/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Dynamics.Ergodic.Conservative
public import Mathlib.LinearAlgebra.Projectivization.Action
public import Mathlib.MeasureTheory.Group.Action
public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.Topology.Algebra.Group.Quotient
public import TauCeti.Topology.Algebra.Projectivization
import TauCeti.MeasureTheory.Measure.Support

/-!
# Recurrence of unipotent maps on real projective space

Let `T = 1 + N` with `N` nilpotent. Suppose `N ^ (k + 1)` is the last power
that does not kill a vector `v`. Under iteration, `N ^ k` applied to the vector
grows linearly, while `N ^ (k + 1)` applied to it stays constant. The ratio of
their norms depends only on the line. Thus a recurrent line lies in the kernel of `N`.

Poincaré recurrence then puts the support of every finite invariant measure
in the fixed point set.
-/

public section

open Filter MeasureTheory Set
open scoped Topology LinearAlgebra.Projectivization

namespace Projectivization

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

private theorem norm_lt_mul_rep_mk_iff (A B : Module.End ℝ V) (c : ℝ)
    (v : V) (hv : v ≠ 0) :
    ‖A (mk ℝ v hv).rep‖ < c * ‖B (mk ℝ v hv).rep‖ ↔ ‖A v‖ < c * ‖B v‖ := by
  obtain ⟨a, ha⟩ := exists_smul_eq_mk_rep ℝ v hv
  rw [← ha, Units.smul_def, map_smul, map_smul, norm_smul, norm_smul, mul_left_comm c]
  exact mul_lt_mul_iff_right₀ (norm_pos_iff.mpr a.ne_zero)

private theorem isOpen_norm_lt_mul_rep {A B : Module.End ℝ V} (hA : Continuous A)
    (hB : Continuous B) (c : ℝ) :
    IsOpen {p : ℙ ℝ V | ‖A p.rep‖ < c * ‖B p.rep‖} := by
  rw [← isQuotientMap_mk'.isOpen_preimage]
  simp only [preimage_ofPred_eq, mk'_eq_mk, norm_lt_mul_rep_mk_iff]
  exact isOpen_lt (hA.comp continuous_subtypeVal).norm
    (continuous_const.mul (hB.comp continuous_subtypeVal).norm)

variable {T : Module.End ℝ V}

private theorem iterate_map_mk (hT : Function.Injective T) (v : V) (hv : v ≠ 0) (n : ℕ) :
    (map T hT)^[n] (mk ℝ v hv) =
      mk ℝ ((T ^ n) v) (by
        have hi : Function.Injective (T ^ n) := by
          simpa only [Function.Injective, pow_apply_eq_iterate] using hT.iterate n
        exact map_zero (T ^ n) ▸ hi.ne hv) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, map_mk]
    simp only [pow_succ', mul_apply_eq_comp]

/-- On two successive levels of the nilpotent filtration, iteration acts by a shear. -/
private theorem pow_apply_shear (T : Module.End ℝ V) {v : V} {k : ℕ}
    (h : ((T - 1) ^ (k + 2)) v = 0) (n : ℕ) :
    ((T - 1) ^ k) ((T ^ n) v) =
        ((T - 1) ^ k) v + (n : ℝ) • ((T - 1) ^ (k + 1)) v ∧
      ((T - 1) ^ (k + 1)) ((T ^ n) v) = ((T - 1) ^ (k + 1)) v := by
  let N := T - 1
  have step (j : ℕ) (w : V) : (N ^ j) (T w) = (N ^ j) w + (N ^ (j + 1)) w := by
    rw [pow_succ, mul_apply_eq_comp]
    simp [N, map_sub]
  have hz (m : ℕ) : (N ^ (k + 2)) ((T ^ m) v) = 0 := by
    have hc : Commute N T := (Commute.refl T).sub_left (Commute.one_left T)
    rw [← mul_apply_eq_comp, ((hc.pow_left _).pow_right _).eq, mul_apply_eq_comp,
      h, map_zero]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ' T, mul_apply_eq_comp, step k, step (k + 1), hz, ih.1, ih.2]
    simp [add_smul, add_assoc]

private theorem lower_nilpotent_order (hi : Function.Injective T) (hc : Continuous T)
    {v : V} (hv : v ≠ 0)
    (hr : ∀ s ∈ 𝓝 (mk ℝ v hv), ∃ᶠ n in atTop, (map T hi)^[n] (mk ℝ v hv) ∈ s)
    {k : ℕ} (hk : ((T - 1) ^ (k + 2)) v = 0) : ((T - 1) ^ (k + 1)) v = 0 := by
  let N := T - 1
  have hN (j : ℕ) : Continuous ⇑(N ^ j) := by
    have h : Continuous ⇑N := hc.sub continuous_id
    have he : ⇑(N ^ j) = (⇑N)^[j] := funext (pow_apply_eq_iterate N j)
    rw [he]
    exact h.iterate j
  by_contra h
  let a := (N ^ k) v
  let b := (N ^ (k + 1)) v
  have hb : 0 < ‖b‖ := norm_pos_iff.mpr h
  obtain ⟨c, hc⟩ := exists_gt (‖a‖ / ‖b‖)
  have hu := (isOpen_norm_lt_mul_rep (hN k) (hN (k + 1)) c).mem_nhds
    ((norm_lt_mul_rep_mk_iff _ _ _ v hv).2 ((div_lt_iff₀ hb).mp hc))
  have hlarge : ∀ᶠ n : ℕ in atTop, c * ‖b‖ + ‖a‖ < (n : ℝ) * ‖b‖ := by
    filter_upwards [tendsto_natCast_atTop_atTop.eventually
      (eventually_gt_atTop ((c * ‖b‖ + ‖a‖) / ‖b‖))] with n hn
    exact (div_lt_iff₀ hb).mp hn
  obtain ⟨n, hn, hgt⟩ := ((hr _ hu).and_eventually hlarge).exists
  rw [iterate_map_mk, mem_ofPred_eq, norm_lt_mul_rep_mk_iff] at hn
  obtain ⟨ha, hb'⟩ := pow_apply_shear T hk n
  rw [ha, hb'] at hn
  have hle := norm_sub_le (a + (n : ℝ) • b) a
  rw [add_sub_cancel_left, norm_smul, Real.norm_natCast] at hle
  exact hgt.not_ge (hle.trans (add_le_add_left hn.le _))

/-- A recurrent line of a unipotent map consists of fixed vectors. -/
theorem fixed_rep_of_recurrent_of_isNilpotent_sub_one (hi : Function.Injective T)
    (hc : Continuous T) (hu : IsNilpotent (T - 1)) (p : ℙ ℝ V)
    (hr : ∀ s ∈ 𝓝 p, ∃ᶠ n in atTop, (map T hi)^[n] p ∈ s) :
    T p.rep = p.rep := by
  obtain ⟨k, hk⟩ := hu
  have h : ((T - 1) ^ k) p.rep = 0 := by rw [hk, LinearMap.zero_apply]
  have hr' : ∀ s ∈ 𝓝 (mk ℝ p.rep p.rep_ne_zero),
      ∃ᶠ n in atTop, (map T hi)^[n] (mk ℝ p.rep p.rep_ne_zero) ∈ s := by
    rwa [mk_rep]
  clear hk
  induction k with
  | zero => exact (p.rep_ne_zero (by simpa using h)).elim
  | succ k ih =>
    cases k with
    | zero => simpa [sub_eq_zero] using h
    | succ j => exact ih (lower_nilpotent_order hi hc p.rep_ne_zero hr' h)

variable [SecondCountableTopology V]

section Measure

variable [MeasurableSpace (ℙ ℝ V)] [OpensMeasurableSpace (ℙ ℝ V)]
  {μ : Measure (ℙ ℝ V)}

/-- A conservative unipotent transformation fixes all vectors on every line in the support.
In particular this applies to a unipotent map that preserves a probability measure. -/
theorem fixed_rep_of_mem_support_of_isNilpotent_sub_one (hi : Function.Injective T)
    (hc : Continuous T) (hu : IsNilpotent (T - 1)) (hμ : Conservative (map T hi) μ)
    {p : ℙ ℝ V} (hp : p ∈ μ.support) : T p.rep = p.rep := by
  have hclosed : IsClosed {q : ℙ ℝ V | T q.rep = q.rep} := by
    rw [← isQuotientMap_mk'.isClosed_preimage]
    have he : mk' ℝ ⁻¹' {q : ℙ ℝ V | T q.rep = q.rep} =
        {v : {v : V // v ≠ 0} | T v.val = v.val} := by
      ext v
      obtain ⟨a, ha⟩ := exists_smul_eq_mk_rep ℝ v.val v.property
      rw [mem_preimage, mk'_eq_mk, mem_ofPred_eq, mem_ofPred_eq, ← ha, Units.smul_def, map_smul]
      exact smul_right_injective _ a.ne_zero |>.eq_iff
    rw [he]
    exact isClosed_eq (hc.comp continuous_subtypeVal) continuous_subtypeVal
  refine Measure.support_subset_of_isClosed hclosed ?_ hp
  exact hμ.ae_frequently_mem_of_mem_nhds.mono fun q hq ↦
    fixed_rep_of_recurrent_of_isNilpotent_sub_one hi hc hu q hq

end Measure

variable {G : Type*} [Group G] [DistribMulAction G V] [SMulCommClass G ℝ V]

variable [ContinuousConstSMul G V]

/-- A continuous equivariant map into projective space sends the support of a finite
invariant measure into lines fixed pointwise by the subgroup generated by unipotent elements.
The same support works for every generator, even for an uncountable family. -/
theorem smul_rep_eq_of_mem_support_of_mem_closure_unipotent
    {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    [SMul G X] [MeasurableConstSMul G X] {ν : Measure X} [IsFiniteMeasure ν]
    [SMulInvariantMeasure G X ν] {f : X → ℙ ℝ V} (hf : Continuous f)
    (he : ∀ g : G, ∀ x : X, f (g • x) = g • f x) {x : X} (hx : x ∈ ν.support)
    {g : G} (hg : g ∈ Subgroup.closure
      {a : G | IsNilpotent (DistribMulAction.toModuleEnd ℝ V a - 1)}) :
    g • (f x).rep = (f x).rep := by
  borelize (ℙ ℝ V)
  have hm : MeasurePreserving f ν (ν.map f) := ⟨hf.measurable, rfl⟩
  have hp := Measure.mem_support_map_of_continuousAt hf.measurable.aemeasurable
    hf.continuousAt hx
  refine MulAction.mem_stabilizer_iff.mp (Subgroup.closure_le _ |>.mpr ?_ <| hg)
  intro a ha
  let T := DistribMulAction.toModuleEnd ℝ V a
  have hi : Function.Injective T := (DistribMulAction.toLinearEquiv ℝ V a).injective
  have hc : Continuous T := continuous_const_smul a
  have hs : Function.Semiconj f (a • ·) (map T hi) := fun y ↦ he a y
  have hmap := hm.of_semiconj (measurePreserving_smul a ν) hs (continuous_map hi hc).measurable
  exact fixed_rep_of_mem_support_of_isNilpotent_sub_one hi hc ha hmap.conservative hp

omit [ContinuousConstSMul G V] in
/-- **Borel density for lines.** Suppose the elements acting unipotently generate `G`.
If `G ⧸ Γ` has a nonzero finite invariant measure, then every line preserved by `Γ`
is fixed pointwise by `G`. -/
theorem smul_rep_eq_of_quotient_of_closure_unipotent_eq_top
    [TopologicalSpace G] [ContinuousSMul G V] {Γ : Subgroup G}
    [HereditarilyLindelofSpace (G ⧸ Γ)] [MeasurableSpace (G ⧸ Γ)]
    [OpensMeasurableSpace (G ⧸ Γ)] [MeasurableConstSMul G (G ⧸ Γ)]
    (ν : Measure (G ⧸ Γ)) [IsFiniteMeasure ν] [NeZero ν] [SMulInvariantMeasure G (G ⧸ Γ) ν]
    (hG : Subgroup.closure {a : G | IsNilpotent (DistribMulAction.toModuleEnd ℝ V a - 1)} = ⊤)
    {p : ℙ ℝ V} (hp : ∀ γ ∈ Γ, γ • p = p) (g : G) : g • p.rep = p.rep := by
  have hrel : ∀ a b : G, (QuotientGroup.leftRel Γ) a b → a • p = b • p := by
    intro a b hab
    have h := hp _ (QuotientGroup.leftRel_apply.mp hab)
    rwa [mul_smul, inv_smul_eq_iff, eq_comm] at h
  let f : G ⧸ Γ → ℙ ℝ V := fun x ↦ Quotient.liftOn' x (fun a : G ↦ a • p) hrel
  have hf : Continuous f := by
    apply (QuotientGroup.isQuotientMap_mk Γ).continuous_iff.mpr
    suffices Continuous (fun a : G ↦ a • p) from this
    rw [← mk_rep p]
    simp only [smul_mk]
    exact continuous_mk (continuous_id.smul continuous_const) _
  have he (a : G) (x : G ⧸ Γ) : f (a • x) = a • f x := by
    induction x using QuotientGroup.induction_on with
    | _ b => exact mul_smul a b p
  obtain ⟨x, hx⟩ := Measure.nonempty_support (NeZero.ne ν)
  have hfix (a : G) : a • (f x).rep = (f x).rep :=
    smul_rep_eq_of_mem_support_of_mem_closure_unipotent hf he hx (hG ▸ Subgroup.mem_top a)
  obtain ⟨a, ha⟩ := MulAction.exists_smul_eq G x (QuotientGroup.mk (1 : G) : G ⧸ Γ)
  have hpx : p = f x := by
    calc
      p = f (QuotientGroup.mk (1 : G)) := (one_smul G p).symm
      _ = a • f x := by rw [← ha, he]
      _ = f x := by
        conv_lhs => rw [← mk_rep (f x), smul_mk]
        exact (mk_eq_mk_iff ℝ _ _ _ _).2 ⟨1, by rw [one_smul, hfix]⟩ |>.trans (mk_rep _)
  rw [hpx, hfix]


end Projectivization
