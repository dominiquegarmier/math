module

public import Math.Dynamics.Ergodic.Linearization.PatchLimit
import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# First-order displacements of nearly equal group elements

Use the difference from one in the ambient algebra. Multiplication
becomes addition at first order. Conjugation acts linearly on the limit.
-/

@[expose] public section

open Set Filter Topology NormedSpace

attribute [local instance] TauCeti.normedAlgebraRatOfReal

namespace Ratner

variable {G R ι : Type*} [Group G] [NormedRing R] [NormedAlgebra ℝ R]
  [FiniteDimensional ℝ R] {ρ : G →* Rˣ} {l : Filter ι} {a : ι → ℝ}

/-- A derivative sends each limit of scaled differences to
the corresponding limit for the composite. -/
theorem tendsto_smul_sub_of_hasFDerivAt {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} {D : E →L[ℝ] F} {u : ι → E} {x v : E}
    (hd : HasFDerivAt f D x) (hu : Tendsto u l (𝓝 x))
    (hv : Tendsto (fun i ↦ a i • (u i - x)) l (𝓝 v)) :
    Tendsto (fun i ↦ a i • (f (u i) - f x)) l (𝓝 (D v)) := by
  have he := (Asymptotics.isBigO_refl a l).smul_isLittleO (hd.isLittleO.comp_tendsto hu)
  have hz := (Asymptotics.isLittleO_one_iff ℝ).mp (he.trans_isBigO (hv.isBigO_one ℝ))
  have h := hz.add ((D.continuous.tendsto _).comp hv)
  simpa only [Function.comp_def, smul_sub, map_sub, map_smul, sub_add_cancel, zero_add] using h

variable [TopologicalSpace G] {f g : ι → G} {u v : R}

/-- The group elements tend to one. The scaled differences from one
in the linear representation tend to `v`. -/
structure HasDisplacement (ρ : G →* Rˣ) (l : Filter ι) (a : ι → ℝ)
    (f : ι → G) (v : R) : Prop where
  tendsto : Tendsto f l (𝓝 1)
  scaled : Tendsto (fun i ↦ a i • ((ρ (f i)).val - 1)) l (𝓝 v)

namespace HasDisplacement

variable [IsTopologicalGroup G] (hρ : IsClosedEmbedding ρ)

omit [FiniteDimensional ℝ R] in
include hρ in
theorem mul (hf : HasDisplacement ρ l a f u) (hg : HasDisplacement ρ l a g v) :
    HasDisplacement ρ l a (fun i ↦ f i * g i) (u + v) := by
  refine ⟨by simpa using hf.tendsto.mul hg.tendsto, ?_⟩
  have ht : Tendsto (fun i ↦ (ρ (g i)).val) l (𝓝 (1 : R)) := by
    simpa [Function.comp_def] using
      ((Units.continuous_val.comp hρ.continuous).tendsto 1).comp hg.tendsto
  have h := (hf.scaled.mul ht).add hg.scaled
  rw [mul_one] at h
  refine h.congr' (Eventually.of_forall fun i ↦ ?_)
  simp only [map_mul, Units.val_mul, smul_mul_assoc, ← smul_add, sub_mul, one_mul]
  rw [sub_add_sub_cancel]

omit [FiniteDimensional ℝ R] in
include hρ in
theorem inv (hf : HasDisplacement ρ l a f u) :
    HasDisplacement ρ l a (fun i ↦ (f i)⁻¹) (-u) := by
  have ht : Tendsto (fun i ↦ (f i)⁻¹) l (𝓝 1) := by simpa using hf.tendsto.inv
  refine ⟨ht, ?_⟩
  have hv : Tendsto (fun i ↦ (ρ ((f i)⁻¹)).val) l (𝓝 (1 : R)) := by
    simpa [Function.comp_def] using
      ((Units.continuous_val.comp hρ.continuous).tendsto 1).comp ht
  have h := (hf.scaled.mul hv).neg
  rw [mul_one] at h
  refine h.congr' (Eventually.of_forall fun i ↦ ?_)
  simp only [map_inv, smul_mul_assoc, sub_mul, Units.mul_inv, one_mul, ← smul_neg,
    neg_sub]

theorem conj (hf : HasDisplacement ρ l a f u) (b : G) :
    HasDisplacement ρ l a (fun i ↦ b * f i * b⁻¹) (conjLinear (ρ b) u) := by
  refine ⟨by simpa using (hf.tendsto.const_mul b).mul_const b⁻¹, ?_⟩
  have hc := (conjLinear (ρ b)).continuous_of_finiteDimensional
  refine ((hc.tendsto _).comp hf.scaled).congr' (Eventually.of_forall fun i ↦ ?_)
  simp only [Function.comp_apply, map_smul, map_sub, map_mul, map_inv]
  change a i • ((ρ b).val * (ρ (f i)).val * (ρ b)⁻¹.val -
    (ρ b).val * 1 * (ρ b)⁻¹.val) = _
  simp only [mul_one, Units.mul_inv, Units.val_mul]

end HasDisplacement

/-- The derivative of the local logarithm at one is the identity. -/
theorem hasFDerivAt_log_one :
    HasFDerivAt log (ContinuousLinearMap.id ℝ R) (1 : R) := by
  have he : HasFDerivAt exp (ContinuousLinearMap.id ℝ R) 0 :=
    (hasStrictFDerivAt_exp_zero (𝕂 := ℝ) (𝔸 := R)).hasFDerivAt
  have hl := (analyticAt_log_one ℝ R).differentiableAt.hasFDerivAt
  have hl' : HasFDerivAt log (fderiv ℝ log (1 : R)) (exp (0 : R)) := by rwa [exp_zero]
  have hc := hl'.comp 0 he
  have hi : HasFDerivAt (fun x : R ↦ x)
      ((fderiv ℝ log (1 : R)).comp (ContinuousLinearMap.id ℝ R)) 0 :=
    hc.congr_of_eventuallyEq (Filter.EventuallyEq.symm (eventually_log_exp R))
  have hh := hi.unique (hasFDerivAt_id _)
  simp only [ContinuousLinearMap.comp_id] at hh
  rwa [← hh]

theorem HasDisplacement.log (hf : HasDisplacement ρ l a f u) (hρ : Continuous ρ) :
    Tendsto (fun i ↦ a i • NormedSpace.log (ρ (f i)).val) l (𝓝 u) := by
  have ht : Tendsto (fun i ↦ (ρ (f i)).val) l (𝓝 (1 : R)) := by
    simpa [Function.comp_def] using
      ((Units.continuous_val.comp hρ).tendsto 1).comp hf.tendsto
  simpa only [log_one, sub_zero, ContinuousLinearMap.id_apply] using
    tendsto_smul_sub_of_hasFDerivAt hasFDerivAt_log_one ht hf.scaled

/-- The right translate to the identity of the derivative of `exp`. -/
noncomputable def expDiff (x y : R) : R := fderiv ℝ exp x y * exp (-x)

theorem continuous_expDiff : Continuous (fun p : R × R ↦ expDiff p.1 p.2) := by
  have hf : Continuous (fderiv ℝ (exp : R → R)) := continuous_iff_continuousAt.mpr
    fun x ↦ (exp_analytic x).fderiv.continuousAt
  exact ((hf.comp continuous_fst).clm_apply continuous_snd).mul
    (exp_continuous.comp continuous_fst.neg)

omit [FiniteDimensional ℝ R] in
@[simp] theorem expDiff_zero (x : R) : expDiff x 0 = 0 := by simp [expDiff]

@[simp] theorem expDiff_zero_left (v : R) : expDiff 0 v = v := by
  have he : HasFDerivAt exp (ContinuousLinearMap.id ℝ R) 0 :=
    (hasStrictFDerivAt_exp_zero (𝕂 := ℝ) (𝔸 := R)).hasFDerivAt
  simp [expDiff, he.fderiv]

variable [IsTopologicalGroup G]

/-- The displacement of a perturbed exponential is its derivative
translated back to the identity on the right. -/
theorem hasDisplacement_linearExp (hρ : IsClosedEmbedding ρ)
    {b : ι → R} (ht : Tendsto b l (𝓝 u))
    (hv : Tendsto (fun i ↦ a i • (b i - u)) l (𝓝 v))
    (hb : ∀ᶠ i in l, b i ∈ linearTangent ρ ⊤) (hu : u ∈ linearTangent ρ ⊤) :
    HasDisplacement ρ l a (fun i ↦ linearExp ρ (b i) * (linearExp ρ u)⁻¹) (expDiff u v) := by
  refine ⟨by simpa using (tendsto_linearExp hρ ht hb hu).mul_const (linearExp ρ u)⁻¹, ?_⟩
  have ho : IsClosed ((⊤ : Subgroup G) : Set G) := isClosed_univ
  have hd := tendsto_smul_sub_of_hasFDerivAt
    (exp_analytic u (𝕂 := ℝ)).differentiableAt.hasFDerivAt ht hv
  refine (hd.mul_const (exp (-u))).congr' ?_
  filter_upwards [hb] with i hi
  simp only [smul_mul_assoc, sub_mul, map_mul, map_inv,
    (linearExp_mem hρ ho hi).2, (linearExp_mem hρ ho hu).2, Units.val_mul,
    ← TauCeti.expUnit_neg, TauCeti.expUnit_coe]
  rw [← exp_add_of_commute (Commute.refl u).neg_right, add_neg_cancel, exp_zero]

end Ratner
