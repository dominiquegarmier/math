module

public import Math.LinearAlgebra.InvariantTests.Lift
public import Math.LinearAlgebra.SplitSelection.PolynomialTail
import Math.MeasureTheory.Polynomial.Family
import Mathlib.Analysis.Matrix.Normed

/-!
# Extending a polynomial matrix arc

Suppose an arc starts at the identity and belongs to a subgroup on
a short interval. The equations of an algebraic subgroup extend to
all times. Past the last singular time, the ratios of values belong
to its identity component, and thus to the original subgroup.
-/

public section

open Matrix Set Filter Topology
open scoped Matrix.Norms.Operator

namespace Ratner

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ℕ}
  {P : ℝ → Matrix ι ι ℝ} {F : Subgroup (GeneralLinearGroup ι ℝ)} {δ : ℝ}

private theorem embedding_val :
    IsEmbedding (Units.val : GeneralLinearGroup ι ℝ → Matrix ι ι ℝ) :=
  Units.isOpenEmbedding_val.isEmbedding

private theorem exists_algebraic_extension
    (hp : IsPolynomialPath d (fun t ↦ Function.uncurry (P t))) (h0 : P 0 = 1)
    (hd : 0 < δ) (hf : ∀ t ∈ Icc 0 δ, ∃ g ∈ F, g.val = P t) :
    ∃ H : Subgroup (GeneralLinearGroup ι ℝ), H.ambientConnectedComponentOfOne ≤ F ∧
      ∀ (t : ℝ) (g : GeneralLinearGroup ι ℝ), g.val = P t → g ∈ H := by
  let c := matrixCoordinates (MonoidHom.id (GeneralLinearGroup ι ℝ))
  let S := (fun t ↦ Function.uncurry (P t)) '' Icc (0 : ℝ) δ
  have hs : S ⊆ c '' (F : Set (GeneralLinearGroup ι ℝ)) := by
    rintro _ ⟨t, ht, rfl⟩
    obtain ⟨g, hg, he⟩ := hf t ht
    exact ⟨g, hg, congrArg Function.uncurry he⟩
  obtain ⟨H, ha, hh, he⟩ := exists_algebraic_subgroup_of_semialgebraic
    (ρ := MonoidHom.id _) IsClosedEmbedding.id F
  have hev := he _ (hp.isSemialgebraic_image_Icc _ _) hs
  have hc : Continuous P := continuous_matrix fun i j ↦
    (continuous_apply (i, j)).comp hp.continuous
  choose! g _ hg using hf
  have ht : Tendsto g (𝓝[≥] 0) (𝓝 1) := by
    rw [embedding_val.tendsto_nhds_iff, Units.val_one, ← h0]
    exact (hc.continuousWithinAt).tendsto.congr'
      ((eventually_mem_set.mpr (Icc_mem_nhdsGE hd)).mono (fun t ht ↦ (hg t ht).symm))
  have hmem : ∀ᶠ t in 𝓝[≥] 0, g t ∈ H ∧ (g t).val = P t := by
    filter_upwards [Icc_mem_nhdsGE hd, ht.eventually hev] with t ht ht'
    exact ⟨ht' ⟨t, ht, congrArg Function.uncurry (hg t ht).symm⟩, hg t ht⟩
  refine ⟨H, ?_, fun t a heq ↦ ?_⟩
  · intro x hx
    obtain ⟨y, hy, rfl⟩ := Subgroup.mem_ambientConnectedComponentOfOne.mp hx
    exact hh y hy
  apply ha
  intro p h
  obtain ⟨_, hb⟩ := exists_degree_bound_eval d p
  obtain ⟨q, -, hq⟩ := hb _ hp
  have hzero : q = 0 := by
    apply Polynomial.eq_of_infinite_eval_eq
    obtain ⟨b, hb, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
      (nhdsWithin_mono 0 Ioi_subset_Ici_self hmem)
    apply (Ioo_infinite hb).mono
    intro t ht
    obtain ⟨ht', hgt⟩ := hsub ht
    change q.eval t = Polynomial.eval t 0
    rw [hq, ← hgt, Polynomial.eval_zero]
    exact h _ ht'
  change MvPolynomial.eval (Function.uncurry a.val) p = 0
  rw [heq]
  exact (hq t).symm.trans (by rw [hzero, Polynomial.eval_zero])

/-- On a final half-line, divide the matrix path on the left by
the value at the first time. All ratios belong to `F`. -/
theorem exists_tail_ratios
    (hp : IsPolynomialPath d (fun t ↦ Function.uncurry (P t))) (h0 : P 0 = 1)
    (hd : 0 < δ) (hf : ∀ t ∈ Icc 0 δ, ∃ g ∈ F, g.val = P t) :
    ∃ (T : ℝ) (B : GeneralLinearGroup ι ℝ), B.val = P T ∧
      ∀ t ≥ T, ∃ g ∈ F, B.val * g.val = P t := by
  obtain ⟨H, hh, he⟩ := exists_algebraic_extension hp h0 hd hf
  have hpoly : ∀ i j, SplitSelection.OnTail 0 (fun t ↦ P t i j) := by
    intro i j
    obtain ⟨p, -, h⟩ := hp (i, j)
    exact ⟨p, fun t _ ↦ (h t).symm⟩
  have hdet := (SplitSelection.OnTail.det hpoly).eventually_abs_ge_one
    (by rw [h0, Matrix.det_one])
  obtain ⟨T, ht⟩ := eventually_atTop.mp hdet
  have hu (t : ℝ) (h : T ≤ t) : ∃ g : GeneralLinearGroup ι ℝ, g.val = P t := by
    have hd : IsUnit (P t).det :=
      isUnit_iff_ne_zero.mpr (abs_pos.mp (lt_of_lt_of_le zero_lt_one (ht t h)))
    exact ⟨GeneralLinearGroup.mk'' _ hd, rfl⟩
  choose! g hg using hu
  refine ⟨T, g T, hg T le_rfl, ?_⟩
  have hc : Continuous P := continuous_matrix fun i j ↦
    (continuous_apply (i, j)).comp hp.continuous
  have hgc : ContinuousOn g (Ici T) :=
    embedding_val.continuousOn_iff.mpr (hc.continuousOn.congr hg)
  let r := fun t ↦ (g T)⁻¹ * g t
  have hr : r '' Ici T ⊆ H.ambientConnectedComponentOfOne := by
    rw [Subgroup.coe_ambientConnectedComponentOfOne]
    apply (isPreconnected_Ici.image r (continuousOn_const.mul hgc)).subset_connectedComponentIn
    · exact ⟨T, self_mem_Ici, inv_mul_cancel _⟩
    rintro _ ⟨t, ht, rfl⟩
    exact H.mul_mem (H.inv_mem (he _ _ (hg _ le_rfl))) (he _ _ (hg _ ht))
  intro t ht
  exact ⟨r t, hh (hr (mem_image_of_mem r ht)), by
    rw [← Units.val_mul, show g T * r t = g t from mul_inv_cancel_left _ _, hg _ ht]⟩

end Ratner
