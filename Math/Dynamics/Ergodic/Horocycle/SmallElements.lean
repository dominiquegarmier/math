module

public import Math.Dynamics.Ergodic.Horocycle.Basic
public import Math.Topology.Algebra.Group.SmallElements
public import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Small stabilizer elements in real SL₂

The three coordinates below record a matrix modulo scalar matrices.
The coordinates of commuting matrices lie on a common line. For a discrete
subgroup a single line works for every sufficiently small element.
-/

@[expose] public section

open Filter Set Matrix.SpecialLinearGroup Topology
open scoped Topology MatrixGroups Matrix.Norms.Operator

namespace Ratner.Horocycle

/-- Matrix entries modulo the scalar matrices, ordered by degree under the
upper flow. -/
def vector (g : SL(2, ℝ)) : Fin 3 → ℝ := ![g 1 0, g 0 0 - g 1 1, g 0 1]

/-- The difference between the trace and the trace of the identity. -/
def traceError (g : SL(2, ℝ)) : ℝ := g 0 0 + g 1 1 - 2

/-- A neighborhood of the identity with separate bounds on the invariant
trace and on the three moving coordinates. -/
def smallSet (δ : ℝ) : Set SL(2, ℝ) := {g | |traceError g| < 1 / 64 ∧ ‖vector g‖ < δ}

@[fun_prop] theorem continuous_vector : Continuous vector := by
  apply continuous_pi
  intro i
  have h (i j : Fin 2) : Continuous (fun g : SL(2, ℝ) ↦ g i j) :=
    continuous_subtypeVal.matrix_elem i j
  fin_cases i
  · exact h 1 0
  · exact (h 0 0).sub (h 1 1)
  · exact h 0 1

@[fun_prop] theorem continuous_traceError : Continuous traceError := by
  unfold traceError
  fun_prop

theorem isOpen_smallSet (δ : ℝ) : IsOpen (smallSet δ) :=
  (isOpen_lt continuous_traceError.abs continuous_const).inter
    (isOpen_lt continuous_vector.norm continuous_const)

theorem one_mem_smallSet {δ : ℝ} (hδ : 0 < δ) : 1 ∈ smallSet δ := by
  have hv : vector 1 = 0 := by ext i; fin_cases i <;> simp [vector]
  simp [smallSet, hv, traceError, hδ, one_add_one_eq_two]

theorem smallSet_mono : Monotone smallSet :=
  fun _ _ hd _ hg ↦ ⟨hg.1, hg.2.trans_le hd⟩

variable {g h : SL(2, ℝ)}

private theorem norm_sub_one_lt_of_mem (hg : g ∈ smallSet (1 / 64)) :
    ‖g.val - 1‖ < 1 / 16 := by
  have ht := abs_lt.mp hg.1
  unfold traceError at ht
  have hv := (pi_norm_lt_iff (by norm_num : (0 : ℝ) < 1 / 64)).mp hg.2
  have hc : |g 1 0| < 1 / 64 := hv 0
  have ha : |g 0 0 - g 1 1| < 1 / 64 := hv 1
  have hb : |g 0 1| < 1 / 64 := hv 2
  have he (i j : Fin 2) : ‖(g.val - 1) i j‖ ≤ 1 / 64 := by
    fin_cases i <;> fin_cases j
    · change |g 0 0 - 1| ≤ 1 / 64
      exact abs_le.mpr (by have := abs_lt.mp ha; constructor <;> linarith)
    · simpa using hb.le
    · simpa using hc.le
    · change |g 1 1 - 1| ≤ 1 / 64
      exact abs_le.mpr (by have := abs_lt.mp ha; constructor <;> linarith)
  apply (Matrix.linfty_opNorm_le_card_nsmul_norm _).trans_lt
  rw [Fintype.card_fin, two_smul]
  have he' := (Matrix.norm_le_iff (by norm_num : (0 : ℝ) ≤ 1 / 64)).mpr he
  linarith

/-- The small elements of a discrete subgroup form a finite set. -/
theorem finite_inter_smallSet (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] :
    ((Γ : Set SL(2, ℝ)) ∩ smallSet (1 / 64)).Finite := by
  have hρ : IsClosedEmbedding (coeMonoidHom : SL(2, ℝ) →* Matrix (Fin 2) (Fin 2) ℝ) :=
    isClosedEmbedding_val
  exact (finite_subgroup_norm_le hρ Γ (1 / 16)).subset fun _ hg ↦
    ⟨hg.1, (norm_sub_one_lt_of_mem hg.2).le⟩

/-- The only scalar matrices in real SL₂ are the two central signs. -/
theorem eq_one_or_neg_one_of_vector_eq_zero (hv : vector g = 0) : g = 1 ∨ g = -1 := by
  have hc : g 1 0 = 0 := congrFun hv 0
  have hd : g 0 0 = g 1 1 := sub_eq_zero.mp (congrFun hv 1)
  have hb : g 0 1 = 0 := congrFun hv 2
  have hdet := g.property
  rw [Matrix.det_fin_two, hc, hd, mul_zero, sub_zero, ← sq] at hdet
  rcases sq_eq_one_iff.mp hdet with h | h
  · left
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hc, hd, hb, h]
  right
  ext i j
  fin_cases i <;> fin_cases j <;> simp [hc, hd, hb, h]

/-- A nonidentity element in the indicated trace range is not scalar. -/
theorem vector_ne_zero (hg : g ≠ 1) (ht : |traceError g| < 1 / 64) : vector g ≠ 0 := by
  intro hv
  rw [(eq_one_or_neg_one_of_vector_eq_zero hv).resolve_left hg] at ht
  norm_num [traceError] at ht

private theorem vector_ne_zero_of_norm (hg : g ≠ 1) (hn : ‖g.val - 1‖ < 1 / 16) :
    vector g ≠ 0 := by
  intro hv
  rw [(eq_one_or_neg_one_of_vector_eq_zero hv).resolve_left hg] at hn
  have h := (Matrix.norm_apply_le_linfty_opNorm _ 0 0).trans_lt hn
  norm_num at h

/-- If `g` is not scalar, the coordinates of any commuting element are
a scalar multiple of its coordinates. -/
theorem exists_vector_eq_smul_of_commute (hg : vector g ≠ 0) (hcomm : Commute g h) :
    ∃ a : ℝ, vector h = a • vector g := by
  have hm (i j : Fin 2) := congrArg (fun k : SL(2, ℝ) ↦ k i j) hcomm.eq
  have h00 := hm 0 0
  have h10 := hm 1 0
  have h01 := hm 0 1
  simp only [coe_mul, Matrix.mul_apply, Fin.sum_univ_two] at h00 h10 h01
  have he (i j : Fin 3) : vector g i * vector h j = vector h i * vector g j := by
    fin_cases i <;> fin_cases j <;> simp only [vector, Fin.zero_eta, Fin.isValue,
      Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val] <;> linarith
  obtain ⟨i, hi⟩ : ∃ i, vector g i ≠ 0 := by
    by_contra! h
    exact hg (funext h)
  refine ⟨vector h i / vector g i, ?_⟩
  ext j
  rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff hi, mul_comm]
  exact he i j

/-- All small nonidentity elements of a discrete subgroup give the same line. -/
theorem exists_vector_eq_smul_of_small {Γ : Subgroup SL(2, ℝ)} [DiscreteTopology Γ]
    (hg : g ∈ Γ) (hne : g ≠ 1) (hgs : g ∈ smallSet (1 / 64))
    (hh : h ∈ Γ) (hhs : h ∈ smallSet (1 / 64)) :
    ∃ a : ℝ, vector h = a • vector g := by
  have hρ : IsClosedEmbedding (coeMonoidHom : SL(2, ℝ) →* Matrix (Fin 2) (Fin 2) ℝ) :=
    isClosedEmbedding_val
  have hs := norm_sub_one_lt_of_mem hgs
  obtain ⟨k, _, hk, hk', hc⟩ := exists_commute_of_discrete hρ Γ hg hne hs
  have hkv := vector_ne_zero_of_norm hk (hk'.trans_lt hs)
  obtain ⟨a, ha⟩ := exists_vector_eq_smul_of_commute hkv (hc _ hg hs).symm
  obtain ⟨b, hb⟩ := exists_vector_eq_smul_of_commute hkv (hc _ hh
    (norm_sub_one_lt_of_mem hhs)).symm
  have hne' : a ≠ 0 := by
    rintro rfl
    exact vector_ne_zero hne hgs.1 (by rw [ha, zero_smul])
  exact ⟨b / a, by rw [ha, hb, smul_smul, div_mul_cancel₀ _ hne']⟩

end Ratner.Horocycle
