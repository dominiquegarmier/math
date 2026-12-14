module

public import Math.LinearAlgebra.Jordan.MatrixFamily
public import Math.LinearAlgebra.Unipotent.Proper
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Trace bounds for matrices with compact powers

Every eigenvalue has modulus at most one. Thus the trace is at most
the dimension in absolute value. Equality with the dimension forces
unipotence. Bounded powers then force the matrix to be the identity.
-/

public section

open Matrix Module Polynomial Set Filter
open Ratner.Jordan

namespace Ratner.SplitSelection

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {x : GeneralLinearGroup ι ℝ} {K : Set (GeneralLinearGroup ι ℝ)}
  (hk : IsCompact K) (hx : ∀ n : ℕ, x ^ n ∈ K)

include hk hx in
private theorem norm_le_of_mem_roots {z : ℂ}
    (hz : z ∈ (complexify x.val).charpoly.roots) : ‖z‖ ≤ 1 := by
  have he : Module.End.HasEigenvalue (complexify x.val).mulVecLin z := by
    rw [Module.End.hasEigenvalue_iff_isRoot_charpoly, Matrix.charpoly_mulVecLin]
    exact (Polynomial.mem_roots (Matrix.charpoly_monic _).ne_zero).mp hz
  obtain ⟨v, hv⟩ := he.exists_hasEigenvector
  have hc : Continuous (fun a : GeneralLinearGroup ι ℝ ↦ complexify a.val) :=
    continuous_matrix fun i j ↦ Complex.continuous_ofReal.comp
      (Units.continuous_val.matrix_elem i j)
  obtain ⟨C, hb⟩ := hk.exists_bound_of_continuousOn
    (hc.matrix_mulVec (continuous_const (y := v))).continuousOn
  by_contra! h
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (C / ‖v‖) h
  have ht := hb (x ^ n) (hx n)
  have heq : complexify (x ^ n).val *ᵥ v = z ^ n • v := by
    rw [Units.val_pow_eq_pow_val, map_pow]
    change (Matrix.toLinAlgEquiv' (complexify x.val ^ n)) v = _
    rw [map_pow]
    exact hv.pow_apply n
  rw [heq, norm_smul, norm_pow] at ht
  exact ((div_lt_iff₀ (norm_pos_iff.mpr hv.2)).mp hn).not_ge ht

private theorem sum_bound (s : Multiset ℂ) (hs : ∀ z ∈ s, ‖z‖ ≤ 1) :
    |s.sum.re| ≤ (s.card : ℝ) := by
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons z s ih =>
    rw [Multiset.sum_cons, Complex.add_re, Multiset.card_cons, Nat.cast_add, Nat.cast_one, add_comm]
    exact (abs_add_le _ _).trans (add_le_add
      (ih fun a ha ↦ hs _ (Multiset.mem_cons_of_mem ha))
      ((Complex.abs_re_le_norm _).trans (hs z (Multiset.mem_cons_self _ _))))

private theorem eq_one_of_sum_eq {s : Multiset ℂ} (hs : ∀ z ∈ s, ‖z‖ ≤ 1)
    (he : s.sum.re = (s.card : ℝ)) (z : ℂ) (hz : z ∈ s) : z = 1 := by
  have hb := hs z hz
  obtain ⟨s, rfl⟩ := Multiset.exists_cons_of_mem hz
  have h := sum_bound s (fun a ha ↦ hs _ (Multiset.mem_cons_of_mem ha))
  rw [Multiset.sum_cons, Complex.add_re, Multiset.card_cons, Nat.cast_add, Nat.cast_one] at he
  have hr : z.re = 1 := by linarith [(le_abs_self _).trans h, z.re_le_norm]
  have hsq : z.re * z.re + z.im * z.im ≤ 1 := by
    rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq]
    exact pow_le_one₀ (norm_nonneg _) hb
  exact Complex.ext hr (by rw [Complex.one_im]; nlinarith [sq_nonneg z.im])

private theorem trace_eq (A : Matrix ι ι ℝ) :
    A.trace = (complexify A).charpoly.roots.sum.re := by
  rw [← Matrix.trace_eq_sum_roots_charpoly]
  simp [Matrix.trace]

private theorem card_eq (A : Matrix ι ι ℝ) :
    (complexify A).charpoly.roots.card = Fintype.card ι := by
  rw [← (IsAlgClosed.splits _).natDegree_eq_card_roots, Matrix.charpoly_natDegree_eq_dim]

include hk hx

/-- A matrix with relatively compact powers has trace bounded in
absolute value by its dimension. -/
theorem abs_trace_le : |x.val.trace| ≤ (Fintype.card ι : ℝ) := by
  rw [trace_eq, ← card_eq x.val]
  exact sum_bound _ fun _ hz ↦ norm_le_of_mem_roots hk hx hz

private theorem unipotent_of_trace (ht : x.val.trace = (Fintype.card ι : ℝ)) :
    IsNilpotent (x.val - 1) := by
  let A := complexify x.val
  have he : A.charpoly.roots = Multiset.replicate (Fintype.card ι) 1 := by
    have hsum : A.charpoly.roots.sum.re = A.charpoly.roots.card := by
      rw [← trace_eq, card_eq, ht]
    have heq := Multiset.eq_replicate_of_mem
      (eq_one_of_sum_eq (fun _ hz ↦ norm_le_of_mem_roots hk hx hz) hsum)
    rwa [card_eq] at heq
  have hp : A.charpoly = (X - 1) ^ Fintype.card ι := by
    conv_lhs => rw [(IsAlgClosed.splits _).eq_prod_roots_of_monic (Matrix.charpoly_monic _), he]
    simp
  refine ⟨Fintype.card ι, complexify_injective ?_⟩
  rw [map_pow, map_sub, map_one, map_zero]
  have h := Matrix.aeval_self_charpoly A
  rw [hp, map_pow, map_sub, aeval_X, map_one] at h
  exact h

/-- The maximal trace forces the identity. A unipotent matrix has
polynomial powers and the compact bound forces each entry to be constant. -/
theorem eq_one_of_trace (ht : x.val.trace = (Fintype.card ι : ℝ)) : x = 1 := by
  obtain ⟨d, hd⟩ := unipotent_of_trace hk hx ht
  apply Units.ext
  ext i j
  let p := powerPolynomial d x.val (Matrix.entryAddMonoidHom ℝ i j)
  have he (n : ℕ) : p.eval (n : ℝ) = (x ^ n).val i j := by
    rw [Units.val_pow_eq_pow_val]
    exact eval_powerPolynomial_nat hd _ n
  have hp : p.degree ≤ 0 := by
    by_contra! hp
    obtain ⟨C, hb⟩ := hk.exists_bound_of_continuousOn
      (Units.continuous_val.matrix_elem i j).continuousOn
    have hl : Tendsto (fun n : ℕ ↦ ‖(n : ℝ)‖) atTop atTop :=
      tendsto_norm_atTop_atTop.comp tendsto_natCast_atTop_atTop
    obtain ⟨n, hn⟩ := ((p.tendsto_norm_atTop hp hl).eventually_gt_atTop C).exists
    rw [he] at hn
    exact hn.not_ge (hb _ (hx n))
  have h1 := he 1
  have h0 := he 0
  rw [eq_C_of_degree_le_zero hp, eval_C] at h1 h0
  simpa using h1.symm.trans h0

end Ratner.SplitSelection
