module

public import Math.LinearAlgebra.InvariantTests.Weights
public import Math.LinearAlgebra.InvariantTests.Flag

/-!
# Centrality on invariant flags

If the split symmetry centralizes the unipotent action on every quotient
of an invariant flag, it is the identity. The proof applies determinant
tests on the inverse images of weight spaces, starting with the first
nonzero term of the flag.
-/

public section

open Matrix Module
open Ratner.LeafEntropy

namespace Ratner

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {U K F : Subgroup (GeneralLinearGroup ι ℝ)} {s g : GeneralLinearGroup ι ℝ}

/-- A diagonal action on the defining space of a split matrix. -/
noncomputable def LeafEntropy.DiagonalAction.ofBasis
    (b : Basis ι ℝ (ι → ℝ)) {d : ι → ℝ} (hd : ∀ i, 0 < d i)
    (he : ∀ i, s.val *ᵥ b i = d i • b i) : DiagonalAction (Matrix.toLin' s.val) ι where
  e := b.equivFun.toContinuousLinearEquiv
  scale := d
  positive := hd
  diagonal v i := by
    change b.repr (Matrix.toLin' s.val v) i = d i * b.repr v i
    have hb (j : ι) : Matrix.toLin' s.val (b j) = d j • b j := he j
    conv_lhs => rw [← b.sum_repr v]
    simp only [map_sum, map_smul, hb, Finsupp.finsetSum_apply, Finsupp.smul_apply,
      b.repr_self, Finsupp.single_apply, smul_eq_mul]
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
    · simp [mul_comm]
    · intro j _ hj
      simp [hj]

namespace SplitTests

variable (h : SplitTests U F (invariantLevel U K) (testDegree ι) g s)
  (hn : ∀ u ∈ U, IsNilpotent (u.val - 1)) (huk : U ≤ K) (hfk : F ≤ K)
  (C : DiagonalAction (Matrix.toLin' s.val) ι)
  {T S : Submodule ℝ (ι → ℝ)}
  (hle : T ≤ S) (ht : ∀ x ∈ K, ∀ v ∈ T, x.val *ᵥ v ∈ T)
  (hs : ∀ x ∈ K, ∀ v ∈ S, x.val *ᵥ v ∈ S)
  (hf : ∀ v ∈ T, s.val *ᵥ v = v)
  (hc : ∀ u ∈ U, ∀ v ∈ S, s.val *ᵥ u.val *ᵥ v - u.val *ᵥ s.val *ᵥ v ∈ T)

include h hn huk hfk C hle ht hs hf hc

private theorem lifted_eq_bot {r : ℝ} (hr : r ≠ 1) (hp : 0 < r) :
    C.part S (· = r) = ⊥ := by
  let D := T ⊔ C.part S (· = r)
  let Z := C.part S (· ≠ r)
  have hs' : ∀ v ∈ S, Matrix.toLin' s.val v ∈ S := hs s (hfk h.mem)
  have hd : D ⊔ Z = S := by
    change (T ⊔ _) ⊔ _ = _
    rw [sup_assoc, C.sup_parts hs' (fun a ↦ eq_or_ne a r), sup_eq_right.mpr hle]
  have hds : D ≤ S := le_sup_left.trans hd.le
  have hsd : ∀ v ∈ D, Matrix.toLin' s.val v ∈ D :=
    C.preserves_lifted_weight hle hf hr hs' (ht s (hfk h.mem))
      (fun _ _ ↦ by rw [sub_self]; exact T.zero_mem)
  have hg : ∀ v ∈ D, g.val *ᵥ v ∈ D := by
    apply C.preserves_lifted_weight (u := Matrix.toLin' g.val) hle hf hr
      (hs _ (hfk h.ratio_mem)) (ht _ (hfk h.ratio_mem))
    intro v _
    change s.val *ᵥ g.val *ᵥ v - g.val *ᵥ s.val *ᵥ v ∈ T
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← Units.val_mul, ← Units.val_mul,
      h.commute.eq, sub_self]
    exact T.zero_mem
  refine C.lifted_weight_eq_bot hle hf hr hs' hp hsd
    (h.det_flag hn huk (C.inf_other_weights hle hf hr) ht ?_ ?_ ?_ hg hsd)
  · intro x hx v hv
    rw [hd]
    exact hs x hx _ (hds hv)
  · intro u hu
    exact C.preserves_lifted_weight (u := Matrix.toLin' u.val) hle hf hr
      (hs _ (huk hu)) (ht _ (huk hu)) (hc _ hu)
  · intro u hu
    exact C.preserves_other_weights (u := Matrix.toLin' u.val) hle hf hr
      (hs _ (huk hu)) (hc _ hu) hs'

/-- Trivial action extends through one step of an invariant flag on
which the commutators with the unipotent action are trivial. -/
theorem fixed_step : ∀ v ∈ S, s.val *ᵥ v = v := by
  let L := Matrix.toLin' s.val - (1 : End ℝ (ι → ℝ))
  suffices S ≤ LinearMap.ker L from fun v hv ↦ sub_eq_zero.mp (this hv)
  apply C.le_of_weight_vectors (hs _ (hfk h.mem))
  intro r v hv hv'
  by_cases hr : r = 1
  · apply LinearMap.mem_ker.mpr
    exact sub_eq_zero.mpr ((C.eq_smul_of_coordinates hv').trans (by rw [hr, one_smul]; rfl))
  by_cases hp : 0 < r
  · have hv'' : v ∈ C.part S (· = r) := ⟨hv, hv'⟩
    rw [h.lifted_eq_bot hn huk hfk C hle ht hs hf hc hr hp] at hv''
    exact (bot_le : (⊥ : Submodule ℝ (ι → ℝ)) ≤ LinearMap.ker L) hv''
  have hz : v = 0 := by
    apply C.e.injective
    rw [map_zero]
    exact funext fun i ↦ hv' i (ne_of_gt ((not_lt.mp hp).trans_lt (C.positive i)))
  rw [hz]
  exact Submodule.zero_mem _

omit C hle ht hs hf hc

/-- The split element does not centralize the unipotent group on
every successive quotient of any invariant flag. -/
theorem not_commuting_on_flag (V : ℕ → Submodule ℝ (ι → ℝ))
    (hv : Monotone V) (h0 : V 0 = ⊥) (he : ∃ n, V n = ⊤)
    (hi : ∀ i, ∀ x ∈ K, ∀ v ∈ V i, x.val *ᵥ v ∈ V i)
    (hcomm : ∀ i, ∀ u ∈ U, ∀ v ∈ V (i + 1),
      s.val *ᵥ u.val *ᵥ v - u.val *ᵥ s.val *ᵥ v ∈ V i) : False := by
  obtain ⟨b, r, hr, hb⟩ := h.split
  let C := DiagonalAction.ofBasis b hr hb
  have hfix (i : ℕ) : ∀ v ∈ V i, s.val *ᵥ v = v := by
    induction i with
    | zero => simp [h0]
    | succ i ih =>
      exact h.fixed_step hn huk hfk C (hv (Nat.le_succ i)) (hi _) (hi _) ih (hcomm i)
  obtain ⟨n, hn⟩ := he
  have he' : Matrix.mulVecLin s.val = Matrix.mulVecLin (1 : Matrix ι ι ℝ) := by
    rw [Matrix.mulVecLin_one]
    exact LinearMap.ext fun v ↦ hfix n v (by rw [hn]; trivial)
  have heq : s = 1 := Units.ext (Matrix.toLin'.injective he')
  exact h.nontrivial (heq.symm ▸ U.one_mem)

/-- In particular the split element does not centralize the
unipotent group itself. -/
theorem not_central (hcomm : ∀ u ∈ U, Commute s u) : False := by
  let V := fun i : ℕ ↦ if i = 0 then (⊥ : Submodule ℝ (ι → ℝ)) else ⊤
  refine h.not_commuting_on_flag hn huk hfk V ?_ rfl ⟨1, rfl⟩ ?_ ?_
  · intro i j hij
    by_cases hi : i = 0
    · simp [V, hi]
    · simp [V, hi, (Nat.ne_zero_of_lt (Nat.pos_of_ne_zero hi |>.trans_le hij))]
  · intro i x hx
    by_cases hi : i = 0 <;> simp [V, hi]
  · intro i u hu v _
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← Units.val_mul, ← Units.val_mul,
      (hcomm _ hu).eq, sub_self]
    exact Submodule.zero_mem _

end SplitTests

end Ratner
