module

public import Math.LinearAlgebra.Jordan.RealPath

/-!
# The unipotent factor

A matrix is unipotent when each entry of its natural powers is a
polynomial in the exponent. Apply this criterion to the additive
coordinate of the character family.
-/

public section

open Matrix Module Polynomial

namespace Ratner.Jordan

variable {ι K : Type*} [Fintype ι] [DecidableEq ι] [Field K]

private theorem shift_sub_pow (A : Matrix ι ι K) (i j : ι) (d : ℕ) :
    ((shift - 1 : End K (ℕ → K)) ^ d) (fun n ↦ (A ^ n) i j) =
      fun n ↦ (A ^ n * (A - 1) ^ d) i j := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [pow_succ', mul_apply_eq_comp, ih]
    funext n
    change (A ^ (n + 1) * (A - 1) ^ d) i j - (A ^ n * (A - 1) ^ d) i j =
      (A ^ n * (A - 1) ^ (d + 1)) i j
    rw [pow_succ A, pow_succ' (A - 1), ← mul_assoc, mul_sub, mul_one, sub_mul,
      Matrix.sub_apply]

/-- Polynomial entries of the powers imply unipotence. -/
theorem isNilpotent_sub_one_of_pow (A : Matrix ι ι K)
    (hp : ∀ i j, ∃ p : K[X], ∀ n : ℕ, (A ^ n) i j = p.eval (n : K)) :
    IsNilpotent (A - 1) := by
  have hm (k : ι × ι) : (fun n : ℕ ↦ (A ^ n) k.1 k.2) ∈ shift.maxGenEigenspace (1 : K) := by
    obtain ⟨p, he⟩ := hp k.1 k.2
    simpa only [he, one_pow, one_mul] using mem_maxGenEigenspace_shift (1 : K) p
  choose d hd using fun k ↦ (End.mem_maxGenEigenspace _ _ _).mp (hm k)
  let D := Finset.univ.sup d
  refine ⟨D, Matrix.ext fun i j ↦ ?_⟩
  have hle : d (i, j) ≤ D := Finset.le_sup (f := d) (Finset.mem_univ _)
  have he : ((shift - 1 : End K (ℕ → K)) ^ D) (fun n ↦ (A ^ n) i j) = 0 := by
    rw [← Nat.sub_add_cancel hle, pow_add, mul_apply_eq_comp]
    have hk := hd (i, j)
    rw [one_smul] at hk
    rw [hk, map_zero]
  rw [shift_sub_pow] at he
  simpa using congrFun he 0

private theorem Regular.translation_pow {f : Point → ℂ} (hf : Regular f) (t : ℝ) :
    ∃ p : ℂ[X], ∀ n : ℕ, f (translation t ^ n) = p.eval (n : ℂ) := by
  induction hf with
  | atom a p =>
    refine ⟨p.comp (X * C (t : ℂ)), fun n ↦ ?_⟩
    simp [translation, eval_comp, mul_comm (t : ℂ)]
  | add _ _ ih jh =>
    obtain ⟨p, hp⟩ := ih
    obtain ⟨q, hq⟩ := jh
    exact ⟨p + q, fun n ↦ by simp only [hp, hq, eval_add]⟩

/-- Every element of the additive path is unipotent. -/
theorem isNilpotent_of_translation {F : Point →* Matrix ι ι ℂ} (hf : RegularMatrix F)
    {t : ℝ} {x : GeneralLinearGroup ι ℝ} (hx : complexify x.val = F (translation t)) :
    IsNilpotent (x.val - 1) := by
  have h : IsNilpotent (F (translation t) - 1) := by
    apply isNilpotent_sub_one_of_pow
    intro i j
    obtain ⟨p, hp⟩ := (hf i j).translation_pow t
    exact ⟨p, fun n ↦ by rw [← map_pow F, hp]⟩
  obtain ⟨k, hk⟩ := h
  refine ⟨k, complexify_injective ?_⟩
  rw [map_pow, map_sub, hx, map_one, map_zero]
  exact hk

end Ratner.Jordan
