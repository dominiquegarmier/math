module

public import Mathlib.Basic.Real.Basic
public import Mathlib.RingTheory.Polynomial.Pochhammer
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Instances.Rat
import Mathlib.Tactic.FieldSimp

/-!
# Polynomial coordinates of unipotent flows

The binomial expansion gives a polynomial on each arithmetic progression.
Each rational number belongs to a progression that also contains every
natural number. The values on the natural numbers determine the polynomial.
Continuity then gives the formula at every real time.
-/

public section

open Polynomial

namespace Ratner

/-- A polynomial that gives the natural samples extends to all real times if
each arithmetic progression has polynomial samples. -/
theorem eval_eq_of_polynomial_progressions {f : ℝ → ℝ} (hf : Continuous f)
    (h : ∀ a s : ℝ, ∃ p : ℝ[X], ∀ n : ℕ, p.eval (n : ℝ) = f (a + n * s))
    {p : ℝ[X]} (hp : ∀ n : ℕ, p.eval (n : ℝ) = f n) : ∀ x : ℝ, p.eval x = f x := by
  suffices (fun x ↦ p.eval x) = f from congrFun this
  apply Rat.denseRange_cast.equalizer p.continuous hf
  ext q
  let m := (-q.num).toNat
  let b := q.num.toNat
  let d := q.den
  have hd : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_ne_zero
  obtain ⟨r, hr⟩ := h (-(m : ℝ) / d) (d : ℝ)⁻¹
  have he : r = p.comp (C (-(m : ℝ) / d) + X * C (d : ℝ)⁻¹) := by
    apply eq_of_infinite_eval_eq
    have hi : Function.Injective (fun n : ℕ ↦ ((n * d + m : ℕ) : ℝ)) := by
      intro n k he
      exact Nat.eq_of_mul_eq_mul_right q.den_pos
        (Nat.add_right_cancel (Nat.cast_injective (R := ℝ) he))
    apply (Set.infinite_range_of_injective hi).mono
    rintro _ ⟨n, rfl⟩
    change r.eval ((n * d + m : ℕ) : ℝ) = _
    rw [hr, eval_comp, eval_add, eval_mul, eval_C, eval_C, eval_X]
    have harg : -(m : ℝ) / d + ((n * d + m : ℕ) : ℝ) * (d : ℝ)⁻¹ = n := by
      push_cast
      field_simp
      ring
    rw [harg, hp]
  have hx : -(m : ℝ) / d + (b : ℝ) * (d : ℝ)⁻¹ = q := by
    have hnum : (b : ℝ) - m = q.num := by exact_mod_cast Int.toNat_sub_toNat_neg q.num
    rw [Rat.cast_def, ← hnum, show q.den = d from rfl]
    ring
  have hh := hr b
  rw [he, eval_comp, eval_add, eval_mul, eval_C, eval_C, eval_X, hx] at hh
  exact hh

variable {A : Type*} [Ring A] {d : ℕ}

/-- The binomial expansion of powers of a unipotent element stops at
a fixed index, independent of the exponent. -/
theorem pow_eq_sum_of_unipotent {a : A} (ha : (a - 1) ^ d = 0) (n : ℕ) :
    a ^ n = ∑ k ∈ Finset.range d, n.choose k • ((a - 1) ^ k) := by
  have he := (Commute.one_right (a - 1)).add_pow n
  simp only [sub_add_cancel, one_pow, mul_one, ← nsmul_eq_mul'] at he
  rw [he]
  rcases le_total (n + 1) d with h | h
  · apply Finset.sum_subset (Finset.range_mono h)
    intro k _ hk
    simp only [Finset.mem_range] at hk
    rw [Nat.choose_eq_zero_of_lt (show n < k by omega), zero_smul]
  · symm
    apply Finset.sum_subset (Finset.range_mono h)
    intro k _ hk
    simp only [Finset.mem_range] at hk
    rw [pow_eq_zero_of_le (not_lt.mp hk) ha, smul_zero]

/-- The Newton polynomial for an additive coordinate of the powers of `a`. -/
@[expose] noncomputable def powerPolynomial (d : ℕ) (a : A) (f : A →+ ℝ) : ℝ[X] :=
  ∑ k ∈ Finset.range d, C (f ((a - 1) ^ k) / k.factorial) * descPochhammer ℝ k

theorem natDegree_powerPolynomial_le (d : ℕ) (a : A) (f : A →+ ℝ) :
    (powerPolynomial d a f).natDegree ≤ d - 1 := by
  apply natDegree_sum_le_of_forall_le
  intro k hk
  apply (natDegree_C_mul_le _ _).trans
  rw [descPochhammer_natDegree]
  exact Nat.le_sub_one_of_lt (Finset.mem_range.mp hk)

theorem eval_powerPolynomial_nat {a : A} (ha : (a - 1) ^ d = 0) (f : A →+ ℝ) (n : ℕ) :
    (powerPolynomial d a f).eval (n : ℝ) = f (a ^ n) := by
  rw [powerPolynomial, eval_finsetSum, pow_eq_sum_of_unipotent ha, map_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [eval_mul, eval_C, descPochhammer_eval_eq_descFactorial,
    Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul, map_nsmul, nsmul_eq_mul]
  have hk : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  field_simp

/-- The dimension bounds the nilpotence order, including dimension zero. -/
theorem pow_card_eq_zero_of_isNilpotent {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : IsNilpotent M) : M ^ Fintype.card ι = 0 := by
  have he := sub_eq_zero.mp
    (Matrix.isNilpotent_charpoly_sub_pow_of_isNilpotent hM).eq_zero
  have h := M.aeval_self_charpoly
  rwa [he, map_pow, aeval_X] at h

/-- The multiplication law converts natural multiples of a time to powers. -/
theorem flow_nat_mul {u : ℝ → A} (h0 : u 0 = 1) (hm : ∀ s t, u (s + t) = u s * u t)
    (s : ℝ) (n : ℕ) : u (n * s) = u s ^ n := by
  induction n with
  | zero => simp [h0]
  | succ n ih => rw [Nat.cast_succ, add_mul, one_mul, hm, ih, pow_succ]

/-- A continuous additive coordinate of a unipotent one-parameter group is
the Newton polynomial determined by its value at time one in the algebra. -/
theorem eval_powerPolynomial_flow {u : ℝ → A} (h0 : u 0 = 1)
    (hm : ∀ s t, u (s + t) = u s * u t) (hn : ∀ s, (u s - 1) ^ d = 0)
    (f : A →+ ℝ) (hc : Continuous (f ∘ u)) (t : ℝ) :
    (powerPolynomial d (u 1) f).eval t = f (u t) := by
  apply eval_eq_of_polynomial_progressions hc
  · intro a s
    let g : A →+ ℝ := f.comp (AddMonoidHom.mulLeft (u a))
    refine ⟨powerPolynomial d (u s) g, fun n ↦ ?_⟩
    rw [eval_powerPolynomial_nat (hn s), Function.comp_apply, hm, flow_nat_mul h0 hm]
    rfl
  · intro n
    rw [eval_powerPolynomial_nat (hn 1), ← flow_nat_mul h0 hm, mul_one]
    rfl

end Ratner
