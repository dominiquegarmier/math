module

public import Math.Dynamics.Ergodic.Opposite.PolynomialLimits
import Math.LinearAlgebra.Unipotent.Separation.Interpolation

/-!
# Diagonal limits in a finite polynomial space

Suppose the rows of a doubly indexed family are polynomials of uniformly
bounded degree on a convergent coordinate sequence. If each column
converges, the diagonal differs from the row limits by a null sequence.
Interpolate the rows at a fixed finite set of indices.
-/

public section

open Filter Set
open scoped Topology

namespace Ratner.Opposite

variable {I : Type*} [Finite I] {d : ℕ} {c : ℕ → I → ℝ} {z : I → ℝ}

omit [Finite I] in
theorem exists_limit_of_boundedPolynomial {f : ℕ → ℝ}
    (hf : BoundedPolynomial c d f) (hc : Tendsto c atTop (𝓝 z)) :
    ∃ a, Tendsto f atTop (𝓝 a) := by
  obtain ⟨p, _, hp⟩ := hf.exists_polynomial
  exact ⟨_, ((MvPolynomial.continuous_eval p).continuousAt.tendsto.comp hc).congr'
    (Eventually.of_forall fun n ↦ (hp n).symm)⟩

/-- The diagonal approaches the corresponding row limits. -/
theorem tendsto_diagonal_of_boundedPolynomial {f : ℕ → ℕ → ℝ} {a : ℕ → ℝ}
    (hf : ∀ m, BoundedPolynomial c d (f m)) (hc : Tendsto c atTop (𝓝 z))
    (hr : ∀ m, Tendsto (f m) atTop (𝓝 (a m)))
    (ht : ∀ n, ∃ b, Tendsto (fun m ↦ f m n) atTop (𝓝 b)) :
    Tendsto (fun n ↦ f n n - a n) atTop (𝓝 0) := by
  let V := polynomialSpace c d
  have : Module.Finite ℝ V := finite_polynomialSpace
  have hone : (fun _ ↦ (1 : ℝ)) ∈ V :=
    (BoundedPolynomial.const _).mono (Nat.zero_le _)
  obtain ⟨k, x, b, _, _, he⟩ := exists_interpolation_at
    (V := V) (y := 0) ⟨⟨_, hone⟩, one_ne_zero⟩
  have h (m n : ℕ) : f m n = ∑ i, (b i).val n * f m (x i) :=
    he ⟨_, hf m⟩ n
  choose L hL using fun i ↦ exists_limit_of_boundedPolynomial
    (show BoundedPolynomial c d (b i).val from (b i).property) hc
  have ha (m : ℕ) : a m = ∑ i, L i * f m (x i) := by
    refine tendsto_nhds_unique (hr m) ?_
    refine (tendsto_finsetSum Finset.univ fun i _ ↦ (hL i).mul_const (f m (x i))).congr' ?_
    exact Eventually.of_forall fun n ↦ (h m n).symm
  choose t ht' using fun i ↦ ht (x i)
  have hz := tendsto_finsetSum Finset.univ fun i _ ↦
    ((hL i).sub_const (L i)).mul (ht' i)
  simp only [sub_self, zero_mul, Finset.sum_const_zero] at hz
  refine hz.congr' (Eventually.of_forall fun n ↦ ?_)
  simp only [sub_mul, Finset.sum_sub_distrib, ← h, ← ha]

end Ratner.Opposite
