module

public import Mathlib.RingTheory.Polynomial.Basic
public import Mathlib.Topology.Algebra.MvPolynomial
public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.RingTheory.PrincipalIdealDomain

/-!
# Minimal algebraic sets in finite coordinates

An algebraic set is the common zero set of real polynomials in the
given coordinates. The coordinates need not be injective. The ascending
chain condition for ideals gives minimal sets with a specified property.
-/

@[expose] public section

open Set MvPolynomial

namespace Ratner

variable {G ι : Type*}

/-- A set cut out by polynomial equations in the coordinates `c`. -/
def AlgebraicSet (c : G → ι → ℝ) (S : Set G) : Prop :=
  ∀ x : G, (∀ p : MvPolynomial ι ℝ, (∀ y ∈ S, eval (c y) p = 0) → eval (c x) p = 0) → x ∈ S

namespace AlgebraicSet

variable {c : G → ι → ℝ} {S T : Set G}

theorem univ (c : G → ι → ℝ) : AlgebraicSet c Set.univ := fun _ _ ↦ trivial

theorem inter (hS : AlgebraicSet c S) (hT : AlgebraicSet c T) :
    AlgebraicSet c (S ∩ T) := fun x h ↦
  ⟨hS x fun p hp ↦ h p fun y hy ↦ hp y hy.1, hT x fun p hp ↦ h p fun y hy ↦ hp y hy.2⟩

theorem iInter {κ : Sort*} {s : κ → Set G} (h : ∀ i, AlgebraicSet c (s i)) :
    AlgebraicSet c (⋂ i, s i) := by
  intro x hx
  exact mem_iInter.mpr fun i ↦ h i x fun p hp ↦ hx p fun y hy ↦ hp y (mem_iInter.mp hy i)

/-- The vanishing ideal of the coordinate image. -/
noncomputable def equations (c : G → ι → ℝ) (S : Set G) : Ideal (MvPolynomial ι ℝ) :=
  ⨅ x ∈ S, RingHom.ker (eval (c x))

theorem mem_equations {p : MvPolynomial ι ℝ} :
    p ∈ equations c S ↔ ∀ x ∈ S, eval (c x) p = 0 := by
  simp only [equations, Ideal.mem_iInf, RingHom.mem_ker]

theorem subset_of_equations (hT : AlgebraicSet c T)
    (h : equations c T ≤ equations c S) : S ⊆ T :=
  fun x hx ↦ hT x fun _ hp ↦ mem_equations.mp (h (mem_equations.mpr hp)) x hx

theorem isClosed [TopologicalSpace G] (h : AlgebraicSet c S) (hc : Continuous c) :
    IsClosed S := by
  apply isClosed_of_closure_subset
  intro x hx
  apply h
  intro p hp
  have h0 : IsClosed {y | eval (c y) p = 0} :=
    isClosed_eq ((MvPolynomial.continuous_eval p).comp hc) continuous_const
  exact closure_minimal (fun y hy ↦ hp y hy) h0 hx

/-- Inverse images under polynomial changes of coordinates are algebraic. -/
theorem preimage (h : AlgebraicSet c S) {H κ : Type*} {d : H → κ → ℝ} {f : H → G}
    (hf : ∀ i, ∃ q : MvPolynomial κ ℝ, ∀ y, eval (d y) q = c (f y) i) :
    AlgebraicSet d (f ⁻¹' S) := by
  choose q hq using hf
  have he (y : H) : (aeval (d y)).comp (aeval q) = aeval (c (f y)) := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [AlgHom.comp_apply, aeval_X, aeval_X, aeval_eq_eval, hq]
  have hei (y : H) (p : MvPolynomial ι ℝ) :
      eval (d y) (aeval q p) = eval (c (f y)) p := by
    rw [← aeval_eq_eval, ← aeval_eq_eval, ← AlgHom.comp_apply, he]
  intro x hx
  apply h
  intro p hp
  rw [← hei]
  apply hx
  intro y hy
  rw [hei]
  exact hp _ hy

/-- Minimize an arbitrary property among algebraic subsets of a given set. -/
theorem exists_minimal [Finite ι] (hS : AlgebraicSet c S)
    {P : Set G → Prop} (h : P S) :
    ∃ M ⊆ S, AlgebraicSet c M ∧ P M ∧
      ∀ T ⊆ M, AlgebraicSet c T → P T → T = M := by
  let F := {T | T ⊆ S ∧ AlgebraicSet c T ∧ P T}
  have hF : (equations c '' F).Nonempty := ⟨_, S, ⟨Subset.rfl, hS, h⟩, rfl⟩
  obtain ⟨_, ⟨M, ⟨hMS, hM, hp⟩, rfl⟩, hm⟩ := wellFounded_gt.has_min _ hF
  refine ⟨M, hMS, hM, hp, fun T hTM hT ht ↦ Subset.antisymm hTM ?_⟩
  apply hT.subset_of_equations
  have he : equations c M ≤ equations c T := by
    intro p hpm
    exact mem_equations.mpr fun x hx ↦ mem_equations.mp hpm x (hTM hx)
  exact le_of_eq (he.eq_of_not_lt (hm _ ⟨T, ⟨hTM.trans hMS, hT, ht⟩, rfl⟩)).symm

end AlgebraicSet

end Ratner
