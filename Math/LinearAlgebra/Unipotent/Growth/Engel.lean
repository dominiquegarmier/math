module

public import Math.LinearAlgebra.Unipotent.Algebraicity
public import Mathlib.Algebra.Lie.Engel

/-!
# A common nilpotence bound for a unipotent subgroup

Apply Engel's theorem to left multiplication by the linear Lie algebra.
The resulting filtration decreases under left multiplication by each
Lie algebra element and by each difference from the identity.
-/

public section

open Set Topology

attribute [local instance 100] LieRing.ofAssociativeRing

namespace Ratner

section Algebra

variable {R : Type*} [Ring R] [Algebra ℝ R] [FiniteDimensional ℝ R]

/-- A Lie subalgebra of nilpotent elements of an associative algebra
lowers a finite filtration under left multiplication. -/
theorem exists_filtration_of_nilpotent_lieSubalgebra (L : LieSubalgebra ℝ R)
    (hn : ∀ x ∈ L, IsNilpotent x) :
    ∃ (F : ℕ → Submodule ℝ R) (d : ℕ), F 0 = ⊤ ∧ F d = ⊥ ∧ Antitone F ∧
      ∀ x ∈ L, ∀ k, ∀ y ∈ F k, x * y ∈ F (k + 1) := by
  let A := Algebra.lmul ℝ R
  let M := L.map A.toLieHom
  have hM : LieModule.IsNilpotent M R := by
    rw [LieModule.isNilpotent_iff_forall (R := ℝ)]
    rintro ⟨x, hx⟩
    obtain ⟨y, hy, rfl⟩ := (LieSubalgebra.mem_map _ _ _).mp hx
    exact (hn y hy).map A
  obtain ⟨d, hd⟩ := (LieModule.isNilpotent_iff ℝ M R).mp hM
  let F := LieModule.lowerCentralSeries ℝ M R
  refine ⟨fun k ↦ (F k).toSubmodule, d, rfl, ?_, ?_, ?_⟩
  · change (F d).toSubmodule = ⊥
    rw [show F d = ⊥ from hd]
    rfl
  · exact fun _ _ h ↦ LieModule.antitone_lowerCentralSeries ℝ M R h
  intro x hx k y hy
  let a : M := ⟨A x, (LieSubalgebra.mem_map _ _ _).mpr ⟨x, hx, rfl⟩⟩
  change x * y ∈ LieModule.lowerCentralSeries ℝ M R (k + 1)
  rw [LieModule.lowerCentralSeries_succ]
  exact LieSubmodule.lie_mem_lie (show a ∈ (⊤ : LieIdeal ℝ M) from trivial)
    (show y ∈ F k from hy)

omit [FiniteDimensional ℝ R] in
/-- Powers of an operator that decreases a filtration decrease it by
the corresponding number of steps. -/
theorem pow_mul_mem_filtration {F : ℕ → Submodule ℝ R} {x : R}
    (hx : ∀ k, ∀ y ∈ F k, x * y ∈ F (k + 1)) (i : ℕ) {k : ℕ} {y : R} (hy : y ∈ F k) :
    x ^ i * y ∈ F (k + i) := by
  induction i with
  | zero => simpa only [pow_zero, one_mul, add_zero]
  | succ i hi =>
    rw [pow_succ', mul_assoc]
    exact hx _ _ hi

omit [FiniteDimensional ℝ R] in
/-- Exponentiating such an operator and subtracting the identity gives
another operator that decreases the filtration. -/
theorem exp_sub_one_mul_mem_filtration [TopologicalSpace R] [IsTopologicalRing R]
    {F : ℕ → Submodule ℝ R} (hF : Antitone F) {x : R} (hn : IsNilpotent x)
    (hx : ∀ k, ∀ y ∈ F k, x * y ∈ F (k + 1)) (k : ℕ) (y : R) (hy : y ∈ F k) :
    (NormedSpace.exp x - 1) * y ∈ F (k + 1) := by
  obtain ⟨n, hn⟩ := hn
  rw [NormedSpace.exp_eq_sum_of_pow_eq_zero ℝ (pow_eq_zero_of_le (Nat.le_succ n) hn),
    Finset.sum_range_succ', Nat.factorial_zero, Nat.cast_one, inv_one, one_smul, pow_zero,
    add_sub_cancel_right, Finset.sum_mul]
  apply Submodule.sum_mem
  intro i _
  rw [smul_mul_assoc]
  exact Submodule.smul_mem _ _ (hF (show k + 1 ≤ k + (i + 1) by omega)
    (pow_mul_mem_filtration hx (i + 1) hy))

end Algebra

open scoped Matrix.Norms.Operator

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {G : Type*} [Group G] [TopologicalSpace G]
  {ρ : G →* Matrix.GeneralLinearGroup ι ℝ} {U : Subgroup G} [ConnectedSpace U]
  (hρ : IsClosedEmbedding ρ) (hU : IsClosed (U : Set G))
  (hn : ∀ u ∈ U, IsNilpotent ((ρ u).val - 1))

include hρ hU hn

/-- A single filtration works for all logarithms and all differences
from the identity in a connected closed unipotent subgroup. -/
theorem exists_unipotent_filtration :
    ∃ (F : ℕ → Submodule ℝ (Matrix ι ι ℝ)) (d : ℕ),
      F 0 = ⊤ ∧ F d = ⊥ ∧ Antitone F ∧
      (∀ u ∈ U, ∀ k, ∀ y ∈ F k, IsNilpotent.log (ρ u).val * y ∈ F (k + 1)) ∧
      ∀ u ∈ U, ∀ k, ∀ y ∈ F k, ((ρ u).val - 1) * y ∈ F (k + 1) := by
  let K := U.map ρ
  have hc : IsConnected (U : Set G) := isConnected_iff_connectedSpace.mpr inferInstance
  have : ConnectedSpace K :=
    isConnected_iff_connectedSpace.mp (hc.image ρ hρ.continuous.continuousOn)
  have hk : IsClosed (K : Set (Matrix.GeneralLinearGroup ι ℝ)) := hρ.isClosedMap _ hU
  have hn' : ∀ a ∈ K, IsNilpotent (a.val - 1) := by
    rintro _ ⟨u, hu, rfl⟩
    exact hn _ hu
  have hL : ∀ x ∈ K.linearLieSubalgebra, IsNilpotent x :=
    fun _ hx ↦ isNilpotent_of_mem_linearLieAlgebra hn'
      ((Subgroup.mem_linearLieSubalgebra_iff hk).mp hx)
  obtain ⟨F, d, h0, hd, hf, hm⟩ := exists_filtration_of_nilpotent_lieSubalgebra _ hL
  have hlog (u : G) (hu : u ∈ U) : IsNilpotent.log (ρ u).val ∈ K.linearLieSubalgebra := by
    have ha : ρ u ∈ (K : Set (Matrix.GeneralLinearGroup ι ℝ)) := ⟨u, hu, rfl⟩
    rw [unipotent_subgroup_eq_log_mem hk hn'] at ha
    exact ha.2
  refine ⟨F, d, h0, hd, hf, fun u hu ↦ hm _ (hlog u hu), ?_⟩
  intro u hu
  have hh := exp_sub_one_mul_mem_filtration hf (hn u hu).isNilpotent_log (hm _ (hlog u hu))
  rwa [(hn u hu).isNilpotent_log.normedSpace_exp_eq_exp, (hn u hu).exp_log] at hh


/-- Every sufficiently long mixed product of differences from the
identity vanishes. The bound is independent of the factors. -/
theorem exists_list_prod_sub_one_eq_zero :
    ∃ d : ℕ, ∀ l : List U, d ≤ l.length →
      (l.map (fun u ↦ (ρ u.val).val - 1)).prod = 0 := by
  obtain ⟨F, d, h0, hd, hf, _, hm⟩ := exists_unipotent_filtration hρ hU hn
  refine ⟨d, fun l hl ↦ ?_⟩
  have hmem : (l.map (fun u ↦ (ρ u.val).val - 1)).prod ∈ F l.length := by
    clear hl
    induction l with
    | nil => rw [List.length_nil, h0]; exact Submodule.mem_top
    | cons u l ih => exact hm _ u.property _ _ ih
  have hz := hf hl hmem
  rwa [hd, Submodule.mem_bot] at hz

end Ratner
