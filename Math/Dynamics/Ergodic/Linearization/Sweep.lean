module

public import Math.Dynamics.Ergodic.GeneratedByFlows
public import Math.Dynamics.Ergodic.Linearization.DenseLifts
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Topology.Algebra.Polynomial

/-!
# Polynomial paths that test conjugation by a generated subgroup

Use interpolation to construct a single path in the subgroup. The
conjugation operators along this path span the conjugation operators
of the subgroup.
-/

@[expose] public section

open Set Filter Topology MeasureTheory MulAction Polynomial

namespace Ratner

variable {G R : Type*} [Group G] [NormedRing R] [NormedAlgebra ℝ R]
  [FiniteDimensional ℝ R] {ρ : G →* Rˣ} {U : Subgroup G} {a b : ℝ → G}
  {d e : ℕ}

/-- A common degree bound for all scalar entries of the adjoint action. -/
def HasAdjointDegree (ρ : G →* Rˣ) (a : ℝ → G) (d : ℕ) : Prop :=
  ∀ (z : R) (A : R →ₗ[ℝ] ℝ), ∃ p : ℝ[X], p.natDegree ≤ d ∧
    ∀ t, p.eval t = A (conjLinear (ρ (a t)) z)

omit [FiniteDimensional ℝ R] in
theorem hasAdjointDegree_const (ρ : G →* Rˣ) (g : G) :
    HasAdjointDegree ρ (fun _ ↦ g) 0 := by
  intro z A
  exact ⟨C (A (conjLinear (ρ g) z)), by simp, by simp⟩

theorem HasAdjointDegree.mul (ha : HasAdjointDegree ρ a d) (hb : HasAdjointDegree ρ b e) :
    HasAdjointDegree ρ (fun t ↦ a t * b t) (d + e) := by
  intro z A
  let B := Module.finBasis ℝ R
  choose p hp h using fun i ↦ ha (B i) A
  choose q hq h' using fun i ↦ hb z (B.coord i)
  refine ⟨∑ i, p i * q i,
    natDegree_sum_le_of_forall_le _ _ fun i _ ↦
      natDegree_mul_le.trans (Nat.add_le_add (hp i) (hq i)), fun t ↦ ?_⟩
  rw [eval_finsetSum, map_mul, map_mul, mul_apply_eq_comp]
  simpa only [eval_mul, h, h', Module.Basis.coord_apply, map_sum, map_smul, smul_eq_mul,
    mul_comm] using congrArg (fun w ↦ A (conjLinear (ρ (a t)) w))
      (B.sum_repr (conjLinear (ρ (b t)) z))

omit [FiniteDimensional ℝ R] in
theorem HasAdjointDegree.comp (ha : HasAdjointDegree ρ a d) (q : ℝ[X]) :
    HasAdjointDegree ρ (fun t ↦ a (q.eval t)) (d * q.natDegree) := by
  intro z A
  obtain ⟨p, hp, he⟩ := ha z A
  exact ⟨p.comp q, by rw [natDegree_comp]; exact Nat.mul_le_mul_right _ hp,
    fun _ ↦ by rw [eval_comp, he]⟩

variable [TopologicalSpace G] [IsTopologicalGroup G] {P : G → Prop}
  (hU : GeneratedByFlows U P)
  (hp : ∀ u : ℝ → G, Continuous u → u 0 = 1 →
    (∀ s t, u (s + t) = u s * u t) → (∀ t, u t ∈ U ∧ P (u t)) →
    ∃ d, HasAdjointDegree ρ u d)

include hU hp in
private theorem exists_path_to_mem {g : G} (hg : g ∈ U) :
    ∃ a : ℝ → G, Continuous a ∧ a 0 = 1 ∧ (∀ t, a t ∈ U) ∧
      (∃ d, HasAdjointDegree ρ a d) ∧ a 1 = g := by
  let K : Subgroup G := {
    carrier := {g | ∃ a : ℝ → G, Continuous a ∧ a 0 = 1 ∧ (∀ t, a t ∈ U) ∧
      (∃ d, HasAdjointDegree ρ a d) ∧ a 1 = g}
    one_mem' := ⟨fun _ ↦ 1, continuous_const, rfl, fun _ ↦ U.one_mem,
      ⟨_, hasAdjointDegree_const _ _⟩, rfl⟩
    mul_mem' := by
      rintro _ _ ⟨a, ha, h₀, hs, ⟨d, h⟩, rfl⟩ ⟨b, hb, h₀', hs', ⟨e, h'⟩, rfl⟩
      exact ⟨_, ha.mul hb, by simp [h₀, h₀'], fun t ↦ U.mul_mem (hs t) (hs' t),
        ⟨_, h.mul h'⟩, rfl⟩
    inv_mem' := by
      rintro _ ⟨a, ha, h₀, hs, ⟨d, h⟩, rfl⟩
      have hj := (hasAdjointDegree_const ρ (a 1)⁻¹).mul (h.comp (1 - X))
      exact ⟨_, continuous_const.mul (ha.comp (1 - X : ℝ[X]).continuous),
        by simp, fun t ↦ U.mul_mem (U.inv_mem (hs 1)) (hs _), ⟨_, hj⟩, by simp [h₀]⟩ }
  suffices U ≤ K from this hg
  apply hU.le
  intro u hu h₀ hm h t
  obtain ⟨d, hd⟩ := hp u hu h₀ hm h
  refine ⟨_, hu.comp (C t * X).continuous, by simp [h₀], fun s ↦ (h _).1,
    ⟨_, hd.comp (C t * X)⟩, by simp⟩

include hU hp in
private theorem exists_path_to_finite (s : Finset (Module.End ℝ R))
    (hs : ↑s ⊆ (fun g ↦ conjLinear (ρ g)) '' (U : Set G)) :
    ∃ a : ℝ → G, Continuous a ∧ a 0 = 1 ∧ (∀ t, a t ∈ U) ∧
      (∃ d, HasAdjointDegree ρ a d) ∧
      ∃ I : Finset ℝ, (0 : ℝ) ∈ I ∧ ↑s ⊆ (fun t ↦ conjLinear (ρ (a t))) '' (I : Set ℝ) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨fun _ ↦ 1, continuous_const, rfl, fun _ ↦ U.one_mem,
      ⟨_, hasAdjointDegree_const _ _⟩, {0}, by simp, by simp⟩
  | @insert f s _ ih =>
    obtain ⟨a, ha, ha₀, has, ⟨d, had⟩, I, hI, hi⟩ := ih
      (fun w hw ↦ hs (Finset.mem_insert_of_mem hw))
    obtain ⟨g, hg, hgf⟩ := hs (show f ∈ insert f s from Finset.mem_insert_self ..)
    obtain ⟨t, ht⟩ := (I.finite_toSet).exists_notMem
    obtain ⟨b, hb, hb₀, hbs, ⟨e, hbe⟩, he⟩ :=
      exists_path_to_mem hU hp (U.mul_mem (U.inv_mem (has t)) hg)
    let p := Lagrange.basis (insert t I) id t
    have hp₀ (r) (hr : r ∈ I) : p.eval r = 0 :=
      Lagrange.eval_basis_of_ne (v := id) (j := r) (fun h ↦ ht (h.symm ▸ hr))
        (Finset.mem_insert_of_mem hr)
    have hp₁ : p.eval t = 1 :=
      Lagrange.eval_basis_self (v := id) (injOn_id _) (Finset.mem_insert_self ..)
    refine ⟨fun r ↦ a r * b (p.eval r), ha.mul (hb.comp p.continuous),
      by simp [hp₀ _ hI, ha₀, hb₀], fun r ↦ U.mul_mem (has r) (hbs _),
      ⟨_, had.mul (hbe.comp p)⟩, insert t I, Finset.mem_insert_of_mem hI, ?_⟩
    intro w hw
    rcases Finset.mem_insert.mp hw with rfl | hw
    · exact ⟨t, Finset.mem_insert_self .., by simp [hp₁, he, hgf]⟩
    obtain ⟨r, hr, rfl⟩ := hi hw
    exact ⟨r, Finset.mem_insert_of_mem hr, by simp [hp₀ r hr, hb₀]⟩

/-- A path in a subgroup whose adjoint values span its adjoint representation. -/
structure IsAdjointSweep (ρ : G →* Rˣ) (U : Subgroup G) (a : ℝ → G) (d : ℕ) : Prop where
  continuous : Continuous a
  zero : a 0 = 1
  mem : ∀ t, a t ∈ U
  polynomial : HasAdjointDegree ρ a d
  span : ∀ g ∈ U, conjLinear (ρ g) ∈
    Submodule.span ℝ (range (fun t ↦ conjLinear (ρ (a t))))

include hU hp in
/-- A group generated by flows with polynomial adjoint action has a
polynomial path whose adjoint values span the adjoint representation. -/
theorem exists_adjointSweep : ∃ a d, IsAdjointSweep ρ U a d := by
  let S := (fun g ↦ conjLinear (ρ g)) '' (U : Set G)
  obtain ⟨s, hs, he⟩ := (Submodule.fg_span_iff_fg_span_finset_subset (R := ℝ) S).mp
    (IsNoetherian.noetherian _)
  obtain ⟨a, ha, h₀, h, ⟨d, hd⟩, I, _, hi⟩ := exists_path_to_finite hU hp s hs
  refine ⟨a, d, ha, h₀, h, hd, fun g hg ↦ ?_⟩
  have hmem : conjLinear (ρ g) ∈ Submodule.span ℝ S :=
    Submodule.subset_span (mem_image_of_mem _ hg)
  rw [he] at hmem
  exact Submodule.span_mono (hi.trans (image_subset_range ..)) hmem

omit [FiniteDimensional ℝ R] [IsTopologicalGroup G] in
/-- It suffices to check preservation of a subspace along the path. -/
theorem IsAdjointSweep.mapsTo (ha : IsAdjointSweep ρ U a d) {V : Submodule ℝ R}
    (h : ∀ t, ∀ z ∈ V, conjLinear (ρ (a t)) z ∈ V) {g : G} (hg : g ∈ U)
    {z : R} (hz : z ∈ V) : conjLinear (ρ g) z ∈ V := by
  refine Submodule.span_induction (p := fun A _ ↦ A z ∈ V) ?_ V.zero_mem
    (fun _ _ _ _ h h' ↦ V.add_mem h h') (fun r _ _ h ↦ V.smul_mem r h) (ha.span g hg)
  rintro _ ⟨t, rfl⟩
  exact h t z hz

/-- For a closed connected subgroup, tangent space preservation along
the path implies normalization by the entire group. -/
theorem IsAdjointSweep.le_normalizer (ha : IsAdjointSweep ρ U a d)
    (hρ : IsClosedEmbedding ρ) {H : Subgroup G} (hH : IsClosed (H : Set G))
    [ConnectedSpace H] (h : ∀ t, ∀ z ∈ linearTangent ρ H,
      conjLinear (ρ (a t)) z ∈ linearTangent ρ H) :
    U ≤ Subgroup.normalizer (H : Set G) := by
  intro g hg
  have hc : ConnectedSpace (H.map (MulAut.conj g).toMonoidHom) := by
    have ht : Continuous (fun b : G ↦ g * b * g⁻¹) := by fun_prop
    exact isConnected_iff_connectedSpace.mp
      ((isConnected_iff_connectedSpace.mpr (inferInstanceAs (ConnectedSpace H))).image _
        ht.continuousOn)
  rw [Subgroup.mem_normalizer_iff_map_conj_eq]
  change H.map (MulAut.conj g).toMonoidHom = H
  refine le_antisymm (le_of_linearTangent_le hρ (isClosed_map_conj hH _) hH ?_)
    (le_of_linearTangent_le hρ hH (isClosed_map_conj hH _) ?_)
  · rw [linearTangent_map_conj hρ hH]
    rintro _ ⟨z, hz, rfl⟩
    exact ha.mapsTo h hg hz
  rw [linearTangent_map_conj hρ hH]
  intro z hz
  exact ⟨_, ha.mapsTo h (U.inv_mem hg) hz, by
    rw [← mul_apply_eq_comp, ← map_mul, ← map_mul, mul_inv_cancel, map_one, map_one]
    rfl⟩

end Ratner
