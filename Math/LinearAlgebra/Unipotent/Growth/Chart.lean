module

public import Math.LinearAlgebra.Unipotent.Growth.Compression
public import Math.LinearAlgebra.Unipotent.Growth.Engel

/-!
# Logarithmic coordinates of a unipotent group

Identify the group with its linear Lie algebra by the exponential and
the finite logarithm. Record the uniform degree bound on products of
exponential paths for later use.
-/

public section

open Set Topology
open scoped Matrix.Norms.Operator

namespace Ratner.Growth

/-- Exponential coordinates and a bound on the degree of all products
of the corresponding paths. -/
structure ExpCoordinates (U R : Type*) [Group U] [TopologicalSpace U]
    [NormedRing R] [NormedAlgebra ℝ R] [Algebra ℚ R] where
  /-- The subspace of infinitesimal generators. -/
  lie : Submodule ℝ R
  nil : ∀ x ∈ lie, IsNilpotent x
  degree : ∃ d : ℕ, ∀ (l : List lie) (i : ℕ), d ≤ i → (word l).coeff i = 0
  norm_one_le : ‖(1 : R)‖ ≤ 1
  /-- The faithful representation in the ambient algebra. -/
  rep : U →* R
  injective : Function.Injective rep
  /-- The group element at time one of the exponential path. -/
  exp : lie → U
  continuous_exp : Continuous exp
  rep_exp : ∀ x : lie, rep (exp x) = IsNilpotent.exp x.val
  /-- A generator whose exponential is the given group element. -/
  log : U → lie
  continuous_log : Continuous log
  exp_log : ∀ u, exp (log u) = u

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] TauCeti.normedAlgebraRatOfReal

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {G : Type*} [Group G] [TopologicalSpace G]
  {ρ : G →* Matrix.GeneralLinearGroup ι ℝ} {U : Subgroup G}

/-- A connected closed unipotent subgroup has exponential coordinates
with a common degree bound on its polynomial words. -/
theorem nonempty_expCoordinates [ConnectedSpace U] (hρ : IsClosedEmbedding ρ)
    (hU : IsClosed (U : Set G)) (hn : ∀ u ∈ U, IsNilpotent ((ρ u).val - 1)) :
    Nonempty (ExpCoordinates U (Matrix ι ι ℝ)) := by
  let K := U.map ρ
  have hc : IsConnected (U : Set G) := isConnected_iff_connectedSpace.mpr inferInstance
  have : ConnectedSpace K :=
    isConnected_iff_connectedSpace.mp (hc.image ρ hρ.continuous.continuousOn)
  have hk : IsClosed (K : Set (Matrix.GeneralLinearGroup ι ℝ)) := hρ.isClosedMap _ hU
  have hn' : ∀ a ∈ K, IsNilpotent (a.val - 1) := by
    rintro _ ⟨u, hu, rfl⟩
    exact hn _ hu
  let A := K.linearLieSubalgebra.toSubmodule
  have hA : ∀ x ∈ A, IsNilpotent x :=
    fun _ hx ↦ isNilpotent_of_mem_linearLieAlgebra hn'
      ((Subgroup.mem_linearLieSubalgebra_iff hk).mp hx)
  let r : U →* Matrix ι ι ℝ := (Units.coeHom _).comp (ρ.comp U.subtype)
  have hr : Function.Injective r :=
    Units.val_injective.comp (hρ.injective.comp Subtype.val_injective)
  have hl (u : U) : IsNilpotent.log (r u) ∈ A := by
    have ha : ρ u.val ∈ (K : Set (Matrix.GeneralLinearGroup ι ℝ)) := ⟨_, u.property, rfl⟩
    rw [unipotent_subgroup_eq_log_mem hk hn'] at ha
    exact ha.2
  let L : U → A := fun u ↦ ⟨_, hl u⟩
  have he (x : A) : ∃ u : U, ρ u.val = TauCeti.expUnit x.val := by
    have h := Subgroup.mem_linearLieAlgebra_iff.mp
      ((Subgroup.mem_linearLieSubalgebra_iff hk).mp x.property) 1
    rw [one_smul] at h
    obtain ⟨u, hu, he⟩ := h
    exact ⟨⟨u, hu⟩, he⟩
  choose E hE using he
  have hre (x : A) : r (E x) = IsNilpotent.exp x.val := by
    change (ρ (E x).val).val = _
    rw [hE, TauCeti.expUnit_coe]
    exact (hA x.val x.property).normedSpace_exp_eq_exp
  refine ⟨⟨A, hA, ?_, ?_, r, hr, E, ?_, hre, L, ?_, ?_⟩⟩
  · obtain ⟨F, d, h0, hd, hf, hm⟩ :=
      exists_filtration_of_nilpotent_lieSubalgebra K.linearLieSubalgebra hA
    exact ⟨d, coeff_word_eq_zero hA h0 hd hf hm⟩
  · cases isEmpty_or_nonempty ι with
    | inl h => rw [Subsingleton.elim (1 : Matrix ι ι ℝ) 0, norm_zero]; norm_num
    | inr h => rw [norm_one]
  · apply continuous_induced_rng.mpr
    apply hρ.isEmbedding.continuous_iff.mpr
    exact (TauCeti.continuous_expUnit.comp continuous_subtypeVal).congr fun x ↦ (hE x).symm
  · have hrc : Continuous r := Units.continuous_val.comp (hρ.continuous.comp continuous_subtypeVal)
    have hlog : Continuous (IsNilpotent.log ∘ r) :=
      (IsNilpotent.continuousOn_log (Fintype.card ι)).comp_continuous hrc
        (fun u ↦ pow_card_eq_zero_of_isNilpotent (hn _ u.property))
    exact hlog.subtype_mk hl
  · intro u
    apply hr
    rw [hre]
    exact (hn _ u.property).exp_log

end Ratner.Growth
