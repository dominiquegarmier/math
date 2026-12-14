module

public import Math.LinearAlgebra.Unipotent.Maximum.ConjugateLimit

/-!
# Unipotent subgroups of maximum Lie dimension

Suppose a closed set contains every conjugate of a maximum-dimensional
connected unipotent subgroup along a unipotent flow. It then contains
the flow itself. Indeed the closed connected limit is another subgroup
of maximum dimension, and the flow normalizes that limit.
-/

public section

open Set Topology Module
open Matrix (GeneralLinearGroup)
open scoped Matrix.Norms.Operator

attribute [local instance 100] LieRing.ofAssociativeRing

namespace Ratner

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {H V W : Subgroup (GeneralLinearGroup ι ℝ)} {w : ℝ → GeneralLinearGroup ι ℝ}

/-- A closed connected unipotent subgroup of largest Lie dimension in `H`. -/
structure MaximumUnipotent (H V : Subgroup (GeneralLinearGroup ι ℝ)) : Prop where
  /-- The subgroup lies in the ambient subgroup. -/
  le : V ≤ H
  /-- The subgroup is closed. -/
  closed : IsClosed (V : Set (GeneralLinearGroup ι ℝ))
  /-- The subgroup is connected. -/
  connected : ConnectedSpace V
  /-- All matrices in the subgroup are unipotent. -/
  unipotent : ∀ v ∈ V, IsNilpotent (v.val - 1)
  /-- The Lie dimension bounds that of every other candidate. -/
  maximum : ∀ W : Subgroup (GeneralLinearGroup ι ℝ), W ≤ H →
    IsClosed (W : Set (GeneralLinearGroup ι ℝ)) → ConnectedSpace W →
    (∀ v ∈ W, IsNilpotent (v.val - 1)) →
    finrank ℝ W.linearLieSubalgebra.toSubmodule ≤ finrank ℝ V.linearLieSubalgebra.toSubmodule

/-- There is a connected unipotent subgroup of largest Lie dimension. -/
theorem exists_maximumUnipotent (H : Subgroup (GeneralLinearGroup ι ℝ)) :
    ∃ V, MaximumUnipotent H V := by
  let S := {W : Subgroup (GeneralLinearGroup ι ℝ) | W ≤ H ∧
    IsClosed (W : Set (GeneralLinearGroup ι ℝ)) ∧ ConnectedSpace W ∧
      ∀ v ∈ W, IsNilpotent (v.val - 1)}
  have hb : ⊥ ∈ S := ⟨bot_le, by simp, inferInstance, by simp⟩
  let d := fun W : Subgroup (GeneralLinearGroup ι ℝ) ↦
    finrank ℝ W.linearLieSubalgebra.toSubmodule
  have hfin : (d '' S).Finite := by
    refine (Set.finite_Iic (finrank ℝ (Matrix ι ι ℝ))).subset ?_
    rintro _ ⟨W, -, rfl⟩
    exact W.linearLieSubalgebra.toSubmodule.finrank_le
  obtain ⟨_, ⟨V, ⟨hle, hc, hconn, hn⟩, rfl⟩, hmax⟩ :=
    Set.exists_max_image _ id hfin ⟨d ⊥, ⊥, hb, rfl⟩
  exact ⟨V, hle, hc, hconn, hn,
    fun W hw hc' hconn' hn' ↦ hmax _ ⟨W, ⟨hw, hc', hconn', hn'⟩, rfl⟩⟩

/-- A maximum-dimensional subgroup is maximal for inclusion. -/
theorem MaximumUnipotent.maximal (hv : MaximumUnipotent H V) :
    MaximalUnipotent (MonoidHom.id _) H V := by
  refine ⟨hv.le, hv.closed, hv.connected, hv.unipotent, ?_⟩
  intro W hle hw hc hconn hn
  have he : V.linearLieSubalgebra.toSubmodule = W.linearLieSubalgebra.toSubmodule :=
    Submodule.eq_of_le_of_finrank_le (Subgroup.linearLieSubalgebra_mono hle)
      (hv.maximum W hw hc hconn hn)
  exact Subgroup.le_of_linearLieSubalgebra_le hc
    (isConnected_iff_connectedSpace.mpr hconn).isPreconnected hv.closed he.ge

/-- Conjugating by a unipotent flow in a closed ambient subgroup
produces another maximum-dimensional subgroup in the limit. -/
theorem MaximumUnipotent.connectedConjugateLimit (hv : MaximumUnipotent H V)
    (hH : IsClosed (H : Set (GeneralLinearGroup ι ℝ))) (hc : Continuous w) (h0 : w 0 = 1)
    (hm : ∀ s t, w (s + t) = w s * w t) (hw : ∀ t, w t ∈ H)
    (hn : ∀ t, IsNilpotent ((w t).val - 1)) :
    MaximumUnipotent H (Ratner.connectedConjugateLimit V w) := by
  refine ⟨connectedConjugateLimit_subset hH (fun t v h ↦
      H.mul_mem (H.mul_mem (hw t) (hv.le h)) (H.inv_mem (hw t))),
    isClosed_connectedConjugateLimit V w, connectedSpace_connectedConjugateLimit V w, ?_, ?_⟩
  · apply connectedConjugateLimit_subset isClosed_unipotent_matrix
    intro t v h
    have hpow (n : ℕ) : ((w t * v * (w t)⁻¹).val - 1) ^ n =
        (w t).val * (v.val - 1) ^ n * (w t).inv := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [pow_succ, pow_succ, ih, Units.val_mul, Units.val_mul]
        simp only [mul_sub, sub_mul, mul_one, mul_assoc, ← mul_assoc (w t).inv (w t).val,
          Units.inv_val, one_mul]
        rfl
    obtain ⟨n, he⟩ := hv.unipotent v h
    exact ⟨n, by rw [hpow, he, mul_zero, zero_mul]⟩
  · intro W hle hw' hconn hn'
    exact (hv.maximum W hle hw' hconn hn').trans
      (finrank_le_lie_connectedConjugateLimit hv.closed hc h0 hm hn)

/-- A closed set containing all conjugates of a maximum-dimensional
subgroup along a unipotent flow contains that entire flow. -/
theorem MaximumUnipotent.flow_mem_of_forall_conj_mem (hv : MaximumUnipotent H V)
    (hH : IsClosed (H : Set (GeneralLinearGroup ι ℝ))) (hc : Continuous w) (h0 : w 0 = 1)
    (hm : ∀ s t, w (s + t) = w s * w t) (hw : ∀ t, w t ∈ H)
    (hn : ∀ t, IsNilpotent ((w t).val - 1))
    {S : Set (GeneralLinearGroup ι ℝ)} (hs : IsClosed S)
    (hconj : ∀ t, ∀ v ∈ V, w t * v * (w t)⁻¹ ∈ S) (t : ℝ) : w t ∈ S := by
  let X : Subgroup (GeneralLinearGroup ι ℝ) := {
    carrier := range w
    one_mem' := ⟨0, h0⟩
    mul_mem' := by
      rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
      exact ⟨a + b, hm a b⟩
    inv_mem' := by
      rintro _ ⟨a, rfl⟩
      exact ⟨-a, eq_inv_of_mul_eq_one_left (by rw [← hm, neg_add_cancel, h0])⟩ }
  have hm' := (hv.connectedConjugateLimit hH hc h0 hm hw hn).maximal
  apply connectedConjugateLimit_subset hs hconj
  refine hm'.le_of_normalizer (X := X) hH ?_
    (isConnected_iff_connectedSpace.mp (isConnected_range hc)) ?_ ⟨t, rfl⟩
  · rintro _ ⟨a, rfl⟩
    exact ⟨hw a, mem_normalizer_connectedConjugateLimit h0 hm a⟩
  · rintro _ ⟨a, rfl⟩
    exact hn a

variable {G : Type*} [Group G] [TopologicalSpace G] {ρ : G →* GeneralLinearGroup ι ℝ}

/-- Choose a maximum-dimensional subgroup in a closed representation
and pull it back to a maximal unipotent subgroup of the original group. -/
theorem exists_maximumUnipotent_of_isClosedEmbedding (hρ : IsClosedEmbedding ρ) :
    ∃ U : Subgroup G, MaximalUnipotent ρ ⊤ U ∧ MaximumUnipotent ρ.range (U.map ρ) := by
  obtain ⟨V, hv⟩ := exists_maximumUnipotent ρ.range
  have he := Subgroup.map_comap_eq_self hv.le
  refine ⟨V.comap ρ, ?_, he.symm ▸ hv⟩
  have hc : ConnectedSpace (V.comap ρ) := by
    refine isConnected_iff_connectedSpace.mp ⟨⟨1, Subgroup.one_mem _⟩,
      hρ.isEmbedding.isInducing.isPreconnected_image.mp ?_⟩
    change IsPreconnected ((V.comap ρ).map ρ : Set (GeneralLinearGroup ι ℝ))
    rw [he]
    exact (isConnected_iff_connectedSpace.mpr hv.connected).isPreconnected
  refine ⟨le_top, hv.closed.preimage hρ.continuous, hc, fun u hu ↦ hv.unipotent (ρ u) hu, ?_⟩
  intro W hw _ hw' hconn hn
  have hconn' : IsConnected (W : Set G) := isConnected_iff_connectedSpace.mpr hconn
  apply Subgroup.map_le_iff_le_comap.mp
  apply hv.maximal.maximal _ (he.ge.trans (Subgroup.map_mono hw)) (Subgroup.map_le_range ρ W)
    (hρ.isClosedMap _ hw') (isConnected_iff_connectedSpace.mp
      (hconn'.image ρ hρ.continuous.continuousOn))
  rintro _ ⟨u, hu, rfl⟩
  exact hn u hu

/-- The closed normal subgroup generated by a maximum-dimensional
unipotent subgroup contains each real unipotent flow. -/
theorem MaximumUnipotent.flow_mem_of_le_normal {U P : Subgroup G} {u : ℝ → G}
    (hv : MaximumUnipotent ρ.range (U.map ρ)) (hρ : IsClosedEmbedding ρ)
    (hp : IsClosed (P : Set G)) (hconj : ∀ a : G, ∀ v ∈ U, a * v * a⁻¹ ∈ P)
    (hc : Continuous u) (h0 : u 0 = 1) (hm : ∀ s t, u (s + t) = u s * u t)
    (hn : ∀ t, IsNilpotent ((ρ (u t)).val - 1)) (t : ℝ) : u t ∈ P := by
  apply (Subgroup.mem_map_iff_mem hρ.injective).mp
  apply hv.flow_mem_of_forall_conj_mem (w := ρ ∘ u) hρ.isClosed_range
    (hρ.continuous.comp hc) (by simp [h0]) (fun _ _ ↦ by simp [hm])
    (fun s ↦ ⟨u s, rfl⟩) hn (hρ.isClosedMap _ hp) _ t
  rintro s _ ⟨v, h, rfl⟩
  exact ⟨_, hconj (u s) v h, by simp⟩

end Ratner
