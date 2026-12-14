module

public import Math.LinearAlgebra.Unipotent.Maximal.Rank
public import Math.LinearAlgebra.Unipotent.Maximal.Normalizer
public import Math.LinearAlgebra.Unipotent.Maximal.Path

/-!
# Maximal unipotent subgroups and algebraic normalizers

Suppose the identity component of an algebraic group normalizes the
maximal unipotent subgroup and lies in the ambient closed subgroup. A
unipotent element of the algebraic group generates a connected unipotent
subgroup. Adjoining it preserves unipotence. Maximality gives containment.
-/

public section

open Matrix (GeneralLinearGroup)
open Topology Set
open scoped Matrix.Norms.Operator Pointwise

namespace Ratner

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {H W X : Subgroup (GeneralLinearGroup ι ℝ)} {g : GeneralLinearGroup ι ℝ}

/-- Unipotence is a closed condition on real matrices. -/
theorem isClosed_unipotent_matrix :
    IsClosed {x : GeneralLinearGroup ι ℝ | IsNilpotent (x.val - 1)} := by
  have he : {x : GeneralLinearGroup ι ℝ | IsNilpotent (x.val - 1)} =
      {x | (x.val - 1) ^ Fintype.card ι = 0} :=
    Set.ext fun _ ↦ ⟨pow_card_eq_zero_of_isNilpotent, fun h ↦ ⟨_, h⟩⟩
  rw [he]
  exact isClosed_eq ((Units.continuous_val.sub continuous_const).pow _) continuous_const

/-- A maximal unipotent subgroup contains each connected unipotent
subgroup of its normalizer inside the ambient closed subgroup. -/
theorem MaximalUnipotent.le_of_normalizer {M : Subgroup (GeneralLinearGroup ι ℝ)}
    (hw : MaximalUnipotent (MonoidHom.id _) M W)
    (hM : IsClosed (M : Set (GeneralLinearGroup ι ℝ)))
    (hle : X ≤ M ⊓ Subgroup.normalizer (W : Set (GeneralLinearGroup ι ℝ)))
    (hc : ConnectedSpace X)
    (hu : ∀ x ∈ X, IsNilpotent (x.val - 1)) : X ≤ W := by
  have hn : X ≤ Subgroup.normalizer (W : Set (GeneralLinearGroup ι ℝ)) := le_trans hle inf_le_right
  have hm : X ⊔ W ≤ M := sup_le (le_trans hle inf_le_left) hw.le
  have he := X.coe_mul_of_left_le_normalizer_right W hn
  apply le_trans (le_trans le_sup_left (Subgroup.le_topologicalClosure (X ⊔ W)))
  refine hw.maximal _ (le_trans le_sup_right (Subgroup.le_topologicalClosure _))
    (Subgroup.topologicalClosure_minimal _ hm hM) (Subgroup.isClosed_topologicalClosure _)
    ?_ ?_
  · have hx : IsConnected (X : Set (GeneralLinearGroup ι ℝ)) :=
      isConnected_iff_connectedSpace.mpr hc
    have hy : IsConnected (W : Set (GeneralLinearGroup ι ℝ)) :=
      isConnected_iff_connectedSpace.mpr hw.connected
    apply isConnected_iff_connectedSpace.mp
    rw [Subgroup.topologicalClosure_coe, he, ← Set.image2_mul, ← Set.image_prod]
    exact ((hx.prod hy).image _ continuous_mul.continuousOn).closure
  · have : ConnectedSpace W := hw.connected
    change ((X ⊔ W).topologicalClosure : Set (GeneralLinearGroup ι ℝ)) ⊆
      {x | IsNilpotent (x.val - 1)}
    rw [Subgroup.topologicalClosure_coe, he]
    apply closure_minimal _ isClosed_unipotent_matrix
    rintro _ ⟨x, hx, v, hv, rfl⟩
    exact unipotent_mul_of_normalizer hw.closed hw.unipotent (hn hx) (hu _ hx) hv

variable {G : Type*} [Group G] [TopologicalSpace G]
  {ρ : G →* GeneralLinearGroup ι ℝ} {L V : Subgroup G}

/-- A maximal unipotent subgroup contains every unipotent element of
an algebraic subgroup whose identity component lies in the normalizer
inside the ambient closed subgroup. -/
theorem MaximalUnipotent.mem_of_unipotent_of_algebraic (hv : MaximalUnipotent ρ L V)
    (hρ : IsClosedEmbedding ρ) (hL : IsClosed (L : Set G))
    (hH : AlgebraicSet (matrixCoordinates (MonoidHom.id _))
      (H : Set (GeneralLinearGroup ι ℝ)))
    (hle : H.ambientConnectedComponentOfOne ≤
      L.map ρ ⊓ Subgroup.normalizer (V.map ρ : Set (GeneralLinearGroup ι ℝ)))
    (hg : g ∈ H) (hn : IsNilpotent (g.val - 1)) : g ∈ V.map ρ := by
  obtain ⟨X, hx, hsub, hc, hu⟩ := exists_connected_unipotent_subgroup_of_algebraic hH hg hn
  exact (hv.map hρ).le_of_normalizer (hρ.isClosedMap _ hL) (hsub.trans hle) hc hu hx

/-- The unipotent elements of the identity component lie in the maximal
unipotent subgroup under the normalizer condition. -/
theorem MaximalUnipotent.mem_of_unipotent (hv : MaximalUnipotent ρ L V)
    (hρ : IsClosedEmbedding ρ) (hL : IsClosed (L : Set G))
    (hH : AlgebraicSet (matrixCoordinates (MonoidHom.id _))
      (H : Set (GeneralLinearGroup ι ℝ)))
    (hle : H.ambientConnectedComponentOfOne ≤
      L.map ρ ⊓ Subgroup.normalizer (V.map ρ : Set (GeneralLinearGroup ι ℝ)))
    (hg : g ∈ H.ambientConnectedComponentOfOne) (hn : IsNilpotent (g.val - 1)) :
    g ∈ V.map ρ :=
  hv.mem_of_unipotent_of_algebraic hρ hL hH hle (H.ambientConnectedComponentOfOne_le hg) hn

end Ratner
