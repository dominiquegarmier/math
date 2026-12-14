module

public import Mathlib.Topology.Algebra.Group.Matrix
public import Mathlib.Analysis.Matrix.Normed
import TauCeti.Geometry.Lie.Subgroup.Units

/-!
# Maximal connected unipotent subgroups

An inclusion of closed connected matrix groups is an equality if their Lie
algebras have the same dimension. This bounds the length of a strictly
increasing chain, even inside a subgroup which need not be closed.
-/

public section

open Matrix (GeneralLinearGroup)
open Topology Set
open scoped Matrix.Norms.Operator

attribute [local instance 100] LieRing.ofAssociativeRing

namespace Ratner

variable {ι G : Type*} [Fintype ι] [DecidableEq ι] [Group G] [TopologicalSpace G]
  {ρ : G →* GeneralLinearGroup ι ℝ} {L U V : Subgroup G}

/-- A maximal closed connected unipotent subgroup of `L`. -/
structure MaximalUnipotent (ρ : G →* GeneralLinearGroup ι ℝ) (L V : Subgroup G) : Prop where
  /-- The subgroup lies in `L`. -/
  le : V ≤ L
  /-- The subgroup is closed. -/
  closed : IsClosed (V : Set G)
  /-- The subgroup is connected. -/
  connected : ConnectedSpace V
  /-- All matrices of the subgroup are unipotent. -/
  unipotent : ∀ u ∈ V, IsNilpotent ((ρ u).val - 1)
  /-- No larger subgroup in `L` has these properties. -/
  maximal : ∀ W : Subgroup G, V ≤ W → W ≤ L → IsClosed (W : Set G) →
    ConnectedSpace W → (∀ u ∈ W, IsNilpotent ((ρ u).val - 1)) → W ≤ V

/-- Every closed connected unipotent subgroup of `L` lies in a maximal one. -/
theorem exists_maximalUnipotent [ConnectedSpace U] (hρ : IsClosedEmbedding ρ) (hUL : U ≤ L)
    (hU : IsClosed (U : Set G)) (hn : ∀ u ∈ U, IsNilpotent ((ρ u).val - 1)) :
    ∃ V, U ≤ V ∧ MaximalUnipotent ρ L V := by
  let S := {W : Subgroup G | U ≤ W ∧ W ≤ L ∧ IsClosed (W : Set G) ∧ ConnectedSpace W ∧
    ∀ u ∈ W, IsNilpotent ((ρ u).val - 1)}
  have hu : U ∈ S := ⟨le_rfl, hUL, hU, inferInstance, hn⟩
  let A := fun W : Subgroup G ↦ (W.map ρ).linearLieSubalgebra.toSubmodule
  let d := fun W : Subgroup G ↦ Module.finrank ℝ (A W)
  have hf : (d '' S).Finite := by
    refine (Set.finite_Iic (Module.finrank ℝ (Matrix ι ι ℝ))).subset ?_
    rintro _ ⟨W, -, rfl⟩
    exact (A W).finrank_le
  obtain ⟨_, ⟨V, ⟨huv, hvl, hc, ho, hv⟩, rfl⟩, hmax⟩ :=
    Set.exists_max_image _ id hf ⟨d U, U, hu, rfl⟩
  refine ⟨V, huv, hvl, hc, ho, hv, ?_⟩
  intro W hvw hwl hwc hwo hw
  have hle : A V ≤ A W := Subgroup.linearLieSubalgebra_mono (Subgroup.map_mono hvw)
  have hdim : d W ≤ d V :=
    hmax _ ⟨W, ⟨huv.trans hvw, hwl, hwc, hwo, hw⟩, rfl⟩
  have he : A V = A W := Submodule.eq_of_le_of_finrank_le hle hdim
  have hconn : IsConnected (W : Set G) := isConnected_iff_connectedSpace.mpr hwo
  apply (Subgroup.map_le_map_iff_of_injective hρ.injective).mp
  exact Subgroup.le_of_linearLieSubalgebra_le (hρ.isClosedMap _ hwc)
    (hconn.image ρ hρ.continuous.continuousOn).isPreconnected (hρ.isClosedMap _ hc) he.ge

/-- A closed embedding preserves maximality inside the image subgroup. -/
theorem MaximalUnipotent.map (hv : MaximalUnipotent ρ L V) (hρ : IsClosedEmbedding ρ) :
    MaximalUnipotent (MonoidHom.id _) (L.map ρ) (V.map ρ) := by
  have hconn : IsConnected (V : Set G) := isConnected_iff_connectedSpace.mpr hv.connected
  refine ⟨Subgroup.map_mono hv.le, hρ.isClosedMap _ hv.closed,
    isConnected_iff_connectedSpace.mp (hconn.image ρ hρ.continuous.continuousOn), ?_, ?_⟩
  · rintro _ ⟨v, h, rfl⟩
    exact hv.unipotent v h
  intro W hvw hwl hwc hwo hw
  have he := Subgroup.map_comap_eq_self (hwl.trans (Subgroup.map_le_range ρ L))
  have hc : ConnectedSpace (W.comap ρ) := by
    refine isConnected_iff_connectedSpace.mp ⟨⟨1, Subgroup.one_mem _⟩,
      hρ.isEmbedding.isInducing.isPreconnected_image.mp ?_⟩
    change IsPreconnected ((W.comap ρ).map ρ : Set (GeneralLinearGroup ι ℝ))
    rw [he]
    exact (isConnected_iff_connectedSpace.mpr hwo).isPreconnected
  have hle : W.comap ρ ≤ L := (Subgroup.map_le_map_iff_of_injective hρ.injective).mp
    (he.le.trans hwl)
  exact he.ge.trans (Subgroup.map_mono (hv.maximal _ (Subgroup.map_le_iff_le_comap.mp hvw)
    hle (hwc.preimage hρ.continuous) hc fun u hu ↦ hw (ρ u) hu))

end Ratner
