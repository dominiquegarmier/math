module

public import Math.Dynamics.Ergodic.LeafEntropy.AtomRatio
public import Mathlib.Topology.Algebra.Group.Basic
public import Mathlib.Topology.Algebra.MulAction
public import Mathlib.MeasureTheory.Group.Measure

/-!
# Partitions subordinate to group orbits

A label gives the atoms of the partition. For almost every point, its atom
lies in the orbit of a compact set of group elements and contains the orbit
of an identity neighborhood. This definition allows noncompact stabilizers.
-/

@[expose] public section

open MeasureTheory Set
open scoped Topology

namespace Ratner.LeafEntropy

variable {X V Y Z : Type*} [MeasurableSpace X] [Group V] [TopologicalSpace V]
  [MulAction V X] [MeasurableSpace Y] [MeasurableSpace Z] {μ : Measure X}

/-- The part of the acting group that sends `x` into its own atom. -/
def leafSet (V : Type*) [Group V] [MulAction V X] (a : X → Y) (x : X) : Set V :=
  {v | v • x ∈ atom a x}

/-- A partition given by a measurable label, subordinate to the orbits of `V`. -/
structure SubordinatePartition (μ : Measure X) (V Y : Type*) [Group V]
    [TopologicalSpace V] [MulAction V X] [MeasurableSpace Y] where
  /-- The label whose fibers are the atoms. -/
  label : X → Y
  /-- The label is measurable. -/
  measurable : Measurable label
  /-- Almost every atom has a compact set of orbit representatives. -/
  bounded : ∀ᵐ x ∂μ, ∃ K : Set V, IsCompact K ∧ atom label x ⊆ (fun v : V ↦ v • x) '' K
  /-- An identity neighborhood acts inside the current atom almost surely. -/
  interior : ∀ᵐ x ∂μ, leafSet V label x ∈ 𝓝 1

namespace SubordinatePartition

variable (η : SubordinatePartition μ V Y)

/-- Almost every atom lies inside a single orbit. -/
theorem ae_atom_subset_orbit :
    ∀ᵐ x ∂μ, atom η.label x ⊆ MulAction.orbit V x := by
  filter_upwards [η.bounded] with x hx
  obtain ⟨K, -, hK⟩ := hx
  intro y hy
  obtain ⟨v, -, hv⟩ := hK hy
  exact ⟨v, hv⟩

/-- A partition stays subordinate under an absolutely continuous change of measure. -/
def ofAbsolutelyContinuous {ν : Measure X} (h : ν ≪ μ) :
    SubordinatePartition ν V Y where
  label := η.label
  measurable := η.measurable
  bounded := h.ae_le η.bounded
  interior := h.ae_le η.interior

/-- A measurable change of labels preserves the atoms. -/
def relabel (e : Y ≃ᵐ Z) : SubordinatePartition μ V Z where
  label := e ∘ η.label
  measurable := e.measurable.comp η.measurable
  bounded := by simpa [atom] using η.bounded
  interior := by simpa [leafSet, atom] using η.interior

/-- The translated atom at a point lies inside the original atom.
Here `T` is the inverse of the transformation on the partition. -/
def Increasing (T : X → X) : Prop :=
  ∀ᵐ x ∂μ, atom (η.label ∘ T) x ⊆ atom η.label x

/-- Transport a partition along an equivariant change of coordinates. -/
def transport (T : X ≃ᵐ X) (D : V ≃ₜ* V) (hT : MeasurePreserving T μ μ)
    (he : ∀ (v : V) (x : X), T (v • x) = D v • T x) : SubordinatePartition μ V Y where
  label := η.label ∘ T
  measurable := η.measurable.comp T.measurable
  bounded := by
    filter_upwards [hT.quasiMeasurePreserving.ae η.bounded] with x hx
    obtain ⟨K, hk, hK⟩ := hx
    refine ⟨D.symm '' K, hk.image D.symm.continuous, ?_⟩
    intro y hy
    obtain ⟨v, hv, hvy⟩ := hK (show T y ∈ atom η.label (T x) from hy)
    refine ⟨D.symm v, mem_image_of_mem _ hv, T.injective ?_⟩
    rw [he, D.apply_symm_apply]
    exact hvy
  interior := by
    filter_upwards [hT.quasiMeasurePreserving.ae η.interior] with x hx
    have ht : Filter.Tendsto D (𝓝 1) (𝓝 (D 1)) := D.continuous.tendsto 1
    rw [map_one] at ht
    have hp : D ⁻¹' leafSet V η.label (T x) ∈ 𝓝 1 := ht hx
    apply Filter.mem_of_superset hp
    intro v hv
    change η.label (T (v • x)) = η.label (T x)
    rw [he]
    exact hv

end SubordinatePartition

end Ratner.LeafEntropy
