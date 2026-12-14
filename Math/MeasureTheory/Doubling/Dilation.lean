module

public import Math.MeasureTheory.Doubling.Covering
public import Math.Dynamics.Ergodic.LeafEntropy.Modulus
public import Math.Topology.Algebra.Group.WordLength
import Mathlib.Topology.Baire.LocallyCompactRegular
import Mathlib.Topology.Connected.LocallyConnected

/-!
# Averages under a dilating group automorphism

We use a compact connected neighborhood that contains all interpolation points
in its interior. The dilates form a doubling family and exhaust the group.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology Pointwise ENNReal

namespace Ratner

variable {H : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  [LocallyCompactSpace H] [T2Space H] {D : H ≃ₜ* H}

/-- An averaging neighborhood for an expanding automorphism. -/
structure DilationBase (D : H ≃ₜ* H) (B : Set H) : Prop where
  compact : IsCompact B
  nhds : B ∈ 𝓝 1
  symm : ∀ u ∈ B, u⁻¹ ∈ B
  connected : IsPreconnected B
  stable : ∀ u ∈ B, D.symm u ∈ B
  tends : ∀ u, Tendsto (fun n ↦ D.symm^[n] u) atTop (𝓝 1)

namespace DilationBase

omit [LocallyCompactSpace H] [T2Space H] [IsTopologicalGroup H] in
theorem image_iterate (D : H ≃ₜ* H) (n : ℕ) (K : Set H) :
    D^[n] '' K = D.symm^[n] ⁻¹' K := by
  ext x
  constructor
  · rintro ⟨u, hu, rfl⟩
    exact ((Function.LeftInverse.iterate (g := D.symm) (f := D) D.symm_apply_apply n u).symm ▸
      hu : D.symm^[n] (D^[n] u) ∈ K)
  · intro hx
    exact ⟨_, hx, Function.LeftInverse.iterate (g := D) (f := D.symm) D.apply_symm_apply n x⟩

private theorem exists_stable_set (hD : ∀ u, Tendsto (fun n ↦ D.symm^[n] u) atTop (𝓝 1)) :
    ∃ A : Set H, IsCompact A ∧ (interior A).Nonempty ∧ ∀ u ∈ A, D.symm u ∈ A := by
  obtain ⟨K, hK, h1⟩ := exists_compact_mem_nhds (1 : H)
  let A := fun n : ℕ ↦ ⋂ m ≥ n, D.symm^[m] ⁻¹' K
  have hc (n) : IsClosed (A n) := isClosed_iInter fun m ↦ isClosed_iInter fun _ ↦
    hK.isClosed.preimage (D.symm.continuous.iterate m)
  have hall : ⋃ n, A n = univ := by
    apply eq_univ_of_forall
    intro x
    obtain ⟨n, hn⟩ := eventually_atTop.1 ((hD x).eventually (eventually_mem_set.mpr h1))
    exact mem_iUnion.mpr ⟨n, mem_iInter₂.mpr hn⟩
  obtain ⟨n, hn⟩ := nonempty_interior_of_iUnion_of_closed hc hall
  refine ⟨A n, (hK.image (D.continuous.iterate n)).of_isClosed_subset (hc n) ?_, hn, ?_⟩
  · change A n ⊆ D^[n] '' K
    rw [image_iterate]
    exact iInter₂_subset n le_rfl
  · intro u hu
    refine mem_iInter₂.mpr fun m hm ↦ ?_
    simpa only [mem_preimage, Function.iterate_succ_apply] using
      (mem_iInter₂.mp hu (m + 1) (hm.trans m.le_succ) : u ∈ D.symm^[m + 1] ⁻¹' K)

omit [LocallyCompactSpace H] [T2Space H] in
private theorem mul_connected {A B : Set H} (ha : IsPreconnected A) (hb : IsPreconnected B) :
    IsPreconnected (A * B) := by
  rw [show A * B = _ from (image_prod (· * ·) (s := A) (t := B)).symm]
  exact (ha.prod hb).image _ continuous_mul.continuousOn

/-- The neighborhood can include a prescribed compact set in its interior. -/
theorem exists_base [LocallyConnectedSpace H] [PreconnectedSpace H]
    (hD : ∀ u, Tendsto (fun n ↦ D.symm^[n] u) atTop (𝓝 1)) {K : Set H} (hK : IsCompact K) :
    ∃ B, DilationBase D B ∧ K ⊆ interior B := by
  obtain ⟨A, hA, ⟨x, hx⟩, ha⟩ := exists_stable_set hD
  let E := A * A⁻¹
  have hE : IsCompact E := hA.mul hA.inv
  have h1 : E ∈ 𝓝 1 := by
    have ht : ∀ᶠ z in 𝓝 (1 : H), z * x ∈ A :=
      (continuous_mul_const x).continuousAt (by simpa using mem_interior_iff_mem_nhds.mp hx)
    filter_upwards [ht] with z hz
    exact ⟨_, hz, x⁻¹, inv_mem_inv.mpr (interior_subset hx), mul_inv_cancel_right z x⟩
  have hd : MapsTo D.symm E E := by
    rintro _ ⟨a, h1, b, h2, rfl⟩
    rw [map_mul]
    exact mul_mem_mul (ha a h1) (mem_inv.mpr (by rw [← map_inv]; exact ha _ h2))
  let F := closure (connectedComponentIn E 1)
  have hf : IsCompact F := hE.of_isClosed_subset isClosed_closure
    (closure_minimal (connectedComponentIn_subset E 1) hE.isClosed)
  have hf1 : F ∈ 𝓝 1 := mem_of_superset (connectedComponentIn_mem_nhds h1) subset_closure
  have hdf : MapsTo D.symm F F := by
    apply MapsTo.closure _ (show Continuous D.symm from D.symm.continuous)
    let R := connectedComponentIn E 1
    have hR : IsPreconnected R := isPreconnected_connectedComponentIn
    have hR1 : 1 ∈ D.symm '' R :=
      ⟨1, mem_of_mem_nhds (connectedComponentIn_mem_nhds h1), map_one D.symm⟩
    have hc := hR.image D.symm D.symm.continuous.continuousOn
    have hs : D.symm '' R ⊆ E := image_subset_iff.mpr fun _ hy ↦
      hd (connectedComponentIn_subset E 1 hy)
    exact image_subset_iff.mp (hc.subset_connectedComponentIn hR1 hs)
  obtain ⟨n, -, hn⟩ := exists_subset_pow hf1 hK
  have hp (m : ℕ) : IsCompact (F ^ m) ∧ IsPreconnected (F ^ m) ∧ MapsTo D.symm (F ^ m) (F ^ m) := by
    induction m with
    | zero => simp [show (1 : Set H) = {1} from rfl, MapsTo, isPreconnected_singleton]
    | succ m ih =>
      rw [pow_succ]
      refine ⟨ih.1.mul hf, mul_connected ih.2.1 isPreconnected_connectedComponentIn.closure, ?_⟩
      rintro _ ⟨a, ha, b, hb, rfl⟩
      rw [map_mul]
      exact mul_mem_mul (ih.2.2 ha) (hdf hb)
  let J := F ^ (n + 1)
  obtain ⟨hj, hc, ht⟩ := hp (n + 1)
  have hJ : J ∈ 𝓝 1 := mem_of_superset hf1 (by
    simpa using pow_subset_pow_right (mem_of_mem_nhds hf1) (Nat.succ_pos n))
  have hsub : J ⊆ J * J⁻¹ := fun y hy ↦
    ⟨y, hy, 1, mem_inv.mpr (by rw [inv_one]; exact mem_of_mem_nhds hJ), mul_one _⟩
  refine ⟨J * J⁻¹, ⟨hj.mul hj.inv, mem_of_superset hJ hsub, ?_, mul_connected hc ?_, ?_, hD⟩,
    (fun _ hx ↦ interior_mono hsub (mem_interior_pow_succ hf1 (hn hx)))⟩
  · rintro _ ⟨a, h1, b, h2, rfl⟩
    rw [mul_inv_rev]
    exact mul_mem_mul (mem_inv.mp h2) (inv_mem_inv.mpr h1)
  · simpa only [image_inv_eq_inv] using hc.image _ continuous_inv.continuousOn
  · rintro _ ⟨a, h1, b, h2, rfl⟩
    rw [map_mul]
    exact mul_mem_mul (ht h1) (mem_inv.mpr (by rw [← map_inv]; exact ht h2))

variable {B : Set H} (h : DilationBase D B)

omit [LocallyCompactSpace H] [T2Space H] [IsTopologicalGroup H] in
theorem iterate_mul (D : H ≃ₜ* H) (n : ℕ) (x y : H) :
    D^[n] (x * y) = D^[n] x * D^[n] y := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [Function.iterate_succ_apply', ih, map_mul]

omit [LocallyCompactSpace H] [T2Space H] [IsTopologicalGroup H] in
theorem iterate_one (D : H ≃ₜ* H) (n : ℕ) : D^[n] 1 = 1 :=
  Function.iterate_fixed (map_one D) n

omit [LocallyCompactSpace H] [T2Space H] [IsTopologicalGroup H] in
theorem image_open (D : H ≃ₜ* H) (n : ℕ) : IsOpenMap D^[n] := by
  induction n with
  | zero => exact (Homeomorph.refl H).isOpenMap
  | succ n ih => exact ih.comp D.toHomeomorph.isOpenMap

include h

omit [LocallyCompactSpace H] [T2Space H] [IsTopologicalGroup H] in
theorem monotone : Monotone (fun n ↦ D^[n] '' B) := by
  apply monotone_nat_of_le_succ
  intro n
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨_, h.stable x hx, by rw [Function.iterate_succ_apply, D.apply_symm_apply]⟩

omit [LocallyCompactSpace H] [T2Space H] [IsTopologicalGroup H] in
theorem absorbs {K : Set H} (hk : IsCompact K) : ∃ n, K ⊆ D^[n] '' B := by
  have hall : K ⊆ ⋃ n, interior (D^[n] '' B) := by
    intro x _
    obtain ⟨n, hn⟩ := ((h.tends x).eventually (eventually_mem_set.mpr
      (interior_mem_nhds.mpr h.nhds))).exists
    refine mem_iUnion.mpr ⟨n, ?_⟩
    rw [image_iterate]
    exact (isOpen_interior.preimage (show Continuous D.symm^[n] from
      D.symm.continuous.iterate n)).subset_interior_iff.mpr (preimage_mono interior_subset) hn
  obtain ⟨n, hn⟩ := hk.elim_directed_cover _ (fun _ ↦ isOpen_interior) hall
    (show Monotone fun n ↦ interior (D^[n] '' B) from
      fun _ _ hn ↦ interior_mono (h.monotone hn)).directed_le
  exact ⟨n, hn.trans interior_subset⟩

variable [MeasurableSpace H] [BorelSpace H] (m : Measure H) [m.IsHaarMeasure] [m.Regular]

omit h [T2Space H] in
theorem volume_ratio {S K : Set H} {z : H} (hs : IsCompact S) (h1 : S ∈ 𝓝 z) (n : ℕ) :
    m (D^[n] '' K) = m K / m S * m (D^[n] '' S) := by
  simp only [image_iterate, LeafEntropy.measure_preimage_iterate_symm]
  rw [mul_left_comm, ENNReal.div_mul_cancel (m.measure_pos_of_mem_nhds h1).ne' hs.measure_lt_top.ne]

omit [T2Space H] in
/-- The ratio between the volume of a product set and the volume of the
averaging set is independent of the scale. -/
theorem doubling :
    DoublingFamily m (fun n ↦ D^[n] '' B) (m (B * B) / m B) := by
  refine ⟨h.monotone, fun n _ ↦ h.compact.image (D.continuous.iterate n), ?_, ?_, ?_,
    ENNReal.div_ne_top (h.compact.mul h.compact).measure_lt_top.ne
      (m.measure_pos_of_mem_nhds h.nhds).ne'⟩
  · intro n _
    simpa only [iterate_one] using (image_open D n).image_mem_nhds h.nhds
  · rintro n _ _ ⟨u, hu, rfl⟩
    refine ⟨_, h.symm u hu, ?_⟩
    apply eq_inv_of_mul_eq_one_left
    rw [← iterate_mul, inv_mul_cancel, iterate_one]
  · intro n _
    have hs : D^[n] '' B * D^[n] '' B ⊆ D^[n] '' (B * B) := by
      rintro _ ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩
      exact ⟨_, mul_mem_mul hx hy, iterate_mul D n x y⟩
    exact (measure_mono hs).trans_eq (volume_ratio m h.compact h.nhds n)

end DilationBase

end Ratner
