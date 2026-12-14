module

public import Math.Dynamics.Ergodic.LeafEntropy.LocalBox
public import Math.Dynamics.Ergodic.LeafEntropy.ReturnDepth

/-!
# Controlling displacement across returns

Two points start in the same box. At each visit of the first point, the
second point also visits. Assume the local ratio remains small through
the next visit. Uniqueness of the small displacement then extends this
control along the whole future trajectory.
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped Topology

namespace Ratner.LeafEntropy

variable {G X : Type*} [Group G] [TopologicalSpace G] [MulAction G X]
  {T : X → X} {D : G → G} {B : Set X} {x y : X}

/-- At each positive time there is a previous visit whose depth still
controls the current time. -/
theorem exists_last_visit (hx : x ∈ B) (ho : ∃ᶠ n in atTop, T^[n] x ∈ B)
    {n : ℕ} (hn : 0 < n) :
    ∃ j < n, T^[j] x ∈ B ∧ n - j < returnDepth T B (T^[j] x) := by
  classical
  let P (i : ℕ) := T^[i] x ∈ B
  let j := Nat.findGreatest P (n - 1)
  have hj : j < n := by
    have : j ≤ n - 1 := Nat.findGreatest_le _
    omega
  have hmem : T^[j] x ∈ B := Nat.findGreatest_spec (Nat.zero_le _) (show P 0 from hx)
  refine ⟨j, hj, hmem, ?_⟩
  obtain ⟨m, hnm, hm⟩ := frequently_atTop.mp ho n
  have hfin : TauCeti.positiveReturnTime T B (T^[j] x) ≠ ⊤ := by
    refine TauCeti.positiveReturnTime_ne_top_iff.mpr ⟨m - j, by omega, ?_⟩
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel (by omega)]
    exact hm
  rw [returnDepth_eq_of_mem hmem]
  by_contra! h
  let k := (TauCeti.positiveReturnTime T B (T^[j] x)).toNat
  have hk : k + j ≤ n - 1 := by change k + 1 ≤ n - j at h; omega
  have hpos : 0 < k := by
    apply Nat.pos_of_ne_zero
    intro h0
    have he : (k : ℕ∞) = TauCeti.positiveReturnTime T B (T^[j] x) := ENat.natCast_toNat hfin
    rw [h0, Nat.cast_zero] at he
    exact TauCeti.positiveReturnTime_ne_zero _ _ _ he.symm
  have hret := TauCeti.iterate_toNat_positiveReturnTime_mem hfin
  rw [← Function.iterate_add_apply] at hret
  exact Nat.findGreatest_is_greatest (P := P) (show j < k + j by omega) hk hret

omit [TopologicalSpace G] in
theorem iterate_smul (h : ∀ (g : G) (x : X), T (g • x) = D g • T x)
    (g : G) (x : X) (n : ℕ) : T^[n] (g • x) = D^[n] g • T^[n] x := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih, h,
      Function.iterate_succ_apply', Function.iterate_succ_apply']

namespace LocalBox

variable (L : LocalBox G X)

/-- Each visit gives a small displacement through the next return. -/
def Tracks (T : X → X) (D : G → G) (B : Set X) (x y : X) : Prop :=
  ∀ n : ℕ, T^[n] x ∈ B → T^[n] y ∈ B ∧
    ∀ j < returnDepth T B (T^[n] x), D^[j] (L.lift (T^[n] y) / L.lift (T^[n] x)) ∈ L.U

variable {L}

/-- The same group displacement tracks the two trajectories at all times. -/
theorem Tracks.small (h : L.Tracks T D B x y) (hB : B ⊆ L.domain) (hx : x ∈ B)
    (ho : ∃ᶠ n in atTop, T^[n] x ∈ B)
    (he : ∀ (g : G) (x : X), T (g • x) = D g • T x) :
    ∀ n : ℕ, D^[n] (L.lift y / L.lift x) ∈ L.U := by
  have hy : y ∈ B := (h 0 hx).1
  have hratio := L.ratio_smul (hB hx) (hB hy)
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn : n = 0
    · subst n
      exact L.ratio_mem (hB hx) (hB hy)
    obtain ⟨j, hj, hmem, hlt⟩ := exists_last_visit hx ho (Nat.pos_of_ne_zero hn)
    obtain ⟨hym, hjk⟩ := h j hmem
    have hr := L.eq_ratio (hB hmem) (hB hym) (ih j hj)
      ((iterate_smul he _ x j).symm.trans (congrArg T^[j] hratio))
    have hsm := hjk (n - j) hlt
    rw [← hr, ← Function.iterate_add_apply, Nat.sub_add_cancel hj.le] at hsm
    exact hsm

/-- If the two points already lie on one contracting leaf, their local
ratio is the contracting displacement, even on an exceptional orbit. -/
theorem Tracks.eq_ratio_of_contracting (h : L.Tracks T D B x y)
    (hB : B ⊆ L.domain) (hx : x ∈ B) (ho : ∃ᶠ n in atTop, T^[n] x ∈ B)
    (he : ∀ (g : G) (x : X), T (g • x) = D g • T x) (hi : Function.Injective D)
    {g : G} (hg : g • x = y) (ht : Tendsto (fun n ↦ D^[n] g) atTop (𝓝 1)) :
    g = L.lift y / L.lift x := by
  have hratio := L.ratio_smul (hB hx) (hB (show y ∈ B from (h 0 hx).1))
  obtain ⟨n, hn, hgn⟩ := (ho.and_eventually (ht L.nhds)).exists
  have hyn := (h n hn).1
  apply hi.iterate n
  exact (L.eq_ratio (hB hn) (hB hyn) hgn
    ((iterate_smul he g x n).symm.trans (congrArg T^[n] hg))).trans
    (L.eq_ratio (hB hn) (hB hyn) (h.small hB hx ho he n)
      ((iterate_smul he _ x n).symm.trans (congrArg T^[n] hratio))).symm

variable [MeasurableSpace X] [TopologicalSpace X] [T2Space X] [ContinuousSMul G X]
  {μ : Measure X}

/-- When bounded iterates of the displacement converge, recurrence of
the support forces the limit to be the identity. -/
theorem Tracks.tendsto_one (h : L.Tracks T D B x y) (hB : B ⊆ L.domain) (hx : x ∈ B)
    (hrx : ReturnsOn μ T B x) (hry : ReturnsOn μ T B y)
    (he : ∀ (g : G) (x : X), T (g • x) = D g • T x)
    (hconv : ∀ g : G, (∀ n : ℕ, D^[n] g ∈ L.U) →
      ∃ c, Tendsto (fun n ↦ D^[n] g) atTop (𝓝 c)) :
    Tendsto (fun n ↦ D^[n] (L.lift y / L.lift x)) atTop (𝓝 1) := by
  have hsm := h.small hB hx hrx.often he
  obtain ⟨c, ht⟩ := hconv _ hsm
  have hc : c ∈ L.U := L.closed.mem_of_tendsto ht (Eventually.of_forall hsm)
  have hratio := L.ratio_smul (hB hx) (hB (show y ∈ B from (h 0 hx).1))
  have hm := hrx.mapsTo_support hry (fun n hn ↦ (h n hn).1)
    (fun n ↦ (iterate_smul he (L.lift y / L.lift x) x n).symm.trans
      (congrArg T^[n] hratio)) ht
  have h1 := L.eq_one_of_mapsTo (hrx.support_subset L.compact_domain.isClosed hB)
    ⟨x, hrx.mem 0 hx⟩ hc hm
  rwa [h1] at ht

end LocalBox

end Ratner.LeafEntropy
