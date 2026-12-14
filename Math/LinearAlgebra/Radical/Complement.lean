module

public import Mathlib.Algebra.Lie.Semisimple.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Algebra.Lie.CartanCriterion

/-!
# A complement modulo the solvable radical

The quotient by the solvable radical has nondegenerate Killing form.
Every ideal in that quotient therefore has a complementary ideal, and
the two ideals commute.
-/

public section

open LieAlgebra

namespace Ratner

variable {k L : Type*} [Field k] [LieRing L] [LieAlgebra k L] [FiniteDimensional k L]

/-- The quotient of a finite-dimensional Lie algebra by its solvable
radical has no nonzero solvable ideals. -/
theorem hasTrivialRadical_quotient :
    HasTrivialRadical k (L ⧸ radical k L) := by
  let R := radical k L
  apply (hasTrivialRadical_iff_no_abelian_ideals _ _).mpr
  intro J hJ
  let I := J.comap R.mkQ
  have hle : derivedSeriesOfIdeal k L 1 I ≤ R := by
    rw [derivedSeriesOfIdeal_succ, derivedSeriesOfIdeal_zero]
    apply (LieSubmodule.lie_le_iff _ _ _).mpr
    intro x hx y hy
    rw [← R.mkQ_ker, LieHom.mem_ker, LieHom.map_lie]
    exact congrArg Subtype.val (show ⁅(⟨R.mkQ x, hx⟩ : J), (⟨R.mkQ y, hy⟩ : J)⁆ = 0 from
      trivial_lie_zero J J _ _)
  have hi : I ≤ R := by
    obtain ⟨n, hn⟩ := IsSolvable.solvable k R
    rw [LieIdeal.derivedSeries_eq_bot_iff] at hn
    apply (LieAlgebra.LieIdeal.solvable_iff_le_radical k L I).mp
    refine (isSolvable_iff k I).mpr ⟨n + 1, ?_⟩
    rw [LieIdeal.derivedSeries_eq_bot_iff, derivedSeriesOfIdeal_add, ← le_bot_iff]
    exact (derivedSeriesOfIdeal_mono hle n).trans hn.le
  apply eq_bot_iff.mpr
  intro z hz
  obtain ⟨x, rfl⟩ := R.surjective_mkQ z
  have hx : x ∈ R := hi hz
  rwa [LieSubmodule.mem_bot, ← LieHom.mem_ker, R.mkQ_ker]

/-- Every element has the same action on a given ideal modulo the radical
as some element of that ideal. -/
theorem exists_sub_lie_mem_radical [CharZero k] (I : LieIdeal k L) (x : L) :
    ∃ y ∈ I, ∀ z ∈ I, ⁅x - y, z⁆ ∈ radical k L := by
  let R := radical k L
  let J := I.map R.mkQ
  have : HasTrivialRadical k (L ⧸ R) := hasTrivialRadical_quotient
  have hc := J.isCompl_killingCompl
  obtain ⟨u, hu, v, hv, he⟩ := (LieSubmodule.mem_sup _ _ (R.mkQ x)).mp
    (show R.mkQ x ∈ J ⊔ J.killingCompl from hc.sup_eq_top.ge (LieSubmodule.mem_top _))
  obtain ⟨y, rfl⟩ := LieIdeal.mem_map_of_surjective R.surjective_mkQ hu
  refine ⟨y, y.property, ?_⟩
  intro z hz
  change ⁅x - y.val, z⁆ ∈ R
  rw [← R.mkQ_ker, LieHom.mem_ker, LieHom.map_lie, map_sub, ← he, add_sub_cancel_left]
  have h : ⁅v, R.mkQ z⁆ ∈ J ⊓ J.killingCompl :=
    ⟨J.lie_mem (LieIdeal.mem_map hz), lie_mem_left _ _ _ _ _ hv⟩
  rwa [hc.inf_eq_bot, LieSubmodule.mem_bot] at h

/-- A surjective Lie endomorphism preserves the solvable radical. -/
theorem map_radical_le_of_surjective {f : L →ₗ⁅k⁆ L} (hf : Function.Surjective f) :
    (radical k L).map f ≤ radical k L := by
  let R := radical k L
  have he (m : ℕ) : (derivedSeriesOfIdeal k L m R).map f =
      derivedSeriesOfIdeal k L m (R.map f) := by
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [derivedSeriesOfIdeal_succ, derivedSeriesOfIdeal_succ, LieIdeal.map_bracket_eq f hf, ih]
  obtain ⟨n, hn⟩ := IsSolvable.solvable k R
  rw [LieIdeal.derivedSeries_eq_bot_iff] at hn
  apply (LieAlgebra.LieIdeal.solvable_iff_le_radical k L _).mp
  refine (isSolvable_iff k _).mpr ⟨n, ?_⟩
  rw [LieIdeal.derivedSeries_eq_bot_iff, ← he, hn, LieIdeal.map_eq_bot_iff]
  exact bot_le

/-- A surjective Lie endomorphism preserves the bracket of the Lie
algebra with its solvable radical. -/
theorem map_lie_radical_le_of_surjective {f : L →ₗ⁅k⁆ L} (hf : Function.Surjective f) :
    LieIdeal.map f ⁅(⊤ : LieIdeal k L), radical k L⁆ ≤ ⁅(⊤ : LieIdeal k L), radical k L⁆ :=
  (LieIdeal.map_bracket_le f).trans
    (LieSubmodule.mono_lie le_top (map_radical_le_of_surjective hf))

end Ratner
