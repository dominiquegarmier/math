module

public import Math.Dynamics.Ergodic.AlgebraicSupport.Ergodic

/-!
# A minimal algebraic support is a coset

An algebraic submonoid of a linear group is a group, by the descending
chain condition applied to left translates. Translating the minimal set
to the identity produces such a submonoid.
-/

public section

open MeasureTheory Set MulAction

namespace Ratner

section

variable {G ι : Type*} [Group G] {c : G → ι → ℝ}
  {M : Set G} (hM : AlgebraicSet c M) (ha : AlgebraicTranslations c)

include hM ha

/-- Left translation preserves algebraic sets. -/
theorem AlgebraicSet.image_mul_left (a : G) : AlgebraicSet c ((a * ·) '' M) := by
  have he : (a * ·) '' M = (fun y ↦ a⁻¹ * y * 1) ⁻¹' M := by
    ext y
    constructor
    · rintro ⟨b, hb, rfl⟩
      simpa using hb
    · intro hy
      exact ⟨_, hy, by simp⟩
  rw [he]
  exact ha _ hM _ _

/-- A left translate of an algebraic set contained in that set is equal
to it. Only finitely many matrix coordinates are needed. -/
theorem AlgebraicSet.image_mul_left_eq_of_subset [Finite ι] {g : G}
    (hg : MapsTo (g * ·) M M) : (g * ·) '' M = M := by
  obtain ⟨S, -, -, ⟨a, rfl⟩, hmin⟩ := hM.exists_minimal
    (P := fun S ↦ ∃ a : G, S = (a * ·) '' M) ⟨1, by simp⟩
  have hs : (a * g * ·) '' M ⊆ (a * ·) '' M := by
    rintro _ ⟨y, hy, rfl⟩
    exact ⟨_, hg hy, (mul_assoc a g y).symm⟩
  have he := hmin _ hs (hM.image_mul_left ha _) ⟨_, rfl⟩
  refine Subset.antisymm hg.image_subset fun y hy ↦ ?_
  obtain ⟨b, hb, heq⟩ := (show a * y ∈ (a * g * ·) '' M from he.symm ▸ mem_image_of_mem _ hy)
  exact ⟨b, hb, mul_left_cancel ((mul_assoc a g b).symm.trans heq)⟩

/-- A multiplicatively closed algebraic set containing the identity also
contains the inverse of each element. -/
theorem AlgebraicSet.inv_mem [Finite ι] (h1 : 1 ∈ M)
    (hm : ∀ a ∈ M, ∀ b ∈ M, a * b ∈ M) {g : G} (hg : g ∈ M) : g⁻¹ ∈ M := by
  have he := hM.image_mul_left_eq_of_subset ha (g := g) (fun b ↦ hm g hg b)
  obtain ⟨b, hb, heq⟩ := (show 1 ∈ (g * ·) '' M by rwa [he])
  exact (eq_inv_of_mul_eq_one_right heq) ▸ hb

end

namespace MinimalSupport

variable {G X ι : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [SecondCountableTopology G] [TopologicalSpace X] [T2Space X]
  [MeasurableSpace X] [BorelSpace X] [MulAction G X] [ContinuousSMul G X]
  {ν : Measure X} [IsFiniteMeasure ν] [ν.InnerRegularCompactLTTop]
  {x : X} [DiscreteTopology (stabilizer G x)] {c : G → ι → ℝ} {M : Set G}
  (hM : MinimalSupport c x ν M) (ha : AlgebraicTranslations c) (hc : Continuous c)
  {U : Subgroup G} [ConnectedSpace U] [ErgodicSMul U X ν]
  {P : G → Prop} (hU : GeneratedByFlows U P)
  (hp : ∀ u : ℝ → G, Continuous u → u 0 = 1 →
    (∀ s t, u (s + t) = u s * u t) → (∀ t, P (u t)) → PolynomialTranslates c u)

include hM ha hc hU hp in
/-- A minimal algebraic set of positive projected measure is a right coset
of an algebraic subgroup containing the acting group. -/
theorem exists_subgroup [Finite ι] :
    ∃ (H : Subgroup G) (a : G), U ≤ H ∧ AlgebraicSet c (H : Set G) ∧
      (∀ g, g ∈ H ↔ g * a ∈ M) ∧ M = (· * a) '' (H : Set G) := by
  obtain ⟨a, he⟩ := essentialLifts_nonempty _ _ _ hM.positive
  let S := (· * a) ⁻¹' M
  have hs : AlgebraicSet c S := by simpa [S] using ha _ hM.algebraic 1 a
  have h1 : 1 ∈ S := by simpa [S] using he.1
  have hmul (g : G) (hg : g ∈ S) (k : G) (hk : k ∈ S) : g * k ∈ S := by
    have h := hM.mul_inv_mul_mem ha hc hU hp he (b := k * a) hk (y := g * a) hg
    simpa only [S, mem_preimage, mul_inv_cancel_left, mul_assoc] using h
  let H : Subgroup G :=
    { carrier := S
      one_mem' := h1
      mul_mem' := fun hg hk ↦ hmul _ hg _ hk
      inv_mem' := fun hg ↦ hs.inv_mem ha h1 hmul hg }
  refine ⟨H, a, fun g hg ↦ hM.mul_mem ha hc U hg he.1, hs, fun _ ↦ Iff.rfl, ?_⟩
  ext g
  constructor
  · intro hg
    exact ⟨g * a⁻¹, show g * a⁻¹ * a ∈ M by simpa using hg, inv_mul_cancel_right g a⟩
  · rintro ⟨b, hb, rfl⟩
    exact hb

end MinimalSupport

end Ratner
