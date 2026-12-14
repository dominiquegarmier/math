module

public import Math.Dynamics.Ergodic.Opposite.NegativeLimit
public import Math.Dynamics.Ergodic.Opposite.StableProjection
public import Math.Dynamics.Ergodic.Linearization.Tangent

/-!
# A contracting limit outside the transverse subgroup

An equivariant retraction ensures that rescaling preserves its kernel.
Choose the exit neighborhood so that the kernel meets the subgroup
only at the identity. The nontrivial contracting limit then lies
outside the subgroup.
-/

public section

open Set Filter Ratner.LeafEntropy TauCeti.ContinuousAut
open scoped Topology

namespace Ratner.Opposite

variable {E : Type*} [NormedRing E] [NormedAlgebra ℝ E] [FiniteDimensional ℝ E]
  {G ι : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [Fintype ι] {ρ : G →* Eˣ} {s : G} (C : DiagonalAction (conjLinear (ρ s)) ι)
  (hρ : Topology.IsClosedEmbedding ρ)
  {N : Subgroup G} {D : Submodule ℝ E}

include C in
omit [TopologicalSpace G] [IsTopologicalGroup G] in
/-- The tangent space of a normalized subgroup has an equivariant retraction. -/
theorem exists_tangent_retraction (hn : s ∈ Subgroup.normalizer (N : Set G)) :
    ∃ π : E →ₗ[ℝ] linearTangent ρ N,
      π.comp (linearTangent ρ N).subtype = LinearMap.id ∧
      ∀ x, (π (conjLinear (ρ s⁻¹) x) : E) = conjLinear (ρ s⁻¹) (π x) :=
  C.inverse.exists_equivariant_retraction (conjLinear_mem_lieSpace ρ (inv_mem hn))

variable (π : E →ₗ[ℝ] D)
  (he : ∀ x, (π (conjLinear (ρ s⁻¹) x) : E) = conjLinear (ρ s⁻¹) (π x))

include he in
omit [FiniteDimensional ℝ E] in
theorem projection_zero_of_conj {a : G} (ha : π ((ρ a).val - 1) = 0) (n : ℕ) :
    π ((ρ ((s ^ n)⁻¹ * a * s ^ n)).val - 1) = 0 := by
  let F (g : G) := (π ((ρ g).val - 1) : E)
  have h : Function.Semiconj F (conj s⁻¹) (conjLinear (ρ s⁻¹)) := by
    intro g
    unfold F
    rw [← he, map_sub (conjLinear (ρ s⁻¹)), conj_apply, map_mul, map_mul, map_inv ρ]
    simp [conjLinear_apply, mul_assoc]
  have hz : F a = 0 := by simp only [F, ha, Submodule.coe_zero]
  have h0 : (conjLinear (ρ s⁻¹))^[n] (0 : E) = 0 :=
    Function.iterate_fixed (map_zero (conjLinear (ρ s⁻¹))) n
  have ht := h.iterate_right n a
  rw [hz, h0, iterate_conj, inv_pow, inv_inv] at ht
  exact Subtype.ext ht

include C hρ he in
/-- Rescale small transverse displacements to a contracting element outside `N`. -/
theorem exists_transverse_limit [LocallyCompactSpace G] [FirstCountableTopology G]
    (ht : ∀ᶠ a in 𝓝 (1 : G), a ∈ N → π ((ρ a).val - 1) = 0 → a = 1)
    {g : ℕ → G} (hg : Tendsto g atTop (𝓝 1))
    (hn : ∀ n, (ρ (g n)).val ∉ nonpositive C.inverse)
    (hp : ∀ n, π ((ρ (g n)).val - 1) = 0) :
    ∃ (φ j : ℕ → ℕ) (w : G), StrictMono φ ∧ Tendsto j atTop atTop ∧
      w ∉ N ∧ w ∈ contractingSubgroup s ∧
      Tendsto (fun n ↦ (s ^ j n)⁻¹ * g (φ n) * s ^ j n) atTop (𝓝 w) := by
  obtain ⟨φ, j, w, hφ, hj, hw, hne, hc, hlim⟩ :=
    exists_contracting_limit C hρ hg hn
      (U := {a | a ∈ N → π ((ρ a).val - 1) = 0 → a = 1}) ht
  refine ⟨φ, j, w, hφ, hj, ?_, hc, hlim⟩
  intro h
  apply hne
  apply hw h
  have hcont : Continuous (fun a ↦ π ((ρ a).val - 1)) :=
    π.continuous_of_finiteDimensional.comp
      ((Units.continuous_val.comp hρ.continuous).sub continuous_const)
  refine tendsto_nhds_unique (hcont.continuousAt.tendsto.comp hlim) ?_
  exact tendsto_const_nhds.congr' (Eventually.of_forall fun n ↦
    (projection_zero_of_conj π he (hp (φ n)) (j n)).symm)

end Ratner.Opposite
