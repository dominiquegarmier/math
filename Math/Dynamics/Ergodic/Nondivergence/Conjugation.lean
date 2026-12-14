module

public import Math.Dynamics.Ergodic.Nondivergence.Unimodular
public import Math.Dynamics.Ergodic.PeriodicOrbit
public import Math.MeasureTheory.Nondivergence.Discrete
public import Math.LinearAlgebra.Unipotent.Adjoint
public import Mathlib.Analysis.Matrix.Normed
import Mathlib.Topology.Algebra.Group.OpenMapping
import Mathlib.Topology.Baire.LocallyCompactRegular

/-!
# Quantitative nondivergence from a discrete additive group of matrices

Assume that all the differences between stabilizer matrices and the identity
belong to one discrete additive subgroup. Conjugation gives a polynomial path
of linear maps on this subgroup. If the moving stabilizer contains a small
nonidentity element, some nonzero vector has a small image on that path.
The discrete subgroup need not have full rank.
-/

public section

open Set Filter MeasureTheory
open scoped MatrixGroups Topology ENNReal Matrix.Norms.Elementwise

namespace Ratner

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {ρ : G →* Matrix.GeneralLinearGroup ι ℝ} {ε : ℝ}

omit [TopologicalSpace G] [IsTopologicalGroup G] in
/-- The matrix of a displacement transforms by linear conjugation. -/
theorem conjLinear_displacement (ρ : G →* Matrix.GeneralLinearGroup ι ℝ) (a b : G) :
    conjLinear (ρ a) ((ρ b : Matrix ι ι ℝ) - 1) =
      (ρ (a * b * a⁻¹) : Matrix ι ι ℝ) - 1 := by
  rw [map_mul, map_mul, map_inv, conjLinear_apply, mul_sub, sub_mul, mul_one, Units.val_inv]
  rfl

/-- For a compact family of conjugating elements, one neighborhood of the
identity maps into the given neighborhood under all conjugations. -/
theorem exists_small_conjugates {C : Set G} (hC : IsCompact C)
    {V : Set G} (ho : IsOpen V) (h1 : 1 ∈ V) : ∃ U : Set G, IsOpen U ∧ 1 ∈ U ∧
      ∀ g ∈ C, ∀ h ∈ U, g⁻¹ * h * g ∈ V := by
  let f (p : G × G) : G := p.1⁻¹ * p.2 * p.1
  have hc : Continuous f := by unfold f; fun_prop
  have hs : C ×ˢ {(1 : G)} ⊆ f ⁻¹' V := by
    intro p hp
    have he : p.2 = 1 := hp.2
    simpa [f, he] using h1
  obtain ⟨D, U, _, hU, hd, h, hh⟩ :=
    generalized_tube_lemma hC isCompact_singleton (ho.preimage hc) hs
  exact ⟨U, hU, h (mem_singleton _), fun g hg a ha ↦
    hh (show (g, a) ∈ D ×ˢ U from ⟨hd hg, ha⟩)⟩

variable {X : Type*} [MulAction G X] {x : X}
  (hρ : Continuous ρ) (hi : Function.Injective ρ)
  (L : Submodule ℤ (Matrix ι ι ℝ)) [hd : DiscreteTopology L]
  (hL : ∀ g : G, g • x = x → (ρ g : Matrix ι ι ℝ) - 1 ∈ L)

include hρ hi hL hd

omit [IsTopologicalGroup G] in
/-- A faithful representation puts the stabilizer in a discrete set
when its matrix displacements belong to a discrete additive subgroup. -/
theorem discrete_stabilizer_of_discrete_displacements :
    DiscreteTopology (MulAction.stabilizer G x) := by
  have hd : IsDiscrete (L : Set (Matrix ι ι ℝ)) :=
    isDiscrete_iff_discreteTopology.mpr inferInstance
  let f (g : G) := (ρ g : Matrix ι ι ℝ) - 1
  have hc : Continuous f := (Units.continuous_val.comp hρ).sub continuous_const
  have hinj : Function.Injective f := fun _ _ he ↦ hi (Units.ext (sub_left_inj.mp he))
  exact isDiscrete_iff_discreteTopology.mp
    ((hd.preimage hc.continuousOn hinj).mono fun g hg ↦ hL g hg)

/-- A uniform upper bound for the time spent in the thin part.
The initial representatives vary over a compact subset of the group.
The bound works for every one-parameter unipotent subgroup. -/
theorem exists_volume_thinPart_bound_of_discrete_displacements
    {C : Set G} (hC : IsCompact C) (hε : 0 < ε) :
    ∃ U : Set G, IsOpen U ∧ 1 ∈ U ∧ ∀ g ∈ C, ∀ u : ℝ → G, Continuous u → u 0 = 1 →
      (∀ s t, u (s + t) = u s * u t) →
      (∀ t, IsNilpotent ((ρ (u t) : Matrix ι ι ℝ) - 1)) →
      ∀ {a b : ℝ}, a < b → 0 ∈ Icc a b →
      volume {t ∈ Icc a b | u t • (g • x) ∈ thinPart X U} ≤
        ENNReal.ofReal (ε * (b - a)) := by
  obtain ⟨r, hr, hh⟩ := @Lattice.exists_discrete_bound (Matrix ι ι ℝ) _ _ _ L hd
    (2 * (Fintype.card ι - 1)) _ hε
  let V := {a : G | ‖(ρ a : Matrix ι ι ℝ) - 1‖ < r}
  have ho : IsOpen V :=
    isOpen_lt ((Units.continuous_val.comp hρ).sub continuous_const).norm continuous_const
  have h1 : 1 ∈ V := by
    change ‖(ρ 1 : Matrix ι ι ℝ) - 1‖ < r
    rw [map_one, Matrix.GeneralLinearGroup.coe_one, sub_self, norm_zero]
    exact hr
  obtain ⟨U, hU, hu, hsmall⟩ := exists_small_conjugates hC ho h1
  refine ⟨U, hU, hu, ?_⟩
  intro g hg u hc h0 hm hn a b hab ht
  let Q (t : ℝ) := conjLinear (ρ (g⁻¹ * u t * g))
  have hQ (B : Matrix ι ι ℝ) (ℓ : Matrix ι ι ℝ →ₗ[ℝ] ℝ) :
      ∃ p : Polynomial ℝ, p.natDegree ≤ 2 * (Fintype.card ι - 1) ∧
        ∀ t, p.eval t = ℓ (Q t B) := by
    obtain ⟨p, hp, he⟩ := (isPolynomialPath_conjLinear hρ hc h0 hm hn
      (conjLinear (ρ g) B)).apply_matrix_linear (ℓ ∘ₗ conjLinear (ρ g⁻¹))
    refine ⟨p, hp, fun t ↦ ?_⟩
    simp only [Q, map_mul, mul_apply_eq_comp]
    exact he t
  have hQ0 : Q 0 = LinearMap.id := by
    unfold Q
    rw [h0, mul_one, inv_mul_cancel, map_one, map_one]
    rfl
  apply (measure_mono _).trans (hh Q hQ hab ⟨0, ht, hQ0⟩)
  rintro t ⟨ht', z, hz, hne, hfix⟩
  let γ := (u t * g)⁻¹ * z * (u t * g)
  have hγ : γ • x = x := by
    unfold γ
    rw [mul_assoc, mul_smul, mul_smul, mul_smul, hfix, ← mul_smul (u t) g x, inv_smul_smul]
  have he : g⁻¹ * u t * g * γ * (g⁻¹ * u t * g)⁻¹ = g⁻¹ * z * g := by
    unfold γ
    group
  refine ⟨ht', _, hL γ hγ, ?_, ?_⟩
  · intro hzero
    have hγ1 : γ = 1 := hi ((Units.ext (sub_eq_zero.mp hzero)).trans (map_one ρ).symm)
    apply hne
    have he' : u t * g * γ * (u t * g)⁻¹ = z := by unfold γ; group
    rw [hγ1, mul_one, mul_inv_cancel] at he'
    exact he'.symm
  · unfold Q
    rw [conjLinear_displacement, he]
    exact hsmall g hg z hz

omit hρ hi hL hd

variable [SecondCountableTopology G] [LocallyCompactSpace G]
  [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
  [ContinuousSMul G X] [MulAction.IsPretransitive G X]

/-- A compact set in a transitive space has a compact set of representatives. -/
theorem exists_compact_smul_cover (x : X) {S : Set X} (hs : IsCompact S) :
    ∃ C : Set G, IsCompact C ∧ S ⊆ (fun g : G ↦ g • x) '' C := by
  choose g hg using fun y : X ↦ MulAction.exists_smul_eq G x y
  choose K hk hi _ using fun y : X ↦ exists_compact_subset isOpen_univ (mem_univ (g y))
  let π (a : G) := a • x
  have hπ : IsOpenMap π := isOpenMap_smul_of_sigmaCompact x
  obtain ⟨t, ht⟩ := hs.elim_finite_subcover (fun y ↦ π '' interior (K y))
    (fun _ ↦ hπ _ isOpen_interior) (fun y _ ↦ mem_iUnion.mpr ⟨y, g y, hi y, hg y⟩)
  refine ⟨⋃ y ∈ t, K y, t.isCompact_biUnion (fun y _ ↦ hk y), ?_⟩
  intro y hy
  obtain ⟨z, hz, a, ha, he⟩ := mem_iUnion₂.mp (ht hy)
  exact ⟨a, mem_iUnion₂.mpr ⟨z, hz, interior_subset ha⟩, he⟩

variable [T2Space G] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  (μ : Measure X) [IsProbabilityMeasure μ] [SMulInvariantMeasure G X μ]

include hρ hi hL hd μ

/-- **Quantitative nondivergence.** If one stabilizer has all its
matrix displacements in a discrete additive subgroup, unipotent flows
starting on any fixed compact set spend most of the time on another
compact set. The same compact set works for every interval containing zero. -/
theorem exists_compact_volume_bound_of_discrete_displacements
    {S : Set X} (hS : IsCompact S) (hε : 0 < ε) :
    ∃ K : Set X, IsCompact K ∧ ∀ y ∈ S, ∀ u : ℝ → G, Continuous u → u 0 = 1 →
      (∀ s t, u (s + t) = u s * u t) →
      (∀ t, IsNilpotent ((ρ (u t) : Matrix ι ι ℝ) - 1)) →
      ∀ {a b : ℝ}, a < b → 0 ∈ Icc a b →
      volume {t ∈ Icc a b | u t • y ∉ K} ≤ ENNReal.ofReal (ε * (b - a)) := by
  obtain ⟨C, hC, hcov⟩ := exists_compact_smul_cover (G := G) x hS
  obtain ⟨U, ho, h1, hh⟩ :=
    exists_volume_thinPart_bound_of_discrete_displacements hρ hi L hL hC hε
  have := discrete_stabilizer_of_discrete_displacements hρ hi L hL
  refine ⟨(thinPart X U)ᶜ, isCompact_compl_thinPart_of_discrete_stabilizer μ x ho h1, ?_⟩
  intro y hy u hc h0 hm hn a b hab ht
  obtain ⟨g, hg, rfl⟩ := hcov hy
  simpa only [mem_compl_iff, not_not] using hh g hg u hc h0 hm hn hab ht

/-- For positive time, the same compact set controls the normalized time
averages of all the unipotent trajectories. -/
theorem exists_compact_timeAverageMeasure_bound_of_discrete_displacements
    {S : Set X} (hS : IsCompact S) (hε : 0 < ε) :
    ∃ K : Set X, IsCompact K ∧ ∀ y ∈ S, ∀ u : ℝ → G, Continuous u → u 0 = 1 →
      (∀ s t, u (s + t) = u s * u t) →
      (∀ t, IsNilpotent ((ρ (u t) : Matrix ι ι ℝ) - 1)) →
      ∀ T : ℝ, 0 < T →
      timeAverageMeasure (fun t ↦ u t • y) T Kᶜ ≤ ENNReal.ofReal ε := by
  obtain ⟨K, hk, hh⟩ :=
    exists_compact_volume_bound_of_discrete_displacements hρ hi L hL μ hS hε
  refine ⟨K, hk, ?_⟩
  intro y hy u hc h0 hm hn T ht
  have hv := hh y hy u hc h0 hm hn ht (left_mem_Icc.mpr ht.le)
  rw [sub_zero] at hv
  have hp : Continuous (fun t ↦ u t • y) := hc.smul continuous_const
  rw [timeAverageMeasure, Measure.map_apply hp.measurable hk.measurableSet.compl,
    ProbabilityTheory.cond_apply measurableSet_Ioc, Real.volume_Ioc, sub_zero,
    ENNReal.inv_mul_le_iff (ENNReal.ofReal_pos.mpr ht).ne' ENNReal.ofReal_ne_top,
    ← ENNReal.ofReal_mul ht.le, mul_comm T]
  apply (measure_mono _).trans hv
  exact fun _ h ↦ ⟨Ioc_subset_Icc_self h.1, h.2⟩

end Ratner
