module

public import Math.Dynamics.Ergodic.Shearing.WordBall
public import Math.LinearAlgebra.Unipotent.Growth.DoublingFamily
import Math.LinearAlgebra.Unipotent.Algebraicity

/-!
# Polynomial families of component symmetries

A sequence of nearby returns outside the normalizer produces a
nonconstant polynomial family of coset coordinates. Each value near
time zero has a representative in the stabilizer of the component.
The representatives are limits of displacements from the original
double cosets.
-/

@[expose] public section

open Filter Set MeasureTheory TauCeti
open scoped Topology Pointwise ENNReal

namespace Ratner

variable {G J : Type*} [Group G] [TopologicalSpace G] {U : Subgroup G}

/-- Convergence along a subsequence after multiplication on both sides
by elements of the subgroup. -/
def DoubleCosetLimit (U : Subgroup G) (g : ℕ → G) (b : G) : Prop :=
  ∃ (φ : ℕ → ℕ) (u v : ℕ → U), StrictMono φ ∧
    Tendsto (fun i ↦ (u i).val * g (φ i) * (v i).val) atTop (𝓝 b)

/-- A nonconstant polynomial arc through the identity coset. All its
values on the unit interval have representatives in a common compact
set, with the indicated symmetries and approximation property. -/
def PolynomialSymmetries (U L : Subgroup G) (g : ℕ → G) (q : G → J → ℝ) : Prop :=
  ∃ (d : ℕ) (P : ℝ → J → ℝ) (W : Set G), IsPolynomialPath d P ∧ IsCompact W ∧
    P 0 = q 1 ∧ (∃ t, P t ≠ q 1) ∧ ∀ t ∈ Icc (0 : ℝ) 1, ∃ b ∈ W,
      b ∈ Subgroup.normalizer (U : Set G) ∧ b ∈ L ∧ q b = P t ∧ DoubleCosetLimit U g b

variable [IsTopologicalGroup G] [FirstCountableTopology G] [Finite J] {g : ℕ → G}
  {q : G → J → ℝ} {φ : ℕ → ℕ}

omit [Finite J] [IsTopologicalGroup G] in
private theorem exists_doubleCosetLimit {W : Set G} {L : Subgroup G} (hL : U ≤ L)
    (hw : IsCompact W) (hφ : StrictMono φ)
    (hq : Continuous q) (hs : ∀ x y : G, q x = q y ↔ x⁻¹ * y ∈ U) {u : ℕ → U}
    (hu : ∀ᶠ i in atTop, (u i).val * g (φ i) ∈ W * (U : Set G)) {y : J → ℝ}
    (ht : Tendsto (fun i ↦ q ((u i).val * g (φ i))) atTop (𝓝 y))
    (hb : ∃ b ∈ Subgroup.normalizer (U : Set G), b ∈ L ∧ q b = y) :
    ∃ b ∈ W, b ∈ Subgroup.normalizer (U : Set G) ∧ b ∈ L ∧ q b = y ∧ DoubleCosetLimit U g b := by
  have he : ∀ᶠ i in atTop, ∃ v : U, (u i).val * g (φ i) * v.val⁻¹ ∈ W := by
    filter_upwards [hu] with i hi
    obtain ⟨w, hw, v, hv, h⟩ := hi
    change w * v = _ at h
    exact ⟨⟨v, hv⟩, by rw [← h]; simpa using hw⟩
  obtain ⟨N, hn⟩ := eventually_atTop.mp he
  choose! v hv using hn
  let f := fun i ↦ (u i).val * g (φ i) * (v i).val⁻¹
  obtain ⟨a, ha, ψ, hψ, ht'⟩ := hw.tendsto_subseq' (x := f)
    ((eventually_ge_atTop N).mono hv).frequently
  have hat : q a = y := tendsto_nhds_unique (hq.continuousAt.tendsto.comp ht')
    ((ht.comp hψ.tendsto_atTop).congr fun i ↦ (Shearing.right_invariant hs _ (v (ψ i))).symm)
  obtain ⟨b, hb, hb', hbq⟩ := hb
  have hba := (hs b a).mp (hbq.trans hat.symm)
  refine ⟨a, ha, ?_, ?_, hat, φ ∘ ψ, u ∘ ψ, (fun i ↦ (v (ψ i))⁻¹), hφ.comp hψ, ht'⟩
  · simpa only [mul_inv_cancel_left] using Subgroup.mul_mem _
      hb (Subgroup.le_normalizer hba)
  · simpa only [mul_inv_cancel_left] using L.mul_mem hb' (hL hba)

variable [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
  {X : Type*} [TopologicalSpace X] [T2Space X] [MeasurableSpace X]
  [StandardBorelSpace X] [BorelSpace X] [HasOuterApproxClosed X] [MulAction G X]
  [ContinuousSMul G X] {μ : Measure X} [IsFiniteMeasure μ] {Q : Set X} {a : ℕ → X} {x : X}
  {ι : Type*} [Fintype ι] [DecidableEq ι] {ρ : G →* Matrix.GeneralLinearGroup ι ℝ}
  [ConnectedSpace U] (hρ : Topology.IsClosedEmbedding ρ) (hU : IsClosed (U : Set G))
  (hn : ∀ u ∈ U, IsNilpotent ((ρ u).val - 1))

include hρ hU hn

/-- Polynomial shearing at a limit of pairs of points from a uniform set. -/
theorem UniformReturns.polynomialSymmetries [MeasurableSpace U] [BorelSpace U]
    {m : Measure U} [m.IsHaarMeasure] {B : Set U} (hb : IsCompact B) (hb1 : B ∈ 𝓝 1)
    (hQ : UniformReturns U μ m (fun n ↦ B ^ n) Q)
    (hq : Continuous q) (hs : ∀ x y : G, q x = q y ↔ x⁻¹ * y ∈ U)
    (hp : PolynomialWordPaths U q) (hg : Tendsto g atTop (𝓝 1))
    (he : ∀ i, g i ∉ Subgroup.normalizer (U : Set G)) (ha : Tendsto a atTop (𝓝 x))
    (hmem : ∀ᶠ i in atTop, a i ∈ Q ∧ g i • a i ∈ Q)
    [SMulInvariantMeasure U X (actionComponentKernel U μ x)] :
    PolynomialSymmetries U ((actionComponentKernel U μ x).smulStabilizer G) g q := by
  let := Fintype.ofFinite J
  have : SecondCountableTopology U := Topology.IsEmbedding.subtypeVal.secondCountableTopology
  have : LocallyCompactSpace U := hU.locallyCompactSpace
  have := isMulRightInvariant_of_unipotent hρ hU hn m
  have hfix (b : G) (h : ∀ u : U, q (u.val * b) = q b) : b ∈ Subgroup.normalizer (U : Set G) :=
    mem_normalizer_of_fixed_coset (algebraicSet_of_closed_unipotent hρ hU hn)
      (algebraicTranslations_matrixCoordinates ρ) hs h
  obtain ⟨W, hw, hw1⟩ := exists_compact_mem_nhds (1 : G)
  obtain ⟨c, d, _, hc⟩ := hp.exists_wordInterpolation hb1 (exists_compact_power_factors hρ hU hn hb)
  obtain ⟨φ, R, P, hφ, hr, hP, h0, hne, hsmall, ht⟩ :=
    Shearing.exists_polynomial_drift hc hp hq hs hb hb1 hw hw1 hg (fun i h ↦ he i (hfix _ h))
  refine ⟨d, P, W, hP, hw, h0, hne, fun t h ↦ ?_⟩
  obtain ⟨u, hu, htu⟩ := ht t h
  have hg' := hg.comp hφ.tendsto_atTop
  have hlim := Shearing.shearingLimit_of_inner_balls hc hq hs hfix hU hb hb1
    (measure_pow_le_of_unipotent hρ hU hn m hb hb1) hw (hg'.eventually hw1) hr hsmall hu htu
  have hsym := hlim.exists_symmetry hU (fun n _ ↦ (Growth.isCompact_pow hb n).measurableSet)
    hQ hq hg' (ha.comp hφ.tendsto_atTop) (hφ.tendsto_atTop.eventually hmem)
  refine exists_doubleCosetLimit ?_ hw hφ hq hs ?_ htu hsym
  · intro v hv
    exact measurePreserving_smul (⟨v, hv⟩ : U) _
  · filter_upwards [hsmall, hu] with i hi hi'
    exact hi _ (pow_subset_pow_right (mem_of_mem_nhds hb1) (by omega) hi')

end Ratner
