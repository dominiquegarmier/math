module

public import Math.Dynamics.Ergodic.Shearing.UniformReturns
import Math.Dynamics.Ergodic.Shearing.Fibers

/-!
# From a shearing limit to a symmetry

This is the measure argument in the Basic Lemma of Margulis and Tomanov.
We use a maximal inequality and compact families of translates of a set
of regular components. Volume bounds in both directions replace a
Jacobian estimate for a change of orbit parameters.
-/

@[expose] public section

open Filter MeasureTheory Set TauCeti
open scoped Pointwise ENNReal Topology

namespace Ratner

variable {G Y : Type*} [Group G] [TopologicalSpace G] [MetricSpace Y]
  {U : Subgroup G} [MeasurableSpace U]

/-- A target value `y` of the coset coordinates `q` is approached on
a positive fraction of the averaging set at every fixed precision.
An element of the same averaging set corrects each displacement into
`W`, with room for a fixed neighborhood `B`. Limits of the corrected
displacements normalize the subgroup. -/
def ShearingLimit (U : Subgroup G) [MeasurableSpace U] (m : Measure U) (F : ℕ → Set U)
    (g : ℕ → G) (q : G → Y) (y : Y) : Prop :=
  ∃ (B : Set U) (W : Set G) (D : ℕ → Set G), IsCompact B ∧ B ∈ 𝓝 1 ∧ IsCompact W ∧
    (∀ (φ : ℕ → ℕ), StrictMono φ → ∀ (f : ℕ → G) (b : G),
      (∀ᶠ i in atTop, f i ∈ D (φ i)) → Tendsto f atTop (𝓝 b) →
      b ∈ Subgroup.normalizer (U : Set G)) ∧
    ∀ ε : ℝ, 0 < ε → ∃ L : ℝ≥0∞, L ≠ ∞ ∧ ∀ᶠ i in atTop,
      ∃ n, 0 < n ∧ ∃ S ⊆ F n, MeasurableSet S ∧ m S ≠ 0 ∧ m S ≠ ∞ ∧ m (F n) ≤ L * m S ∧
        (∀ u ∈ S, ∃ v : U, u.val * g i * v.val⁻¹ ∈ W ∧ ∀ w ∈ B, w * v ∈ F n) ∧
        ∀ u ∈ S, ∀ v : U, u.val * g i * v.val⁻¹ ∈ D i ∧ dist y (q (u.val * g i * v.val⁻¹)) ≤ ε

variable {X : Type*} [MulAction G X] [TopologicalSpace X] [T2Space X]
  [MeasurableSpace X] [StandardBorelSpace X] [BorelSpace X] [HasOuterApproxClosed X]
  [IsTopologicalGroup G] [T2Space G] [FirstCountableTopology G]
  [ContinuousSMul G X] [BorelSpace U] [SecondCountableTopology U]
  {m : Measure U} [SFinite m] [m.IsHaarMeasure] [m.IsMulRightInvariant]
  {μ : Measure X} [IsFiniteMeasure μ] {Q : Set X} {F : ℕ → Set U}
  {g : ℕ → G} {q : G → Y} {y : Y} {a : ℕ → X} {x : X}

/-- A shearing limit along pairs of regular points gives a symmetry of
the component probability at their common limit. -/
theorem ShearingLimit.exists_symmetry (hs : ShearingLimit U m F g q y)
    (hU : IsClosed (U : Set G)) (hf : ∀ n, 0 < n → MeasurableSet (F n))
    (hQ : UniformReturns U μ m F Q) (hq : Continuous q)
    (hg : Tendsto g atTop (𝓝 1)) (ha : Tendsto a atTop (𝓝 x))
    (hp : ∀ᶠ i in atTop, a i ∈ Q ∧ g i • a i ∈ Q) :
    ∃ b ∈ Subgroup.normalizer (U : Set G), b ∈ (actionComponentKernel U μ x).smulStabilizer G ∧
      q b = y := by
  obtain ⟨B, W, D, hb, h1, hw, hn, he⟩ := hs
  obtain ⟨C, hc, hqc, hv⟩ := hQ
  obtain ⟨K, hk, hpair⟩ := exists_displacement_pairs m hU hw hb h1
  have ht : Tendsto (fun i ↦ g i • a i) atTop (𝓝 x) := by simpa using hg.smul ha
  suffices hh : ∃ b ∈ K, b ∈ Subgroup.normalizer (U : Set G) ∧
      b ∈ (actionComponentKernel U μ x).smulStabilizer G ∧ q b = y by
    obtain ⟨b, _, hb⟩ := hh
    exact ⟨b, hb⟩
  apply hc.exists_symmetry_of_approximation hU hk hq ha ht hn
  intro ε hε
  obtain ⟨L, hl, hL⟩ := he ε hε
  obtain ⟨r, hr, hr'⟩ := hpair L hl
  obtain ⟨V, hV, hret⟩ := hv r hr
  refine ⟨V, hV, ?_⟩
  filter_upwards [hp, hL] with i hi hi'
  obtain ⟨n, hn, S, hsf, hm, hs0, hs', hratio, hmoves, hd⟩ := hi'
  let A := fun z : X ↦ F n ∩ (· • z) ⁻¹' (V • C)ᶜ
  have hA (z : X) : MeasurableSet (A z) := (hf n hn).inter
    ((hV.smul_set hc.compact).measurableSet.compl.preimage
      (show Continuous (fun u : U ↦ u • z) by fun_prop).measurable)
  obtain ⟨u, hu, v, hv, hu', hv', hk⟩ := hr' (g i) S (F n) _ _ hm (hf n hn)
    (hA (g i • a i)) (hA (a i)) hs0 hs' hratio (hret _ hi.2 n hn) (hret _ hi.1 n hn) hmoves
  obtain ⟨hD, hdist⟩ := hd u hu v
  refine ⟨_, hk, hD, hc.matched_of_visits (hqc hi.1) (hqc hi.2)
    (r := v) (s := u) ?_ ?_ ?_, hdist⟩
  · exact by_contra fun hh ↦ hv' ⟨hv, hh⟩
  · exact by_contra fun hh ↦ hu' ⟨hsf hu, hh⟩
  · simp [Subgroup.smul_def, mul_smul]

end Ratner
