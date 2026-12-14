module

public import Math.LinearAlgebra.InvariantTests.Interpolation
public import Math.Dynamics.Ergodic.Shearing.DilationExit
public import Math.Dynamics.Ergodic.Shearing.Normalizer
import Math.LinearAlgebra.Unipotent.Separation.Interpolation

/-!
# Finite samples for coset coordinates under dilations

The translates of each polynomial have a common degree bound. Evaluation
at finitely many points of the subgroup therefore determines all the
translated coordinate functions.
-/

@[expose] public section

open Set MvPolynomial Filter
open scoped Topology Pointwise

namespace Ratner.Shearing

variable {G ι J : Type*} [Group G] [TopologicalSpace G] {P : Subgroup G}
  [Fintype ι] [DecidableEq ι] {ρ : G →* Matrix.GeneralLinearGroup ι ℝ}
  {q : G → J → ℝ} {k : ℕ}

/-- Use the same samples for every left and right translate of the coordinates. -/
structure CosetSamples (P : Subgroup G) (q : G → J → ℝ) (k : ℕ) where
  /-- The sampling points on the subgroup. -/
  x : Fin k → P
  /-- The interpolation weights. -/
  b : Fin k → P → ℝ
  continuous : ∀ i, Continuous (b i)
  total : ∀ z, ∑ i, b i z = 1
  recover : ∀ a c : G, ∀ z : P, q (a * z.val * c) =
    ∑ i, b i z • q (a * (x i).val * c)

/-- A family of polynomial coordinates admits finite interpolation. -/
theorem exists_cosetSamples [Finite J] (hρ : Continuous ρ)
    {p : J → MvPolynomial (ι × ι) ℝ}
    (he : ∀ g i, q g i = eval (matrixCoordinates ρ g) (p i)) (P : Subgroup G) :
    ∃ k, Nonempty (CosetSamples P q k) := by
  let := Fintype.ofFinite J
  choose d hd using fun i ↦ BoundedPolynomial.exists_bound (matrixCoordinates ρ) (p i)
  let D := Finset.univ.sup d
  let c := fun z : P ↦ matrixCoordinates ρ z.val
  let V : Submodule ℝ (P → ℝ) :=
    { carrier := {f | BoundedPolynomial c D f}
      zero_mem' := (BoundedPolynomial.const 0).mono (Nat.zero_le _)
      add_mem' := fun hf hg ↦ hf.add hg
      smul_mem' := fun r f hf ↦ hf.const_mul r }
  have : Module.Finite ℝ V := BoundedPolynomial.finite (c := c) (d := D) fun _ h ↦ h
  have h1 : (fun _ ↦ (1 : ℝ)) ∈ V := (BoundedPolynomial.const _).mono (Nat.zero_le _)
  obtain ⟨k, x, b, -, -, hr⟩ :=
    exists_interpolation_at (V := V) (y := 1) ⟨⟨_, h1⟩, one_ne_zero⟩
  refine ⟨k, ⟨x, fun i ↦ (b i).val, ?_, ?_, ?_⟩⟩
  · intro i
    have hb : BoundedPolynomial c D (b i).val := (b i).property
    obtain ⟨f, -, hf⟩ := hb.exists_polynomial
    rw [funext hf]
    exact f.continuous_eval.comp ((continuous_matrixCoordinates hρ).comp continuous_subtypeVal)
  · intro z
    simpa only [mul_one] using (hr ⟨_, h1⟩ z).symm
  · intro a b' z
    ext i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, he]
    have hv : (fun u : P ↦ eval (matrixCoordinates ρ (a * u.val * b')) (p i)) ∈ V := by
      have hi := (hd i).mono (show d i ≤ D from Finset.le_sup (f := d) (Finset.mem_univ i))
      exact ((hi.rightTranslate b').leftTranslate a).comp Subtype.val
        (fun j ↦ BoundedPolynomial.coord (c := c) j)
    exact hr ⟨_, hv⟩ z

variable [Fintype J] [FirstCountableTopology P] {B : Set P} {W : Set G}
  {D : P ≃ₜ* P} {g : ℕ → G} {T : ℕ → ℕ}

/-- The coset coordinates converge also for varying parameters. The
limit differs from the identity value at an interior sample. -/
theorem CosetSamples.exists_limit (A : CosetSamples P q k)
    (hB : IsCompact B) (hx : range A.x ⊆ interior B) (hw : IsCompact W)
    (hD : ∀ n, ∃ a : G, ∀ z : P, (D^[n] z).val = a * z.val * a⁻¹)
    (hq : Continuous q) (hs : ∀ x y : G, q x = q y ↔ x⁻¹ * y ∈ P)
    {δ : ℝ} (hd : 0 < δ)
    (he : ∀ᶠ i in atTop, (∀ u ∈ D^[T i] '' B, u.val * g i ∈ W * (P : Set G)) ∧
      ∃ z ∈ B, δ ≤ dist (q 1) (q ((D^[T i] (D z)).val * g i))) :
    ∃ (φ : ℕ → ℕ) (L : P → J → ℝ), StrictMono φ ∧ (∃ z ∈ interior B, L z ≠ q 1) ∧
      ∀ z, Tendsto (fun p : ℕ × P ↦ q ((D^[T (φ p.1)] p.2).val * g (φ p.1)))
        (atTop ×ˢ 𝓝 z) (𝓝 (L z)) := by
  let F (i : ℕ) (z : P) := q ((D^[T i] z).val * g i)
  let Y (i : ℕ) (r : Fin k) := F i (A.x r)
  have hY : ∀ᶠ i in atTop, ∀ r, Y i r ∈ q '' W := by
    filter_upwards [he] with i hi
    exact fun r ↦ mem_image_of_mem_mul hs
      (hi.1 _ (mem_image_of_mem _ (interior_subset (hx (mem_range_self r)))))
  obtain ⟨v, -, φ, hφ, hv⟩ := (isCompact_pi_infinite (fun _ : Fin k ↦ hw.image hq)).tendsto_subseq'
    (x := Y) hY.frequently
  let L (z : P) := ∑ r, A.b r z • v r
  have ht (z : P) : Tendsto (fun p : ℕ × P ↦ F (φ p.1) p.2)
      (atTop ×ˢ 𝓝 z) (𝓝 (L z)) := by
    have heq (i : ℕ) (x : P) : F i x = ∑ r, A.b r x • Y i r := by
      obtain ⟨a, ha⟩ := hD (T i)
      simpa only [Y, F, ha, mul_assoc] using A.recover a (a⁻¹ * g i) x
    simp_rw [heq]
    exact tendsto_finsetSum _ fun r _ ↦
      ((A.continuous r).continuousAt.tendsto.comp tendsto_snd).smul
        ((tendsto_pi_nhds.mp hv r).comp tendsto_fst)
  refine ⟨φ, L, hφ, ?_, ht⟩
  by_contra! heq
  have hval (r : Fin k) : v r = q 1 := by
    have ht' := (ht (A.x r)).comp (tendsto_id.prodMk tendsto_const_nhds)
    exact (tendsto_nhds_unique (tendsto_pi_nhds.mp hv r) ht').trans
      (heq _ (hx (mem_range_self r)))
  have hl (z) : L z = q 1 := by simp only [L, hval, ← Finset.sum_smul, A.total, one_smul]
  obtain ⟨N, hn⟩ := eventually_atTop.mp (hφ.tendsto_atTop.eventually he)
  choose! u hu hd' using fun i hi ↦ (hn i hi).2
  obtain ⟨z, -, ψ, hψ, hz⟩ := hB.tendsto_subseq' (x := u)
    ((eventually_ge_atTop N).mono hu).frequently
  have hh := (ht (D z)).comp
    (hψ.tendsto_atTop.prodMk (D.continuous.continuousAt.tendsto.comp hz))
  have hb : δ ≤ dist (q 1) (L (D z)) :=
    ge_of_tendsto (tendsto_const_nhds.dist hh)
      ((hψ.tendsto_atTop.eventually (eventually_ge_atTop N)).mono fun i hi ↦ hd' _ hi)
  rw [hl, dist_self] at hb
  exact hd.not_ge hb

end Ratner.Shearing
