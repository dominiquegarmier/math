module

public import Math.Dynamics.Ergodic.Linearization.Coordinates
public import Math.LinearAlgebra.Unipotent.AlgebraicSet
public import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Topology

/-!
# Avoiding algebraic sets under left translation

Start outside an algebraic set. On every exponential line the
exceptional times have measure zero. Fubini's theorem and one
nonzero scaling then give the same result on a full tangent frame.
-/

public section

open Set Filter Topology Metric NormedSpace MeasureTheory MvPolynomial
open scoped Matrix.Norms.Operator

attribute [local instance] TauCeti.normedAlgebraRatOfReal

namespace Ratner

variable {k : ℕ} {G ι : Type*}

private theorem analyticAt_eval {f : ℝ → ι → ℝ} {t : ℝ}
    (h : ∀ i, AnalyticAt ℝ (fun r ↦ f r i) t) (p : MvPolynomial ι ℝ) :
    AnalyticAt ℝ (fun r ↦ eval (f r) p) t := by
  induction p using MvPolynomial.induction_on with
  | C a => simpa only [eval_C] using (analyticAt_const (𝕜 := ℝ) (x := t) (v := a))
  | add p q hp hq =>
    simp only [map_add]
    exact hp.add hq
  | mul_X p i hp =>
    simp only [map_mul, eval_X]
    exact hp.mul (h i)

/-- A continuous function which is analytic on lines from zero
and nonzero at zero is nonzero almost everywhere. -/
theorem ae_ne_zero_of_analytic_lines {f : (Fin k → ℝ) → ℝ}
    (hc : Continuous f) (hf : f 0 ≠ 0)
    (ha : ∀ u, AnalyticOnNhd ℝ (fun t : ℝ ↦ f (t • u)) univ) :
    ∀ᵐ u ∂volume, f u ≠ 0 := by
  have he (u) : ∀ᵐ t : ℝ ∂volume, f (t • u) ≠ 0 := by
    rcases (ha u).eqOn_zero_or_eventually_ne_zero_of_preconnected isPreconnected_univ
      with h | h
    · exact (hf (by simpa using h (mem_univ (0 : ℝ)))).elim
    simpa using h.filter_mono
      (ae_restrict_le_codiscreteWithin (μ := volume) MeasurableSet.univ)
  have hm : MeasurableSet {p : (Fin k → ℝ) × ℝ | f (p.2 • p.1) ≠ 0} :=
    (isOpen_ne_fun (hc.comp (continuous_snd.smul continuous_fst)) continuous_const).measurableSet
  have hs : ∀ᵐ t : ℝ ∂volume, ∀ᵐ u ∂volume, f (t • u) ≠ 0 :=
    (Measure.ae_ae_comm hm).mp (Eventually.of_forall he)
  obtain ⟨t, ht, ht'⟩ := (hs.and (volume.ae_ne 0)).exists
  simpa only [smul_inv_smul₀ ht'] using
    (Measure.quasiMeasurePreserving_smul volume (inv_ne_zero ht')).ae ht

variable [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [Fintype ι] [DecidableEq ι] {ρ : G →* Matrix.GeneralLinearGroup ι ℝ}
  (hρ : IsClosedEmbedding ρ) {N : Subgroup G}
  {B : (Fin k → ℝ) →L[ℝ] Matrix ι ι ℝ} {P : Matrix ι ι ℝ →L[ℝ] (Fin k → ℝ)}
  (h : IsTangentFrame ρ N B P)

include hρ h in
/-- Left translation through the tangent frame preserves avoidance
of an algebraic set for almost all parameters. -/
theorem IsTangentFrame.ae_mul_notMem_algebraic {S : Set G}
    (hS : AlgebraicSet (matrixCoordinates ρ) S) {g : G} (hg : g ∉ S) :
    ∀ᵐ u ∂volume, linearExp ρ (B u) * g ∉ S := by
  obtain ⟨p, hp, hn⟩ := not_forall.mp (mt (hS g) hg) |>.imp fun _ ↦ not_imp.mp
  let F (u) := matrixCoordinates ρ (linearExp ρ (B u) * g)
  have hc : Continuous F :=
    (continuous_matrixCoordinates hρ.continuous).comp ((h.continuous_exp hρ).mul_const _)
  have he : eval (F 0) p ≠ 0 := by simpa [F, linearExp_zero hρ] using hn
  have ha (u) (t : ℝ) (_ : t ∈ univ) :
      AnalyticAt ℝ (fun r : ℝ ↦ eval (F (r • u)) p) t := by
    apply analyticAt_eval
    rintro ⟨i, j⟩
    have hb : AnalyticAt ℝ (fun r : ℝ ↦ r • B u) t := analyticAt_id.smul analyticAt_const
    have hd : AnalyticAt ℝ (fun r : ℝ ↦ exp (r • B u) * (ρ g).val) t :=
      ((exp_analytic _).comp hb).mul analyticAt_const
    have hm (r : ℝ) : F (r • u) (i, j) =
        (Matrix.entryLinearMap ℝ ℝ i j) (exp (r • B u) * (ρ g).val) := by
      change (ρ (linearExp ρ (B (r • u)) * g)).val i j = _
      rw [map_mul]
      erw [h.map_exp hρ (r • u), Units.val_mul, TauCeti.expUnit_coe, map_smul]
      rfl
    simp only [hm]
    exact ((Matrix.entryLinearMap ℝ ℝ i j).toContinuousLinearMap.analyticAt _).comp hd
  filter_upwards [ae_ne_zero_of_analytic_lines ((continuous_eval p).comp hc) he ha]
    with u hu hmem
  exact hu (hp _ hmem)

end Ratner
