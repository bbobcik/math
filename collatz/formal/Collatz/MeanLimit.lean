module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.Tactic.Linarith

/-! A reusable quantitative Cauchy criterion in L¹. All approximants
are nonnegative. Taking the absolute value of a representative of
the L¹ limit produces a nonnegative measurable version everywhere. -/

@[expose] public section
noncomputable section
namespace Collatz.InverseTree
open MeasureTheory Filter Topology Real

variable {X : Type} [MeasurableSpace X] {μ : Measure X}

/-- L¹ distance for ordinary functions, before taking the quotient
by almost-everywhere equality. -/
def meanError (μ : Measure X) (f g : X → ℝ) := ∫ x, |f x - g x| ∂μ

/-- This quantity is unchanged on exchanging the two functions. -/
theorem mean_symm (μ : Measure X) (f g : X → ℝ) :
    meanError μ f g = meanError μ g f := by simp only [meanError,abs_sub_comm (f _) (g _)]

/-- Bound the error through an intermediate approximation. -/
theorem mean_triangle {f g h : X → ℝ} (hf : Integrable f μ)
    (hg : Integrable g μ) (hh : Integrable h μ) :
    meanError μ f h ≤ meanError μ f g + meanError μ g h := by
  unfold meanError
  erw [← integral_add (hf.sub hg).abs (hg.sub hh).abs]
  exact integral_mono (hf.sub hh).abs ((hf.sub hg).abs.add (hg.sub hh).abs)
    (fun x => abs_sub_le _ _ _)

/-- The setwise integral error is bounded by the global L¹ error. -/
theorem set_error {f g : X → ℝ} (hf : Integrable f μ)
    (hg : Integrable g μ) (s : Set X) :
    |(∫ x in s, f x ∂μ) - ∫ x in s, g x ∂μ| ≤ meanError μ f g := by
  rw [← integral_sub hf.integrableOn hg.integrableOn]
  apply abs_integral_le_integral_abs.trans
  exact integral_mono_measure Measure.restrict_le_self
    (Eventually.of_forall fun _ => abs_nonneg _) (hf.sub hg).abs

/-- The distance in the complete space is computed by the same integral. -/
theorem mean_dist {f g : X → ℝ} (hf : Integrable f μ) (hg : Integrable g μ) :
    dist (hf.toL1 f) (hg.toL1 g) = meanError μ f g := by
  rw [L1.dist_eq_integral_dist]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toL1,hg.coeFn_toL1] with x a b
  rw [a,b,Real.dist_eq]

/-- If every subsequent refinement has error at most r(l) against
level l, the same bound holds against a single measurable limit. -/
theorem mean_limit (u : ℕ → X → ℝ) (hu : ∀ i, Integrable (u i) μ)
    (pos : ∀ i x, 0 ≤ u i x) {r : ℕ → ℝ} (hr : Tendsto r atTop (𝓝 0))
    (h : ∀ᶠ l : ℕ in atTop, ∀ n ≥ l, meanError μ (u n) (u l) ≤ r l) :
    ∃ f : X → ℝ, Measurable f ∧ Integrable f μ ∧ (∀ x, 0 ≤ f x) ∧
      ∀ᶠ l : ℕ in atTop, meanError μ (u l) f ≤ r l := by
  let v (i) := (hu i).toL1 (u i)
  have c : CauchySeq v := by
    refine Metric.cauchySeq_iff'.mpr ?_
    intro ε he
    obtain ⟨l,hl,e⟩ := (h.and (hr.eventually_lt_const he)).exists
    exact ⟨l,fun n hn => (mean_dist (hu n) (hu l)).trans_le (hl n hn) |>.trans_lt e⟩
  obtain ⟨y,lim⟩ := cauchySeq_tendsto_of_complete c
  have iy := L1.integrable_coeFn y
  refine ⟨fun x => |y x|,continuous_abs.measurable.comp (Lp.stronglyMeasurable y).measurable,iy.abs,
    fun _ => abs_nonneg _,?_⟩
  filter_upwards [h] with l hl
  have d : dist y (v l) ≤ r l := by
    apply le_of_tendsto (lim.dist tendsto_const_nhds)
    filter_upwards [eventually_ge_atTop l] with n hn
    exact (mean_dist (hu n) (hu l)).trans_le (hl n hn)
  rw [dist_comm,← Integrable.toL1_coeFn y iy,mean_dist] at d
  refine le_trans ?_ d
  apply integral_mono ((hu l).sub iy.abs).abs ((hu l).sub iy).abs
  intro x
  change |u l x - (|y x|)| ≤ |u l x - y x|
  simpa only [abs_of_nonneg (pos l x)] using abs_abs_sub_abs_le_abs_sub (u l x) (y x)

end Collatz.InverseTree
