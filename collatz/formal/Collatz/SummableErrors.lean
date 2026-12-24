module

public import Collatz.MeanLimit

/-! Summable normalized mean errors are eventually below their thresholds
almost everywhere. The proof uses Tonelli for nonnegative norms and the
necessary condition that terms of a convergent series tend to zero. -/

@[expose] public section
noncomputable section
namespace Collatz.InverseTree
open MeasureTheory Filter Topology
open scoped ENNReal

/-- If the sum of normalized integrals is finite, then all but finitely many
pointwise errors lie below their respective positive thresholds. -/
theorem ae_eventually_le {X : Type} [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] {g : ℕ → X → ℝ} {a : ℕ → ℝ}
    (ig : ∀ j, Integrable (g j) μ) (pos : ∀ j x, 0 ≤ g j x)
    (pa : ∀ j, 0 < a j)
    (h : Summable (fun j => (∫ x, g j x ∂μ) / a j)) :
    ∀ᵐ x ∂μ, ∀ᶠ j : ℕ in atTop, g j x ≤ a j := by
  let f (j : ℕ) (x : X) := g j x / a j
  have fi (j : ℕ) : Integrable (f j) μ := (ig j).div_const _
  have fn (j : ℕ) (x : X) : 0 ≤ f j x := div_nonneg (pos j x) (le_of_lt (pa j))
  have hs : Summable (fun j => ∫ x, ‖f j x‖ ∂μ) := by
    convert h using 1
    funext j
    simp only [Real.norm_eq_abs, abs_of_nonneg (fn j _)]
    exact integral_div (a j) (g j)
  have lin (j : ℕ) : ∫⁻ x, ‖f j x‖ₑ ∂μ = ‖∫ x, ‖f j x‖ ∂μ‖ₑ := by
    dsimp [eNorm]
    rw [lintegral_coe_eq_integral _ (fi j).norm]
    simp only [ENNReal.coe_nnreal_eq, coe_nnNorm, Real.norm_eq_abs]
    rw [abs_of_nonneg (integral_nonneg (fun x => abs_nonneg (f j x)))]
  have finite : (∑' j, ∫⁻ x, ‖f j x‖ₑ ∂μ) ≠ ∞ := by
    simp_rw [lin]
    exact ENNReal.tsum_coe_ne_top_iff_summable.2 (NNReal.summable_coe.1 hs.abs)
  have ae : ∀ᵐ x ∂μ, Summable (fun j => ‖f j x‖) := by
    have meas (j : ℕ) : AEMeasurable (fun x => ‖f j x‖ₑ) μ := (fi j).aestronglyMeasurable.eNorm
    rw [← lintegral_tsum meas] at finite
    filter_upwards [ae_lt_top' (AEMeasurable.tsum meas) finite] with x hx
    exact tsum_eNorm_ne_top_iff_summable_norm.1 hx.ne
  filter_upwards [ae] with x hx
  have limit := hx.tendsto_atTop_zero
  filter_upwards [limit.eventually (gt_mem_nhds (show (0:ℝ) < 1 by norm_num))] with j hj
  have fj : f j x < 1 := by simpa [Real.norm_eq_abs, abs_of_nonneg (fn j x)] using hj
  exact le_of_lt ((div_lt_one (pa j)).mp fj)

end Collatz.InverseTree
