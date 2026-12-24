module

public import Collatz.QuotientLaws
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! Integrals of functions depending on finitely many ternary digits.
The cells partition all units, so such an integral is a finite sum of
cell probabilities times values. -/

@[expose] public section
noncomputable section
namespace Collatz.InverseTree
open MeasureTheory Finset
open scoped Classical ENNReal

/-- A finite-level function is the sum of its constant values on cells. -/
private theorem level_as_sum (n : ℕ) (g : ℕ → ℝ) :
    (fun x : TernaryUnit => g (x.val n)) =
      fun x => ∑ z ∈ range (3^n), (cell n z).indicator (fun _ => g z) x := by
  funext x
  symm
  calc
    _ = (cell n (x.val n)).indicator (fun _ => g (x.val n)) x := by
      apply Finset.sum_eq_single (x.val n)
      · intro z _ hz
        simp [cell,Ne.symm hz]
      · intro absent
        exact (absent (mem_range.mpr (x.lt n))).elim
    _ = _ := by simp [cell]

/-- Every function of the first n trits is measurable. -/
theorem measurable_level (n : ℕ) (g : ℕ → ℝ) :
    Measurable (fun x : TernaryUnit => g (x.val n)) := by
  rw [level_as_sum]
  exact Finset.measurable_sum _ fun z _ => measurable_const.indicator (cell_measurable n z)

/-- Finite-level functions are integrable under every finite measure. -/
theorem integrable_level (n : ℕ) (g : ℕ → ℝ) (μ : Measure TernaryUnit)
    [IsFiniteMeasure μ] : Integrable (fun x : TernaryUnit => g (x.val n)) μ := by
  rw [level_as_sum]
  exact integrable_finsetSum _ fun z _ => (integrable_const (g z)).indicator (cell_measurable n z)

/-- Integrating one cell gives its mass times the function's value. -/
theorem integral_level (n : ℕ) (g : ℕ → ℝ) (μ : Measure TernaryUnit)
    [IsFiniteMeasure μ] : (∫ x : TernaryUnit, g (x.val n) ∂μ) =
      ∑ z ∈ range (3^n), μ.real (cell n z) * g z := by
  rw [level_as_sum, integral_finsetSum _ (fun z _ =>
    (integrable_const (g z)).indicator (cell_measurable n z))]
  apply sum_congr rfl
  intro z _
  simpa only [smul_eq_mul] using integral_indicator_const (μ := μ) (g z) (cell_measurable n z)

/-- Under uniform units, each unit cell has equal mass and nonunit cells
are absent. The zero-extension assumption removes nonunit terms. -/
theorem uniform_level {n : ℕ} (hn : 1 ≤ n) (g : ℕ → ℝ)
    (h : ∀ z, z%3 = 0 → g z = 0) :
    (∫ x : TernaryUnit, g (x.val n) ∂uniformUnits) =
      (∑ z ∈ range (3^n), g z) / unitScale n := by
  rw [integral_level]
  rw [Finset.sum_div]
  apply sum_congr rfl
  intro z hz
  by_cases hu : z%3 = 0
  · simp [h z hu]
  · have eq := uniform_cell hn (mem_range.mp hz) hu
    rw [measureReal_def,eq,ENNReal.toReal_ofReal (div_nonneg zero_le_one (scale_pos n).le)]
    ring

end Collatz.InverseTree
