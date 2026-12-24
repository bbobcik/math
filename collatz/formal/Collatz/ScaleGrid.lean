module

public import Collatz.GapEntropy
public import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# A finite grid for the mean-four estimate

A finite grid for the mean-four smoothing estimate. For 200t
gaps use 305t further trits. Each group of t consecutive indices is
priced at the ratio of its lower endpoint to the translated upper
endpoint. Ignore the first group whose lower endpoint is zero.
-/

@[expose] public section
noncomputable section
namespace TritPrice
open Real Finset

/-- At this width even a small excess in time and a small exponential
allowance on the real affine sum fit inside the available trits. -/
theorem precision_margin : (4 + 1 / 1000) * log 2 + 1 / 2000 < (505 / 200) * log 3 := by
  linarith [log_two_lt_d9, log_three_gt_d9]

/-- At the target mean, after charging the first 200t trits at full
entropy, the remaining deficit buys strictly less than 118.4t signal. -/
theorem signal_margin :
    505 * log 3 - 200 * GapEntropy.geometric 4 < 8 / 9 * (592 / 5) := by
  unfold GapEntropy.geometric
  rw [show (4 : ℝ) - 1 = 3 by norm_num, show (4 : ℝ) = 2 * 2 by norm_num,
    log_mul (by norm_num) (by norm_num)]
  linarith [log_two_gt_d9, log_three_lt_d9]

/-- Ratio for indices (j+1)t through (j+2)t-1. -/
def ratio (j : ℕ) : ℝ := ((j : ℝ) + 1) / (j + 202)

/-- Each grid ratio contributes a positive amount to the scale estimate. -/
theorem ratio_pos (j : ℕ) : 0 < ratio j := by unfold ratio; positivity

/-- Every ratio stays below one, as required for the geometric estimates. -/
theorem ratio_lt (j : ℕ) : ratio j < 1 := by
  unfold ratio
  exact (div_lt_one (by positivity)).mpr (by linarith)

/-- Integer lower sum with four decimal places per cell. -/
private def lower : ℕ → ℕ
  | 0 => 0
  | n + 1 => lower n + 10000 * (n + 1) / (n + 202)

/-- The integer calculation rounds down and therefore certifies a lower bound. -/
private theorem lower_le (n : ℕ) : (lower n : ℝ) ≤ 10000 * ∑ j ∈ range n, ratio j := by
  induction n with
  | zero => simp [lower]
  | succ n ih =>
    rw [lower, Nat.cast_add, sum_range_succ, mul_add (10000 : ℝ)]
    apply add_le_add ih
    unfold ratio
    rw [← mul_div_assoc]
    apply (le_div_iff₀ (by positivity)).mpr
    exact_mod_cast Nat.div_mul_le_self (10000 * (n + 1)) (n + 202)

/-- The finite grid has enough slack to allow a decay exponent
strictly above one and rounding of the scale endpoints. -/
theorem grid_margin : (119 : ℝ) < ∑ j ∈ range 304, ratio j := by
  have check : 1190000 < lower 304 := by decide +kernel
  have cast : (1190000 : ℝ) < lower 304 := by exact_mod_cast check
  linarith [lower_le 304]

end TritPrice
