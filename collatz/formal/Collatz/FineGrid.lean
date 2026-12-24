module

public import Collatz.SignalDecay
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! A finer finite grid for a stronger signal-decay margin. The lower sum
rounds each ratio down to five decimal places, using natural arithmetic. -/

@[expose] public section
noncomputable section
namespace TritPrice.Fine
open Real Finset
set_option maxRecDepth 8192

/-- Lower endpoint divided by translated upper endpoint for each grid cell. -/
def ratio (j : ℕ) : ℝ := ((j:ℝ)+1)/(j+802)

/-- All grid ratios are positive. -/
theorem ratio_pos (j : ℕ) : 0 < ratio j := by unfold ratio; positivity

/-- All grid ratios are strictly below one. -/
theorem ratio_lt (j : ℕ) : ratio j < 1 := by
  unfold ratio
  exact (div_lt_one (by positivity)).mpr (by linarith)

/-- Sum of the integer lower approximations at scale 100,000. -/
private def lower : ℕ → ℕ
  | 0 => 0
  | n+1 => lower n + 100000*(n+1)/(n+802)

/-- Rounding each cell downward bounds the exact real sum from below. -/
private theorem lower_le (n : ℕ) : (lower n:ℝ) ≤ 100000 * ∑ j ∈ range n, ratio j := by
  induction n with
  | zero => simp [lower]
  | succ n ih =>
    rw [lower,Nat.cast_add,sum_range_succ,mul_add (100000:ℝ)]
    apply add_le_add ih
    unfold ratio
    rw [← mul_div_assoc]
    apply (le_div_iff₀ (by positivity)).mpr
    exact_mod_cast Nat.div_mul_le_self (100000*(n+1)) (n+802)

/-- The five-decimal lower sum exceeds the stated grid threshold. -/
theorem grid_margin : (478.37:ℝ) < ∑ j ∈ range 1219, ratio j := by
  have check : 47837000 < lower 1219 := by decide +kernel
  have cast : (47837000:ℝ) < lower 1219 := by exact_mod_cast check
  linarith [lower_le 1219]

/-- Grid credit after charging the fixed signal budget. -/
def credit := (∑ j ∈ range 1219, ratio j * (1 - log (ratio j))) - 2368/5

/-- Grid cost, including endpoint rounding at scale T. -/
def cost (T : ℕ) := ∑ j ∈ range 1219, ratio j * (-log (ratio j) + 1/T)

/-- Every entropy term is below 0.368 since its maximum is exp(-1). -/
private theorem log_term (j : ℕ) : ratio j * -log (ratio j) ≤ (368:ℝ)/1000 := by
  have hp := ratio_pos j
  have h := Real.mul_exp_neg_le_exp_neg_one (-log (ratio j))
  rw [neg_neg,Real.exp_log hp] at h
  have b : exp (-1) < (368:ℝ)/1000 := by linarith [Real.exp_neg_one_lt_d9]
  nlinarith

/-- The larger grid leaves more than one percent excess credit above cost. -/
theorem slack {T : ℕ} (ht : 100000 ≤ T) :
    0 < cost T ∧ (5053/5000:ℝ)*cost T < credit := by
  have big : (100000:ℝ) ≤ T := by exact_mod_cast ht
  have pos : (0:ℝ) < T := by linarith
  have small : 1/(T:ℝ) ≤ 1/100000 :=
    one_div_le_one_div_of_le (by norm_num) big
  constructor
  · apply sum_pos _ (nonempty_range_iff.mpr (by decide))
    intro j _
    have a := neg_pos.mpr (log_neg (ratio_pos j) (ratio_lt j))
    exact mul_pos (ratio_pos _) (by positivity)
  have cap : cost T ≤ 1219*((368:ℝ)/1000+1/100000) := by
    unfold cost
    calc
      _ ≤ ∑ _j ∈ range 1219, ((368:ℝ)/1000+1/100000) := by
        apply sum_le_sum
        intro j _
        have h1 := log_term j
        have h2 := mul_le_mul (ratio_lt j).le small (by positivity) (by norm_num)
        nlinarith
      _ = _ := by simp; ring
  have diff : credit - cost T = (1-1/(T:ℝ))*(∑ j ∈ range 1219, ratio j) - 2368/5 := by
    unfold credit cost
    rw [sub_right_comm,← sum_sub_distrib,mul_sum]
    congr 1
    apply sum_congr rfl
    intro i _
    ring
  have h := mul_le_mul (show (99999:ℝ)/100000 ≤ 1-1/(T:ℝ) by linarith)
    grid_margin.le (by norm_num) (by linarith)
  linarith

/-- A second anchor for the shorter grids used at smaller means.
The marginal ratio here crosses three tenths. -/
theorem short_margin : (57:ℝ) < ∑ j ∈ range 343, ratio j := by
  have check : 5700000 < lower 343 := by decide +kernel
  have cast : (5700000:ℝ) < lower 343 := by exact_mod_cast check
  linarith [lower_le 343]

end TritPrice.Fine
