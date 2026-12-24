module

public import Collatz.ExtremeEntropy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Converting a flexible budget to a lower bound

A flexible lower certificate. It suffices to attain the desired
number of choices with a small positive excess over four ticks per gap.
Each excess tick can be recovered by appending two inexpensive gaps.
-/

@[expose] public section
namespace Collatz.InverseTree
open Real

/-- Two gaps save one tick at every unit. A residue modulo 27
determines legality of both steps, including the final unit test. -/
theorem cheapPairs (s y : ℕ) (hy : y % 3 ≠ 0) : 1 ≤ gaps (7 * s) (2 * s) y := by
  have base : ∀ z < 3 ^ (2 + 1), z % 3 ≠ 0 → 1 ≤ gaps 7 2 z := by decide +kernel
  simpa only [one_pow] using repeatLower base s y hy

/-- Extend all words by the same number of gaps. The actual
continuation may depend on the terminal unit of each word. -/
theorem absorb (k r s y : ℕ) (hy : y % 3 ≠ 0) (fit : k ≤ 4 * r + s) :
    gaps k r y ≤ gaps (4 * (r + 2 * s)) (r + 2 * s) y := by
  have t := appendLower (cheapPairs s) k r y hy
  rw [Nat.mul_one] at t
  exact t.trans (budgetMono (by omega) _ _ hy)

/-- Allow the block length, time and menu size to depend on the
target accuracy. All three are uniform over initial units. -/
def FlexibleBlocks : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ r k B : ℕ, 0 < r ∧ (k : ℝ) ≤ (4 + ε) * r ∧
    exp ((4 * log (4 / 3) - ε) * r) ≤ (B : ℝ) ∧ ∀ z : Root, B ≤ count k r z

/-- The extra gaps have relative size at most twice the budget error.
Choose the initial error small enough to pay for this dilution. -/
theorem lower_of_flexible (h : FlexibleBlocks) : LowerBlocks := by
  intro δ hd
  let t := 4 * log (4 / 3)
  have ht : 0 ≤ t := mul_nonneg (by norm_num) (log_nonneg (by norm_num : (1 : ℝ) ≤ 4 / 3))
  let ε := δ / (1 + 2 * t)
  have pos : 0 < 1 + 2 * t := by linarith
  obtain ⟨r, k, B, hr, fit, base, all⟩ := h ε (div_pos hd pos)
  -- Natural subtraction records only the excess over the mean-four budget.
  let s := k - 4 * r
  have excess : (s : ℝ) ≤ ε * r := by
    rcases le_total k (4 * r) with le | le
    · rw [show s = 0 from Nat.sub_eq_zero_of_le le, Nat.cast_zero]
      exact mul_nonneg (div_pos hd pos).le (Nat.cast_nonneg _)
    unfold s
    rw [Nat.cast_sub le]
    push_cast
    linarith
  refine ⟨r + 2 * s, B, by omega, ?_, ?_⟩
  · apply le_trans _ base
    apply exp_le_exp.mpr
    change (t - δ) * ↑(r + 2 * s : ℕ) ≤ (t - ε) * r
    push_cast
    have eq : ε * (1 + 2 * t) = δ := div_mul_cancel₀ _ pos.ne'
    linarith [congrArg (fun x : ℝ => x * r) eq, mul_le_mul_of_nonneg_left excess ht,
      mul_nonneg hd.le (Nat.cast_nonneg (α := ℝ) s)]
  intro y _ hy
  exact (all ⟨y, hy⟩).trans (absorb k r s y hy (by unfold s; omega))

/-- Combine the flexible lower construction with the upper estimate to obtain Conjecture C.
-/
theorem conjectureC_of_flexible (h : FlexibleBlocks) : ConjectureC :=
  conjectureC_of_lower (lower_of_flexible h)

end Collatz.InverseTree
