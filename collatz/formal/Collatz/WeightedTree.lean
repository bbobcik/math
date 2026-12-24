module

public import Collatz.Residues
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Give each legal odd inverse weight w and each double weight one.
The coefficient of w^m counts paths with m odd positions, including any
unused final ticks as doubles. Evaluating at one gives the ordinary leaf count. -/

@[expose] public section
noncomputable section
namespace Collatz.InverseTree
open Finset

/-- Total weight of the pruned histories of k ticks rooted at z. -/
def weighted (w : ℝ) : ℕ → ℕ → ℝ
  | 0, _ => 1
  | k+1, z => weighted w k (2*z) + if legal z then w * weighted w k (oddParent z) else 0

/-- At unit weight the history count is the original leaf count. -/
theorem weighted_one (k z : ℕ) : weighted 1 k z = leaves k z := by
  induction k generalizing z with
  | zero => simp [weighted,leaves]
  | succ k ih => simp [weighted,leaves,ih]

/-- At depth k only k+1 trits can affect the count, for every choice of weight. -/
theorem weighted_congr (w : ℝ) {k x y : ℕ} (h : x ≡ y [MOD 3^(k+1)]) :
    weighted w k x = weighted w k y := by
  induction k generalizing x y with
  | zero => rfl
  | succ k ih =>
    rw [weighted,weighted,ih ((h.mul_left 2).of_dvd (pow_dvd_pow _ (Nat.le_succ _)))]
    by_cases hx : legal x
    · obtain ⟨hy,p⟩ := branch_congr h hx
      rw [ite_eq_left hx,ite_eq_left hy,ih p]
    have hy : ¬legal y := fun a => hx (branch_congr h.symm a).1
    rw [ite_eq_right hx,ite_eq_right hy]

/-- Grouping by odd count gives the fixed-clock polynomial. The all-even
history supplies the constant term at every depth. -/
theorem weighted_sum (w : ℝ) (k z : ℕ) :
    weighted w k z = ∑ m ∈ range (k+1), w^m * gaps k m z := by
  induction k generalizing z with
  | zero => simp [weighted,gaps]
  | succ k ih =>
    have shift : ∑ m ∈ range (k+1), w^(m+1)*(gaps k (m+1) (2*z) : ℝ) + 1 =
        ∑ m ∈ range (k+1), w^m*(gaps k m (2*z) : ℝ) := by
      rw [sum_range_succ _ k,sum_range_succ' (fun m => w^m*(gaps k m (2*z) : ℝ)) k,
        overBudget (Nat.lt_succ_self k)]
      simp [gaps]
    rw [weighted,ih,ih,sum_range_succ' (fun m => w^m * (gaps (k+1) m z : ℝ)),← shift]
    by_cases h : legal z
    · simp only [gaps,h,↓reduceIte,Nat.cast_add,mul_add,sum_add_distrib,pow_succ',
        mul_assoc,← mul_sum,Nat.cast_one,pow_zero,one_mul]
      ring
    simp [gaps,h]

/-- A single layer is a lower bound when weights are nonnegative. -/
theorem layer_le_weighted {w : ℝ} (hw : 0 ≤ w) (k m z : ℕ) :
    w^m * gaps k m z ≤ weighted w k z := by
  rw [weighted_sum]
  by_cases h : m ≤ k
  · exact single_le_sum (f := fun i => w^i * (gaps k i z : ℝ))
      (fun i _ => by positivity) (mem_range.mpr (Nat.lt_succ_of_le h))
  rw [overBudget (lt_of_not_ge h),Nat.cast_zero,mul_zero]
  exact sum_nonneg fun i _ => by positivity

/-- The all-even path guarantees a positive normalizing factor. -/
theorem one_le_weighted {w : ℝ} (hw : 0 ≤ w) (k z : ℕ) : 1 ≤ weighted w k z := by
  simpa only [gaps,pow_zero,Nat.cast_one,mul_one] using layer_le_weighted hw k 0 z

end Collatz.InverseTree
