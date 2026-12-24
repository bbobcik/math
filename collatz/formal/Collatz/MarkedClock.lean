module

public import Collatz.MarkedMass
public import Collatz.BinomialQuarter
public import Collatz.ClockGroups
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Keep the odd count when separating the time at which a trit
becomes known. If at least n successes occurred, its n-th trit
is already fixed. With exactly n−1 successes the two last choices
supply the trit. Earlier histories are still flat on its siblings. -/

@[expose] public section
noncomputable section
namespace Collatz.InverseTree
open Finset MeasureTheory Real


/-- Probability of the remaining number of successes, given that
success n occurred at time s. Used only for s ≤ k. -/
def markWeight (k n m s : ℕ) :=
  if n ≤ m then binomialQuarter (k-s) (m-n) else 0

/-- A block of possible completion times with prescribed final count. -/
def markBlock (k n m : ℕ) (S : Finset ℕ) (z : ℕ) :=
  ∑ s ∈ S, markWeight k n m s * clockMass s n z

/-- Contribution of the two signs at the first unread trit. -/
def markLast (k i m z : ℕ) :=
  if m = i then 2*(clockMass (k+1) (i+1) z + otherMass k (i+1) z) else 0

/-- The probability of a remaining count is nonnegative. -/
theorem markWeight_nonneg (k n m s : ℕ) : 0 ≤ markWeight k n m s := by
  unfold markWeight
  split <;> [apply binomial_nonneg;exact le_rfl]

/-- At fixed precision the contribution from any time block is positive
or zero, even when some of its clocks are impossible. -/
theorem markBlock_nonneg (k n m : ℕ) (S : Finset ℕ) (z : ℕ) :
    0 ≤ markBlock k n m S z :=
  sum_nonneg fun _ _ => mul_nonneg (markWeight_nonneg ..) (clock_nonneg ..)

/-- Both last signs are genuine positive measures. -/
theorem markLast_nonneg (k i m z : ℕ) : 0 ≤ markLast k i m z := by
  unfold markLast
  split
  · rw [otherMass]
    exact mul_nonneg (by norm_num) (add_nonneg (clock_nonneg ..) (clock_nonneg ..))
  exact le_rfl

/-- After the n-th success, the remaining k−s trials are binomial.
The identity includes zero trits and the empty clock. -/
theorem marked_ready {n m : ℕ} (h : n ≤ m) (k z : ℕ) :
    markedMass k n m z = markBlock k n m (range (k+1)) z := by
  induction k generalizing n m z with
  | zero =>
    cases n with
    | zero => simp [markedMass,markBlock,markWeight,clock_start]
    | succ n => simp [markedMass,markBlock,clock_initial,show m ≠ 0 by omega]
  | succ k ih =>
    cases n with
    | zero => simp [markedMass,markBlock,markWeight,clock_start]
    | succ n =>
      have hm : m ≠ 0 := by omega
      have hh : n ≤ m-1 := by omega
      rw [markedMass,ite_eq_right hm,ih h]
      rw [show markedMass k n (m-1) = markBlock k n (m-1) (range (k+1)) from
        funext (ih hh)]
      unfold markBlock
      rw [sum_range_succ' (n := k+1),clock_initial,mul_zero,add_zero]
      simp only [markWeight,h,hh,↓reduceIte,Nat.succ_sub_succ_eq_sub,
        show m-(n+1) = m-1-n by omega,clock_step]
      unfold oddPull
      split <;> simp only [mul_sum,← sum_add_distrib,mul_zero,add_zero]
      all_goals apply sum_congr rfl; intro s _; ring

/-- With i odd ticks, trit i is exactly the final sign. The formula
comes from an auxiliary success at k+1, in either of its two phases. -/
theorem marked_last (k i z : ℕ) :
    markedMass k (i+1) i z = 2*(clockMass (k+1) (i+1) z + otherMass k (i+1) z) := by
  induction k generalizing i z with
  | zero =>
    cases i with
    | zero =>
      have b := unseen_bottom z
      simp only [unseen,knownMass,readyMass,sum_range_one,clock_initial,zero_add,sub_eq_zero] at b
      simpa only [markedMass,↓reduceIte] using b
    | succ i => simp [markedMass,otherMass,clock_step,oddPull,clock_initial]
  | succ k ih =>
    rw [markedMass,ih,clock_step (k+1),other_step]
    cases i with
    | zero => simp [clock_start,otherMass,oddPull]; ring
    | succ i =>
      have eq := funext (ih i)
      simp only [Nat.succ_ne_zero,ite_false,Nat.add_sub_cancel,eq,oddPull]
      split <;> ring

/-- Before the final unit trit is reached, the next child is uniform. -/
theorem marked_flat {i m : ℕ} (h : m < i) (k : ℕ) : OnDigits i (markedMass k (i+1) m) := by
  induction k generalizing m i with
  | zero =>
    intro x y he
    have e : x%3 = y%3 := he.of_dvd (dvd_pow_self _ (by omega))
    simp [markedMass,treeMass,quotient,e]
  | succ k ih =>
    intro x y he
    rw [markedMass,markedMass,ih h (he.mul_left 2)]
    by_cases hm : m = 0
    · simp [hm]
    obtain ⟨j,rfl⟩ : ∃ j, i = j+1 := ⟨i-1,by omega⟩
    rw [(ih (m := m-1) (i := j) (by omega)).pull he]

/-- Every block of known histories is contained in the full marked law. -/
theorem markBlock_le (k n m : ℕ) {S : Finset ℕ} (hs : S ⊆ range (k+1)) (z : ℕ) :
    markBlock k n m S z ≤ markedMass k n m z := by
  by_cases h : n ≤ m
  · rw [marked_ready h]
    exact sum_le_sum_of_subset_of_nonneg hs fun _ _ _ =>
      mul_nonneg (markWeight_nonneg ..) (clock_nonneg ..)
  simpa [markBlock,markWeight,h] using marked_nonneg k n m z

/-- The two last choices form the entire slice m = i. -/
theorem markLast_le (k i m z : ℕ) : markLast k i m z ≤ markedMass k (i+1) m z := by
  unfold markLast
  split
  · subst m
    exact (marked_last k i z).ge
  exact marked_nonneg ..

end Collatz.InverseTree
