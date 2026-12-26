module

public import Triples.ExactUpper
public import Triples.Lower
import Mathlib.Tactic.Linarith

/-!
# Allocating the two stretches (Section 3)

Both lists of gaps have a useful rounding property. Every prefix
has at most its proportional share of divisions. We can therefore
round the number of positive rows down directly, even if neither
stretch consists of whole turns.
-/

@[expose] public section
noncomputable section
namespace Collatz.Triples
open Real

/-- Prefix bounds, including the incomplete final turn. -/
theorem negative_prefix (n : ℕ) :
    12*gaps negRow n ≤ 19*n ∧ 3*charges negRow n ≤ 4*n+24 := by
  have check : ∀ i : Fin 12, 12*gaps negRow i ≤ 19*i.val ∧
    3*charges negRow i ≤ 4*i.val+24 := by decide +kernel
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases small : n < 12
    · exact check ⟨n,small⟩
    obtain ⟨k,e⟩ := Nat.exists_eq_add_of_le (show 12 ≤ n by omega)
    rw [show n = k+12 by omega]
    obtain ⟨a,b⟩ := ih k (by omega)
    have g : gaps negRow (k+12) = gaps negRow k+19 :=
      period_sum (fun i => (negRow i).gap) (fun i => congrArg Template.gap (neg_period i)) k
    have c : charges negRow (k+12) = charges negRow k+16 :=
      period_sum (fun i => (negRow i).charge) (fun i => congrArg Template.charge (neg_period i)) k
    omega

/-- Bound both gap and cost totals in the positive portion, including its possible
incomplete turn. -/
theorem positive_prefix (n : ℕ) :
    3*gaps posRow n ≤ 5*n ∧ 3*charges posRow n ≤ n := by
  have check : ∀ i : Fin 3, 3*gaps posRow i ≤ 5*i.val ∧
    3*charges posRow i ≤ i.val := by decide +kernel
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases small : n < 3
    · exact check ⟨n,small⟩
    obtain ⟨k,e⟩ := Nat.exists_eq_add_of_le (show 3 ≤ n by omega)
    rw [show n = k+3 by omega]
    obtain ⟨a,b⟩ := ih k (by omega)
    have g : gaps posRow (k+3) = gaps posRow k+5 :=
      period_sum (fun i => (posRow i).gap) (fun i => congrArg Template.gap (pos_period i)) k
    have c : charges posRow (k+3) = charges posRow k+1 :=
      period_sum (fun i => (posRow i).charge) (fun i => congrArg Template.charge (pos_period i)) k
    omega

/-- The fraction of rows assigned to the positive pattern. -/
def share : ℝ := 12*slope-19

/-- The desired logarithmic slope lies strictly between the two cycle slopes, so both
parts of the schedule have positive limiting length. -/
theorem share_range : 0 < share ∧ share < 1 := by
  unfold share
  constructor <;> linarith [slope_bounds.1,slope_bounds.2]

/-- Cumulative division count when the first stretch has length n. -/
def schedule (n i : ℕ) := gaps negRow (min n i) + gaps posRow (i-n)

/-- Up to the switch the cumulative schedule is that of the negative template. -/
theorem schedule_left {n i : ℕ} (le : i ≤ n) : schedule n i = gaps negRow i := by
  rw [schedule,min_eq_right le,Nat.sub_eq_zero_of_le le]
  rfl

/-- After the switch retain the entire negative gap total and add the positive prefix
measured from its own origin. -/
theorem schedule_right (n i : ℕ) :
    schedule n (n+i) = gaps negRow n + gaps posRow i := by
  rw [schedule,min_eq_left (by omega),Nat.add_sub_cancel_left]

/-- Every step consumes a positive gap, including the first step of the second
template. -/
theorem schedule_inc (n i : ℕ) : schedule n i < schedule n (i+1) := by
  by_cases lt : i < n
  · rw [schedule_left lt.le,schedule_left lt]
    exact Nat.lt_add_of_pos_right (neg_checked i).2.2.1
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt lt)
  rw [schedule_right,Nat.add_assoc,schedule_right]
  exact Nat.add_lt_add_left (Nat.lt_add_of_pos_right (pos_checked k).2.2.1) _

/-- All prefix ratios exceed or equal one. The additive term of the
actual map will make the inequalities strict. -/
theorem schedule_slope {n b : ℕ} (budget : (b : ℝ) ≤ share*(n+b : ℕ))
    (i : ℕ) (le : i ≤ n+b) : 2^(schedule n i) ≤ 3^i := by
  have cmp : 12*schedule n i ≤ 19*i+(i-n) := by
    have := (negative_prefix (min n i)).1
    have := (positive_prefix (i-n)).1
    unfold schedule
    omega
  have extra : ((i-n : ℕ) : ℝ) ≤ share*i := by
    by_cases h : i ≤ n
    · rw [Nat.sub_eq_zero_of_le h,Nat.cast_zero]
      exact mul_nonneg share_range.1.le (Nat.cast_nonneg _)
    rw [Nat.cast_sub (by omega : n ≤ i)]
    push_cast at budget
    have step := mul_le_mul_of_nonneg_left (show (i : ℝ) ≤ n+b by exact_mod_cast le)
      (sub_nonneg.mpr share_range.2.le)
    linarith
  have bound : (schedule n i : ℝ) ≤ slope*i := by
    have h : 12*(schedule n i : ℝ) ≤ 19*i+((i-n : ℕ) : ℝ) := by exact_mod_cast cmp
    unfold share at extra
    linarith
  have lp : 0 < log 2 := log_pos (by norm_num)
  have eq : slope*log 2 = log 3 := div_mul_cancel₀ _ lp.ne'
  have logs : log ((2 : ℝ)^(schedule n i)) ≤ log ((3 : ℝ)^i) := by
    rw [log_pow,log_pow]
    linarith only [mul_le_mul_of_nonneg_right bound lp.le,congrArg (fun u => u*(i : ℝ)) eq]
  exact_mod_cast (Real.log_le_log_iff (by positivity) (by positivity)).mp logs

end Collatz.Triples
