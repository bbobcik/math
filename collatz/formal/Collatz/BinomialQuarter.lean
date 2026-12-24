module

public import Collatz.DepthStatement
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Elementary identities for the quarter-binomial reference law. The
index m counts marked ticks; the law vanishes beyond the clock k. -/

@[expose] public section
noncomputable section
namespace Collatz.InverseTree
open Finset

/-- Every binomial mass is nonnegative. -/
theorem binomial_nonneg (k m : ℕ) : 0 ≤ binomialQuarter k m := by
  unfold binomialQuarter
  positivity

/-- A k-tick word cannot contain more than k marked ticks. -/
theorem binomial_zero {k m : ℕ} (h : k < m) : binomialQuarter k m = 0 := by
  simp [binomialQuarter,Nat.choose_eq_zero_of_lt h]

/-- The binomial masses add to one, including any extra zero tail. -/
theorem binomial_sum {k N : ℕ} (h : k ≤ N) :
    ∑ m ∈ range (N+1), binomialQuarter k m = 1 := by
  have base : (∑ m ∈ range (k+1), binomialQuarter k m) = 1 := by
    have e := (add_pow (1/4:ℝ) (3/4:ℝ) k).symm
    norm_num at e ⊢
    convert e using 1
    apply sum_congr rfl
    intro m _
    simp [binomialQuarter]
    ring
  rw [← base]
  symm
  apply sum_subset (range_mono (by omega))
  intro x hx hn
  exact binomial_zero (by simp only [mem_range] at hx hn; omega)

/-- Adding one tick either keeps the marked count or increases it by one. -/
theorem binomial_step (k m : ℕ) : binomialQuarter (k+1) m =
    3/4*binomialQuarter k m + (if m = 0 then 0 else 1/4*binomialQuarter k (m-1)) := by
  cases m with
  | zero => simp [binomialQuarter,pow_succ]; ring
  | succ m =>
    simp only [Nat.succ_ne_zero,ite_false,Nat.add_sub_cancel]
    by_cases hm : m < k
    · have h1 : k+1-(m+1) = k-m := by omega
      have h2 : k-(m+1)+1 = k-m := by omega
      simp only [binomialQuarter,Nat.choose_succ_succ,Nat.cast_add,h1,pow_succ]
      rw [← h2,pow_succ]
      ring
    · by_cases eq : m=k
      · subst m
        simp [binomialQuarter,Nat.choose_succ_self,
          pow_succ]
        ring
      · have hk : k < m := by omega
        simp [binomial_zero (show k+1 < m+1 by omega),binomial_zero (show k < m+1 by omega),binomial_zero hk]

end Collatz.InverseTree
