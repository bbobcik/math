module

public import Hits.Cutoffs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The four strict cutoffs in Theorem 1.2 -/

@[expose] public section
noncomputable section
namespace Collatz.Hits
open Triples Real
open scoped Classical

def delta := 2-Triples.slope
def clock (n : ℕ) := ⌊Triples.slope*n⌋₊
def rho (n : ℕ) := Triples.slope*n-clock n
def deadline (n : ℕ) : ℕ :=
  if rho n < delta then 1 else if rho n < 4*delta-1 then 4
  else if rho n < 7*delta-2 then 7 else 10

theorem slope_range : 19/12 < Triples.slope ∧ Triples.slope < 159/100 := by
  refine ⟨slope_bounds.1,?_⟩
  have lp : 0 < log 2 := log_pos (by norm_num)
  have h := log_lt_log (by positivity) (by norm_num : (3 : ℝ)^100 < 2^159)
  rw [log_pow,log_pow] at h
  unfold Triples.slope
  rw [div_lt_iff₀ lp]
  norm_num at h
  linarith

theorem power_compare (n j : ℕ) : (2:ℕ)^j ≤ 3^n ↔ (j:ℝ) ≤ Triples.slope*n := by
  have lp : 0 < log 2 := log_pos (by norm_num)
  have h : (2:ℕ)^j ≤ 3^n ↔ (2:ℝ)^j ≤ 3^n := by norm_cast
  rw [h,← log_le_log_iff (by positivity) (by positivity),log_pow,log_pow]
  unfold Triples.slope
  rw [div_mul_eq_mul_div, le_div_iff₀ lp,mul_comm (log 3)]

theorem no_tie {n : ℕ} (hn : 0 < n) (j : ℕ) : Triples.slope*n ≠ (j:ℝ) := by
  intro eq
  have lp : 0 < log 2 := log_pos (by norm_num)
  unfold Triples.slope at eq
  rw [div_mul_eq_mul_div,div_eq_iff lp.ne'] at eq
  have e : (3:ℝ)^n = 2^j := by
    apply (log_injOn_pos (by simp) (by simp))
    rw [log_pow,log_pow,mul_comm (n:ℝ),eq]
  have en : (3:ℕ)^n = 2^j := by exact_mod_cast e
  cases j with
  | zero => have := Nat.one_lt_pow hn.ne' (by decide : 1 < 3); simp at en; omega
  | succ j =>
    have odd : Odd ((3:ℕ)^n) := Odd.pow (by decide : Odd (3:ℕ))
    rw [en,pow_succ] at odd
    obtain ⟨k,hk⟩ := odd
    omega

theorem region {n : ℕ} (hn : 0 < n) : 0 < rho n ∧ rho n < 1 := by
  have pos : 0 ≤ Triples.slope*n :=
    mul_nonneg (by linarith [slope_range.1]) (by positivity)
  exact ⟨sub_pos.mpr (lt_of_le_of_ne (Nat.floor_le pos) (no_tie hn (clock n)).symm),
    sub_lt_iff_lt_add'.mpr (Nat.lt_floor_add_one _)⟩

theorem split_clock {n : ℕ} (hn : 0 < n) : clock n + target n + 1 = 2*n := by
  obtain ⟨a,b⟩ := region hn
  unfold rho at a b
  have h := Nat.floor_le (show 0 ≤ (2-Triples.slope)*n from
    mul_nonneg (by linarith [slope_range.2]) (by positivity))
  have g := Nat.lt_floor_add_one ((2-Triples.slope)*n)
  change ((target n:ℝ)) ≤ _ at h
  change _ < (target n:ℝ)+1 at g
  have x : clock n + target n < 2*n := by
    exact_mod_cast (show (clock n:ℝ)+target n < 2*n by linarith)
  have y : 2*n < clock n + target n + 2 := by
    exact_mod_cast (show 2*(n:ℝ) < clock n + (target n:ℝ)+2 by linarith)
  omega

/-- At offset 1+3r the phase-two gap sum is 2+5r. -/
theorem records {n : ℕ} (hn : 0 < n) :
    (deadline n = 1 ∧ rho n < delta) ∨
    (deadline n = 4 ∧ delta < rho n ∧ rho n < 4*delta-1) ∨
    (deadline n = 7 ∧ 4*delta-1 < rho n ∧ rho n < 7*delta-2) ∨
    (deadline n = 10 ∧ 7*delta-2 < rho n ∧ rho n < 10*delta-3) := by
  have away (j k : ℕ) : rho n ≠ k - Triples.slope*(j:ℝ) := by
    intro e
    unfold rho at e
    apply no_tie (by omega : 0 < n+j) (clock n+k)
    push_cast
    linarith
  have a := away 1 2
  have b := away 4 7
  have c := away 7 12
  norm_num at a b c
  have last : rho n < 10*delta-3 := by unfold delta; linarith [slope_range.2,(region hn).2]
  unfold deadline delta
  unfold delta at last
  split_ifs <;> simp only [true_and, Nat.reduceEqDiff, false_and, false_or, or_false] <;> grind

end Collatz.Hits
