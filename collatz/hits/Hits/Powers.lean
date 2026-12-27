module

public import Hits.Clock
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Exact power comparisons in Appendix B -/

@[expose] public section
namespace Collatz.Hits
open Triples

theorem clock_eq (n : ℕ) : clock n = (3^n:ℕ).log2 := by
  have pos : 0 ≤ Triples.slope*n := mul_nonneg (by linarith [slope_range.1]) (by positivity)
  apply (Nat.floor_eq_iff pos).mpr
  refine ⟨(power_compare _ _).mp (Nat.log2_self_le (by positivity)),?_⟩
  have h := mt (power_compare n ((3^n:ℕ).log2+1)).mpr (not_le_of_gt Nat.lt_log2_self)
  push_cast at h
  exact lt_of_not_ge h

def test (H L : ℕ) : Bool :=
  (List.range L).all fun j =>
    decide ((3*H+1)^(j+1) < H^(j+1)*2^((3^(j+1):ℕ).log2+1))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem comparisons : test 7000 163 = true ∧ test 131072 500 = true := by
  decide +kernel

/-- Multiply by H at each step. The current input absorbs
the additive term, even if it is below the initial input. -/
theorem envelope {x s : ℕ → ℕ} {n H : ℕ} (p : Diagram x s n) (start : s 0 = 0)
    (high : ∀ i < n, H ≤ x i) (j : ℕ) (hj : j ≤ n) :
    H^j*aligned x s j ≤ (3*H+1)^j*x 0 := by
  induction j with
  | zero => simp [aligned,start]
  | succ j ih =>
    have u : H*2^s j ≤ aligned x s j := by
      rw [mul_comm]
      exact Nat.mul_le_mul_left _ (high j hj)
    rw [pow_succ,pow_succ (3*H+1),p.step j hj]
    calc
      _ ≤ (3*H+1)*(H^j*aligned x s j) := by
        linarith only [Nat.mul_le_mul_left (H^j) u]
      _ ≤ _ := by
        rw [mul_comm ((3*H+1)^j),mul_assoc]
        exact Nat.mul_le_mul_left _ (ih (by omega))

theorem short_budget {x s : ℕ → ℕ} {n H : ℕ} (p : Diagram x s n) (start : s 0 = 0)
    (hn : 0 < n) (bound : H = 7000 ∧ n ≤ 163 ∨ H = 131072 ∧ n ≤ 500)
    (high : ∀ i < n, H ≤ x i) (endpt : x 0 ≤ x n) : s n ≤ clock n := by
  have h : (3*H+1)^n < H^n*2^(clock n+1) := by
    rw [clock_eq]
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    rcases bound with ⟨rfl,l⟩|⟨rfl,l⟩
    · exact of_decide_eq_true (List.all_eq_true.mp comparisons.1 j (List.mem_range.mpr l))
    · exact of_decide_eq_true (List.all_eq_true.mp comparisons.2 j (List.mem_range.mpr l))
  have pos : 0 < x 0 := by have := high 0 hn; omega
  have e := envelope p start high n le_rfl
  have w := Nat.mul_le_mul_left (H^n) (Nat.mul_le_mul_left (2^s n) endpt)
  have z := (w.trans e).trans_lt (Nat.mul_lt_mul_of_pos_right h pos)
  rw [← mul_assoc] at z
  have lt := Nat.lt_of_mul_lt_mul_left (Nat.lt_of_mul_lt_mul_right z)
  exact Nat.le_of_not_gt fun bad => lt.not_ge (Nat.pow_le_pow_right (by decide) bad)

end Collatz.Hits
