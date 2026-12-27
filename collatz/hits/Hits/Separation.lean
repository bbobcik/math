module

public import Hits.Comparison
import Matveev.StatementCheck
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # An independent separation estimate for Lemma 5.1

The paper uses Ellison. The kernel proof uses the formalization of
Matveev by Javier Cobos del Álamo and contributors only for exponents
above 10^14. Below that threshold a rational approximation suffices.
-/

@[expose] public section
namespace Collatz.Hits
open Real Finset Triples

-- Bound the error of the rational approximation by the Taylor
-- remainders for log 2 and log (3/2), with exact rational arithmetic.
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem ratio :
    0 < 483615324366283 * log 3 - 766512153894657 * log 2 ∧
    483615324366283 * log 3 - 766512153894657 * log 2 < 1 / 10^15 := by
  have a := abs_log_sub_add_sum_range_le (x := 1/2) (by norm_num) 114
  have b := abs_log_sub_add_sum_range_le (x := 1/3) (by norm_num) 72
  rw [show (1:ℝ)-1/2 = 2⁻¹ by norm_num, log_inv, abs_of_pos (by norm_num : (0:ℝ)<1/2)] at a
  rw [show (1:ℝ)-1/3 = 2/3 by norm_num, log_div (by norm_num) (by norm_num),
    abs_of_pos (by norm_num : (0:ℝ)<1/3)] at b
  norm_num [sum_range_succ] at a b
  obtain ⟨a₁,a₂⟩ := abs_le.mp a
  obtain ⟨b₁,b₂⟩ := abs_le.mp b
  constructor <;> linarith

private theorem moderate (n j : ℕ) (pos : 490 ≤ n) (small : n ≤ 10^14)
    (lt : (n:ℝ)*log 3 < j*log 2) :
    1/10^15 < j*log 2 - (n:ℝ)*log 3 := by
  obtain ⟨l,u⟩ := ratio
  have np : 0 < (n:ℝ) := by positivity
  have diff : (n:ℝ)*766512153894657 < j*483615324366283 := by
    apply lt_of_mul_lt_mul_right _ (le_of_lt (log_pos (by norm_num : (1:ℝ)<2)))
    linarith [mul_pos np l]
  have gap : n*766512153894657+1 ≤ j*483615324366283 :=
    Nat.succ_le_of_lt (by exact_mod_cast diff)
  have rgap : (n:ℝ)*766512153894657+1 ≤ j*483615324366283 := by exact_mod_cast gap
  have bound : (n:ℝ) ≤ 10^14 := by exact_mod_cast small
  linarith [mul_le_mul_of_nonneg_right rgap (log_pos (by norm_num : (1:ℝ)<2)).le,
    mul_lt_mul_of_pos_left u np, log_two_gt_d9]
private theorem large_margin (n j t H : ℕ) (large : 10^14 ≤ n) (cap : j ≤ 2*n)
    (hj : n ≤ j) (room : n ≤ 3*t+160) (high : 2^t ≤ H) :
    log ((n:ℝ)/H) < -(1.4 * 30 ^ 5 * 2 ^ (4.5 : ℝ) *
      (1 + log (j:ℝ)) * (log 2 * log 3)) := by
  have np : 0 < (n:ℝ) := by positivity
  have jp : 0 < (j:ℝ) := by exact_mod_cast (show 0 < j by omega)
  have hp : 0 < (H:ℝ) := by exact_mod_cast (lt_of_lt_of_le (by positivity : 0 < 2^t) high)
  have nmin : (10:ℝ)^14 ≤ n := by exact_mod_cast large
  have jmax : (j:ℝ) ≤ 2*n := by exact_mod_cast cap
  have ht : (n:ℝ) ≤ 3*t+160 := by exact_mod_cast room
  have ltH := log_le_log (by positivity) (show (2:ℝ)^t ≤ H by exact_mod_cast high)
  rw [log_pow] at ltH
  have hlog : (0.69:ℝ)*t ≤ log H := by
    linarith [mul_le_mul_of_nonneg_left (show 0.69 ≤ log 2 by linarith [log_two_gt_d9])
      (Nat.cast_nonneg (α := ℝ) t)]
  have l (y : ℝ) (hy : 0 < y) : log y ≤ 35+y/10^14 := by
    have e := log_le_sub_one_of_pos (div_pos hy (by positivity : (0:ℝ)<2^50))
    rw [log_div hy.ne' (by positivity),log_pow] at e
    norm_num at e
    linarith [log_two_lt_d9]
  have r : (2:ℝ)^(4.5:ℝ) ≤ 32 := by
    apply (rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
      (by norm_num : (4.5:ℝ) ≤ (5:ℕ))).trans
    rw [rpow_natCast]
    norm_num
  have nonneg := log_natCast_nonneg j
  have scale : 1.4 * 30 ^ 5 * (2:ℝ) ^ (4.5 : ℝ) * (log 2 * log 3) ≤ 2000000000 := by
    have u := mul_le_mul (show log 2 ≤ 1 by linarith [log_two_lt_d9])
      (show log 3 ≤ 1.1 by linarith [log_three_lt_d9])
      (log_pos (by norm_num : (1:ℝ)<3)).le (by norm_num)
    have z := mul_le_mul r u
      (mul_nonneg (log_pos (by norm_num : (1:ℝ)<2)).le (log_pos (by norm_num : (1:ℝ)<3)).le)
      (by norm_num)
    linarith
  rw [log_div np.ne' hp.ne']
  linarith [l _ np,l _ jp,mul_le_mul_of_nonneg_right scale
    (by linarith : 0 ≤ 1+log (j:ℝ))]

private theorem suffices_gap (n j H : ℕ) (hp : 0 < H)
    (sep : (n:ℝ)/H < j*log 2 - n*log 3) :
    (3*H+1)^n < H^n*2^j := by
  have h : 0 < (H:ℝ) := by positivity
  have a := log_le_sub_one_of_pos (by positivity : (0:ℝ) < (3*H+1)/(3*(H:ℝ)))
  rw [log_div (by positivity) (by positivity),log_mul (by norm_num) h.ne'] at a
  have e : (3*(H:ℝ)+1)/(3*H)-1 ≤ 1/H := by field_simp; linarith
  have r : (3*(H:ℝ)+1)^n < H^n*(2:ℝ)^j := by
    rw [← log_lt_log_iff (by positivity) (by positivity),log_mul (by positivity) (by positivity),
      log_pow,log_pow,log_pow]
    rw [div_eq_mul_one_div] at sep
    linarith [mul_le_mul_of_nonneg_left (a.trans e) (Nat.cast_nonneg (α := ℝ) n)]
  exact_mod_cast r

/-- For either range the gap between the two logarithms exceeds
n/H. This absorbs every added one via the envelope estimate. -/
private theorem separate
    (n j t H : ℕ) (pos : 490 ≤ n) (room : n ≤ 3*t+160)
    (high : 2^t ≤ H) (cap : j ≤ 2*n) (lt : (3:ℕ)^n < 2^j) :
    (3*H+1)^n < H^n*2^j := by
  have hp := lt_of_lt_of_le (by positivity : 0 < 2^t) high
  have smaller : (3:ℝ)^n < 2^j := by exact_mod_cast lt
  have logs := log_lt_log (by positivity) smaller
  rw [log_pow,log_pow] at logs
  apply suffices_gap n j H hp
  rcases le_total n (10^14) with small|large
  · have u : n*10^15 < H := by
      have h := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 110 ≤ t)
      omega
    apply lt_trans _ (moderate n j pos small logs)
    rw [div_lt_div_iff₀ (by positivity) (by positivity),one_mul]
    exact_mod_cast u
  have hj : n ≤ j := by
    by_contra! h
    exact lt.not_ge ((Nat.pow_le_pow_right (by decide) h.le).trans (Nat.pow_le_pow_left (by decide) n))
  have ne : (2:ℚ)^(-(j:ℤ))*3^(n:ℤ) ≠ 1 := by
    rw [zpow_neg,zpow_natCast,zpow_natCast,inv_mul_eq_div]
    exact ne_of_lt ((div_lt_one (by positivity)).mpr (by exact_mod_cast lt))
  have a := Matveev.StatementCheck.two_three _ _ ne
  have m : max |-(j:ℤ)| |(n:ℤ)| = (j:ℤ) := by
    rw [abs_neg,abs_of_nonneg (by positivity),abs_of_nonneg (by positivity)]
    omega
  rw [m,Int.cast_natCast,zpow_neg,zpow_natCast,zpow_natCast,inv_mul_eq_div,
    abs_of_neg (sub_neg.mpr ((div_lt_one (by positivity)).mpr smaller)),neg_sub] at a
  have b := (large_margin n j t H large cap hj room high).trans a
  have cmp := (log_lt_log_iff (by positivity) (sub_pos.mpr
    ((div_lt_one (by positivity)).mpr smaller))).mp b
  have d := one_sub_inv_le_log_of_pos (by positivity : 0 < (2:ℝ)^j/3^n)
  rw [inv_div,log_div (by positivity) (by positivity),log_pow,log_pow] at d
  exact cmp.trans_le d
/-- Uniform power comparison at every cut used in the paper. Rounding
the input threshold down avoids nonintegral powers in the hypotheses. -/
theorem late_power {N n X : ℕ} (long : 500 ≤ N) (lo : N-2 ≤ n) (hi : n ≤ N+10)
    (large : 2^(3*N/8) ≤ X) :
    (3*(X/2^50)+1)^n < (X/2^50)^n*2^(clock n+1) := by
  rw [clock_eq]
  apply separate n _ (3*N/8-50) _ (by omega) (by omega) _ _ Nat.lt_log2_self
  · apply (Nat.le_div_iff_mul_le (by decide : 0 < 2^50)).mpr
    rw [← pow_add, Nat.sub_add_cancel (by omega : 50 ≤ 3*N/8)]
    exact large
  · have h : (3:ℕ)^n < 2^(2*n) := by
      rw [pow_mul]
      exact Nat.pow_lt_pow_left (by decide) (by omega)
    exact (Nat.log2_lt (by positivity)).mpr h

/-- Exact sign of the endpoint displacement, including the two
cuts just before N. The forward implication uses the affine error.
For the reverse implication the integer power comparison absorbs it. -/
theorem sign {x s : ℕ → ℕ} {N n : ℕ} (long : 500 ≤ N)
    (lo : N-2 ≤ n) (hi : n ≤ N+10)
    (d : Diagram x s n) (zero : s 0 = 0)
    (large : 2^(3*N/8) ≤ x 0) (high : ∀ i < n, x 0 ≤ 2^50*x i) :
    (x 0 < x n ↔ s n ≤ clock n) ∧ (x n < x 0 ↔ clock n < s n) := by
  have rise (h : s n ≤ clock n) : x 0 < x n := by
    obtain ⟨e,eq,_,pos⟩ := d.affine 0 n (by omega)
    simp only [aligned,Nat.zero_add,zero,pow_zero,one_mul] at eq
    rw [clock_eq] at h
    have le := Nat.mul_le_mul_right (x 0) ((Nat.le_log2 (by positivity)).mp h)
    have := pos (by omega)
    exact Nat.lt_of_mul_lt_mul_left (show 2^s n*x 0 < 2^s n*x n by omega)
  have fall (h : clock n < s n) : x n < x 0 := by
    apply fall_of_power d zero (lt_of_lt_of_le (by positivity) large) _ (late_power long lo hi large)
    · exact (Nat.floor_lt (mul_nonneg (by linarith [slope_range.1]) (by positivity))).mp h
    intro i h
    have := high i h
    omega
  omega

theorem deadline_from_table {x s : ℕ → ℕ} {N : ℕ} (p : Path x N) (long : 500 ≤ N)
    (d : Diagram x s (N+10)) (initial : s 0 = 0)
    (total : s N = clock N) (gaps : Future s N) (large : 2^(3*N/8) ≤ x 0)
    (high : ∀ i < N, x 0 ≤ 2^50*x i) :
    (∀ i ≤ N+deadline N, 1 < x i) ∧ x (N+deadline N) < x 0 := by
  have last : deadline N ≤ 10 := by unfold deadline; split_ifs <;> decide
  exact deadline_of_estimates p (by omega) d initial total gaps
    (lt_of_lt_of_le (Nat.pow_lt_pow_right (by decide) (by omega : 50 < 3*N/8)) large)
    high (late_power long (by omega) (by omega) large)

end Collatz.Hits

namespace Collatz.Hits
open Triples

/-- On a high path the endpoint comparison enforces the integer
budget. The local score bound then forces equality in all three counts. -/
theorem long_squeeze {x s : ℕ → ℕ} {N K : ℕ} (p : Path x N) (long : 500 ≤ N)
    (wide : 49 ≤ K) (few : count x K N ≤ target N)
    (d : Diagram x s N) (zero : s 0 = 0)
    (large : 2^(3*N/8) ≤ x 0) (high : ∀ i < N, x 0 ≤ 2^50*x i)
    (q : Collatz.Hits.score x s N ≤ 1) :
    count x K N = target N ∧ count x 49 N = target N ∧
      s N = clock N ∧ Collatz.Hits.score x s N = 1 := by
  have cmp := sign long (by omega) (by omega) d zero large high
  exact squeeze (by omega) wide few (le_of_not_gt (mt cmp.2.mpr p.endpoint.not_gt)) q

end Collatz.Hits
