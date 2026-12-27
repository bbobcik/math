module

public import Interchange.Survival

/-! Estimates for a block of R ticks and its successor. At the
larger scale, eight old blocks make a group and 2R groups cut the
expected surviving mass by at least half. -/
@[expose] public section
noncomputable section
namespace Collatz.Interchange

def groups (R : ℕ) := 2*R*R^3
def blocks (R : ℕ) := 8*groups R
def span (R : ℕ) := R*blocks R

theorem span_eq (R : ℕ) : span R = 16*R^5 := by unfold span blocks groups; ring

theorem span_lb {R : ℕ} (h : 4800 ≤ R) : 4800*R ≤ span R := by
  rw [span_eq]
  have e : 4800 ≤ R^4 := h.trans (Nat.le_self_pow (by decide) _)
  rw [show 5 = 4+1 by rfl,pow_succ,← mul_assoc]
  exact Nat.mul_le_mul_right _ (by omega)

theorem span_ub {R : ℕ} (h : 4800 ≤ R) : span R ≤ R^6 := by
  rw [span_eq,pow_succ' R 5]
  exact Nat.mul_le_mul_right _ (by omega)

/-- A single exponential bound will cover all polynomial factors
in the state counts, the length ranges and the initial sizes. -/
theorem scale_room {R : ℕ} (h : 4800 ≤ R) : (2*R)^64 ≤ 2^R := by
  induction R,h using Nat.le_induction with
  | base => decide +kernel
  | succ R h ih =>
    have e := Nat.pow_le_pow_left (show 100*(2*(R+1)) ≤ 101*(2*R) by omega) 64
    rw [mul_pow 100,mul_pow 101] at e
    have d := Nat.mul_le_mul_right ((2*R)^64)
      (show (101:ℕ)^64 ≤ 100^64*2 by decide +kernel)
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 100^64 by positivity)
    rw [pow_succ' 2 R]
    exact (e.trans d).trans (by rw [mul_assoc]; exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ ih))

theorem scale_poly {R : ℕ} (h : 4800 ≤ R) {j : ℕ} (le : j ≤ 64) :
    2^64*R^j ≤ 2^R := by
  have a := scale_room h
  rw [mul_pow] at a
  exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega : 0 < R) le)).trans a

theorem span_pow {R : ℕ} (h : 4800 ≤ R) : span R ≤ 2^R :=
  (span_ub h).trans ((Nat.le_mul_of_pos_left _ (by positivity)).trans (scale_poly h (by decide)))

theorem stake_below {k a : ℤ} {m : ℕ} (h : a+2*(m:ℤ) ≤ k) :
    (2:ℝ)^m * stake k ≤ stake a := by
  apply (mul_le_mul_of_nonneg_left (stake_anti h) (by positivity : 0 ≤ (2:ℝ)^m)).trans
  unfold stake
  rw [zpow_add₀ (by norm_num),show (2:ℤ)*m = ↑(2*m:ℕ) by omega,zpow_natCast,
    pow_mul,mul_left_comm,← mul_pow]
  exact mul_le_of_le_one_right (stake_pos _).le (pow_le_one₀ (by norm_num) (by norm_num))

theorem stake_above {k b : ℤ} {m : ℕ} (h : b-(m:ℤ) ≤ k) :
    stake k ≤ (2:ℝ)^m * stake b := by
  apply (stake_anti h).trans
  unfold stake
  rw [sub_eq_add_neg,zpow_add₀ (by norm_num),zpow_neg,zpow_natCast,← inv_pow,mul_comm]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) (by norm_num) _)
    (stake_pos _).le

private theorem linear_power {a : ℝ} (pos : 0 ≤ a) (n : ℕ) :
    1+n*a ≤ (1+a)^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,Nat.cast_succ]
    have hn : (0:ℝ) ≤ n := by positivity
    nlinarith only [ih,mul_le_mul_of_nonneg_right ih pos,mul_nonneg hn (sq_nonneg a)]

theorem half_power {x : ℝ} {n : ℕ} (h : 0 ≤ x) (le : x ≤ 1) (gain : 1 ≤ n*x) :
    2*(1-x)^n ≤ 1 := by
  have b : 2 ≤ (1+x)^n := by linarith [linear_power h n]
  apply (mul_le_mul_of_nonneg_right b (pow_nonneg (sub_nonneg.mpr le) _)).trans
  rw [← mul_pow]
  exact pow_le_one₀ (mul_nonneg (by linarith) (by linarith)) (by nlinarith)

/-- The parameter d records the one-block decrease. The slack in
the probability of either first bit is spent only at conditioning. -/
structure Scale (R : ℕ) (d : ℝ) (next : Word → Law) : Prop where
  size : 4800 ≤ R
  pos : 0 < d
  small : d ≤ 1/1000
  gain : 5 ≤ 2*(R:ℝ)*d
  law : ∀ x, Contracts (next x) R (1/5+d) d

theorem initial_scale : Scale 4800 (1/1000) baseLaw :=
  ⟨le_rfl,by norm_num,le_rfl,by norm_num,base_contract⟩

namespace Scale
variable {R : ℕ} {d : ℝ} {next : Word → Law} (s : Scale R d next)
include s

theorem contraction : (2:ℝ)^(R^3)*(1-(1/5+d)*d)^groups R ≤ 1 := by
  have hd := s.pos
  have ds := s.small
  have gain : 1 ≤ ↑(2*R:ℕ)*((1/5+d)*d) := by
    push_cast
    have e := s.gain
    nlinarith only [e,mul_nonneg (by positivity : 0 ≤ (R:ℝ)) (sq_nonneg d)]
  have z : (1/5+d)*d ≤ 1 := by nlinarith
  unfold groups
  rw [pow_mul,← mul_pow]
  exact pow_le_one₀ (mul_nonneg (by norm_num) (pow_nonneg (by linarith) _))
    (half_power (by positivity) z gain)

end Scale
end Collatz.Interchange
