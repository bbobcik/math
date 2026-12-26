module

public import Triples.History
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The prefix test for inverse histories (Section 8)

The positive orbit and negative model have the same affine part.
Their separation is therefore multiplied by 3^t divided by 2^s.
A fixed finite loss of slope is incompatible with a sufficiently
large initial separation. Keeping the recurrence in integers also
gives the lower bound on the time before a large start reaches 2743.
-/

@[expose] public section
namespace Collatz.Triples.InversePath
open Grid
variable {x a s : ℕ → ℕ} {N H : ℕ}

/-- Pair the actual input with its inverse magnitude. In their weighted sum the two
affine constants cancel and only powers of two and three remain. -/
theorem separated (h : InversePath x s a H N) (d : Diagram x s N)
    (start : s 0 = 0) {t : ℕ} (ht : t < N) :
    2^(s t)*(23*x t+a t) = 3^t*(23*x 0+a 0) := by
  induction t with
  | zero => simp [start]
  | succ t ih =>
    have gap := d.rise t (by omega)
    have e : 2^(s (t+1)-s t)*(23*x (t+1)+a (t+1)) = 3*(23*x t+a t) := by
      linarith [d.gap t (by omega),h.step t ht]
    rw [show s (t+1) = s t+(s (t+1)-s t) by omega,pow_add,mul_assoc,e,
      pow_succ',mul_assoc,← ih (by omega)]
    ring

/-- Apply the cancellation identity at every prefix. The width allowance keeps the
initial correction too small to reverse the comparison of integer powers. -/
theorem slopes (h : InversePath x s a H N) (path : Excursion x N) (d : Diagram x s N)
    (start : s 0 = 0) {T : ℕ} (room : T < N) (big : 2^(2*T)*a 0 < 2^H) :
    ∀ t ≤ T, 2^(s t) ≤ 3^t := by
  intro t ht
  have cmp := h.separated d start (ht.trans_lt room)
  -- The initial match makes the positive sum a multiple of the modulus. Even a
  -- one-unit gap between the integer powers would therefore dominate the correction.
  have size := Nat.le_of_dvd (by have := path.start; omega : 0 < 23*x 0+a 0)
    (h.obs 0 (by omega))
  have above := (path.prefix (ht.trans room.le)).endpoint
  have bound := prefix_budget path d start (ht.trans room.le)
  have small := Nat.mul_le_mul_right (a 0)
    (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : s t ≤ 2*T))
  by_contra! e
  have high := Nat.mul_le_mul_right (23*x 0+a 0) (show 3^t+1 ≤ 2^(s t) from e)
  have low := Nat.mul_le_mul_left (2^(s t)) (show 23*x 0 ≤ 23*x t + a t by omega)
  linarith

/-- This is the cleared-denominator version of summing the inverse
slopes. The slope at zero equals one, which is sufficient throughout. -/
theorem delay (h : InversePath x s a H N) (d : Diagram x s N) (start : s 0 = 0)
    {t : ℕ} (room : t < N) (sl : ∀ i ≤ t, 2^(s i) ≤ 3^i) :
    3*a 0 ≤ 3*a t + 23*t := by
  -- Keep the powers on both sides while summing. The slope bound limits each
  -- correction to one copy of 23 after rescaling.
  have total : ∀ j ≤ t, 3^j*(3*a 0) ≤ 2^(s j)*(3*a j)+3^j*(23*j) := by
    intro j hj
    induction j with
    | zero => simp [start]
    | succ j ih =>
      have lt := d.rise j (by omega)
      have e := congrArg (fun u => 2^(s j)*u) (h.step j (by omega))
      rw [mul_add,← mul_assoc _ (2^_),← pow_add,Nat.add_sub_of_le lt.le] at e
      rw [pow_succ]
      linarith [ih (by omega),sl j (by omega)]
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < (3 : ℕ)^t)
  rw [mul_add]
  exact (total t le_rfl).trans (Nat.add_le_add_right
    (Nat.mul_le_mul_right _ (sl t le_rfl)) _)

end Collatz.Triples.InversePath
