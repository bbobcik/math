module

public import Interchange.Clock

/-! Integer affine forms. The ordinary numerator records a contribution
at each odd tick. The second numerator uses heights increased by one,
so its contributions come from the even ticks. Both forms have the same
linear term. -/
@[expose] public section
namespace Collatz.Interchange
open InverseTree

/-- Contribution of the constant terms after clearing all powers of two.
When the first input is odd its unit contribution is multiplied by three
once for every remaining odd input. -/
def num : Word → ℕ
  | [] => 0
  | b :: w => 2 * num w + if b then 3^(w.count true) else 0

def shifted : Word → ℕ
  | [] => 0
  | b :: w => 2 * shifted w + if b then 0 else 3^(w.count true)

theorem shift_identity (w : Word) :
    shifted w + 3^(w.count true) = num w + 2^w.length := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    cases b <;> simp [num, shifted, pow_succ] <;> omega

/-- An integral solution of the affine equation forces the word as
well as the endpoint. The odd coefficient of the input recovers the first
bit, and exact cancellation of two leaves the same test for the tail. -/
theorem affine_iff (w : Word) (n y : ℕ) :
    2^w.length*y = 3^(w.count true)*n + num w ↔
      forwardBits w.length n = w ∧ height n w.length = y := by
  induction w generalizing n with
  | nil => simp [num, forwardBits, height,eq_comm]
  | cons b w ih =>
    have odd : (3^w.count true)%2 = 1 := by rw [Nat.pow_mod]; simp
    rw [List.length_cons, forwardBits_succ, List.cons.injEq, and_assoc]
    change _ ↔ _ ∧ forwardBits w.length (tick n) = w ∧ height (tick n) w.length = y
    rw [← ih]
    cases b
    · simp only [num, Bool.false_eq_true, ↓reduceIte, Nat.add_zero, List.count_cons,
        beq_iff_eq, decide_eq_false_iff_not, pow_succ]
      have parity : (3^w.count true*n)%2 = n%2 := by rw [Nat.mul_mod,odd]; simp
      by_cases hn : n%2 = 0
      · have ht : n = 2*tick n := by unfold tick; rw [ite_eq_left hn]; omega
        have hmul : 3^w.count true*n = 2*(3^w.count true*tick n) := by
          conv => lhs; rhs; rw [ht]
          ring
        rw [hmul]
        rw [mul_right_comm (2^w.length) 2 y]
        omega
      · rw [mul_right_comm (2^w.length) 2 y]
        omega
    · simp only [num, ↓reduceIte, List.count_cons_self, decide_eq_true_eq, pow_succ]
      let p := 3^w.count true
      have mul : 3^w.count true * 3 * n + (2*num w + 3^w.count true) =
          p*(3*n+1) + 2*num w := by dsimp [p]; ring
      rw [mul,mul_right_comm (2^w.length) 2 y]
      have parity : (p*(3*n+1))%2 = (3*n+1)%2 := by rw [Nat.mul_mod,odd]; simp
      by_cases hn : n%2 = 1
      · have ht : 3*n+1 = 2*tick n := by unfold tick; rw [ite_eq_right (by omega)]; omega
        rw [ht, ← mul_assoc p 2, mul_comm p 2, mul_assoc 2 p]
        change _ ↔ _ ∧ _ = p * tick n + _
        omega
      · omega

theorem affine {n : ℕ} {w : Word} (h : realizes n w) :
    2^w.length * height n w.length = 3^(w.count true)*n + num w :=
  (affine_iff w n _).mpr ⟨h.2,rfl⟩

theorem shifted_iff (w : Word) (n y : ℕ) :
    2^w.length*(y+1) = 3^(w.count true)*(n+1) + shifted w ↔
      forwardBits w.length n = w ∧ height n w.length = y := by
  rw [← affine_iff, mul_add, mul_add, mul_one, mul_one]
  have := shift_identity w
  omega

theorem shifted_affine {n : ℕ} {w : Word} (h : realizes n w) :
    2^w.length * (height n w.length+1) = 3^(w.count true)*(n+1) + shifted w :=
  (shifted_iff w n _).mpr ⟨h.2,rfl⟩

theorem num_append (u v : Word) :
    num (u ++ v) = 3^v.count true * num u + 2^u.length * num v := by
  induction u with
  | nil => simp [num]
  | cons b u ih =>
    cases b <;> simp [num, ih, pow_succ, List.count_append, pow_add] <;> ring

theorem shifted_append (u v : Word) :
    shifted (u ++ v) = 3^v.count true * shifted u + 2^u.length * shifted v := by
  induction u with
  | nil => simp [shifted]
  | cons b u ih =>
    cases b <;> simp [shifted, ih, pow_succ, List.count_append, pow_add] <;> ring

@[simp] theorem ones_len (r : ℕ) : (ones r).length = r := by simp [ones]
@[simp] theorem ones_weight (r : ℕ) : (ones r).count true = r := by simp [ones]
@[simp] theorem ones_shift (r : ℕ) : shifted (ones r) = 0 := by
  induction r with
  | zero => rfl
  | succ r ih =>
    change shifted (true :: ones r) = 0
    simp [shifted,ih]

/-- Exactly the first r inputs are prescribed here. A further odd
input is allowed. -/
theorem run_iff (n y r : ℕ) : 2^r*(y+1) = 3^r*(n+1) ↔
    forwardBits r n = ones r ∧ height n r = y := by
  simpa only [ones_len,ones_weight,ones_shift,Nat.add_zero] using shifted_iff (ones r) n y

theorem run_eq {n r : ℕ} (h : realizes n (ones r)) :
    2^r*(height n r+1) = 3^r*(n+1) := by
  simpa only [ones_len,ones_weight,ones_shift,Nat.add_zero] using shifted_affine h

theorem run_dvd {n r : ℕ} (h : realizes n (ones r)) : 2^r ∣ n+1 := by
  exact (((show Nat.Coprime 2 3 by decide).pow r r).dvd_of_dvd_mul_left
    ⟨_,(run_eq h).symm⟩)

end Collatz.Interchange
