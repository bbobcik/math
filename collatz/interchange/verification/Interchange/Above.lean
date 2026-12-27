module

public import Interchange.Affine

/-! A positive affine offset can only raise a trajectory. This test
walks the word once, comparing the powers of three and two immediately
after each tick. It does not evaluate any particular representative. -/
@[expose] public section
namespace Collatz.Interchange

def high : Word → ℕ → ℕ → Bool
  | [], _, _ => true
  | b::w, p, q =>
    let r := if b then 3*p else p
    2*q < r && high w r (2*q)

private theorem next_high {n x p q : ℕ} (h : p*n ≤ q*x) :
    (if decide (x%2=1) then 3*p else p)*n ≤ (2*q)*tick x := by
  by_cases hx : x%2=0
  · have h2 : 2*tick x = x := by unfold tick; rw [ite_eq_left hx]; omega
    rw [mul_comm 2 q,mul_assoc,h2,ite_eq_right (by simp [hx])]
    exact h
  · have h2 : 2*tick x = 3*x+1 := by unfold tick; rw [ite_eq_right hx]; omega
    rw [mul_comm 2 q,mul_assoc,h2,ite_eq_left (by simp; omega),mul_assoc]
    apply (Nat.mul_le_mul_left 3 h).trans
    rw [mul_left_comm]
    exact Nat.mul_le_mul_left q (Nat.le_succ _)

theorem high_sound {n x p q : ℕ} {w : Word} (h : realizes x w)
    (test : high w p q = true) (hn : 0 < n) (bound : p*n ≤ q*x) :
    ∀ i, 0 < i → i ≤ w.length → n < height x i := by
  induction w generalizing x p q with
  | nil => simp
  | cons b w ih =>
    obtain ⟨hx,h⟩ := h
    rw [List.length_cons,InverseTree.forwardBits_succ,List.cons.injEq] at h
    obtain ⟨rfl,tail⟩ := h
    simp only [high, Bool.and_eq_true, decide_eq_true_eq] at test
    have e := next_high bound
    simp only [decide_eq_true_eq] at e
    rintro (_|i) hi il
    · omega
    · cases i with
      | zero => exact Nat.lt_of_mul_lt_mul_left ((Nat.mul_lt_mul_of_pos_right test.1 hn).trans_le e)
      | succ i =>
        exact ih ⟨tick_pos hx,tail⟩ test.2 e _ (Nat.succ_pos _) (Nat.le_of_succ_le_succ il)

theorem above_of_high {n : ℕ} {w : Word} (h : realizes n w) (hn : 1 < n)
    (test : high w 1 1 = true) : above n w.length :=
  ⟨hn,high_sound h test h.1 le_rfl⟩

theorem endpoint_gain {n c : ℕ} {w : Word} (h : realizes n w)
    (e : 2^w.length*c < 3^w.count true) : c*n < height n w.length := by
  apply Nat.lt_of_mul_lt_mul_left (a := 2^w.length)
  rw [← mul_assoc,affine h]
  exact (Nat.mul_lt_mul_of_pos_right e h.1).trans_le (Nat.le_add_right _ _)

end Collatz.Interchange
