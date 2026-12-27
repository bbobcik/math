module

public import Interchange.Clock
public import Mathlib.Tactic.Linarith

/-! Simultaneous separation from slope one. Two different powers of
two less than a fixed distance apart in the exponent cannot both be
very close to powers of three. All constants are integers. -/
@[expose] public section
namespace Collatz.Interchange

/-- At scale D the relative error is at most 1/D. -/
def near (D t : ℕ) := ∃ p : ℕ, (D-1)*2^t ≤ D*3^p ∧ D*3^p ≤ (D+1)*2^t

private theorem close_integer {a b D : ℕ} (size : 2*b+1 < D)
    (lo : (D-1)*b ≤ (D+1)*a) (hi : (D-1)*a ≤ (D+1)*b) : a = b := by
  have E : D-1+1 = D := by omega
  have mulB := congrArg (fun z => z*b) E
  rcases lt_trichotomy a b with h|h|h
  · have := Nat.mul_le_mul_left (D+1) (show a+1 ≤ b from h)
    nlinarith only [lo,this,mulB,size]
  · exact h
  · have := Nat.mul_le_mul_left (D-1) (show b+1 ≤ a from h)
    nlinarith only [hi,this,mulB,size,E]

/-- At most one exponent in any interval of width r can be near. -/
theorem separated {D t i : ℕ} (size : 2*2^i+1 < D) (pos : 0 < i)
    (a : near D t) (b : near D (t+i)) : False := by
  obtain ⟨p,ap,bp⟩ := a
  obtain ⟨q,aq,bq⟩ := b
  rw [pow_add,mul_left_comm] at aq bq
  have lt : p < q := by
    by_contra! h
    have le := aq.trans ((Nat.mul_le_mul_left D
      (Nat.pow_le_pow_right (by decide : 0 < 3) h)).trans bp)
    rw [mul_comm (D+1)] at le
    have small := Nat.le_of_mul_le_mul_left le (by positivity)
    have two := Nat.pow_le_pow_right (by decide : 0 < 2) pos
    have := (Nat.mul_le_mul_left (D-1) two).trans small
    omega
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le lt.le
  rw [pow_add,← mul_assoc D] at aq bq
  have low : (D-1)*2^i ≤ (D+1)*3^j := by
    refine Nat.le_of_mul_le_mul_left ?_ (show 0 < 2^t by positivity)
    rw [← mul_assoc (2^t) (D+1),mul_comm (2^t) (D+1)]
    exact aq.trans (Nat.mul_le_mul_right _ bp)
  have high : (D-1)*3^j ≤ (D+1)*2^i := by
    refine Nat.le_of_mul_le_mul_left ?_ (show 0 < 2^t by positivity)
    rw [← mul_assoc (2^t) (D-1),mul_comm (2^t) (D-1)]
    exact (Nat.mul_le_mul_right _ ap).trans bq
  have eq := close_integer size low high
  have odd : (3^j)%2 = 1 := by rw [Nat.pow_mod]; simp
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
  rw [eq,pow_succ] at odd
  omega

/-- The extra ending and the incoming duration are bounded separately.
All their length differences lie in one window. Of two consecutive,
disjoint windows one must therefore be entirely clear. The choice of
wait is simultaneous for all odd budgets. -/
theorem clear_window (T S M : ℕ) :
    let D := 2^(2*(T+S)+3)
    ∃ L ≥ M, S ≤ L ∧ ∀ c ≤ T, ∀ s ≤ S, ¬ near D (L+c-s) := by
  intro D
  let w := T+S
  by_cases a : ∀ c ≤ T, ∀ s ≤ S, ¬ near D (M+S+c-s)
  · exact ⟨M+S,by omega,by omega,a⟩
  push Not at a
  obtain ⟨c,hc,s,hs,h⟩ := a
  refine ⟨M+S+w+1,by omega,by omega,?_⟩
  intro d hd r hr bad
  let t := M+S+c-s
  let i := M+S+w+1+d-r-t
  have ht : M+S+w+1+d-r = t+i := by omega
  have hi : i ≤ 2*(T+S)+1 := by omega
  have size : 2*2^i+1 < D := by
    have e := Nat.pow_le_pow_right (by decide : 0 < 2) hi
    have j : 0 < 2^i := by positivity
    dsimp [D]
    rw [show 2*(T+S)+3 = (2*(T+S)+1)+2 by omega, pow_add]
    omega
  rw [ht] at bad
  exact separated size (by omega) h bad

end Collatz.Interchange
