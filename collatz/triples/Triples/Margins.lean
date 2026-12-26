module

public import Triples.Trajectory
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Changes at the edges of a word (Section 5)

If a word ends in b identical bits then the integer or its successor
is divisible by 2^b. At the first change the resulting quotient is
odd. A small error below an odd multiple cannot erase that change.
The same calculation with an even multiple excludes a change.
-/

@[expose] public section
namespace Collatz.Triples

/-- At the end of a string of equal bits, use the next integer for a
string of ones. This includes the case of one bit. -/
theorem flat_low {y : ℤ} {b : ℕ} (pos : 0 < b)
    (flat : ∀ i, 0 < i → i < b → ¬ Mark y i) :
    y + upper y (b-1) % 2 = 2^b * rounded y b := by
  induction b with
  | zero => omega
  | succ b ih =>
    simp only [rounded,Nat.add_sub_cancel]
    have cut := cut_digit y b
    rw [pow_succ]
    by_cases h : b = 0
    · subst b
      simp only [upper, pow_zero, Int.ediv_one] at cut ⊢
      omega
    have same : upper y b % 2 = upper y (b-1) % 2 :=
      by_contra fun ne => flat b (by omega) (by omega) ⟨by omega,ne⟩
    have eq := ih (by omega) (fun i a l => flat i a (by omega))
    unfold rounded at eq
    rw [← same] at eq
    conv at eq => rhs; arg 2; lhs; rw [cut]
    exact eq.trans (by ring)

/-- Both central half-intervals give the same criterion for a mark,
including the exact lower endpoint in the negative half. -/
theorem near_mark {y A : ℤ} {j : ℕ}
    (lo : 2^(j+1)*A - 2^j ≤ y) (hi : y < 2^(j+1)*A + 2^j) :
    Mark y (j+1) ↔ A % 2 = 1 := by
  have p : (0 : ℤ) < 2^j := by positivity
  rw [pow_succ] at lo hi
  have e := (Int.ediv_eq_iff_of_pos p (x := y) (y := upper y j)).mp rfl
  have bounds : 2*A-1 ≤ upper y j ∧ upper y j < 2*A+1 := by
    constructor
    · by_contra! h
      have := mul_le_mul_of_nonneg_right (show upper y j + 1 ≤ 2*A-1 by omega) p.le
      nlinarith
    · by_contra! h
      have := mul_le_mul_of_nonneg_right h p.le
      nlinarith
  simp only [Mark, Nat.add_sub_cancel, upper_add, pow_one]
  rcases (show upper y j = 2*A ∨ upper y j = 2*A-1 by omega) with h | h <;> rw [h] <;> omega

/-- Propagate a signed error interval for k triplings. The upper end
is open because the extra integer at one step is at most two. -/
theorem propagate {x : ℕ → ℤ} {t : ℕ} {a r : ℤ}
    (lo : a-r ≤ x t) (hi : x t < a+r) (k : ℕ)
    (step : ∀ i, t ≤ i → i < t+k → TripleStep (x i) (x (i+1))) :
    3^k*a - 3^k*r ≤ x (t+k) ∧ x (t+k) < 3^k*a + 3^k*r := by
  induction k with
  | zero => simpa using And.intro lo hi
  | succ k ih =>
    have prev := ih (fun i h l => step i h (by omega))
    have s := step (t+k) (by omega) (by omega)
    rw [pow_succ,← Nat.add_assoc]
    unfold TripleStep at s
    constructor <;> linarith

/-- A low run ending in a change persists at its upper cut for as
long as the possible error fits below half the modulus. -/
theorem bottom_survives {x : ℕ → ℤ} {t b k : ℕ} (mark : Mark (x t) b)
    (flat : ∀ i, 0 < i → i < b → ¬ Mark (x t) i)
    (step : ∀ i, t ≤ i → i < t+k → TripleStep (x i) (x (i+1)))
    (room : 2*k < b) : Mark (x (t+k)) b := by
  cases b with
  | zero => omega
  | succ j =>
    have eq := flat_low mark.1 flat
    obtain ⟨lo,hi⟩ := propagate (a := 2^(j+1)*rounded (x t) (j+1)) (r := 1)
      (by omega : _ ≤ x t) (by omega) k step
    have bound : (3 : ℤ)^k ≤ 2^j := calc
      _ ≤ ((2 : ℤ)^2)^k := pow_le_pow_left₀ (by decide) (by decide) _
      _ ≤ _ := by rw [← pow_mul]; exact pow_le_pow_right₀ (by decide) (by omega)
    have odd : (3^k * rounded (x t) (j+1)) % 2 = 1 := by
      have h : (3 : ℤ)^k % 2 = 1 := by
        clear * - k
        induction k with
        | zero => decide
        | succ k ih => rw [pow_succ]; omega
      rw [Int.mul_emod, h, mark.odd]
      decide
    exact (near_mark (A := 3^k * rounded (x t) (j+1))
      (by linarith : _ ≤ x (t+k)) (by linarith)).mpr odd

end Collatz.Triples
