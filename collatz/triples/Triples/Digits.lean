module

public import Triples.Compression
import Mathlib.Tactic.Ring

/-!
# Digits of a rational with odd denominator (Sections 3 and 4)

The least significant bit of a/q is the parity of a. Removing it
leaves (a−q(a mod 2))/(2q). Thus all finite digit tests can be run
with signed integer numerators. We prove their agreement with the
observation on every positive lift.
-/

@[expose] public section
namespace Collatz.Triples

/-- Numerator after removing one bit. -/
def strip (q a : ℤ) := (a-q*(a%2))/2

/-- Numerator after removing i bits, retaining the same denominator. -/
def tail (q a : ℤ) : ℕ → ℤ
  | 0 => a
  | i+1 => strip q (tail q a i)

/-- The three lowest bits are ones just when a is congruent to −q
modulo eight. This also applies to signed numerators. -/
def score (q a : ℤ) : ℕ → ℕ
  | 0 => 0
  | k+1 => score q a k + if 2 ≤ k ∧ tail q a (k-2)%8 = (-q)%8 then 1 else 0

/-- The subtracted bit is chosen to make the division exact. -/
theorem strip_eq {q : ℤ} (odd : q%2 = 1) (a : ℤ) :
    2*strip q a = a-q*(a%2) := by
  unfold strip
  rcases Int.emod_two_eq_zero_or_one a with h | h <;> rw [h] <;> simp only [mul_zero,mul_one] <;> omega

/-- Agreement at the current bit and at all remaining positions. -/
theorem strip_matches {q a : ℤ} {x k : ℕ} (odd : q%2 = 1)
    (matchAt : q*x ≡ a [ZMOD 2^(k+1)]) :
    q*((x/2 : ℕ) : ℤ) ≡ strip q a [ZMOD 2^k] := by
  have two : (q*x)%2 = a%2 := Int.ModEq.of_dvd (dvd_pow_self _ (by omega)) matchAt
  rw [Int.mul_emod,odd] at two
  have low : (x : ℤ)%2 = a%2 := by omega
  have decomp : (x : ℤ) = 2*((x/2 : ℕ) : ℤ)+a%2 := by omega
  apply Int.ModEq.mul_left_cancel' (by decide : (2 : ℤ) ≠ 0)
  rw [← pow_succ']
  have eq : (2 : ℤ)*(q*((x/2 : ℕ) : ℤ)) = q*x-q*(a%2) := by
    conv => rhs; lhs; rhs; rw [decomp]
    ring
  rw [eq,strip_eq odd]
  exact matchAt.sub_right _

/-- Transfer a match to a cut i bits above the input. -/
theorem tail_matches {q a : ℤ} {x k : ℕ} (odd : q%2 = 1)
    (matchAt : q*x ≡ a [ZMOD 2^k]) (i : ℕ) (le : i ≤ k) :
    q*((x/2^i : ℕ) : ℤ) ≡ tail q a i [ZMOD 2^(k-i)] := by
  induction i with
  | zero => simpa [tail]
  | succ i ih =>
    have prev := ih (by omega)
    rw [show k-i = k-(i+1)+1 by omega] at prev
    rw [tail,pow_succ (2 : ℕ),← Nat.div_div_eq_div_mul]
    exact strip_matches odd prev

/-- Odd factors can be cancelled modulo eight. -/
private theorem cancel_eight {q y : ℤ} (odd : q%2 = 1) :
    (q*y)%8 = (-q)%8 ↔ y%8 = 7 := by
  have h : (-q)%8 = (-(q%8))%8 := by omega
  rw [Int.mul_emod,h]
  rcases (show q%8 = 1 ∨ q%8 = 3 ∨ q%8 = 5 ∨ q%8 = 7 by omega) with e | e | e | e <;>
    rw [e] <;> omega

/-- Read the window at i as a residue modulo eight after discarding the i lower bits.
The three required bits give residue seven. -/
theorem hit_iff (x i : ℕ) : hit x i = true ↔ x/2^i%8 = 7 := by
  simp only [hit,Bool.and_eq_true,Nat.testBit_eq_decide_div_mod_eq,decide_eq_true_eq,
    pow_add,← Nat.div_div_eq_div_mul]
  norm_num
  omega

/-- Every measured start is counted exactly once in the signed test. -/
theorem score_eq {q a : ℤ} {x k : ℕ} (odd : q%2 = 1)
    (matchAt : q*x ≡ a [ZMOD 2^k]) : copies x k = score q a k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [copies,score,ih (Int.ModEq.of_dvd (pow_dvd_pow _ (Nat.le_succ k)) matchAt)]
    by_cases h : 2 ≤ k
    · have eq : (q*((x/2^(k-2) : ℕ) : ℤ))%8 = tail q a (k-2)%8 :=
        Int.ModEq.of_dvd (pow_dvd_pow (2 : ℤ) (by omega : 3 ≤ k+1-(k-2)))
          (tail_matches odd matchAt (k-2) (by omega))
      have iff : tail q a (k-2)%8 = (-q)%8 ↔ hit x (k-2) = true := by
        rw [← eq,cancel_eight odd,hit_iff]
        omega
      simp only [iff]
    · simp [h]

end Collatz.Triples
