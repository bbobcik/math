module

public import Mathlib.Data.Int.ModEq
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Separating integer biases

Integer separation for the entropy estimate.
Store gaps in reverse of the paper's order, with g encoding g+1 ticks.
Thus the head is the last gap, and zero entries are legal one-tick gaps.
All bounds here hold without a legality assumption on intermediate roots.
-/

@[expose] public section
namespace Collatz.GapBias

/-- Total ticks S, including each odd operation. -/
def cost : List ℕ → ℕ
  | [] => 0
  | g :: gs => (g + 1) + cost gs

/-- Numerator bias F. Appending a gap to the inverse walk multiplies
the old numerator by its power of two and subtracts another power of three. -/
def bias : List ℕ → ℕ
  | [] => 0
  | g :: gs => 2 ^ (g + 1) * bias gs + 3 ^ gs.length

/-- A nonempty bias is odd, so it cannot hide powers of two. -/
theorem odd_bias (g : ℕ) (gs : List ℕ) : bias (g :: gs) % 2 = 1 := by
  have h (n : ℕ) : 3 ^ n % 2 = 1 := by
    induction n with
    | zero => rfl
    | succ n ih => rw [pow_succ]; omega
  rw [bias, pow_succ, Nat.mul_right_comm]
  have := h gs.length
  omega

/-- An odd factor determines the exponent uniquely. -/
theorem odd_scale {a b u v : ℕ} (hu : u % 2 = 1) (hv : v % 2 = 1)
    (eq : 2 ^ a * u = 2 ^ b * v) : a = b := by
  have aux {i j x y : ℕ} (h : x % 2 = 1) (e : 2 ^ i * x = 2 ^ j * y) : j ≤ i := by
    by_contra! lt
    obtain ⟨r, hr⟩ := Nat.pow_dvd_pow 2 lt
    rw [hr, pow_succ, mul_assoc, mul_assoc] at e
    have := Nat.mul_left_cancel (Nat.pow_pos (by decide)) e
    omega
  exact Nat.le_antisymm (aux hv eq.symm) (aux hu eq)

/-- Length, total ticks and bias recover the full list. Total ticks
matter for the first gap, which on its own has bias one at every cost. -/
theorem recover {xs ys : List ℕ} (len : xs.length = ys.length)
    (time : cost xs = cost ys) (eq : bias xs = bias ys) : xs = ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all
  | cons g gs ih =>
    cases ys with
    | nil => simp at len
    | cons h hs =>
      simp only [List.length_cons, Nat.succ.injEq] at len
      rw [bias, bias, len] at eq
      have prod := Nat.add_right_cancel eq
      rw [cost, cost] at time
      have head : g = h := by
        cases gs <;> cases hs
        · simp [cost] at time; exact time
        · simp at len
        · simp at len
        · exact Nat.succ.inj (odd_scale (odd_bias _ _) (odd_bias _ _) prod)
      subst h
      rw [ih len (Nat.add_left_cancel time) (Nat.mul_left_cancel (Nat.pow_pos (by decide)) prod)]

/-- Bound F by the modulus needed for separating two translations.
The stronger factor-two estimate makes the induction close directly. -/
theorem size (xs : List ℕ) : 2 * bias xs + 2 ^ cost xs ≤ 3 ^ xs.length * 2 ^ cost xs := by
  induction xs with
  | nil => simp [cost, bias]
  | cons g gs ih =>
    rw [cost, bias, List.length_cons, pow_add 2 (g + 1) (cost gs), pow_succ 3]
    have big : 1 ≤ 2 ^ (g + 1) * 2 ^ cost gs := Nat.mul_pos
      (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))
    nlinarith [Nat.mul_le_mul_left (2 ^ (g + 1)) ih, Nat.mul_le_mul_left (3 ^ gs.length) big]

/-- At fixed U, S and length n, the translation W satisfies
F + 3^n W = 2^S U. If 2^S ≤ 3^N, its first N trits determine the list.
The signed formulation permits negative W and arbitrary integer U. -/
theorem separate {xs ys : List ℕ} {u w v : ℤ} {N : ℕ}
    (len : xs.length = ys.length) (time : cost xs = cost ys)
    (hw : (bias xs : ℤ) + 3 ^ xs.length * w = 2 ^ cost xs * u)
    (hv : (bias ys : ℤ) + 3 ^ ys.length * v = 2 ^ cost ys * u)
    (fit : 2 ^ cost xs ≤ 3 ^ N) (same : w ≡ v [ZMOD 3 ^ N]) : xs = ys := by
  rw [← len, ← time] at hv
  have congr : bias xs ≡ bias ys [MOD 3 ^ xs.length * 3 ^ N] := by
    apply Int.natCast_modEq_iff.mp
    push_cast
    rw [show (bias xs : ℤ) = 2 ^ cost xs * u - 3 ^ xs.length * w by omega,
        show (bias ys : ℤ) = 2 ^ cost xs * u - 3 ^ xs.length * v by omega]
    exact (Int.ModEq.refl _).sub same.mul_left'
  have bound := Nat.mul_le_mul_left (3 ^ xs.length) fit
  have a := size xs
  have b := size ys
  rw [← len, ← time] at b
  have pos : 0 < 2 ^ cost xs := Nat.pow_pos (by decide)
  exact recover len time (congr.eq_of_lt_of_lt (by omega) (by omega))

end Collatz.GapBias
