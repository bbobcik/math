module

public import Triples.Intervals
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
# Rounded upper coefficients (Section 5)

Positions increase towards the more significant end. An integer at a
cut means the quotient after removing all lower positions. Unlike a
bounded representation of a strip, this quotient includes every higher
bit. In particular no condition on the digits above the upper run is
necessary in the difference calculation.
-/

@[expose] public section
namespace Collatz.Triples

/-- All digits of x from position c upwards. -/
def upper (x : ℤ) (c : ℕ) : ℤ := x / 2^c

/-- At the end of a run of ones add one to the upper quotient. At the
end of a run of zeros leave it unchanged. Only positive c are used. -/
def rounded (x : ℤ) (c : ℕ) : ℤ := upper x c + upper x (c-1) % 2

/-- A change compares the two bits on opposite sides of the cut. -/
def Mark (x : ℤ) (c : ℕ) : Prop :=
  0 < c ∧ upper x c % 2 ≠ upper x (c-1) % 2

/-- Stripping L further positions agrees with division in one step. -/
theorem upper_add (x : ℤ) (c L : ℕ) : upper x (c+L) = upper x c / 2^L := by
  unfold upper
  rw [Int.ediv_ediv_of_nonneg (by positivity), pow_add]

/-- At a change the two opposite bits sum to one modulo two. -/
theorem Mark.odd {x : ℤ} {c : ℕ} (m : Mark x c) : rounded x c % 2 = 1 := by
  have ne := m.2
  unfold rounded
  omega

/-- An equal-bit interval is specified by its binary remainder. Its
common bit is the bit just below the top cut. -/
def ConstantRun (x : ℤ) (b g : ℕ) : Prop :=
  0 < g ∧ upper x b % 2^g = (2^g-1) * (upper x (b+g-1) % 2)

/-- The upper run cancels entirely except for the single high
boundary bit. This is the signed identity used before applying Evertse. -/
theorem gap_identity {x : ℤ} {c L g : ℕ} (run : ConstantRun x (c+L) g) :
    rounded x c - 2^(L+g) * rounded x (c+L+g) =
      upper x c % 2^L + upper x (c-1) % 2 - 2^L * (upper x (c+L+g-1) % 2) := by
  have upperRun := Int.emod_add_mul_ediv (upper x (c+L)) (2^g)
  rw [run.2, ← upper_add] at upperRun
  have gap := Int.emod_add_mul_ediv (upper x c) (2^L)
  rw [← upper_add, ← upperRun] at gap
  unfold rounded
  rw [pow_add]
  linear_combination -gap

/-- If both rounded coefficients are divisible by 3^h, the h links
have to be paid for by the width and short bits of the intervening
gap. The top coefficient is allowed to be arbitrarily large. -/
theorem old_run_gap {ε δ : ℝ} (he : 0 < ε) (hd : 0 < δ) :
    ∃ H : ℕ, ∀ h ≥ H, ∀ (x : ℤ) (c L g n X : ℕ),
      Mark x c → ConstantRun x (c+L) g →
      (3 : ℤ)^h ∣ rounded x c → (3 : ℤ)^h ∣ rounded x (c+L+g) →
      Pieces L 0 n X (upper x c % 2^L) →
      (n : ℝ) * (δ * h) ≤ L → (h : ℝ) ≤ X + ε * L := by
  obtain ⟨H, gap⟩ := interval_age he hd
  refine ⟨H, ?_⟩
  intro h hh x c L g n X mark run lo hi p space
  have odd := mark.odd
  have pos := run.1
  apply gap h hh L n X _ (upper x (c-1) % 2) (upper x (c+L+g-1) % 2) p
    (by rw [abs_le]; omega) (by rw [abs_le]; omega) _ _ space
  · rw [← gap_identity run]
    obtain ⟨k, e⟩ := Nat.exists_eq_succ_of_ne_zero (show L+g ≠ 0 by omega)
    rw [e, pow_succ, mul_right_comm]
    omega
  · rw [← gap_identity run]
    exact dvd_sub lo (dvd_mul_of_dvd_right hi _)

end Collatz.Triples
