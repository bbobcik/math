module

public import Collatz.ClockMass
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! On conditioning on a success at k+1, the last unit trit of the
pruned tree at time k can have either sign. Flipping that sign is a
cyclic shift of one trit depending only on the parity of the time.
These formulas are proved directly from the first-tick recursion. -/

@[expose] public section
noncomputable section
namespace Collatz.InverseTree
open Finset

/-- Multiply by 2^(−k) modulo three. This is the change of argument
needed for the other choice of final unit trit. -/
def phaseTrit (k : ℕ) := if k%2 = 0 then 1 else 2

/-- One doubling cancels one step of the inverse phase. -/
theorem phase_double (k : ℕ) : 2*phaseTrit (k+1) ≡ phaseTrit k [MOD 3] := by
  unfold Nat.ModEq phaseTrit
  split <;> split <;> omega

/-- A shift at trit i remains a shift at that trit after a double. -/
theorem phase_congr (k i z : ℕ) :
    2*(z+3^i*phaseTrit (k+1)) ≡ 2*z+3^i*phaseTrit k [MOD 3^(i+1)] := by
  rw [mul_add,mul_left_comm 2 (3^i),pow_succ]
  exact ((phase_double k).mul_left' (3^i)).add_left _

/-- The subprobability with the last sign reversed, extended by zero
to precision zero where there is no final sign. -/
def otherMass (k : ℕ) : ℕ → ℕ → ℝ
  | 0, _ => 0
  | i+1, z => clockMass (k+1) (i+1) (z+3^i*phaseTrit k)

/-- Dropping an odd tick also drops one trit from the phase shift. -/
theorem other_pull (k n z : ℕ) :
    oddPull (clockMass (k+1) n) (z+3^n*phaseTrit (k+1)) =
      oddPull (otherMass k n) z := by
  cases n with
  | zero => simp [oddPull,clock_start,otherMass]
  | succ i =>
    have e : (z+3^(i+1)*phaseTrit (k+1))%3 = z%3 := by
      rw [pow_succ',mul_assoc]
      omega
    unfold oddPull
    rw [e]
    split
    · rename_i h
      rw [otherMass]
      apply clock_digits
      have a : oddParent (z+3^(i+1)*phaseTrit (k+1)) =
          oddParent z + 3^i*(2*phaseTrit (k+1)) := by
        unfold oddParent
        rw [pow_succ',mul_assoc,mul_left_comm (3^i) 2]
        omega
      rw [a,pow_succ]
      exact ((phase_double k).mul_left' (3^i)).add_left _
    rfl

/-- The other last sign evolves by the very same transfer. -/
theorem other_step (k n z : ℕ) :
    otherMass (k+1) (n+1) z = 3/4*otherMass k (n+1) (2*z) +
      1/4*oddPull (otherMass k n) z := by
  rw [otherMass,clock_step,other_pull,clock_digits _ _ (phase_congr k n z),otherMass]

/-- Probability of the fully determined cylinder from all prefixes
whose last success has already occurred. -/
def readyMass (k n z : ℕ) := ∑ s ∈ range (k+1), clockMass s n z

/-- All cylinders known by tick k+1 split by their first tick. -/
theorem ready_step (k n z : ℕ) :
    readyMass (k+1) (n+1) z = 3/4*readyMass k (n+1) (2*z) +
      1/4*oddPull (readyMass k n) z := by
  unfold readyMass
  rw [sum_range_succ',clock_initial,add_zero]
  simp_rw [clock_step]
  rw [sum_add_distrib,← mul_sum,← mul_sum]
  unfold oddPull
  split <;> simp_all only [sum_const_zero]

/-- In addition to completed histories, include the two legal last
choices if the next success occurs at k+1. Its probability is divided
by p = 1/4, with a factor 1/2 for each sign. -/
def knownMass (k n z : ℕ) :=
  readyMass k n z + 2 * (clockMass (k+1) n z + otherMass k n z)

/-- The transfer identity includes the bottom trit and time zero. -/
theorem known_step (k n z : ℕ) :
    knownMass (k+1) (n+1) z = 3/4*knownMass k (n+1) (2*z) +
      1/4*oddPull (knownMass k n) z := by
  unfold knownMass
  rw [ready_step,clock_step,other_step]
  unfold oddPull
  split <;> ring

end Collatz.InverseTree
