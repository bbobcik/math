module

public import Triples.SmallCheck
import Mathlib.Tactic.Linarith

/-!
# Interpreting the descent computation (Appendix A)

The low set bit calculation is justified at every exact signed step.
A periodic trajectory can be extended for as many steps as the descent
test asks for. If the starting magnitude is minimal, none of those
steps can witness descent.
-/

@[expose] public section
namespace Collatz.Triples.Grid

/-- Subtracting one from an odd number changes exactly its lowest
bit. Each additional factor of two adds one more changed low bit. -/
theorem xor_low {y : ℕ} (odd : y%2 = 1) (g : ℕ) :
    ((2^g*y) ^^^ (2^g*y-1))+1 = 2*2^g := by
  induction g with
  | zero =>
    simp only [pow_zero,one_mul,mul_one]
    have div : (y ^^^ (y-1))/2 = 0 := by
      rw [Nat.xor_div_two,show (y-1)/2 = y/2 by omega,Nat.xor_self]
    have rem := (Nat.xor_mod_two_eq_one (a := y) (b := y-1)).mpr (by omega)
    omega
  | succ g ih =>
    rw [pow_succ',Nat.mul_assoc]
    let x := 2^g*y
    have pos : 0 < x := Nat.mul_pos (by positivity) (by omega)
    have div : ((2*x) ^^^ (2*x-1))/2 = x ^^^ (x-1) := by
      rw [Nat.xor_div_two,show 2*x/2 = x by omega,show (2*x-1)/2 = x-1 by omega]
    have rem := (Nat.xor_mod_two_eq_one (a := 2*x) (b := 2*x-1)).mpr (by omega)
    change (x ^^^ (x-1))+1 = _ at ih
    change ((2*x) ^^^ (2*x-1))+1 = _
    omega

/-- On a known factorization with odd cofactor the executable stripping operation
recovers precisely that cofactor. -/
theorem removeTwos_eq {y : ℕ} (odd : y%2 = 1) (g : ℕ) :
    removeTwos (2^g*y) = y := by
  rw [removeTwos,xor_low odd,Nat.mul_div_cancel_left _ (by decide),
    Nat.mul_div_cancel_left _ (by positivity)]

/-- A return with no smaller visited value can never trigger a
successful descent test, independently of the chosen fuel. -/
theorem no_descent {d : Grid} {a : ℕ → ℕ}
    (step : ∀ i, d.next (a i) = a (i+1)) (low : ∀ i, a 0 ≤ a i)
    (fuel i : ℕ) : d.descends (a 0) fuel (a i) = false := by
  induction fuel generalizing i with
  | zero => rfl
  | succ k ih =>
    rw [descends,step]
    simp [ih,Nat.not_lt.mpr (low (i+1))]

/-- The arithmetic size condition on the odd magnitude matches the
half-open interval of indices in the certificate. -/
theorem listed {d : Grid} {a : ℕ → ℕ}
    (verified : Sieve.check d.test 0 d.depth = true)
    (odd : a 0%2 = 1) (bound : a 0 < 2^(d.depth+1)) (eligible : d.admits (a 0) = true)
    (step : ∀ i, d.next (a i) = a (i+1)) (low : ∀ i, a 0 ≤ a i) :
    a 0 ∈ d.candidates := by
  rw [pow_succ] at bound
  have check := Sieve.checked _ _ _ verified (a 0/2) (by omega) (by omega)
  simp only [test,show 2*(a 0/2)+1 = a 0 by omega,eligible,no_descent step low] at check
  simpa using check

end Collatz.Triples.Grid
