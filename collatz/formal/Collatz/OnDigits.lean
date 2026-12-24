module

public import Collatz.Residues
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! A function on residues modulo a power of three may be evaluated
at any natural representative. The lemmas below allow refinement
of the precision and translation by a full period. -/

@[expose] public section
noncomputable section
namespace Collatz.InverseTree
open Finset

/-- The entries depend only on k trits, even though arbitrary natural
representatives can be used to write an inequality. -/
def OnDigits (k : ℕ) (f : ℕ → ℝ) : Prop :=
  ∀ ⦃x y : ℕ⦄, x ≡ y [MOD 3^k] → f x = f y

/-- A function of k digits is also a function of any larger precision. -/
theorem OnDigits.raise {k n : ℕ} {f : ℕ → ℝ} (h : OnDigits k f) (le : k ≤ n) :
    OnDigits n f := fun _ _ e => h (e.of_dvd (pow_dvd_pow _ le))

/-- Adding a multiple of the modulus preserves a vector entry. -/
theorem OnDigits.shift {k : ℕ} {f : ℕ → ℝ} (h : OnDigits k f) (z j : ℕ) :
    f (z+j*3^k) = f z := by
  apply h
  simp [Nat.ModEq]

end Collatz.InverseTree
