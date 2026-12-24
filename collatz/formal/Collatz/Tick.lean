module

import Mathlib.Tactic.Ring

/-!
# One step of the Collatz map

Forward transition and basic checks. The examples distinguish one tick from an
accelerated odd-to-odd step. They do not address infinite trajectories.
-/
namespace Collatz

/-- One clock tick always divides by two exactly once. For odd inputs,
first form 3n + 1. This transition alone does not stop at 1. -/
@[expose] public def tick (n : ℕ) : ℕ :=
  if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

-- The first two examples follow consecutive ticks. Removing all factors
-- of two at once would jump from 69 to 13 and skip both intermediate values.
example : tick 69 = 104 := by decide
example : tick 104 = 52 := by decide

-- Here the first halving already gives an odd result.
example : tick 75 = 113 := by decide

/-- Writing an odd input as 2k + 1 exposes the factor of two that
the odd branch divides out. The ring tactic proves the identity by expansion. -/
public theorem oddNumerator (k : ℕ) :
    3 * (2 * k + 1) + 1 = 2 * (3 * k + 2) := by
  ring

end Collatz
