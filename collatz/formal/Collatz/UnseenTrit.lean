module

public import Collatz.LastChoice
public import Collatz.QuotientLaws
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Decompose the finite tree law into contributions whose next trit
is already known, a final two-choice term, and unfinished histories.
The latter have constant mass on siblings. All terms are nonnegative. -/

@[expose] public section
noncomputable section
namespace Collatz.InverseTree
open Finset

/-- On the probability scale, transfer has the usual Bernoulli factors.
The odd branch is automatically zero when the parent is pruned. -/
theorem tree_mass_step (k n z : ℕ) :
    (treeMass (k+1)).mass (n+1) z = 3/4*(treeMass k).mass (n+1) (2*z) +
      1/4*oddPull ((treeMass k).mass n) z := by
  have scale : unitScale (n+1) = 3*unitScale n := by unfold unitScale; rw [pow_succ]; ring
  simp only [treeMass,quotient,scale,oddPull]
  split <;> ring

/-- Amount left in histories with fewer than n−1 successes. -/
def unseen (k n z : ℕ) := (treeMass k).mass n z - knownMass k n z

/-- The subtracted terms obey the same transfer. -/
theorem unseen_step (k n z : ℕ) :
    unseen (k+1) (n+1) z = 3/4 * unseen k (n+1) (2*z) + 1/4 * oddPull (unseen k n) z := by
  unfold unseen
  rw [tree_mass_step,known_step]
  unfold oddPull
  split <;> ring

/-- The trivial cylinder is completely known at every clock. -/
theorem unseen_zero (k z : ℕ) : unseen k 0 z = 0 := by
  simp [unseen,knownMass,treeMass,quotient,unitScale,readyMass,clock_start,otherMass]

/-- At time zero the two choices give the full uniform unit law
on the first trit. The higher trits have yet to be exposed. -/
theorem unseen_bottom (z : ℕ) : unseen 0 1 z = 0 := by
  simp only [unseen,knownMass,treeMass,quotient,unitScale,readyMass,otherMass,phaseTrit,
    clock_initial,clock_step,oddPull,clock_start]
  norm_num
  rw [clock_initial 0]
  split_ifs <;> norm_num <;> omega

/-- There are no unfinished histories at the first trit. -/
theorem unseen_first (k z : ℕ) : unseen k 1 z = 0 := by
  induction k generalizing z with
  | zero => exact unseen_bottom _
  | succ k ih =>
    rw [unseen_step,ih]
    simp [oddPull,unseen_zero]

/-- Every unfinished history contributes a nonnegative equal amount to
the three children. The two endpoints k = 0 and n = 0 are separate. -/
theorem unseen_flat (k n : ℕ) :
    (∀ z, 0 ≤ unseen k (n+1) z) ∧ OnDigits n (unseen k (n+1)) := by
  induction k generalizing n with
  | zero =>
    cases n with
    | zero => simp [unseen_first,OnDigits]
    | succ i =>
      have e (z : ℕ) : unseen 0 (i+2) z = quotient 0 (i+2) z / unitScale (i+2) := by
        simp [unseen,knownMass,treeMass,readyMass,otherMass,clock_step,oddPull,clock_initial]
      constructor
      · intro z
        rw [e]
        exact div_nonneg (quotient_nonneg _ _ _) (scale_pos _).le
      intro x y he
      have h : x%3 = y%3 := he.of_dvd (dvd_pow_self _ (by omega))
      simp [e,quotient,h]
  | succ k ih =>
    cases n with
    | zero => simp [unseen_first,OnDigits]
    | succ i =>
      constructor
      · intro z
        rw [unseen_step]
        unfold oddPull
        split <;> linarith [(ih (i+1)).1 (2*z),(ih i).1 (oddParent z)]
      intro x y he
      rw [unseen_step,unseen_step,(ih (i+1)).2 (he.mul_left 2),(ih i).2.pull he]

end Collatz.InverseTree
