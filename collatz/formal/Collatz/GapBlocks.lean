module

public import Collatz.Residues
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Repeating a finite lower bound

A finite certificate at a single gap length gives an asymptotic
lower estimate. Only a family of certificates with shrinking errors could
establish the full rate.
-/

@[expose] public section
namespace Collatz.InverseTree

/-- Test the block on one representative of each unit residue, then
iterate it s times. The final state of one block is the next root. -/
theorem repeatLower {l r B : ℕ}
    (h : ∀ y < 3 ^ (r + 1), y % 3 ≠ 0 → B ≤ gaps l r y)
    (s z : ℕ) (hz : z % 3 ≠ 0) :
    B ^ s ≤ gaps (l * s) (r * s) z := by
  -- Reduce each new root separately. The same finite table works after every block.
  have full (y : ℕ) (hy : y % 3 ≠ 0) : B ≤ gaps l r y := by
    have eq : y ≡ y % 3 ^ (r + 1) [MOD 3 ^ (r + 1)] := by
      unfold Nat.ModEq
      rw [Nat.mod_mod]
    rw [gaps_congr eq]
    apply h _ (Nat.mod_lt _ (Nat.pow_pos (by decide)))
    rw [pow_succ'] at eq ⊢
    exact fun he => hy (Eq.trans (eq.of_mul_right _) he)
  induction s with
  | zero => simp [gaps]
  | succ s ih =>
    rw [pow_succ, Nat.mul_succ, Nat.mul_succ]
    exact (Nat.mul_le_mul_right B ih).trans (appendLower full _ _ _ hz)

set_option maxHeartbeats 1000000 in
/-- A small unconditional instance at mean four. The finite check has
81 residues, of which 54 are units. Each block gives at least four choices. -/
theorem fourChoices (s z : ℕ) (hz : z % 3 ≠ 0) : 4 ^ s ≤ gaps (12 * s) (3 * s) z := by
  apply repeatLower _ s z hz
  decide +kernel

/-- Different completed lists give distinct leaves after padding.
This is only a coarse lower bound on the growth rate. -/
theorem leavesLower (k z : ℕ) (hz : z % 3 ≠ 0) : 4 ^ (k / 12) ≤ leaves k z := by
  have fit := Nat.mul_div_le k 12
  rw [depth]
  apply ((fourChoices (k / 12) z hz).trans (budgetMono fit _ _ hz)).trans
  exact Finset.single_le_sum (f := fun m => gaps k m z) (fun _ _ => Nat.zero_le _)
    (Finset.mem_range.mpr (by omega))

end Collatz.InverseTree
