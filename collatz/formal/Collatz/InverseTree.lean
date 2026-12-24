module

public import Collatz.Tick
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Pruning and counting inverse paths

Pruned inverse trees. Depth counts individual ticks, even on a return to 1.
The root is assumed prime to three. Every recursive call preserves that condition.
A gap ends at an odd predecessor and includes all doubles since the previous gap.
-/

@[expose] public section
namespace Collatz.InverseTree

/-- Candidate for the odd predecessor. Only use it when the branch is legal. -/
def oddParent (z : ℕ) := (2 * z - 1) / 3

/-- Multiples of three are pruned even when the division is exact. -/
def legal (z : ℕ) : Prop := z % 3 = 2 ∧ oddParent z % 3 ≠ 0

/-- Compute legality from the residue and the candidate predecessor. -/
instance (z : ℕ) : Decidable (legal z) := by unfold legal; infer_instance

/-- The two branches describe exactly the surviving preimages of a unit.
Their parities separate them even when a label recurs at another depth. -/
theorem predecessors {z x : ℕ} (hz : z % 3 ≠ 0) :
    (x % 3 ≠ 0 ∧ tick x = z) ↔ x = 2 * z ∨ (legal z ∧ x = oddParent z) := by
  unfold tick legal oddParent
  split <;> omega

/-- Count all histories at exactly k ticks. The empty history counts once. -/
def leaves : ℕ → ℕ → ℕ
  | 0, _ => 1
  | k + 1, z => leaves k (2 * z) + if legal z then leaves k (oddParent z) else 0

/-- The path consisting solely of doubles is always present. -/
theorem positive (k z : ℕ) : 0 < leaves k z := by
  induction k generalizing z with
  | zero => exact Nat.zero_lt_one
  | succ k ih =>
    rw [leaves]
    exact Nat.add_pos_left (ih (2 * z)) _

/-- Count lists of m completed gaps costing at most k ticks from z.
After the last gap, unused time has a unique filling by doubles. -/
def gaps : ℕ → ℕ → ℕ → ℕ
  | _, 0, _ => 1
  | 0, _ + 1, _ => 0
  | k + 1, m + 1, z => gaps k (m + 1) (2 * z) + if legal z then gaps k m (oddParent z) else 0

/-- Each gap requires at least one tick. -/
theorem overBudget {k m : ℕ} (h : k < m) (z : ℕ) : gaps k m z = 0 := by
  induction k generalizing m z with
  | zero => cases m with
    | zero => omega
    | succ => rfl
  | succ k ih =>
    cases m with
    | zero => omega
    | succ m => simp [gaps, ih (m := m + 1) (by omega), ih (m := m) (by omega)]

/-- Partition leaves by their number of odd steps. Split off the zero-gap term,
then shift the gap index only on the odd branch. -/
theorem depth (k z : ℕ) : leaves k z = ∑ m ∈ Finset.range (k + 1), gaps k m z := by
  induction k generalizing z with
  | zero => simp [leaves, gaps]
  | succ k ih =>
    rw [leaves, ih, ih, Finset.sum_range_succ' (gaps (k + 1) · z)]
    simp only [gaps, Finset.sum_add_distrib]
    have even : (∑ m ∈ Finset.range (k + 1), gaps k (m + 1) (2 * z)) + 1 =
        ∑ m ∈ Finset.range (k + 1), gaps k m (2 * z) := by
      have h := Finset.sum_range_succ' (gaps k · (2 * z)) (k + 1)
      rw [Finset.sum_range_succ, overBudget (Nat.lt_succ_self k), Nat.add_zero] at h
      simpa only [gaps] using h.symm
    by_cases h : legal z <;> simp [h] <;> omega

-- At 5 the candidate 3 is pruned. From 1 the return via 2 is counted.
example : leaves 1 5 = 1 := by decide
example : leaves 2 1 = 2 := by decide
example : gaps 2 1 1 = 1 := by decide

/-- Extra time can always be spent doubling. Preserve the first tick
of every nonempty list and apply the same argument to the remainder. -/
theorem budgetMono {k l : ℕ} (h : k ≤ l) (m z : ℕ) (hz : z % 3 ≠ 0) :
    gaps k m z ≤ gaps l m z := by
  induction k generalizing m l z with
  | zero => cases m <;> simp [gaps]
  | succ k ih =>
    cases l with
    | zero => omega
    | succ l =>
      cases m with
      | zero => simp [gaps]
      | succ m =>
        rw [gaps, gaps]
        apply Nat.add_le_add (ih (by omega) _ _ (by omega))
        split
        · next a => exact ih (by omega) _ _ a.2
        · exact le_rfl

/-- Concatenate lists. The first list ends on its last odd step, so
unused time is available to the second list. The split after m odd
steps is unambiguous. Induction follows the first list one tick at a time. -/
theorem appendLower {l r B : ℕ} (h : ∀ y : ℕ, y % 3 ≠ 0 → B ≤ gaps l r y)
    (k m z : ℕ) (hz : z % 3 ≠ 0) :
    gaps k m z * B ≤ gaps (k + l) (m + r) z := by
  induction k generalizing m z with
  | zero =>
    cases m with
    | zero => simpa [gaps] using h z hz
    | succ => simp [gaps]
  | succ k ih =>
    cases m with
    | zero =>
      rw [gaps, one_mul, Nat.zero_add]
      exact (h z hz).trans (budgetMono (by omega) _ _ hz)
    | succ m =>
      rw [gaps, Nat.succ_add k, Nat.succ_add m, gaps, Nat.add_mul]
      apply Nat.add_le_add
      · simpa only [Nat.succ_add] using ih (m + 1) (2 * z) (by omega)
      · split
        · next a => exact ih m _ a.2
        · simp

/-- Among the first four opportunities, at least one odd branch survives.
The branch tests depend only on the residue modulo nine. -/
theorem shortGap (z : ℕ) (hz : z % 3 ≠ 0) : 1 ≤ gaps 4 1 z := by
  have h : legal z ∨ legal (2 * z) ∨ legal (2 * (2 * z)) ∨ legal (2 * (2 * (2 * z))) := by
    unfold legal oddParent
    have : z % 9 = 1 ∨ z % 9 = 2 ∨ z % 9 = 4 ∨ z % 9 = 5 ∨ z % 9 = 7 ∨ z % 9 = 8 := by omega
    rcases this with h | h | h | h | h | h <;> omega
  simp only [gaps]
  split_ifs <;> first | omega | tauto

/-- Append r more gaps with at most four ticks each. Different prefixes
remain distinct, so the count cannot decrease. -/
theorem extend (k m r z : ℕ) (hz : z % 3 ≠ 0) :
    gaps k m z ≤ gaps (k + 4 * r) (m + r) z := by
  induction r with
  | zero => simp
  | succ r ih =>
    apply ih.trans
    simpa [Nat.mul_succ, Nat.add_assoc] using
      appendLower shortGap (k + 4 * r) (m + r) z hz

end Collatz.InverseTree
