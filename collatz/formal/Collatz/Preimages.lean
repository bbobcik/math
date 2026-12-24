module

public import Collatz.InverseTree
public import Mathlib.Data.Finset.Card

/-!
# Counting distinct forward preimages

Relate the path count to distinct integer inputs of the forward map.
The depth is fixed. No set of previously visited labels is carried along.
-/

@[expose] public section
namespace Collatz.InverseTree

/-- All surviving starting labels with image z after exactly k ticks. -/
def inputs : ℕ → ℕ → Finset ℕ
  | 0, z => {z}
  | k + 1, z => inputs k (2 * z) ∪ if legal z then inputs k (oddParent z) else ∅

/-- An admissible starting label stays admissible throughout its forward orbit. -/
theorem unit_iterate (k x : ℕ) (hx : x % 3 ≠ 0) : tick^[k] x % 3 ≠ 0 := by
  induction k with
  | zero => exact hx
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    generalize tick^[k] x = y at *
    unfold tick
    split <;> omega

/-- Membership uses only the starting residue and the forward endpoint. -/
theorem mem_inputs {k z x : ℕ} (hz : z % 3 ≠ 0) :
    x ∈ inputs k z ↔ x % 3 ≠ 0 ∧ tick^[k] x = z := by
  induction k generalizing z with
  | zero => simp [inputs]; rintro rfl; exact hz
  | succ k ih =>
    rw [inputs, Finset.mem_union, ih (by omega), Function.iterate_succ_apply']
    have step : (x % 3 ≠ 0 ∧ tick (tick^[k] x) = z) ↔
        x % 3 ≠ 0 ∧ (tick^[k] x = 2 * z ∨ legal z ∧ tick^[k] x = oddParent z) := by
      exact and_congr_right fun hx => by
        rw [← predecessors hz, and_iff_right (unit_iterate k x hx)]
    rw [step]
    by_cases h : legal z
    · rw [ite_eq_left h, ih h.2]
      tauto
    · simp [h]

/-- The two subtrees cannot share a leaf at equal depth. Its forward
image at the preceding depth would have to be both parents. -/
theorem card_inputs (k z : ℕ) (hz : z % 3 ≠ 0) :
    (inputs k z).card = leaves k z := by
  induction k generalizing z with
  | zero => simp [inputs, leaves]
  | succ k ih =>
    have hd : (2 * z) % 3 ≠ 0 := by omega
    rw [inputs, leaves]
    by_cases h : legal z
    · have dis : Disjoint (inputs k (2 * z)) (inputs k (oddParent z)) := by
        apply Finset.disjoint_left.mpr
        intro x he ho
        have eq := ((mem_inputs hd).mp he).2.symm.trans ((mem_inputs h.2).mp ho).2
        unfold oddParent at eq
        omega
      rw [ite_eq_left h, ite_eq_left h, Finset.card_union_of_disjoint dis, ih _ hd, ih _ h.2]
    · simp [h, ih _ hd]

-- The root 1 is itself one of the two depth-two inputs.
example : inputs 2 1 = {4, 1} := by decide

end Collatz.InverseTree
