module

public import Collatz.WordSplit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Realizing gap counts by distinct words

Realize the recursion gaps k m z as a finite family of distinct
m-gap words. Every word has the required initial m trits and costs at most
k ticks. The lower argument in LegalWords adds one trit to characterize pruning.
-/

@[expose] public section
noncomputable section
namespace Collatz.InverseTree
open StationaryWords GapBias Finset

/-- Prepending a gap translates the required residue. Only divisibility
of the next numerator is needed for the trit formula. -/
theorem first_gap {m g z y : ℕ} (w : Word m) (step : 2 ^ (g + 1) * z = 1 + 3 * y)
    (tail : (y : ZMod (3 ^ m)) = digits m w) :
    (z : ZMod (3 ^ (m + 1))) = digits (m + 1) (g, w) := by
  apply (digits_spec _ _ _).mpr
  have t := (digits_spec _ _ _).mp tail
  simp only [Word.list, List.reverse_cons, cost_append, bias_append]
  simp only [List.length_nil, List.length_singleton, cost, bias, pow_zero, mul_zero, zero_add,
      add_zero, mul_one, pow_one]
  rw [pow_add 2, mul_assoc, step, mul_add, mul_one, mul_left_comm _ 3, pow_succ' 3]
  exact (t.mul_left' 3).add_left _

/-- One additional doubling increments the first gap, preserving all
subsequent odd positions relative to that gap. -/
theorem more_time {m z : ℕ} (u : Word (m + 1))
    (h : (↑(2 * z) : ZMod (3 ^ (m + 1))) = digits (m + 1) u) :
    (z : ZMod (3 ^ (m + 1))) = digits (m + 1) (u.1 + 1, u.2) := by
  apply (digits_spec _ _ _).mpr
  have t := (digits_spec _ _ _).mp h
  simp only [Word.list, List.reverse_cons, cost_append, bias_append, List.length_singleton,
    cost, bias, mul_zero, zero_add, add_zero, pow_one] at t ⊢
  rw [← Nat.add_assoc _ (u.1 + 1) 1, pow_succ 2, mul_assoc]
  exact t

/-- The properties used by the transfer are weaker than characterizing
all legal lists. Equality of cardinalities still prevents double counting. -/
def Family (k m z : ℕ) (s : Finset (Word m)) : Prop :=
  s.card = gaps k m z ∧ ∀ u ∈ s, Word.ticks m u ≤ k ∧ (z : ZMod (3 ^ m)) = digits m u

/-- Build the family by its first inverse tick. In the zero-gap case
there is one empty word, even when there is time left to spend. -/
theorem family (k m z : ℕ) : ∃ s, Family k m z s := by
  classical
  induction k generalizing m z with
  | zero =>
    cases m with
    | zero =>
      refine ⟨{(() : Word 0)}, by rw [gaps]; rfl, ?_⟩
      intro u _
      exact ⟨by simp [Word.ticks], (digits_spec _ _ _).mpr (by unfold Nat.ModEq; rw [pow_zero,
          Nat.mod_one, Nat.mod_one])⟩
    | succ m => exact ⟨∅, by simp [gaps], by simp⟩
  | succ k ih =>
    cases m with
    | zero =>
      refine ⟨{(() : Word 0)}, by rw [gaps]; rfl, ?_⟩
      intro u _
      exact ⟨by rw [Word.ticks]; exact Nat.cast_nonneg _,
          (digits_spec _ _ _).mpr (by unfold Nat.ModEq; rw [pow_zero, Nat.mod_one, Nat.mod_one])⟩
    | succ m =>
      obtain ⟨s, card, ok⟩ := ih (m + 1) (2 * z)
      let inc : Word (m + 1) ↪ Word (m + 1) :=
        ⟨fun u => (u.1 + 1, u.2), by
          intro u v e
          have h₁ := congrArg Prod.fst e
          have h₂ := congrArg Prod.snd e
          exact Prod.ext (Nat.succ.inj h₁) h₂⟩
      have even : ∀ u ∈ s.map inc, Word.ticks (m + 1) u ≤ (↑(k + 1 : ℕ) : ℝ) ∧
          (z : ZMod (3 ^ (m + 1))) = digits (m + 1) u := by
        intro u hu
        obtain ⟨v, hv, rfl⟩ := mem_map.mp hu
        obtain ⟨t, d⟩ := ok v hv
        refine ⟨?_, more_time v d⟩
        rw [Word.ticks] at t ⊢
        change ((↑(v.1 + 1 : ℕ) : ℝ) + 1) + Word.ticks m v.2 ≤ _
        push_cast
        linarith
      by_cases h : legal z
      · obtain ⟨r, num, good⟩ := ih m (oddParent z)
        let odd : Word m ↪ Word (m + 1) :=
          ⟨fun u => (0, u), fun _ _ e => congrArg Prod.snd e⟩
        -- A leading zero records an immediate odd step. Doubling makes that entry positive.
        have dis : Disjoint (s.map inc) (r.map odd) := by
          apply disjoint_left.mpr
          intro u hu hv
          obtain ⟨v, _, rfl⟩ := mem_map.mp hu
          obtain ⟨w, _, e⟩ := mem_map.mp hv
          exact Nat.succ_ne_zero v.1 (congrArg Prod.fst e.symm)
        refine ⟨s.map inc ∪ r.map odd, ?_, ?_⟩
        · rw [card_union_of_disjoint dis, card_map, card_map, card, num, gaps, ite_eq_left h]
        intro u hu
        rcases mem_union.mp hu with left | right
        · exact even u left
        obtain ⟨w, hw, rfl⟩ := mem_map.mp right
        obtain ⟨t, d⟩ := good w hw
        -- Legality recovers the exact integer equation hidden by natural division.
        have step : 2 ^ (0 + 1) * z = 1 + 3 * oddParent z := by
          have a := h.1
          unfold oddParent
          omega
        refine ⟨?_, first_gap w step d⟩
        change ((↑(0 : ℕ) : ℝ) + 1) + Word.ticks m w ≤ _
        push_cast
        linarith
      · exact ⟨s.map inc, by rw [card_map, card, gaps, ite_eq_right h]; simp only [Nat.add_zero],
          even⟩

end Collatz.InverseTree
