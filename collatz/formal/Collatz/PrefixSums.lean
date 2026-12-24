module

public import Collatz.StationaryWords
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Cylinder sums on a finite alphabet

Finite alphabet cylinder sums. A bounded stationary process on
natural symbols has exact finite marginal identities on this tree.
-/

@[expose] public section
noncomputable section
namespace StationaryWords
open Finset
variable (B : ℕ)

/-- Words of a given length using symbols less than B. -/
def alphabet : ℕ → Finset (List ℕ)
  | 0 => {[]}
  | n + 1 => (range B).biUnion fun i => (alphabet n).image (List.cons i)

/-- Membership checks both the prescribed length and the bound on each gap index. -/
theorem mem_alphabet (n : ℕ) (w : List ℕ) :
    w ∈ alphabet B n ↔ w.length = n ∧ ∀ i ∈ w, i < B := by
  induction n generalizing w with
  | zero => simp [alphabet]; grind
  | succ n ih =>
    cases w with
    | nil => simp [alphabet]
    | cons i w => simp [alphabet, ih]; grind

/-- Enumerate nonempty words by their first letter and the remaining suffix. -/
theorem alphabet_sum (n : ℕ) (f : List ℕ → ℝ) :
    ∑ w ∈ alphabet B (n + 1), f w = ∑ i ∈ range B, ∑ w ∈ alphabet B n, f (i :: w) := by
  rw [alphabet, sum_biUnion]
  · exact sum_congr rfl fun i _ => sum_image (by intro a _ b _ e; exact (List.cons.inj e).2)
  intro i _ j _ ne
  exact disjoint_left.mpr fun w hi hj => by
    obtain ⟨u, _, rfl⟩ := mem_image.mp hi
    obtain ⟨v, _, eq⟩ := mem_image.mp hj
    exact ne (List.cons.inj eq.symm).1

/-- Split the finite sum at a fixed position, counting each concatenation once. -/
theorem alphabet_append (n k : ℕ) (f : List ℕ → ℝ) :
    ∑ w ∈ alphabet B (n + k), f w =
      ∑ u ∈ alphabet B n, ∑ v ∈ alphabet B k, f (u ++ v) := by
  induction n generalizing f with
  | zero => simp [alphabet]
  | succ n ih =>
    rw [Nat.succ_add, alphabet_sum, alphabet_sum B n]
    exact sum_congr rfl fun i _ => ih (fun w => f (i :: w))

/-- Enumerate extensions by the last letter for right marginal calculations. -/
theorem alphabet_last (n : ℕ) (f : List ℕ → ℝ) :
    ∑ w ∈ alphabet B (n + 1), f w =
      ∑ u ∈ alphabet B n, ∑ i ∈ range B, f (u ++ [i]) := by
  rw [alphabet_append]
  exact sum_congr rfl fun u _ => by
    rw [alphabet_sum B 0 (fun w => f (u ++ w))]
    simp [alphabet]

/-- The extra support condition localizes every infinite marginal sum. -/
structure Restricted (p : Law) : Prop where
  /-- Consistency in both directions under shift. -/
  law : Stationary p
  /-- A letter at or above the alphabet bound rules out the entire word. -/
  cut (w : List ℕ) (i : ℕ) : i ∈ w → B ≤ i → p w = 0

variable {B} {p : Law}
namespace Restricted

/-- Stationarity permits summing away one preceding letter within the bounded alphabet. -/
theorem left (h : Restricted B p) (w : List ℕ) :
    ∑ i ∈ range B, p (i :: w) = p w := by
  exact (hasSum_sum_of_ne_finset_zero (s := range B) (f := fun i => p (i :: w))
    (fun i hi => h.cut _ i (by simp) (by simpa using hi))).unique (h.law.2.2 w).1

/-- Consistency permits summing away one following letter within the bounded alphabet. -/
theorem right (h : Restricted B p) (w : List ℕ) :
    ∑ i ∈ range B, p (w ++ [i]) = p w := by
  exact (hasSum_sum_of_ne_finset_zero (s := range B) (f := fun i => p (w ++ [i]))
    (fun i hi => h.cut _ i (by simp) (by simpa using hi))).unique (h.law.2.2 w).2

/-- An arbitrary unobserved past of length n leaves the given word probability unchanged. -/
theorem before (h : Restricted B p) (n : ℕ) (w : List ℕ) :
    ∑ u ∈ alphabet B n, p (u ++ w) = p w := by
  induction n with
  | zero => simp [alphabet]
  | succ n ih =>
    rw [alphabet_sum, sum_comm]
    simpa only [List.cons_append, h.left] using ih

/-- An arbitrary unobserved future of length n leaves the given word probability unchanged.
-/
theorem after (h : Restricted B p) (n : ℕ) (w : List ℕ) :
    ∑ u ∈ alphabet B n, p (w ++ u) = p w := by
  induction n with
  | zero => simp [alphabet]
  | succ n ih =>
    rw [alphabet_last]
    simp only [← List.append_assoc, h.right, ih]

/-- The bounded alphabet captures the entire probability at each length. -/
theorem total (h : Restricted B p) (n : ℕ) : ∑ u ∈ alphabet B n, p u = 1 := by
  simpa [h.law.1] using h.before n []

end Restricted
end StationaryWords
