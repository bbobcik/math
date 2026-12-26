module

public import Triples.Lower
import Mathlib.Tactic.Linarith

/-!
# Entry to the signed path in a wide window (Section 7)

A sliding interval of 2m steps costs at most K/8 divisions somewhere
near the beginning. We state a finite version with E fixing the
allowed initial loss. Only the coarse division budget is needed.
-/

@[expose] public section
namespace Collatz.Triples
open Finset

/-- Monotonicity in the number of observed inputs on a fixed path. -/
theorem cost_time (x : ℕ → ℕ) (K : ℕ) {i j : ℕ} (le : i ≤ j) :
    cost x K i ≤ cost x K j := by
  induction j, le using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih => rw [cost]; omega

/-- The measured cost of a subinterval cannot exceed the total. -/
theorem cost_block (x : ℕ → ℕ) (K a r N : ℕ) (le : a+r ≤ N) :
    cost (fromTime x a) K r ≤ cost x K N := by
  have := cost_time x K le
  rw [cost_split] at this
  omega

/-- Expenses in all sliding intervals bound the waiting time.
We allow a real loss of at most 3N/E rows, in integer form. -/
theorem early_entry {x s : ℕ → ℕ} {N K m E : ℕ} (p : Diagram x s N)
    (divs : s N ≤ 2*N) (ep : 0 < E) (mp : 0 < m) (time : 8*E*m ≤ N)
    (wide : 64*E*m ≤ K) :
    ∃ a, 2*m ≤ a ∧ a < N ∧ E*a ≤ 3*N ∧ s a-s (a-2*m) ≤ K/8 := by
  let I := (range (N-2*m)).filter (fun i => K/8 < s (i+2*m)-s i)
  have spent : I.card*(K/8+1) ≤ 2*m*s N :=
    expensive p.mono (filter_subset _ _) (fun i hi => (mem_filter.mp hi).2)
  have room : 8*E*m ≤ K/8+1 := by rw [show 64*E*m = 8*(8*E*m) by ring] at wide; omega
  have low := Nat.mul_le_mul_left I.card room
  have high := Nat.mul_le_mul_left (2*m) divs
  have few : 2*(E*I.card) ≤ N := by
    apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < 4*m)
    linarith only [low,spent,high]
  have short : E*(I.card+2*m) < E*N := by
    have le : 1*N ≤ E*N := Nat.mul_le_mul_right _ ep
    have positive : 0 < E*m := Nat.mul_pos ep mp
    linarith only [few,time,le,positive]
  have fit : I.card+2*m < N := Nat.lt_of_mul_lt_mul_left short
  have miss : ¬ range (I.card+1) ⊆ I := by
    intro h
    have := card_le_card h
    rw [card_range] at this
    omega
  obtain ⟨i,hi,out⟩ := not_subset.mp miss
  have lt := mem_range.mp hi
  refine ⟨i+2*m,by omega,by omega,?_,?_⟩
  · have := Nat.mul_le_mul_left E (Nat.le_of_lt_succ lt)
    linarith
  · rw [Nat.add_sub_cancel]
    exact le_of_not_gt (fun h => out (mem_filter.mpr ⟨mem_range.mpr (by omega),h⟩))

end Collatz.Triples
