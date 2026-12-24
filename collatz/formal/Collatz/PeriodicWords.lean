module

public import Collatz.StationaryPressure
import Mathlib.Tactic.Linarith

/-!
# Stationary laws from periodic words

A finite ensemble of circular words gives an exactly stationary
law by choosing a uniform phase. Each state includes the chosen word
and its current position. Only invariance under a permutation is needed.
-/

@[expose] public section
noncomputable section
namespace StationaryWords
open Finset

variable {X : Type*} (T : Equiv.Perm X) (label : X → ℕ)

/-- Record consecutive labels, starting at the present state. -/
def read : ℕ → X → List ℕ
  | 0, _ => []
  | n + 1, x => label x :: read n (T x)

/-- Expose the next symbol at the far end of a word. -/
theorem read_next (n : ℕ) (x : X) :
    read T label (n + 1) x = read T label n x ++ [label (T^[n] x)] := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [read, ih, read, Function.iterate_succ_apply, List.cons_append]

variable [Fintype X] (w : X → ℝ)

/-- Probability of the cylinder specified by a word. Repeated labels
at distinct states contribute separate masses. -/
def periodic (u : List ℕ) : ℝ :=
  ∑ x, if read T label u.length x = u then w x else 0

/-- Left refinements shift the phase before reading the shorter word. -/
theorem left_sum (inv : ∀ x, w (T x) = w x) (u : List ℕ) :
    HasSum (fun i => periodic T label w (i :: u)) (periodic T label w u) := by
  unfold periodic
  rw [← Equiv.sum_comp T (fun x => if read T label u.length x = u then w x else 0)]
  apply hasSum_sum
  intro x _
  rw [inv]
  apply (hasSum_ite_eq (label x) (if read T label u.length (T x) = u then w x else 0)).congr_fun
  intro i
  simp only [List.length_cons, read, List.cons.injEq]
  by_cases h : i = label x
  · simp [h]
  · simp [h, Ne.symm h]

/-- Right refinements leave the starting position unchanged. -/
theorem right_sum (u : List ℕ) :
    HasSum (fun i => periodic T label w (u ++ [i])) (periodic T label w u) := by
  unfold periodic
  apply hasSum_sum
  intro x _
  apply (hasSum_ite_eq (label (T^[u.length] x))
    (if read T label u.length x = u then w x else 0)).congr_fun
  intro i
  simp only [List.length_append, List.length_singleton, read_next]
  simp only [← List.reverse_inj (ys := u ++ [i])]
  simp only [List.reverse_append, List.reverse_singleton, List.cons_append, List.nil_append,
      List.cons.injEq, List.reverse_inj]
  by_cases h : i = label (T^[u.length] x)
  · simp [h]
  · simp [h, Ne.symm h]

/-- The probability and consistency axioms hold before taking a limit. -/
theorem stationary_periodic (pos : ∀ x, 0 ≤ w x) (mass : ∑ x, w x = 1)
    (inv : ∀ x, w (T x) = w x) : Stationary (periodic T label w) := by
  refine ⟨by simp [periodic, read, mass], ?_, fun u =>
    ⟨left_sum T label w inv u, right_sum T label w u⟩⟩
  intro u
  constructor
  · exact sum_nonneg fun x _ => by split <;> simp [pos]
  · apply le_trans _ mass.le
    exact sum_le_sum fun x _ => by split <;> simp [pos]

/-- The expected cost is just the average cost of the observed symbol.
No extra budget is spent crossing the join in a circular word. -/
theorem bounded_periodic (pos : ∀ x, 0 ≤ w x) (mass : ∑ x, w x = 1)
    (inv : ∀ x, w (T x) = w x) {A : ℝ}
    (avg : ∑ x, w x * ((label x : ℝ) + 1) ≤ A) : Bounded A (periodic T label w) := by
  have law := stationary_periodic T label w pos mass inv
  refine ⟨law, fun i => law.2.1 [i], ?_⟩
  intro s
  apply le_trans _ avg
  simp only [periodic, List.length_singleton, read, List.cons.injEq, and_true, sum_mul,
    ite_mul, zero_mul]
  rw [sum_comm]
  apply sum_le_sum
  intro x _
  rw [sum_ite_eq]
  split
  · exact le_rfl
  · exact mul_nonneg (pos x) (by linarith [Nat.cast_nonneg (α := ℝ) (label x)])

end StationaryWords
