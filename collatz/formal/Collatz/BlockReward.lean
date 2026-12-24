module

public import Collatz.PlanReader
import Mathlib.Tactic.Linarith

/-!
# Rewards at completed block boundaries

Count one reward per completed block, at its terminal unit.
Starting inside a plan changes the time of the first payment but
there are still exactly t payments in m*t gap steps.
-/

@[expose] public section
noncomputable section
namespace Collatz.InverseTree.Rule
open FiniteMean StationaryWords Finset
variable {m K : ℕ} (R : Rule m K)

/-- Transition between block boundaries. -/
def jump (g : Root → ℝ) (x : Root) := R.draw (fun s => g s.stop) x

/-- A full menu jump averages the observable over a probability distribution of endpoints.
-/
theorem jump_prob (x : Root) : Prob (fun g => R.jump g x) := by
  have h := R.draw_prob x
  exact ⟨h.const, fun hf hg le => h.mono (hf.comp _) (hg.comp _) (fun w => le _),
    fun hf hg => h.add (hf.comp _) (hg.comp _), fun c _ hf => h.scale c (hf.comp _)⟩

/-- Total expected reward from t blocks, including the initial state. -/
def earn (g : Root → ℝ) : ℕ → Root → ℝ
  | 0, _ => 0
  | t + 1, x => g x + R.jump (earn g t) x

/-- Accumulating rewards over finitely many jumps still gives a finite range of totals. -/
theorem simple_earn {g : Root → ℝ} (hg : Simple g) (t : ℕ) : Simple (R.earn g t) := by
  induction t with
  | zero => exact constant 0
  | succ t ih => exact hg.add (R.simple_draw (ih.comp Plan.stop))

/-- Pay the endpoint reward once, when the final pending gap is read. -/
def pay (g : Root → ℝ) (s : Plan m K) := if s.todo.length = 1 then g s.stop else 0

/-- The payment can only be zero or a value already taken by the reward. -/
theorem simple_pay {g : Root → ℝ} (hg : Simple g) : Simple (pay (m := m) (K := K) g) := by
  unfold pay
  simpa only [ite_mul, one_mul, zero_mul] using
    (indicator (fun s : Plan m K => s.todo.length = 1)).mul (hg.comp Plan.stop)

/-- Expected cumulative payment during the next n individual gaps. -/
def total (g : Root → ℝ) (n : ℕ) (s : Plan m K) :=
  ∑ i ∈ range n, R.reader.act^[i] (pay g) s

variable {g : Root → ℝ}

/-- Separate the current payment from the expected reward after one transition. -/
theorem one_more (hg : Simple g) (n : ℕ) (s : Plan m K) :
    R.total g (n + 1) s = pay g s + R.step (R.total g n) s := by
  unfold total
  rw [sum_range_succ', add_comm]
  congr 1
  simp only [Function.iterate_succ_apply']
  exact ((R.reader.prob s).sum _ (R.reader.finite_iterate (simple_pay hg))).symm

/-- A horizon ending before completion of the current plan earns nothing. -/
theorem before (hg : Simple g) (n : ℕ) (s : Plan m K) (lt : n < s.todo.length) :
    R.total g n s = 0 := by
  induction n generalizing s with
  | zero => simp [total]
  | succ n ih =>
    have ne : s.todo.length ≠ 1 := by omega
    rw [R.one_more hg, pay, step, ite_eq_right ne, ite_eq_right ne, zero_add]
    exact ih _ (by rw [(s.tail_eq ne).1, List.length_tail]; omega)

/-- At completion, collect the endpoint reward and draw the next plan there. -/
theorem complete (hg : Simple g) (n : ℕ) (s : Plan m K) :
    R.total g (n + s.todo.length) s = g s.stop + R.draw (R.total g n) s.stop := by
  by_cases h : s.todo.length = 1
  · rw [h, R.one_more hg, pay, step, ite_eq_left h, ite_eq_left h]
  have t := s.tail_eq h
  have len : s.todo.length = s.follow.todo.length + 1 := by
    rw [t.1, List.length_tail]; have := s.positive; omega
  rw [len, ← Nat.add_assoc, R.one_more hg, pay, step, ite_eq_right h, ite_eq_right h,
    zero_add, complete hg n s.follow, t.2.1]
termination_by s.todo.length
decreasing_by omega

/-- Starting with a fresh draw, the extra k gaps cannot complete another block. -/
theorem fresh (hg : Simple g) (t k : ℕ) (hk : k < m) (x : Root) :
    R.draw (R.total g (m * t + k)) x = R.jump (R.earn g t) x := by
  induction t generalizing x with
  | zero =>
    have zero : ∀ w, R.total g (m * 0 + k) (R.start x w) = 0 := fun w =>
      R.before hg _ _ (by simpa [R.length_start] using hk)
    simp only [draw, uniform, zero, jump, earn]
  | succ t ih =>
    unfold jump draw uniform
    congr 1
    apply sum_congr rfl
    intro w _
    have eq : m * (t + 1) + k = m * t + k + (R.start x w).todo.length := by
      rw [R.length_start, Nat.mul_succ]; omega
    dsimp only
    rw [eq, R.complete hg, ih, earn]

/-- Every m consecutive gaps pay exactly once, even when starting midway through a plan. -/
theorem blocks (hg : Simple g) (t : ℕ) (s : Plan m K) :
    R.total g (m * t) s = R.earn g t s.stop := by
  cases t with
  | zero => simp [total, earn]
  | succ t =>
    have a := s.positive
    have b := s.length
    rw [show m * (t + 1) = m * t + (m - s.todo.length) + s.todo.length by rw [Nat.mul_succ]; omega,
      R.complete hg, R.fresh hg _ _ (by omega), earn]

end Collatz.InverseTree.Rule
