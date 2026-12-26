module

public import Triples.Neighbors
public import Triples.Regroup
import Mathlib.Tactic.Linarith

/-!
# Active chains of equal digits (Section 5)

A chain is kept at its current upper mark. Its history records widths
in chronological order. When it advances, the low cut moves up and
the upper mark stays put. The two width estimates ensure that the
lifetime used by the summation argument is valid and that in a strip
with no long runs all ages are bounded by the initial width.
-/

@[expose] public section
namespace Collatz.Triples

/-- Finite history at one upper cut. Each step removes one or two
positions. The lower estimate is used to bound the age. -/
structure History where
  cut : ℕ
  age : ℕ
  last : ℕ
  w : ℕ → ℕ
  current : w age = last
  bounds : ∀ i ≤ age, last + (age-i) ≤ w i ∧ w i ≤ last + 2*(age-i)

/-- The current row's entry in the age estimate. -/
def History.now (a : History) : Run := ⟨a.last, a.age⟩

/-- The entire chain as it would be counted if observation ended now. -/
def History.life (a : History) : Lifetime where
  n := a.age + 1
  g := a.last
  w := a.w
  sizes i hi := by have := (a.bounds i (by omega)).2; omega

/-- A new run begins with no incoming link. -/
def fresh (c g : ℕ) : History where
  cut := c
  age := 0
  last := g
  w := fun _ => g
  current := rfl
  bounds := by intro i hi; omega

/-- At birth the entire history is one run of width g. There is no contribution from
earlier ages. -/
theorem fresh_runs (c g : ℕ) : (fresh c g).life.runs = [⟨g,0⟩] := by
  simp [Lifetime.runs, History.life, fresh, List.ofFn_succ]

/-- Append one new width. The history before the new age stays intact. -/
def History.push (a : History) (g : ℕ) (step : g < a.last ∧ a.last ≤ g+2) :
    History where
  cut := a.cut
  age := a.age+1
  last := g
  w i := if i ≤ a.age then a.w i else g
  current := by simp
  bounds i hi := by
    split
    · rename_i h
      have := a.bounds i h
      omega
    · omega

/-- In the flattened list, updating a history appends exactly one
occurrence. Its age is the length of the previous history. -/
theorem History.push_runs (a : History) (g : ℕ) (step : g < a.last ∧ a.last ≤ g+2) :
    (a.push g step).life.runs = a.life.runs ++ [(a.push g step).now] := by
  simp only [Lifetime.runs, life, push, now]
  rw [List.ofFn_succ', List.concat_eq_append]
  congr 1
  · apply congrArg List.ofFn
    funext i
    simp [Nat.le_of_lt_succ i.isLt]
  · simp

/-- An active history at row t, restricted to cuts in [lo,hi]. -/
structure Active (x : ℕ → ℤ) (t lo hi : ℕ) (a : History) : Prop where
  start : lo + a.last ≤ a.cut
  stop : a.cut ≤ hi
  room : a.last ≤ a.cut
  adjacent : Neighbors (x t) (a.cut-a.last) a.cut
  links : Age x a.cut t a.age

/-- No chain can predate the first observed row. -/
theorem Age.le_time {x : ℕ → ℤ} {c t j : ℕ} (a : Age x c t j) : j ≤ t := by
  induction a with
  | start => omega
  | link => omega

/-- The upper mark identifies the destination. Existence follows from
the carry calculation. The start of the new interval moves towards it. -/
theorem Active.advance {x : ℕ → ℤ} {t lo hi : ℕ} {a : History} (live : Active x t lo hi a)
    (step : TripleStep (x t) (x (t+1))) (long : 3 ≤ a.last) :
    ∃ (g : ℕ) (shrink : g < a.last ∧ a.last ≤ g+2),
      Active x (t+1) lo hi (a.push g shrink) := by
  have pos := live.adjacent.left.1
  have room := live.room
  have run := live.adjacent.linked
  rw [show a.cut - (a.cut - a.last) = a.last by omega] at run
  obtain ⟨j, hj, next⟩ := run.advance step long
  have shrink : a.last-j < a.last ∧ a.last ≤ a.last-j+2 := by omega
  refine ⟨a.last-j, shrink, ?_⟩
  have adj := next.neighbors
  rw [show a.cut-a.last-1+j+1+(a.last-j) = a.cut by omega,
    show a.cut-a.last-1+j+1 = a.cut-(a.last-j) by omega] at adj
  have start := live.start
  exact ⟨by simp only [History.push]; omega, live.stop, by simp only [History.push]; omega,
    adj, Age.link live.links (by simp only [History.push]; omega) run long step⟩

end Collatz.Triples
