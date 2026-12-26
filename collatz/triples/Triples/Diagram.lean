module

public import Triples.Signed
import Mathlib.Tactic.Ring

/-!
# Consecutive blocks of an odd path (Sections 2 and 8)

The cumulative number of halvings provides a common horizontal
coordinate. Every block can start the count anew. Costs refer to
half-open time intervals, so adjacent blocks share no input.
-/

@[expose] public section
namespace Collatz.Triples

/-- A function viewed from time a. -/
def fromTime {α : Type} (x : ℕ → α) (a : ℕ) := fun i => x (a+i)

/-- Restricting and resetting the vertical alignment. -/
def offsets (s : ℕ → ℕ) (a : ℕ) := fun i => s (a+i)-s a

/-- The gap form of the aligned recurrence is useful when subtracting
the initial offset. -/
theorem Diagram.gap {x s : ℕ → ℕ} {T : ℕ} (p : Diagram x s T)
    (i : ℕ) (hi : i < T) : 3*x i+1 = 2^(s (i+1)-s i)*x (i+1) := by
  apply Nat.eq_of_mul_eq_mul_left (by positivity : 0 < (2 : ℕ)^(s i))
  rw [← Nat.mul_assoc _ (2^_),← pow_add,Nat.add_sub_of_le (p.rise i hi).le]
  have e := p.step i hi
  unfold aligned at e
  rw [e]
  ring

/-- Build an aligned diagram from exact local gap equations. -/
theorem diagram_of_gaps {x s : ℕ → ℕ} {T : ℕ}
    (odd : x 0%2 = 1)
    (gaps : ∀ i < T, x (i+1)%2 = 1 ∧ s i < s (i+1) ∧
      3*x i+1 = 2^(s (i+1)-s i)*x (i+1)) : Diagram x s T := by
  constructor
  · intro i hi
    cases i with
    | zero => exact odd
    | succ i => exact (gaps i hi).1
  · intro i j le hj
    induction j, le using Nat.le_induction with
    | base => exact le_rfl
    | succ j _ ih => exact (ih (by omega)).trans (gaps j hj).2.1.le
  · exact fun i hi => (gaps i hi).2.1
  · intro i hi
    obtain ⟨_,lt,eq⟩ := gaps i hi
    unfold aligned
    calc
      _ = 2^(s i)*(2^(s (i+1)-s i)*x (i+1)) := by
        rw [← Nat.mul_assoc,← pow_add,Nat.add_sub_of_le lt.le]
      _ = _ := by rw [← eq]; ring

/-- Every admissible segment supplies all the data used in the
local theorem. Choosing gaps does not add a hypothesis. -/
theorem Segment.diagram {x : ℕ → ℕ} {N : ℕ} (p : Segment x N) :
    ∃ s, Diagram x s N ∧ s 0 = 0 := by
  have pick : ∀ i < N, ∃ g, 0 < g ∧ 3*x i+1 = 2^g*x (i+1) :=
    fun i hi => (p.step i hi).2
  choose! g hg eq using pick
  let s := fun i => ∑ j ∈ Finset.range i, g j
  refine ⟨s,diagram_of_gaps p.odd ?_,by simp [s]⟩
  intro i hi
  have e : s (i+1) = s i + g i := Finset.sum_range_succ _ _
  rw [e,Nat.add_sub_cancel_left]
  exact ⟨(p.step i hi).1,by have := hg i hi; omega,eq i hi⟩

/-- Slice a block without assuming that it is itself an excursion. -/
theorem Diagram.slice {x s : ℕ → ℕ} {T : ℕ} (p : Diagram x s T)
    (a r : ℕ) (room : a+r ≤ T) : Diagram (fromTime x a) (offsets s a) r := by
  apply diagram_of_gaps (p.odd a (by omega))
  intro i hi
  have le := p.mono a (a+i) (by omega) (by omega)
  have lt := p.rise (a+i) (by omega)
  simp only [offsets,fromTime,← Nat.add_assoc]
  rw [show s (a+i+1)-s a-(s (a+i)-s a) = s (a+i+1)-s (a+i) by omega]
  exact ⟨p.odd _ (by omega),by omega,p.gap _ (by omega)⟩

/-- The time endpoint is excluded from both definitions of the first
summand. In the second summand it becomes the first input. -/
theorem cost_split (x : ℕ → ℕ) (K a r : ℕ) :
    cost x K (a+r) = cost x K a + cost (fromTime x a) K r := by
  induction r with
  | zero => simp [cost]
  | succ r ih =>
    rw [← Nat.add_assoc]
    simp only [cost,ih,fromTime,Nat.add_assoc]

end Collatz.Triples
