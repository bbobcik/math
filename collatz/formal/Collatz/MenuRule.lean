module

public import Collatz.GapPath
public import Collatz.ReaderPressure
import Mathlib.Tactic.Linarith

/-!
# Uniform choices from finite sets of legal words

A finite rule chooses uniformly among legal words. Between
draws the state retains the unconsumed list and its final root.
-/

@[expose] public section
noncomputable section
namespace FiniteMean
open Finset
variable {X Y : Type}

/-- Finite case distinctions between simple tests are simple. -/
theorem pieces {i : X → Y} (hi : (Set.range i).Finite)
    {g : Y → X → ℝ} (h : ∀ y, Simple (g y)) : Simple (fun x => g (i x) x) := by
  apply (hi.biUnion (t := fun y => Set.range (g y)) (fun y _ => h y)).subset
  rintro _ ⟨x, rfl⟩
  exact Set.mem_biUnion (Set.mem_range_self x) (Set.mem_range_self x)

/-- Arithmetic mean over a finite set. -/
def uniform (s : Finset X) : Mean X := fun f => (∑ x ∈ s, f x) / s.card

/-- A nonempty finite menu can be sampled by normalized counting. -/
theorem uniform_prob {s : Finset X} (hs : s.Nonempty) : Prob (uniform s) := by
  have pos : (0 : ℝ) < s.card := Nat.cast_pos.mpr (card_pos.mpr hs)
  constructor
  · intro c; simp [uniform, mul_div_cancel_left₀ _ pos.ne']
  · intro f g _ _ le
    exact div_le_div_of_nonneg_right (sum_le_sum fun i _ => le i) pos.le
  · intro f g _ _; simp only [uniform, sum_add_distrib, add_div]
  intro c f _; simp only [uniform, ← mul_sum, mul_div_assoc]

end FiniteMean

namespace Collatz.InverseTree
open FiniteMean StationaryWords GapBias High Finset

/-- At least two choices at each state and a uniform clock bound K.
The first m+1 digits alone determine the set of available lists. -/
structure Rule (m K : ℕ) where
  /-- Number of gaps consumed before the next choice is positive. -/
  length : 0 < m
  /-- Available words at each eligible root. -/
  menu : Root → Finset (Word m)
  /-- Even a fallback choice supplies at least one bit of randomness. -/
  multiple (x) : 2 ≤ (menu x).card
  /-- Every offered word stays in the pruned tree. -/
  legal (x) (w) : w ∈ menu x → Allowed x.val w
  /-- The same time allowance applies at every root. -/
  budget (x) (w) : w ∈ menu x → time w ≤ K
  /-- The first m + 1 ternary digits suffice to choose the menu. -/
  local_menu (x y : Root) : x.val ≡ y.val [MOD 3 ^ (m + 1)] → menu x = menu y

/-- State just before reading the next gap. -/
structure Plan (m K : ℕ) where
  /-- Current root while reading the chosen word. -/
  start : Root
  /-- Root at which the next choice will be made. -/
  stop : Root
  /-- Unread gaps in traversal order. -/
  todo : List ℕ
  /-- The unread part still connects the two roots legally. -/
  path : Path start todo stop
  /-- At least one gap remains before the next choice. -/
  live : todo ≠ []
  /-- A partial word fits within one block. -/
  length : todo.length ≤ m
  /-- The remaining gaps fit the original time allowance. -/
  budget : cost todo.reverse ≤ K

namespace Rule
open scoped Classical
variable {m K : ℕ} (R : Rule m K)

/-- The guaranteed choice count excludes an empty menu at any root. -/
theorem nonempty (x : Root) : (R.menu x).Nonempty :=
  card_pos.mp (lt_of_lt_of_le (by decide) (R.multiple x))

/-- The extension outside the menu is irrelevant to all averages. -/
def pick (x : Root) (w : Word m) : Word m :=
  if _ : w ∈ R.menu x then w else (R.nonempty x).choose

/-- Even a candidate outside the menu is mapped to a legal choice. -/
theorem picked (x : Root) (w : Word m) : R.pick x w ∈ R.menu x := by
  unfold pick
  split
  · assumption
  exact (R.nonempty x).choose_spec

/-- Package a chosen word, its path and its remaining budget into a fresh plan. -/
def start (x : Root) (w : Word m) : Plan m K where
  start := x
  stop := (allowed_path x _ (R.legal x _ (R.picked x w))).choose
  todo := Word.list m (R.pick x w)
  path := (allowed_path x _ (R.legal x _ (R.picked x w))).choose_spec
  live h := R.length.ne' (by simpa [Word.length] using congrArg List.length h)
  length := (Word.length ..).le
  budget := R.budget x _ (R.picked x w)

/-- On a genuine menu entry the selection procedure leaves the word unchanged. -/
theorem list_start (x : Root) {w : Word m} (hw : w ∈ R.menu x) :
    (R.start x w).todo = Word.list m w := by simp [start, pick, hw]

/-- Every fresh plan lasts exactly m gaps, regardless of its tick cost. -/
theorem length_start (x : Root) (w : Word m) : (R.start x w).todo.length = m :=
  Word.length ..

/-- Uniformly draw a plan at a block boundary. -/
def draw (f : Plan m K → ℝ) (x : Root) := uniform (R.menu x) (fun w => f (R.start x w))

/-- The budget restricts all root-dependent menus to finitely many possibilities. -/
theorem menu_range : (Set.range R.menu).Finite := by
  let a := fun x : Root => (x.val : ZMod (3 ^ (m + 1)))
  have ex (i : ZMod (3 ^ (m + 1))) : ∃ s, ∀ x, a x = i → R.menu x = s := by
    by_cases h : ∃ x, a x = i
    · obtain ⟨x, rfl⟩ := h
      exact ⟨R.menu x, fun y e => R.local_menu y x ((ZMod.natCast_eq_natCast_iff ..).mp e)⟩
    exact ⟨∅, fun x e => (h ⟨x, e⟩).elim⟩
  choose s ok using ex
  exact (Set.finite_range s).subset (by rintro _ ⟨x, rfl⟩; exact ⟨_, (ok _ x rfl).symm⟩)

/-- Finite menus and finite reward ranges give only finitely many possible averages. -/
theorem simple_draw {f : Plan m K → ℝ} (hf : Simple f) : Simple (R.draw f) := by
  apply pieces R.menu_range (g := fun s x => uniform s (fun w => f (R.start x w)))
  intro s
  exact (simple_sum s (a := fun w x => f (R.start x w)) (fun w => hf.comp _)).combine
    (constant s.card) (·/·)

end Rule
end Collatz.InverseTree
