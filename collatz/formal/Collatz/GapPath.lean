module

public import Collatz.MenuTransfer
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Legal paths between eligible roots

Legal runs with both endpoints retained. The same relation
supports concatenation, pruning and changes of ternary precision.
-/

@[expose] public section
namespace Collatz.InverseTree
open StationaryWords GapBias High Finset

/-- All intermediate roots are units by construction. -/
inductive Path : Root → List ℕ → Root → Prop
  /-- An empty list leaves the root unchanged. -/
  | nil (z : Root) : Path z [] z
  /-- The index `g` counts doublings, so a completed gap takes `g + 1` ticks. -/
  | cons {x y z : Root} {g : ℕ} {u : List ℕ} :
      2 ^ (g + 1) * x.val = 1 + 3 * y.val → Path y u z → Path x (g :: u) z

namespace Path
variable {x y z : Root} {u v : List ℕ}

/-- Join paths at a common root while preserving the order of the gaps. -/
theorem append (a : Path x u y) (b : Path y v z) : Path x (u ++ v) z := by
  induction a with
  | nil => exact b
  | cons e _ ih => exact cons e (ih b)

/-- A list acts by an affine map on the permitted initial units. -/
theorem affine (h : Path x u z) :
    2 ^ cost u.reverse * x.val = bias u.reverse + 3 ^ u.length * z.val := by
  induction h with
  | nil => simp [cost, bias]
  | @cons x y z g u step _ ih =>
    simp only [List.reverse_cons, cost_append, bias_append, List.length_cons,
      List.length_nil, pow_zero, cost, bias, mul_zero, zero_add, add_zero, mul_one, pow_one]
    rw [pow_add 2, mul_assoc, step, mul_add, mul_one, mul_left_comm _ 3, ih, pow_succ]
    ring

/-- A starting root and a prescribed gap list determine at most one endpoint. -/
theorem unique (a : Path x u y) (b : Path x u z) : y = z := by
  have t := a.affine.symm.trans b.affine
  exact Subtype.ext (Nat.eq_of_mul_eq_mul_left (by positivity) (Nat.add_left_cancel t))

/-- A realized path supplies the arithmetic legality certificate for its word. -/
theorem allowed {m : ℕ} {w : Word m} (a : Path x (Word.list m w) z) :
    Allowed x.val w := by
  induction m generalizing x with
  | zero =>
    obtain ⟨s, c, e⟩ := menu_exists 0 0 x.val x.property
    have card : s.card = 1 := c
    obtain ⟨t, ht⟩ := card_eq_one.mp card
    exact ((e w).mp (ht.symm ▸ (show w ∈ ({t} : Finset (Word 0)) from
      mem_singleton.mpr (by change Unit at t w; cases t; cases w; rfl)))).2
  | succ m ih =>
    obtain ⟨g, w⟩ := w
    rw [allowed_step]
    cases a with
    | cons h tail => exact ⟨_, h, ih tail⟩

end Path

/-- Every counted prefix admits a unique terminal root. -/
theorem allowed_path {m : ℕ} (x : Root) (w : Word m) (h : Allowed x.val w) :
    ∃ z, Path x (Word.list m w) z := by
  induction m generalizing x with
  | zero => exact ⟨x, Path.nil _⟩
  | succ m ih =>
    obtain ⟨g, w⟩ := w
    obtain ⟨y, e, ok⟩ := (allowed_step _ _ _).mp h
    obtain ⟨z, t⟩ := ih ⟨y, allowed_unit ok⟩ w ok
    exact ⟨z, Path.cons e t⟩

end Collatz.InverseTree
