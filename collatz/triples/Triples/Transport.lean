module

public import Triples.LeadingCount
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Transport of digit changes (Section 5)

Cutting off low digits shifts positions. Adding a sufficiently high
multiple leaves a prescribed initial segment unchanged. Complementing
all bits preserves changes, even for signed integers. These operations
allow a long run in the middle to be treated as a leading word.
-/

@[expose] public section
namespace Collatz.Triples
open Finset

/-- Adding a multiple of 2^h preserves all bits strictly below h. -/
theorem high_digit (y A : ℤ) {i h : ℕ} (lt : i < h) :
    upper (y + 2^h*A) i % 2 = upper y i % 2 := by
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le lt
  have e : (2 : ℤ)^h*A = 2*(2^k*A)*2^i := by rw [hk,pow_add,pow_succ]; ring
  rw [e,upper,Int.add_mul_ediv_right _ _ (by positivity),← upper]
  omega

/-- Complementation commutes with removing low bits. The minus one
accounts for the closed lower end of each division interval. -/
theorem complement_upper (y : ℤ) (i : ℕ) :
    upper (-y-1) i = -upper y i - 1 := by
  have p : (0 : ℤ) < 2^i := by positivity
  have e := (Int.ediv_eq_iff_of_pos p (x := y) (y := upper y i)).mp rfl
  rw [upper, Int.ediv_eq_iff_of_pos p]
  constructor <;> linarith

/-- Binary complementation sends y to −y−1 and preserves the location of a change
between adjacent bits. -/
theorem complement_mark (y : ℤ) (i : ℕ) : Mark (-y-1) i ↔ Mark y i := by
  simp only [Mark,complement_upper]
  omega

/-- Adding a multiple of 2^h preserves every cut below h. -/
theorem high_mark (y A : ℤ) {i h : ℕ} (lt : i < h) :
    Mark (y + 2^h*A) i ↔ Mark y i := by
  rw [Mark, high_digit _ _ lt, high_digit _ _ (by omega : i-1 < h)]
  rfl

/-- After deleting the low bits, an interior cut reads the same pair of bits at its
translated position. -/
theorem shift_mark (y : ℤ) (b : ℕ) {i : ℕ} (pos : 0 < i) :
    Mark (upper y b) i ↔ Mark y (b+i) := by
  simp only [Mark, show b+i-1 = b+(i-1) by omega, upper]
  simp [Int.ediv_ediv_of_nonneg (by positivity : (0 : ℤ) ≤ 2^b),pow_add,pos,
    show 0 < b+i by omega]

/-- Inject marked cuts, preserving the row number up to a fixed offset. -/
theorem census_shift {x y : ℕ → ℤ} {b t H T h s : ℕ} (time : t+T ≤ s)
    (room : b+H ≤ h)
    (send : ∀ i < T, ∀ j, j ≤ H → Mark (y i) j → Mark (x (t+i)) (b+j)) :
    census y 1 H T ≤ census x 1 h s := by
  let f := fun i => (changes (x i) 1 h).card
  have cmp : census y 1 H T ≤ ∑ i ∈ range T, f (t+i) := by
    refine sum_le_sum fun i hi => card_le_card_of_injOn (fun j => b+j) ?_ ?_
    · intro j hj
      obtain ⟨lo,up,m⟩ := mem_changes.mp hj
      change b+j ∈ changes (x (t+i)) 1 h
      exact mem_changes.mpr ⟨by omega,by omega,send i (mem_range.mp hi) j up m⟩
    · intro j _ k _ e
      exact Nat.add_left_cancel e
  apply le_trans _ (census_mono le_rfl le_rfl time)
  change _ ≤ ∑ i ∈ range (t+T), f i
  rw [sum_range_add]
  exact cmp.trans (Nat.le_add_left _ _)

/-- Subtraction of an exact geometric progression preserves all
allowed carries. Complementation reverses their order. -/
theorem TripleStep.translate {x y A : ℤ} (s : TripleStep x y) :
    TripleStep (x-A) (y-3*A) := by unfold TripleStep at *; omega

/-- Complementing both words replaces the carry e by 2−e. This permits a single
argument for the two bit values. -/
theorem TripleStep.complement {x y : ℤ} (s : TripleStep x y) :
    TripleStep (-x-1) (-y-1) := by unfold TripleStep at *; omega

end Collatz.Triples
