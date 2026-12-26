module

public import Triples.Cells
import Mathlib.Tactic.NormNum

/-!
# An empty neighbourhood constrains the centre (Sections 4 and 6)

All columns refer to the low bit of a ten-bit cell. We first prove
the deletion rule for arbitrary square radii up to 25, then apply
it three times in a rectangle of 51 rows and 53 columns.
-/

@[expose] public section
namespace Collatz.Triples
open Sieve

/-- All neighbours used in the induction have their own smaller
squares inside the original one. -/
theorem Diagram.square {x s : ℕ → ℕ} {T : ℕ} (p : Diagram x s T)
    (r i b : ℕ) (radius : r ≤ 25) (early : r ≤ i) (late : i+r ≤ T)
    (room : s T+r < b)
    (empty : ∀ t j, i ≤ t+r → t ≤ i+r → b ≤ j+r → j ≤ b+r →
      cell (aligned x s t) j < 896) :
    r+1 ≤ rank (cell (aligned x s i) b) := by
  induction r generalizing i b with
  | zero => exact base (empty i b le_rfl le_rfl le_rfl le_rfl)
  | succ r ih =>
    have sub : ∀ t j, i ≤ t+1 → t ≤ i+1 → b ≤ j+1 → j ≤ b+1 →
        r+1 ≤ rank (cell (aligned x s t) j) := by
      intro t j a d e f
      exact ih t j (by omega) (by omega) (by omega) (by omega)
        (fun u v _ _ _ _ => empty u v (by omega) (by omega) (by omega) (by omega))
    have l := horizontal (aligned x s i) (b-1)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ b)] at l
    have right := horizontal (aligned x s i) b
    have next := p.vertical (i := i) (b := b) (by omega)
      (lt_of_le_of_lt (p.mono _ _ (by omega) le_rfl) (by omega))
    have prev := p.vertical (i := i-1) (b := b) (by omega)
      (lt_of_le_of_lt (p.mono _ _ (by omega) le_rfl) (by omega))
    rw [Nat.sub_add_cancel (by omega : 1 ≤ i)] at prev
    apply improve (empty i b (by omega) (by omega) (by omega) (by omega)) (by omega)
    · exact (sub i (b-1) (by omega) (by omega) (by omega) (by omega)).trans
        (l.limits (.inl rfl)).1
    · exact (sub i (b+1) (by omega) (by omega) (by omega) (by omega)).trans
        (right.limits (.inl rfl)).2
    · exact (sub (i+1) b (by omega) (by omega) (by omega) (by omega)).trans
        (next.limits (.inr rfl)).1
    · exact (sub (i-1) b (by omega) (by omega) (by omega) (by omega)).trans
        (prev.limits (.inr rfl)).2

/-- Twelve bits at b. The cells beginning at b, b+1 and b+2 read
the overlapping ten-bit subwords from right to left. -/
def word (z b : ℕ) := z / 2^b % 4096

/-- The factor 805 is checked directly on the three adjacent cells.
No infinite extension of an observed word is assumed. -/
theorem Diagram.rectangle {x s : ℕ → ℕ} {T i b : ℕ} (p : Diagram x s T)
    (early : 25 ≤ i) (late : i+25 ≤ T) (room : s T+25 < b)
    (empty : ∀ t j, i ≤ t+25 → t ≤ i+25 → b ≤ j+25 → j ≤ b+27 →
      cell (aligned x s t) j < 896) :
    805*word (aligned x s i) b%4096 = 0 ∨
    3291 ≤ 805*word (aligned x s i) b%4096 := by
  have high : ∀ j, b ≤ j → j ≤ b+2 → 26 ≤ rank (cell (aligned x s i) j) := by
    intro j h k
    exact p.square 25 i j le_rfl early late (by omega)
      (fun t l a d _ _ => empty t l a d (by omega) (by omega))
  apply near (w := word (aligned x s i) b) (Nat.mod_lt _ (by decide))
  · have eq : word (aligned x s i) b / 4 = cell (aligned x s i) (b+2) := by
      rw [word,cell,pow_add,← Nat.div_div_eq_div_mul]
      norm_num
      omega
    rw [eq]
    exact high _ (by omega) le_rfl
  · have eq : word (aligned x s i) b / 2 % 1024 = cell (aligned x s i) (b+1) := by
      rw [word,cell,pow_succ,← Nat.div_div_eq_div_mul]
      omega
    rw [eq]
    exact high _ (by omega) (by omega)
  · have eq : word (aligned x s i) b % 1024 = cell (aligned x s i) b := by
      unfold word cell
      omega
    rw [eq]
    exact high _ le_rfl (by omega)

end Collatz.Triples
