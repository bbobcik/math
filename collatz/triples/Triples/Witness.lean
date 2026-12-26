module

public import Triples.Approximation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# From a change to an actual triple (Section 6)

Twelve bits restrict the error after scaling to 805 units at the
lowest of these columns. The approximation adds at most one more.
The mark would require 1024 units. Thus no comparison of the number
of changes before and after a carry is needed.
-/

@[expose] public section
namespace Collatz.Triples

/-- Convert the finite residue check to a signed distance estimate.
The two cases round down and up respectively. -/
private theorem word_distance {z b : ℕ}
    (near : 805*word z b%4096 = 0 ∨ 3291 ≤ 805*word z b%4096) :
    ∃ a : ℤ, 2^(b+12)*a - 805*2^b ≤ 805*(z : ℤ) ∧
      805*(z : ℤ) ≤ 2^(b+12)*a + 805*2^b := by
  let q : ℤ := ↑(z/2^b)
  have rem : 805*q%4096 = 0 ∨ 3291 ≤ 805*q%4096 := by
    have e : 805*(z/2^b)%4096 = 0 ∨ 3291 ≤ 805*(z/2^b)%4096 := by
      unfold word at near
      rw [Nat.mul_mod 805 (z/2^b) 4096]
      exact near
    unfold q
    exact_mod_cast e
  have pos : 0 < (2 : ℤ)^b := by positivity
  have eq : (z : ℤ)/2^b = q := by unfold q; push_cast; rfl
  have d := (Int.ediv_eq_iff_of_pos pos).mp eq
  have choose : ∃ a : ℤ, 4096*a-805 ≤ 805*q ∧ 805*q ≤ 4096*a := by
    rcases rem with r | r
    · exact ⟨805*q/4096,by omega,by omega⟩
    · exact ⟨805*q/4096+1,by omega,by omega⟩
  obtain ⟨a,lo,hi⟩ := choose
  refine ⟨a,?_⟩
  rw [pow_add]
  have low := mul_le_mul_of_nonneg_right lo pos.le
  have high := mul_le_mul_of_nonneg_right hi pos.le
  constructor <;> linarith

/-- The measured change sits eleven columns above the low bit of
the twelve-bit word. At this height the closest multiple would have
even coefficient at the marked cut, which is impossible. -/
theorem incompatible {z b B j : ℕ} {y : ℤ}
    (near : 805*word z b%4096 = 0 ∨ 3291 ≤ 805*word z b%4096)
    (approx : Approx (805*(z : ℤ)) y B) (room : B ≤ b) (cut : b+11 = B+j)
    (mark : Mark y j) : False := by
  obtain ⟨a,lo,hi⟩ := word_distance near
  have pos : (0 : ℤ) < 2^b := by positivity
  have small : (2 : ℤ)^B ≤ 2^b := pow_le_pow_right₀ (by decide) room
  have changed : Mark (2^B*y) (B+j) := by
    apply (shift_mark _ B mark.1).mp
    rw [upper,mul_comm,Int.mul_ediv_cancel _ (by positivity)]
    exact mark
  rw [← cut] at changed
  have cmp := near_mark (y := 2^B*y) (j := b+10) (A := 2*a)
  rw [pow_add _ b 12] at lo hi
  rw [show b+10+1 = b+11 by omega,pow_add _ b 11,pow_add _ b 10] at cmp
  unfold Approx at approx
  have := (cmp (by linarith) (by linarith)).mp changed
  omega

/-- A witness is specified by the row and low column of its cell.
Its actual triple starts seven positions higher. -/
theorem Diagram.witness {x s : ℕ → ℕ} {T i B j : ℕ} {y : ℤ}
    (p : Diagram x s T) (early : 25 ≤ i) (late : i+25 ≤ T)
    (bottom : s T+26 ≤ B) (high : 11 ≤ j)
    (approx : Approx (scaled x s i) y B) (mark : Mark y j) :
    ∃ t c, i ≤ t+25 ∧ t ≤ i+25 ∧ B+j ≤ c+36 ∧ c ≤ B+j+16 ∧
      896 ≤ cell (aligned x s t) c := by
  let b := B+j-11
  by_contra! h
  have near := p.rectangle (b := b) early late (by unfold b; omega)
    (fun t c a d _ _ => h t c a d (by unfold b at *; omega) (by unfold b at *; omega))
  exact incompatible near approx (by unfold b; omega) (by unfold b; omega) mark

end Collatz.Triples
