module

public import Triples.Templates
import Mathlib.Tactic.Ring

/-!
# Backward agreement with a template (Section 3)

At an odd step the two numerators satisfy the same affine equation.
Tracing backwards gains the observed gap in bits of precision because
three is invertible. In particular a stretch of K prescribed gaps gives
K correct input bits even with no agreement assumed at its far end.
-/

@[expose] public section
namespace Collatz.Triples

/-- Cancel three modulo a power of two, including the trivial modulus. -/
theorem cancel_three {a b : ℤ} {k : ℕ} (h : 3*a ≡ 3*b [ZMOD 2^k]) :
    a ≡ b [ZMOD 2^k] := by
  have gcd : Int.gcd ((2 : ℤ)^k) 3 = 1 := by
    rw [Int.gcd_eq_natAbs,Int.natAbs_pow]
    exact ((by decide : Nat.Coprime 2 3).pow_left k).gcd_eq_one
  have e := Int.ModEq.cancel_left_div_gcd (by positivity) h
  rwa [gcd,Int.natCast_one,Int.ediv_one] at e

/-- One step backwards, without a lower bound on the terminal precision. -/
theorem backward_match {x y g k : ℕ} {a b : ℤ}
    (step : 3*x+1 = 2^g*y) (eq : 3*a+805 = 2^g*b)
    (last : Matches y b k) : Matches x a (g+k) := by
  have e : (2 : ℤ)^g*(805*y) ≡ 2^g*b [ZMOD 2^g*2^k] := Int.ModEq.mul_left' last
  have cast : 3*(x : ℤ)+1 = 2^g*(y : ℤ) := by exact_mod_cast step
  rw [← pow_add,← eq,show (2 : ℤ)^g*(805*y) = 3*(805*x)+805 by linarith] at e
  apply cancel_three
  simpa only [add_sub_cancel_right] using e.sub_right 805

/-- Cumulative sum of a sequence of natural charges or gaps. -/
def prefixSum (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => prefixSum f n + f n

/-- Total number of halvings before row n, with the initial row at time zero. -/
def gaps (r : ℕ → Template) := prefixSum (fun i => (r i).gap)
/-- Total template cost of the first n rows, excluding the row reached after the last
step. -/
def charges (r : ℕ → Template) := prefixSum (fun i => (r i).charge)

/-- A run of prescribed gaps lifts the terminal agreement. We retain
just one extra bit per step, sufficient for the switch estimate. -/
theorem imitate {x s : ℕ → ℕ} {N H : ℕ} (p : Diagram x s N)
    (r : ℕ → Template) (ok : ∀ i, Checked (r i) (r (i+1)))
    (same : ∀ i < N, s (i+1)-s i = (r i).gap)
    (last : Matches (x N) (r N).z H) (i : ℕ) (hi : i ≤ N) :
    Matches (x i) (r i).z (N-i+H) := by
  induction hi using Nat.decreasingInduction with
  | self => simpa
  | of_succ i hi ih =>
    have step := p.gap i hi
    rw [same i hi] at step
    obtain ⟨_,_,gp,eq,_⟩ := ok i
    exact (backward_match step eq ih).lower (by omega)

/-- A match at K bits suffices for the complete charge when K≥24. -/
theorem Checked.copies_eq {a b : Template} (h : Checked a b) {x K : ℕ}
    (large : 24 ≤ K) (m : Matches x a.z K) : copies x K = a.charge := by
  obtain ⟨_,_,_,_,count,safe⟩ := h
  rw [score_eq (by decide : (805 : ℤ)%2 = 1) m,safe.stable K large,count]

/-- Equality of row charges gives equality of the two totals. -/
theorem imitation_cost {x s : ℕ → ℕ} {N K : ℕ} (p : Diagram x s N)
    (r : ℕ → Template) (ok : ∀ i, Checked (r i) (r (i+1)))
    (same : ∀ i < N, s (i+1)-s i = (r i).gap)
    (large : 24 ≤ K) (last : Matches (x N) (r N).z K) :
    cost x K N = charges r N := by
  suffices h : ∀ n ≤ N, cost x K n = charges r n from h _ le_rfl
  intro n hn
  induction n with
  | zero => rfl
  | succ n ih =>
    have m := imitate p r ok same last n (by omega)
    rw [cost,ih (by omega),(ok n).copies_eq large (m.lower (by omega))]
    rfl

end Collatz.Triples
