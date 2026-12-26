module

public import Triples.Orbits
public import Triples.Small.Pos1
public import Triples.Small.Pos5
public import Triples.Small.Neg5
public import Triples.Small.Pos7
public import Triples.Small.Neg7
public import Triples.Small.Pos23
public import Triples.Small.Neg23
import Mathlib.Tactic.Linarith

/-!
# The two ranges for a signed return (Appendix A)

On a return the sign cannot change. Rotate the test for the small
range to a minimum and repeat the return as often as needed. Once
the minimum is listed, forward closure covers even rows preceding
the chosen minimum in the original order.
-/

@[expose] public section
namespace Collatz.Triples
open Grid

/-- A nonempty closed walk of signed numerators over 805. The differences of
successive cumulative gaps label the steps. A walk may traverse a shorter period
several times. -/
structure SignedReturn (z : ℕ → ℤ) (s : ℕ → ℕ) (n : ℕ) : Prop where
  pos : 0 < n
  eq : z n = z 0
  step : ∀ i < n, SignedStep (z i) (z (i+1)) (s (i+1)-s i)

namespace SignedReturn

variable {z : ℕ → ℤ} {s : ℕ → ℕ} {n : ℕ}

/-- Closure supplies the incoming step at the initial vertex, where there is no
preceding index. -/
theorem odd (h : SignedReturn z s n) {i : ℕ} (hi : i ≤ n) : z i%2 = 1 := by
  cases i with
  | zero =>
    rw [← h.eq,← Nat.sub_add_cancel h.pos]
    exact (h.step _ (by have := h.pos; omega)).odd
  | succ i => exact (h.step i hi).odd

/-- Positivity propagates. The return rules out any crossing. -/
theorem sign (h : SignedReturn z s n) {i : ℕ} (hi : i ≤ n) :
    decide (z 0 < 0) = decide (z i < 0) := by
  have prop : ∀ a b, a ≤ b → b ≤ n → 0 ≤ z a → 0 ≤ z b := by
    intro a b le hn ha
    induction b, le using Nat.le_induction with
    | base => exact ha
    | succ j _ ih =>
      have e := (h.step j hn).eq
      by_contra! neg
      have hp := mul_neg_of_pos_of_neg (by positivity : (0 : ℤ) < 2^(s (j+1)-s j)) neg
      linarith [ih (by omega)]
  have l := prop 0 i (by omega) hi
  have r := prop i n hi le_rfl
  rw [h.eq] at r
  by_cases e : z 0 < 0
  · rw [decide_eq_true e,decide_eq_true (by omega : z i < 0)]
  · rw [decide_eq_false e,decide_eq_false (by omega : ¬z i < 0)]

/-- A single choice of sign, denominator and residue mask works throughout the return.
-/
theorem fits (h : SignedReturn z s n) {d : Grid} (first : d.Fits (z 0))
    {i : ℕ} (hi : i ≤ n) : d.Fits (z i) := by
  induction i with
  | zero => exact first
  | succ i ih =>
    exact ((ih (by omega)).advance (h.step i hi) (first.sign.trans (h.sign hi))).1

/-- Repeat a single exact turn by reducing indices modulo its length. -/
theorem rotate (h : SignedReturn z s n) (i : ℕ) : z ((i+1)%n) = z (i%n+1) := by
  have := Nat.mod_lt i h.pos
  rw [← Nat.mod_add_mod]
  rcases Nat.eq_or_lt_of_le (show i%n+1 ≤ n by omega) with e | e
  · rw [e,Nat.mod_self,h.eq]
  · rw [Nat.mod_eq_of_lt e]

/-- A visit to the small range puts the entire return in the stored closure. Otherwise
every step is covered by the large graph. -/
theorem ranges (h : SignedReturn z s n) {d : Grid} (first : d.Fits (z 0)) :
    (∀ i < n, 2^(d.depth+1) ≤ d.mag (z i)) ∨
    (∀ i < n, ∃ r ∈ labels, r.src = z i) := by
  classical
  by_cases big : ∀ i < n, 2^(d.depth+1) ≤ d.mag (z i)
  · exact Or.inl big
  right
  push Not at big
  obtain ⟨j,hj,small⟩ := big
  -- Rotate to a minimum. Its future never descends below the starting magnitude,
  -- which is exactly the obstruction tested by the small sieve.
  obtain ⟨k,km,low⟩ := Finset.exists_min_image (Finset.range n) (fun i => d.mag (z i))
    ⟨j,Finset.mem_range.mpr hj⟩
  have hk := Finset.mem_range.mp km
  let a := fun i => d.mag (z ((k+i)%n))
  have start : a 0 = d.mag (z k) := by simp [a,Nat.mod_eq_of_lt hk]
  have next : ∀ i, d.next (a i) = a (i+1) := by
    intro i
    unfold a
    rw [← Nat.add_assoc,h.rotate]
    have lt := Nat.mod_lt (k+i) h.pos
    exact ((h.fits first lt.le).advance (h.step _ lt)
      (first.sign.trans (h.sign lt))).2.2
  have verified : Sieve.check d.test 0 d.depth = true := by
    cases d
    · exact checked_pos1
    · exact checked_pos5
    · exact checked_neg5
    · exact checked_pos7
    · exact checked_neg7
    · exact checked_pos23
    · exact checked_neg23
  have mem : a 0 ∈ d.candidates := by
    apply listed verified _ _ _ next
    · intro i
      rw [start]
      exact low _ (Finset.mem_range.mpr (Nat.mod_lt (k+i) h.pos))
    · rw [start]; exact (h.fits first hk.le).odd (h.odd hk.le)
    · rw [start]; exact (low j (Finset.mem_range.mpr hj)).trans_lt small
    · rw [start]; exact (h.fits first hk.le).maskOK
  rw [start] at mem
  -- The sieve need only list the minimum. Forward closure of the stored edges
  -- recovers every other vertex, even above the cutoff.
  have all : ∀ t, ∃ r ∈ labels, r.src = z ((k+t)%n) := by
    intro t
    induction t with
    | zero =>
      rw [Nat.add_zero,Nat.mod_eq_of_lt hk]
      exact Grid.seed (h.fits first hk.le) mem
    | succ t ih =>
      rw [← Nat.add_assoc,h.rotate]
      exact (Grid.charge ih (h.step _ (Nat.mod_lt _ h.pos))).1
  intro i hi
  have found := all (n-k+i)
  rwa [show k+(n-k+i) = n+i by omega,Nat.add_mod_left,Nat.mod_eq_of_lt hi] at found

end SignedReturn
end Collatz.Triples
