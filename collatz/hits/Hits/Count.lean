module

public import Triples.Observation
public import Hits.Base
import Mathlib.Tactic.Linarith

/-! # Counting inputs rather than positions

The low bits of the mask mark the starting positions of triples. The
connection with Paper V's positional predicate is proved below.
-/

@[expose] public section
namespace Collatz.Hits
open Triples

/-- The measured path ends before the first visit to one. No injectivity
or comparison with the start is required at intermediate cuts. -/
structure Path (x : ℕ → ℕ) (N : ℕ) : Prop where
  odd : x 0 % 2 = 1
  live : ∀ i ≤ N, 1 < x i
  step : ∀ i < N, Step (x i) (x (i+1))
  endpoint : x 0 ≤ x N

theorem of_excursion {x : ℕ → ℕ} {N : ℕ} (p : Excursion x N) : Path x N := by
  refine ⟨p.odd, ?_, p.step, p.endpoint⟩
  intro i hi
  rcases Nat.eq_or_lt_of_le hi with rfl | lt
  · exact p.start.trans_le p.endpoint
  exact p.before i lt

def mask (x K : ℕ) := (x &&& (x >>> 1) &&& (x >>> 2)) % 2^(K-2)

/-- A single input contributes at most one, regardless of overlaps. -/
def indicator (x K : ℕ) := if mask x K = 0 then 0 else 1

/-- The input at the terminal cut is excluded. -/
def count (x : ℕ → ℕ) (K : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => count x K n + indicator (x n) K

noncomputable def target (N : ℕ) := ⌊(2-slope)*N⌋₊

theorem bit (x K i : ℕ) :
    (mask x K).testBit i = true ↔ i+3 ≤ K ∧ hit x i = true := by
  simp only [mask, Nat.testBit_mod_two_pow, Nat.testBit_and, Nat.testBit_shiftRight,
    Bool.and_eq_true, decide_eq_true_eq, hit, Nat.add_comm 1 i, Nat.add_comm 2 i]
  exact and_congr_left' (by omega)

theorem miss_iff (x K : ℕ) :
    indicator x K = 0 ↔ ∀ i, i+3 ≤ K → hit x i ≠ true := by
  simp only [indicator, ite_eq_left_iff, Nat.one_ne_zero, imp_false, not_not]
  constructor
  · intro h i hi eq
    have := (bit x K i).mpr ⟨hi,eq⟩
    simp [h] at this
  · intro h
    apply Nat.eq_of_testBit_eq
    intro i
    have : (mask x K).testBit i ≠ true := fun e =>
      h i ((bit x K i).mp e).1 ((bit x K i).mp e).2
    simp [Bool.eq_false_iff.mpr this]

theorem mono (x : ℕ → ℕ) (N : ℕ) {K L : ℕ} (le : K ≤ L) :
    count x K N ≤ count x L N := by
  induction N with
  | zero => exact le_rfl
  | succ n ih =>
    rw [count,count]
    apply Nat.add_le_add ih
    by_cases h : indicator (x n) L = 0
    · have a := (miss_iff (x n) K).mpr fun i hi => (miss_iff _ _).mp h i (hi.trans le)
      omega
    unfold indicator at *
    split_ifs at * <;> omega

end Collatz.Hits
