module

public import Triples.Margins
import Mathlib.Tactic.Linarith

/-!
# Leading words under tripling (Section 5)

Starting with integer part one, after i steps the leading word has
more than i and at most 2i+1 bits. Its highest change is the transition
to zero. To control the opposite end we use the first maximum of the
bottom run. Constants here leave room for integer rounding.
-/

@[expose] public section
namespace Collatz.Triples
open Finset
open scoped Classical

/-- The factor 3 is between 2 and 4. -/
theorem leading_growth {x : ℕ → ℤ} {T : ℕ} (one : x 0 = 1)
    (step : ∀ i < T, TripleStep (x i) (x (i+1))) (i : ℕ) (h : i ≤ T) :
    2^i ≤ x i ∧ x i < 2^(2*i+1) := by
  induction i with
  | zero => rw [one]; decide
  | succ i ih =>
    have prev := ih (by omega)
    have s := step i h
    unfold TripleStep at s
    rw [show 2*(i+1)+1 = 2*i+1+2 by omega, pow_add _ _ 2, pow_succ]
    have pos : (0 : ℤ) < 2^i := by positivity
    constructor <;> linarith

/-- The first cut with zero quotient is the uppermost change.
The least marked cut is at most that high. -/
theorem extreme_marks {y : ℤ} {i : ℕ} (growth : 2^i ≤ y ∧ y < 2^(2*i+1)) :
    ∃ b d, Mark y b ∧ (∀ j, 0 < j → j < b → ¬ Mark y j) ∧ Mark y d ∧
      upper y d = 0 ∧ b ≤ d ∧ i < d ∧ d ≤ 2*i+1 ∧ (∀ j, Mark y j → j ≤ d) := by
  have pos : 0 < y := lt_of_lt_of_le (by positivity) growth.1
  have ex : ∃ d : ℕ, y < 2^d := ⟨_,growth.2⟩
  let d := Nat.find ex
  have lt : y < 2^d := Nat.find_spec ex
  have big : i < d := by
    by_contra! h
    exact (not_lt.mpr ((pow_le_pow_right₀ (by decide) h).trans growth.1)) lt
  have zero : ∀ j : ℕ, d ≤ j → upper y j = 0 := fun j h =>
    Int.ediv_eq_zero_of_lt pos.le (lt.trans_le (pow_le_pow_right₀ (by decide) h))
  have top : Mark y d := by
    have low : 2^(d-1) ≤ y := le_of_not_gt (Nat.find_min ex (by omega : d-1 < d))
    have twice := cut_digit y (d-1)
    rw [show d-1+1 = d by omega,zero d le_rfl] at twice
    have p : 0 < upper y (d-1) := by
      change 1 ≤ y / 2^(d-1)
      rw [Int.le_ediv_iff_mul_le (by positivity)]
      simpa using low
    exact ⟨by omega,by rw [zero d le_rfl]; omega⟩
  have existsMark : ∃ b, Mark y b := ⟨d,top⟩
  refine ⟨Nat.find existsMark,d,Nat.find_spec existsMark,
    fun _ _ h => Nat.find_min existsMark h,top,zero d le_rfl,
    Nat.find_min' existsMark top,big,Nat.find_min' ex growth.2,?_⟩
  intro j mark
  by_contra! h
  exact mark.2 (by rw [zero j h.le,zero (j-1) (by omega)])

/-- Choose the earliest time attaining the maximum. If this time is
late, the preceding block has short bottom runs by survival. Otherwise
the maximum itself is small and we use the final block. -/
theorem usable_block {x : ℕ → ℤ} {L : ℕ} (pos : 0 < L)
    (step : ∀ i < 64*L, TripleStep (x i) (x (i+1)))
    (b : ℕ → ℕ) (marks : ∀ i ≤ 64*L, Mark (x i) (b i))
    (flat : ∀ i ≤ 64*L, ∀ j, 0 < j → j < b i → ¬ Mark (x i) j)
    (small : ∀ i ≤ 64*L, b i ≤ 2*i+1) :
    ∃ T ≤ 64*L, 4*L ≤ T ∧ ∀ i, T-4*L ≤ i → i < T → b i + 4*L ≤ i+1 := by
  obtain ⟨j,hj,hmax⟩ := (range (64*L+1)).exists_max_image b (by simp)
  have ex : ∃ i, b i = b j := ⟨j,rfl⟩
  let T := Nat.find ex
  have ht : T ≤ j := Nat.find_min' ex rfl
  have eq : b T = b j := Nat.find_spec ex
  have time := mem_range.mp hj
  by_cases late : 16*L ≤ T
  · refine ⟨T,by omega,by omega,?_⟩
    intro i start stop
    have strict := Nat.find_min ex stop
    have le := hmax i (mem_range.mpr (by omega))
    have mark := marks i (by omega)
    by_contra! h
    have m := bottom_survives (k := T-i) mark (flat i (by omega))
      (fun r _ hr => step r (by omega)) (by omega)
    rw [Nat.add_sub_of_le stop.le] at m
    exact flat T (by omega) _ mark.1 (by omega) m
  · refine ⟨64*L,le_rfl,by omega,?_⟩
    intro i start stop
    have := small T (by omega)
    have := hmax i (mem_range.mpr (by omega))
    omega

end Collatz.Triples
