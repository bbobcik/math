module

public import Triples.Outside
import Mathlib.Tactic.Linarith

/-!
# The first extra factor of three (Section 8)

A negative inverse with denominator 69 cannot have a bounded
score unless its numerator is divisible by 3 or 23. The successor
mask excludes the latter case. This test precedes the cancellation
of three at each inverse step.
-/

@[expose] public section
namespace Collatz.Triples

/-- A uniformly bounded score at arbitrarily large widths forces the numerator to
share a factor with 69. -/
theorem excluded69 {a C : ℕ} (h : ∀ i, score 69 (-(a : ℤ)) i ≤ C) :
    3 ∣ a ∨ 23 ∣ a := by
  obtain ⟨k,none⟩ := score_stable h
  obtain ⟨r,lt⟩ := pow_unbounded_of_one_lt |-(a : ℤ)| (by decide : (1 : ℤ) < 2)
  let i := max k r
  let z := -(a : ℤ)
  have big := lt.trans_le (pow_le_pow_right₀ (by decide) (le_max_right k r))
  obtain ⟨lo,hi,_⟩ := tail_small (by decide : (0 : ℤ) < 69) (by decide) big
  change tail 69 z i ≤ 0 at hi
  have clear := tail_clear (by decide : (0 : ℤ) < 69) (by decide) 22 i hi
    (fun j hj => none j ((le_max_left _ _).trans hj))
  have check : ∀ b : Fin 70, clearTail 69 22 b = true → 3 ∣ b.val ∨ 23 ∣ b.val := by
    decide +kernel
  have test := check ⟨(-tail 69 z i).toNat,by unfold i z at *; omega⟩ clear
  have back : ∀ j, (3 ∣ tail 69 z j ∨ 23 ∣ tail 69 z j) → 3 ∣ z ∨ 23 ∣ z := by
    intro j
    induction j with
    | zero => exact fun g => g
    | succ j ih =>
      intro d
      rw [tail] at d
      apply ih
      have := strip_eq (by decide : (69 : ℤ)%2 = 1) (tail 69 z j)
      omega
  change 3 ∣ (-tail 69 z i).toNat ∨ 23 ∣ (-tail 69 z i).toNat at test
  have res := back i (by omega)
  unfold z at res
  omega

/-- Uniform detection over a finite bound on the unreduced numerator. -/
theorem detect69 (A C : ℕ) :
    ∃ P : ℕ, ∀ H ≥ P, ∀ a ≤ A, score 69 (-(a : ℤ)) H ≤ C → 3 ∣ a ∨ 23 ∣ a := by
  have point : ∀ a : ℕ, ∃ k, score 69 (-(a : ℤ)) k ≤ C → 3 ∣ a ∨ 23 ∣ a := by
    intro a
    by_contra! e
    exact (e 0).2.2 (by
      exact (excluded69 (fun i => (e i).1)).resolve_left (e 0).2.1)
  choose k hk using point
  refine ⟨(Finset.range (A+1)).sup k,?_⟩
  intro H le a small bound
  exact hk a ((score_mono _ _ ((Finset.le_sup
    (Finset.mem_range.mpr (by omega : a < A+1))).trans le)).trans bound)

/-- Low agreement in the negative branch. -/
def NegativeMatch (x a H : ℕ) := 2^H ∣ 23*x+a

/-- Express divisibility of the unsigned sum as a congruence with a negative
numerator. -/
theorem negative_word {q a x H : ℕ} (h : 2^H ∣ q*x+a) :
    (q : ℤ)*x ≡ -(a : ℤ) [ZMOD 2^H] := by
  apply Int.ModEq.symm
  rw [Int.modEq_iff_dvd,sub_neg_eq_add]
  exact_mod_cast h

/-- Recover the unsigned divisibility condition from the signed congruence used in the
score estimate. -/
theorem negative_match {q a x H : ℕ} (h : (q : ℤ)*x ≡ -(a : ℤ) [ZMOD 2^H]) :
    2^H ∣ q*x+a := by
  have e := Int.modEq_iff_dvd.mp h.symm
  rw [sub_neg_eq_add] at e
  exact_mod_cast e

end Collatz.Triples
