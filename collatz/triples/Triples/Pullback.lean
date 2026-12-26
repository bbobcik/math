module

public import Triples.SixtyNine
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# One inverse step at fixed precision (Section 8)

The gap can be as large as the entire prefix budget. The weight
bound at this one input excludes an uncancelled factor of three.
The resulting numerator is again eligible for the negative grid.
-/

@[expose] public section
namespace Collatz.Triples
open Grid

/-- The odd magnitudes allowed by the negative grid of denominator 23. -/
structure Eligible (a : ℕ) : Prop where
  odd : a%2 = 1
  mask : neg23.admits a = true

/-- Oddness rules out zero, so an eligible magnitude can be normalized by its bit
length. -/
theorem Eligible.pos {a : ℕ} (h : Eligible a) : 0 < a := by have := h.odd; omega

/-- The mask excludes residue zero. This prevents a trial fraction from losing its
factor 23. -/
theorem Eligible.unit {a : ℕ} (h : Eligible a) : ¬23 ∣ a := by
  intro div
  have mask := h.mask
  unfold admits at mask
  change (340830 >>> (a%23))%2 == 1 at mask
  rw [Nat.mod_eq_zero_of_dvd div] at mask
  contradiction

/-- Multiplication by a power of two preserves the mask and adding the denominator
leaves the residue unchanged. -/
theorem Eligible.double {a : ℕ} (h : Eligible a) (g : ℕ) :
    neg23.admits (2^g*a+23) = true := by
  have same : neg23.admits (2^g*a) = true := by
    induction g with
    | zero => simpa using h.mask
    | succ g ih => rw [pow_succ',mul_assoc,(invariant _ _).1,ih]
  unfold admits at *
  change (340830 >>> ((2^g*a+23)%23))%2 == 1
  rw [Nat.add_mod_right]
  exact same

/-- A backward trial initially has denominator 69. The score bound forces cancellation
and eligibility rules out cancellation by 23, leaving division by three. -/
theorem pullback {x y g b H C A : ℕ}
    (detect : ∀ a ≤ A, score 69 (-(a : ℤ)) H ≤ C → 3 ∣ a ∨ 23 ∣ a)
    (step : 3*x+1 = 2^g*y) (gp : 0 < g) (dest : Eligible b)
    (m : NegativeMatch y b H) (cost : copies x H ≤ C) (bound : 2^g*b+23 ≤ A) :
    ∃ a, Eligible a ∧ NegativeMatch x a H ∧ 3*a = 2^g*b+23 := by
  -- Retain the full modulus when substituting the actual step. The only division
  -- required later is by the odd factor three.
  have raw : 2^H ∣ 69*x+(2^g*b+23) := by
    rw [show 69*x+(2^g*b+23) = 2^g*(23*y+b) by linarith]
    exact dvd_mul_of_dvd_right m _
  have check := detect _ bound (by
    rw [← score_eq (by decide : (69 : ℤ)%2 = 1) (negative_word raw)]
    exact cost)
  -- A factor of 23 would already divide the destination magnitude, since powers of
  -- two are units modulo 23.
  have no : ¬23 ∣ 2^g*b+23 := by
    intro div
    have d : 23 ∣ 2^g*b := by omega
    exact dest.unit (((by decide : Nat.Coprime 23 2).pow_right g).dvd_of_dvd_mul_left d)
  obtain ⟨a,eq⟩ := check.resolve_right no
  have odd : a%2 = 1 := by
    obtain ⟨k,e⟩ := Nat.exists_eq_succ_of_ne_zero gp.ne'
    rw [e,pow_succ',mul_assoc] at eq
    omega
  have mask := dest.double g
  rw [eq,(invariant _ _).2] at mask
  refine ⟨a,⟨odd,mask⟩,?_,eq.symm⟩
  rw [eq,show 69*x+3*a = 3*(23*x+a) by ring] at raw
  exact ((by decide : Nat.Coprime 2 3).pow_left H).dvd_of_dvd_mul_left raw

/-- Each undivided step multiplies a positive input by at most
four. Staying above the initial input bounds all prefix gaps. -/
theorem prefix_budget {x s : ℕ → ℕ} {N : ℕ} (path : Excursion x N)
    (d : Diagram x s N) (start : s 0 = 0) {j : ℕ} (hj : j ≤ N) : s j ≤ 2*j := by
  have grow : 2^(s j)*x j ≤ 2^(2*j)*x 0 := by
    induction j with
    | zero => simp [start]
    | succ j ih =>
      have e := d.step j hj
      unfold aligned at e
      have low := Nat.mul_le_mul_left (2^(s j)) (path.before j hj).le
      rw [Nat.mul_succ,pow_add]
      linarith [ih (by omega)]
  have pos := path.start
  have above := (path.prefix hj).endpoint
  exact (pow_le_pow_iff_right₀ (by decide : (1 : ℕ) < 2)).mp
    (Nat.le_of_mul_le_mul_right ((Nat.mul_le_mul_left _ above).trans grow) (by omega))

end Collatz.Triples
