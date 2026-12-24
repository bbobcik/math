module

public import Collatz.Residues
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# The orbit of a unit under doubling

Doubling visits every ternary unit. At each new precision we can
choose one of three corrections that leave earlier trits unchanged.
-/

@[expose] public section
namespace Collatz.InverseTree

/-- Cubing moves the leading nonconstant trit up exactly one place. -/
theorem period_step (l : ℕ) :
    ∃ q : ℕ, q % 3 = 1 ∧ 2 ^ (2 * 3 ^ l) = 1 + 3 ^ (l + 1) * q := by
  induction l with
  | zero => exact ⟨1, rfl, rfl⟩
  | succ l ih =>
    obtain ⟨q, h, e⟩ := ih
    refine ⟨q + 3 ^ (l + 1) * q ^ 2 + 3 ^ (2 * l + 1) * q ^ 3, ?_, ?_⟩
    · rw [pow_succ 3 l, pow_succ 3 (2 * l)]
      ring_nf
      simp [Nat.add_mod, h]
    rw [pow_succ 3 l, ← mul_assoc, pow_mul, e, pow_succ 3 (l + 1), pow_succ 3 (2 * l),
      pow_mul 3 2 l, ← pow_mul 3 2 l, Nat.mul_comm 2 l, pow_mul, pow_succ 3 l]
    ring

/-- One step cycles the possible next trits. -/
theorem next_unit {x z r : ℕ} (hx : x % 3 ≠ 0) (hr : 3 ∣ r)
    (h : x ≡ z [MOD r]) {q : ℕ} (hq : q % 3 = 1) :
    ∃ i : ℕ, i < 3 ∧ (1 + r * q) ^ i * x ≡ z [MOD r * 3] := by
  have H : ∃ t : ℕ, t < 3 ∧ x + r * t ≡ z [MOD r * 3] := by
    let t := (z / r + 3 - x / r % 3) % 3
    have e : x / r + t ≡ z / r [MOD 3] := by
      unfold t Nat.ModEq
      rw [Nat.add_mod_mod]
      generalize x / r = a, z / r = b
      omega
    refine ⟨t, Nat.mod_lt _ (by decide), ?_⟩
    have d := (e.mul_left' r).add_left (x % r)
    rw [Nat.mul_add, ← Nat.add_assoc, Nat.mod_add_div, show x % r = z % r from h,
        Nat.mod_add_div] at d
    exact d
  obtain ⟨t, ht, eq⟩ := H
  -- One turn preserves the lower digits and moves just the next digit modulo three.
  have step (y : ℕ) : (1 + r * q) * y ≡ y + r * y [MOD r * 3] := by
    rw [add_mul, one_mul, mul_assoc]
    exact (((show q ≡ 1 [MOD 3] from hq).mul_right y).mul_left' r).add_left y
      |>.trans (by rw [one_mul])
  have two : (1 + r * q) ^ 2 * x ≡ x + r * (x + x) [MOD r * 3] := by
    have mod : (1 + r * q) * x ≡ x [MOD 3] := by
      have zero := Nat.modEq_zero_iff_dvd.mpr hr
      simpa using (((zero.mul_right q).add_left 1).mul_right x)
    rw [sq, mul_assoc]
    apply (step _).trans
    rw [mul_add, ← Nat.add_assoc]
    exact (step x).add (mod.mul_left' r)
  have cases : t = 0 ∨ x % 3 = t ∨ (x + x) % 3 = t := by omega
  rcases cases with a | a | a
  · exact ⟨0, by decide, by simpa [a] using eq⟩
  · have u : x ≡ t [MOD 3] := by unfold Nat.ModEq; omega
    exact ⟨1, by decide, by rw [pow_one]; exact (step x).trans (((u.mul_left' r).add_left x).trans
        eq)⟩
  have u : x + x ≡ t [MOD 3] := by unfold Nat.ModEq; omega
  exact ⟨2, by decide, two.trans (((u.mul_left' r).add_left x).trans eq)⟩

/-- The extra cost is bounded in terms of the fixed low precision. -/
theorem reach_unit (l x z : ℕ) (hx : x % 3 ≠ 0) (hz : z % 3 ≠ 0) :
    ∃ j : ℕ, j < 2 * 3 ^ l ∧ 2 ^ j * x ≡ z [MOD 3 ^ (l + 1)] := by
  induction l with
  | zero =>
    by_cases h : x % 3 = z % 3
    · exact ⟨0, by decide, by simpa [Nat.ModEq] using h⟩
    exact ⟨1, by decide, by change 2 * x % 3 = z % 3; omega⟩
  | succ l ih =>
    obtain ⟨j, hj, e⟩ := ih
    obtain ⟨q, hq, p⟩ := period_step l
    have unit : 2 ^ j * x % 3 ≠ 0 := by
      clear hj e
      induction j with
      | zero => simpa
      | succ j ih => rw [pow_succ', mul_assoc]; omega
    obtain ⟨i, hi, t⟩ := next_unit unit (dvd_pow_self _ (by omega)) e hq
    refine ⟨2 * 3 ^ l * i + j, ?_, ?_⟩
    · rw [pow_succ 3 l]
      nlinarith
    rw [pow_add 2, pow_mul 2, p, mul_assoc, pow_succ 3 (l + 1)]
    exact t

end Collatz.InverseTree
