module

public import Collatz.DigitAddition
public import Collatz.InverseTree

/-! The first gap determines the first inverse action on a ternary
residue. Removing one double preserves precision. Removing an odd
inverse costs exactly one trit, even at depth one. -/

@[expose] public section
noncomputable section
namespace Collatz.InverseTree
open StationaryWords Quarter

/-- State the first-gap congruence with an arbitrary representative. -/
theorem head_digit {n : ℕ} (u : Word n) (g z : ℕ) :
    digits (n+1) (g,u) = (z : ZMod (3^(n+1))) ↔
      2^(g+1)*z ≡ 1+3*value u [MOD 3^(n+1)] := by
  have e : 2^(g+1)*value (n := n+1) (g,u) ≡ 1+3*value u [MOD 3^(n+1)] :=
    concat (m := 1) (g,()) u
  rw [← ZMod.natCast_zmod_val (digits (n+1) (g,u)),ZMod.natCast_eq_natCast_iff]
  constructor
  · intro h
    exact (h.mul_left _).symm.trans e
  intro h
  exact Nat.ModEq.cancel_left_of_coprime
    ((by decide : Nat.Coprime 3 2).pow (n+1) (g+1)) (e.trans h.symm)

/-- A leading even tick changes the representative by doubling. -/
theorem digit_double {n : ℕ} (u : Word n) (g z : ℕ) :
    digits (n+1) (g+1,u) = (z : ZMod (3^(n+1))) ↔
      digits (n+1) (g,u) = (↑(2*z:ℕ) : ZMod (3^(n+1))) := by
  rw [head_digit,head_digit,pow_succ 2 (g+1),mul_assoc]

/-- At the last trit the odd predecessor can have any residue. At every
higher precision its mass will itself impose the pruning test. -/
theorem digit_odd {n : ℕ} (u : Word n) (z : ℕ) :
    digits (n+1) (0,u) = (z : ZMod (3^(n+1))) ↔
      z%3 = 2 ∧ digits n u = (oddParent z : ZMod (3^n)) := by
  rw [head_digit,zero_add,pow_one,← ZMod.natCast_zmod_val (digits n u),
    ZMod.natCast_eq_natCast_iff]
  have eq (h : z%3 = 2) : 2*z = 1+3*oddParent z := by unfold oddParent; omega
  constructor
  · intro h
    have low : 2*z%3 = (1+3*value u)%3 := h.of_dvd (dvd_pow_self _ (by omega))
    have hz : z%3 = 2 := by omega
    rw [eq hz,pow_succ'] at h
    exact ⟨hz,(Nat.ModEq.mul_left_cancel' (by decide : 3 ≠ 0)
      (Nat.ModEq.add_left_cancel' 1 h)).symm⟩
  rintro ⟨hz,h⟩
  rw [eq hz,pow_succ']
  exact (h.symm.mul_left' 3).add_left _

end Collatz.InverseTree
