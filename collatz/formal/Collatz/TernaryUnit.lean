module

public import Collatz.Residues

/-! A ternary unit is specified by its compatible least nonnegative
representatives. Precision zero has a single class. Each extra trit
chooses one of three lifts, with the zero first trit excluded. This
description also includes roots with no ordinary integer representative. -/

@[expose] public section
namespace Collatz.InverseTree

/-- An element of the inverse limit of units modulo powers of three. -/
structure TernaryUnit where
  val : ℕ → ℕ
  lt (n : ℕ) : val n < 3^n
  unit (n : ℕ) : val (n+1) % 3 ≠ 0
  next (n : ℕ) : val (n+1) % 3^n = val n

namespace TernaryUnit

/-- The nonnegative representatives agree with every lower precision. -/
theorem project (x : TernaryUnit) {m n : ℕ} (h : m ≤ n) : x.val n % 3^m = x.val m := by
  induction n, h using Nat.le_induction with
  | base => exact Nat.mod_eq_of_lt (x.lt m)
  | succ n le ih =>
    rw [← Nat.mod_mod_of_dvd _ (pow_dvd_pow 3 le),x.next,ih]

/-- Every positive integer eligible as a root defines a compatible tower. -/
def ofNat (z : ℕ) (hz : z%3 ≠ 0) : TernaryUnit where
  val n := z % 3^n
  lt n := Nat.mod_lt _ (Nat.pow_pos (by decide))
  unit n := by rwa [Nat.mod_mod_of_dvd _ (dvd_pow_self _ (by omega))]
  next n := Nat.mod_mod_of_dvd _ (pow_dvd_pow _ (Nat.le_succ n))

/-- The class at depth zero carries no information. -/
theorem zero (x : TernaryUnit) : x.val 0 = 0 := by
  have h := x.lt 0
  simp at h
  exact h

end TernaryUnit
end Collatz.InverseTree
