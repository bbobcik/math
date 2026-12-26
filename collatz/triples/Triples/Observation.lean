module

/-!
# Overlapping triples on an odd excursion (Sections 1 and 2)

The integer and the width are separate arguments. The observation never
changes the trajectory. Reading one more bit can introduce just one new
start position, even when it shares both lower bits with a previous hit.

A path is specified by its values and exact division equations. Only the
first N steps are constrained. The odd quotient in each equation forces
the exponent to be the full number of factors of two.
-/

@[expose] public section
namespace Collatz.Triples

/-- A copy of 111 with least significant bit at position i. Natural number
bits above the leading bit are false, so this also implements zero padding. -/
def hit (x i : Nat) : Bool :=
  x.testBit i && x.testBit (i + 1) && x.testBit (i + 2)

/-- Charge each possible position once, including positions in longer runs. -/
def copies (x : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => copies x k + if 2 ≤ k ∧ hit x (k - 2) then 1 else 0

/-- Sum over the N inputs. In particular x N is never charged. -/
def cost (x : Nat → Nat) (K : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => cost x K n + copies (x n) K

/-- The factor left after removing the indicated positive power of two is odd. -/
def Step (x y : Nat) : Prop :=
  y % 2 = 1 ∧ ∃ g : Nat, 0 < g ∧ 3 * x + 1 = 2 ^ g * y

/-- Uniqueness of the exponent follows by removing the common powers of two.
An extra power on just one side would make the other quotient even. -/
theorem exponent_unique {a b y z : Nat} (hy : y % 2 = 1) (hz : z % 2 = 1)
    (h : 2 ^ a * y = 2 ^ b * z) : a = b := by
  have impossible : ∀ i j u v : Nat, u % 2 = 1 →
      2 ^ i * u = 2 ^ j * v → i < j → False := by
    intro i j u v hu eq lt
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le lt
    rw [hk, Nat.pow_add, Nat.pow_succ, Nat.mul_assoc, Nat.mul_assoc] at eq
    have e := Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide : 0 < 2)) eq
    rw [e] at hu
    omega
  exact Nat.le_antisymm (Nat.le_of_not_gt (impossible b a z y hz h.symm))
    (Nat.le_of_not_gt (impossible a b y z hy h))

/-- The equations describe a function on its domain, so allowing paths as
witnesses of the minimum adds no choices beyond the initial integer. -/
theorem Step.unique {x y z : Nat} (a : Step x y) (b : Step x z) : y = z := by
  obtain ⟨hy, g, _, hg⟩ := a
  obtain ⟨hz, j, _, hj⟩ := b
  have eq := hg.symm.trans hj
  cases exponent_unique hy hz eq
  exact Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide)) eq

/-- The endpoint-only relaxation retains distinctness of inputs, and
permits equality of the endpoint with the initial value. -/
structure Segment (x : Nat → Nat) (N : Nat) : Prop where
  odd : x 0 % 2 = 1
  start : 1 < x 0
  before : ∀ i, i < N → 1 < x i
  step : ∀ i, i < N → Step (x i) (x (i+1))
  distinct : ∀ i j, i < j → j < N → x i ≠ x j
  endpoint : x 0 ≤ x N

/-- Every nonempty prefix finishes strictly above the original start.
No comparison of consecutive inputs is imposed. -/
structure Excursion (x : Nat → Nat) (N : Nat) : Prop extends Segment x N where
  above : ∀ j, 0 < j → j ≤ N → x 0 < x j

/-- Restricting at the last exceptional input in Section 8 uses exactly
this closure property, which fails for the endpoint-only relaxation. -/
theorem Excursion.prefix {x : Nat → Nat} {n N : Nat} (h : Excursion x N)
    (le : n ≤ N) : Excursion x n where
  odd := h.odd
  start := h.start
  before i hi := h.before i (Nat.lt_of_lt_of_le hi le)
  step i hi := h.step i (Nat.lt_of_lt_of_le hi le)
  distinct i j hij hj := h.distinct i j hij (Nat.lt_of_lt_of_le hj le)
  endpoint := by
    cases n with
    | zero => exact Nat.le_refl _
    | succ k => exact Nat.le_of_lt (h.above _ (Nat.succ_pos k) le)
  above j hj hjn := h.above j hj (Nat.le_trans hjn le)

/-- A wider window includes all previously charged positions. -/
theorem copies_mono (x : Nat) {k l : Nat} (h : k ≤ l) : copies x k ≤ copies x l := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => exact Nat.le_trans ih (by rw [copies]; exact Nat.le_add_right _ _)

/-- Summation preserves the comparison on the same path. -/
theorem cost_mono (x : Nat → Nat) (n : Nat) {k l : Nat} (h : k ≤ l) :
    cost x k n ≤ cost x l n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih => exact Nat.add_le_add ih (copies_mono _ h)

/-- The introduction's three inputs, with an arbitrary constant continuation
after the last observed operation. -/
def examplePath : Nat → Nat
  | 0 => 15
  | 1 => 23
  | 2 => 35
  | _ => 53

/-- At width four the rows score two, one and zero. -/
theorem example_cost : cost examplePath 4 3 = 3 := by decide

end Collatz.Triples
