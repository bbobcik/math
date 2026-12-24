module

public import Collatz.BiasBudget
public import Collatz.SignalProduct
import Mathlib.Tactic.Ring

/-!
# Addition of ternary residues under concatenation

A concatenated word is read by multiplying by the binary time
factor and adding the shifted suffix to the integer numerator.
At the next trit the carry is determined by the two low prefixes.
-/

@[expose] public section
noncomputable section
namespace StationaryWords.Quarter
open High Information Real TritStream Collatz.GapBias
variable {m n : ℕ}

/-- Use the canonical natural representative so that carries can be computed by division. -/
def value (u : Word n) := (digits n u).val

/-- Concatenation identity before removing the invertible time factor. -/
theorem concat (u : Word m) (v : Word n) :
    2 ^ time u * value (Word.join m n (u, v)) ≡
      numerator u + 3 ^ m * value v [MOD 3 ^ (n + m)] := by
  have full := (digits_spec (n + m) (Word.join m n (u, v)) (value (Word.join m n (u,
      v)))).mp (ZMod.natCast_zmod_val _)
  have tail := (digits_spec n v _).mp (ZMod.natCast_zmod_val _)
  rw [Word.list_join, List.reverse_append, cost_append, bias_append, List.length_reverse,
    Word.length, pow_add 2, mul_assoc, show (3 : ℕ) ^ (n + m) = 3 ^ m * 3 ^ n by rw [Nat.add_comm n
        m, pow_add]] at full
  apply Nat.ModEq.cancel_left_of_coprime
    (((by decide : Nat.Coprime 3 2).pow_left (n + m)).pow_right (time v))
  rw [mul_add, mul_left_comm (2 ^ time v) (3 ^ m),
      show (3 : ℕ) ^ (n + m) = 3 ^ m * 3 ^ n by rw [Nat.add_comm n m, pow_add]]
  exact full.trans ((tail.mul_left' (3 ^ m)).symm.add_left _)

/-- The history records both low parts and the first clock. -/
def context (i : ℕ) (x : Word m × Word n) :=
  (record (m + i) x.1, low i (value x.2))

/-- Full digit label obtained by joining the prefix and suffix before encoding. -/
def whole (x : Word m × Word n) := value (Word.join m n x)

/-- Shift the suffix by m ternary places and add the prefix numerator. -/
def combined (x : Word m × Word n) := numerator x.1 + 3 ^ m * value x.2

/-- At fixed prefix time, removing the invertible time factor preserves low-digit equality.
-/
theorem read_low (i : ℕ) (hi : i ≤ n) (x y : Word m × Word n)
    (h : time x.1 = time y.1) :
    low (m + i) (whole x) = low (m + i) (whole y) ↔
      low (m + i) (combined x) = low (m + i) (combined y) := by
  have part (z : Word m × Word n) : 2 ^ time z.1 * whole z ≡ combined z [MOD 3 ^ (m + i)] :=
    (concat z.1 z.2).of_dvd (pow_dvd_pow _ (by omega))
  have a := part x
  rw [h] at a
  constructor
  · intro l
    exact a.symm.trans (((show whole x ≡ whole y [MOD 3 ^ (m + i)] from l).mul_left _).trans (part
        y))
  intro l
  exact Nat.ModEq.cancel_left_of_coprime
    (((by decide : Nat.Coprime 3 2).pow_left (m + i)).pow_right (time y.1))
    (a.trans (Nat.ModEq.trans l (part y).symm))

/-- Lower digits of the shifted summand depend only on the suffix history. -/
theorem shifted {i x y : ℕ} (h : low i x = low i y) :
    low (m + i) (3 ^ m * x) = low (m + i) (3 ^ m * y) := by
  unfold low
  rw [pow_add]
  exact Nat.ModEq.mul_left' _ h

/-- The recorded prefix and low suffix digits determine the low m+i digits of the full label. -/
theorem known (i : ℕ) (hi : i ≤ n) :
    Knows (context (m := m) (n := n) i) (fun x => low (m + i) (whole x)) := by
  intro x y h
  simp only [context, record, Prod.mk.injEq] at h
  apply (read_low i hi x y h.1.1).mpr
  exact Nat.ModEq.add h.1.2 (shifted h.2)

/-- The next trit of the concatenation and the sum of the two new
trits induce the same partition on each history. -/
theorem partition (i : ℕ) (hi : i + 1 ≤ n) (x y : Word m × Word n)
    (h : context i x = context i y) :
    block (m + i) 1 (whole x) = block (m + i) 1 (whole y) ↔
      nextTrit (m + i) x.1 + (block i 1 (value x.2) : ZMod 3) =
      nextTrit (m + i) y.1 + (block i 1 (value y.2) : ZMod 3) := by
  have lo := known i (by omega) x y h
  simp only [context, record, Prod.mk.injEq] at h
  have base := (read_low i (by omega) x y h.1.1).mp lo
  have step := read_low (i + 1) hi x y h.1.1
  rw [← Nat.add_assoc, TritStream.split (m + i) 1, TritStream.split (m + i) 1] at step
  dsimp only at lo
  simp only [lo, base, true_and] at step
  rw [step]
  let d := fun _ : Word m × Word n => ()
  let a := fun z : Word m × Word n => numerator z.1
  let b := fun z : Word m × Word n => 3 ^ m * value z.2
  have same : hist d a b (m + i) x = hist d a b (m + i) y := by
    simp only [hist, d, a, b, h.1.2, shifted (m := m) h.2]
  have scale (z : Word m × Word n) : block (m + i) 1 (b z) = block i 1 (value z.2) := by
    unfold block b
    rw [pow_add, Nat.mul_div_mul_left _ _ (by positivity)]
  unfold combined
  rw [addition d a b (m + i) 1 x, addition d a b (m + i) 1 y, same, add_left_inj, scale, scale]
  rfl

end StationaryWords.Quarter
