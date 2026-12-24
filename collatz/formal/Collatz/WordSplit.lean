module

public import Collatz.Residual
public import Collatz.ConditionalSplit
import Mathlib.Tactic.Ring

/-!
# Splitting a word at a gap boundary

Splitting the inverse entropy chain at an arbitrary gap boundary.
A full ternary residue gives the initial prefix residue. Once the first
word is known, subtract its bias and cancel the consumed power of three
to recover the suffix residue.
-/

@[expose] public section
noncomputable section
namespace Collatz.GapBias

/-- Concatenation is written in reverse order in the bias routines. -/
theorem cost_append (u v : List ℕ) : cost (u ++ v) = cost u + cost v := by
  induction u with
  | nil => simp [cost]
  | cons g u ih => simp only [List.cons_append, cost, ih, Nat.add_assoc]

/-- Composition scales each bias by the clock or length factor from the other segment. -/
theorem bias_append (u v : List ℕ) :
    bias (u ++ v) = 2 ^ cost u * bias v + 3 ^ v.length * bias u := by
  induction u with
  | nil => simp [bias, cost]
  | cons g u ih =>
    rw [List.cons_append, bias, ih, bias, cost, List.length_append, pow_add, pow_add]
    ring

end Collatz.GapBias

namespace StationaryWords
open Collatz.GapBias

namespace Word

/-- The order n+m in the target makes the recursion on m definitional. -/
def join : (m n : ℕ) → Word m × Word n ≃ Word (n + m)
  | 0, n => Equiv.punitProd (Word n)
  | m + 1, n => (Equiv.prodAssoc ℕ (Word m) (Word n)).trans
      ((Equiv.refl ℕ).prodCongr (join m n))

/-- Joining structured words preserves the order of the underlying gap lists. -/
theorem list_join (m n : ℕ) (u : Word m) (v : Word n) :
    list (n + m) (join m n (u, v)) = list m u ++ list n v := by
  induction m with
  | zero => rfl
  | succ m ih =>
    change u.1 :: list (n + m) (join m n (u.2, v)) = (u.1 :: list m u.2) ++ list n v
    rw [ih, List.cons_append]

/-- The dependent length index agrees with the number of entries in the list. -/
theorem length (n : ℕ) (u : Word n) : (list n u).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [list, List.length_cons, ih]

/-- Summing over the missing prefix uses left consistency repeatedly. -/
theorem prefixes {p : Law} (h : Stationary p) (m : ℕ) (v : List ℕ) :
    HasSum (fun u => p (list m u ++ v)) (p v) := by
  induction m with
  | zero =>
    change HasSum (fun _ : Unit => p ([] ++ v)) (p v)
    simp
  | succ m ih =>
    apply sum_cols (f := fun u : ℕ × Word m => p (list (m + 1) u ++ v))
      (fun _ => (h.2.1 _).1) _ ih
    intro w
    exact (h.2.2 (list m w ++ v)).1

end Word

/-- Clear the invertible power of two using a natural representative. -/
theorem digits_spec (n : ℕ) (w : Word n) (z : ℕ) :
    (z : ZMod (3 ^ n)) = digits n w ↔
      2 ^ cost (Word.list n w).reverse * z ≡ bias (Word.list n w).reverse [MOD 3 ^ n] := by
  let k := cost (Word.list n w).reverse
  have cop := ((by decide : Nat.Coprime 2 3).pow_left k).pow_right n
  have unit := (ZMod.isUnit_iff_coprime _ _).mpr cop
  rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_mul]
  change (z : ZMod (3 ^ n)) = ↑(bias (Word.list n w).reverse) * (2 ^ k : ZMod (3 ^ n))⁻¹ ↔ _
  rw [Nat.cast_pow, Nat.cast_ofNat] at unit ⊢
  constructor
  · intro h
    rw [h, mul_comm, mul_assoc, ZMod.inv_mul_of_unit _ unit, mul_one]
  · intro h
    rw [← h, mul_comm _ (z : ZMod (3 ^ n)), mul_assoc, ZMod.mul_inv_of_unit _ unit, mul_one]

/-- For a fixed prefix, choose a large representative z of the full
residue. The difference is then nonnegative and division is exact.
The quotient represents the suffix residue. -/
theorem split_digits {m n : ℕ} (u : Word m) (v : Word n) (z : ℕ)
    (hz : (z : ZMod (3 ^ (n + m))) = digits (n + m) (Word.join m n (u, v)))
    (large : bias (Word.list m u).reverse ≤ z) :
    (z : ZMod (3 ^ m)) = digits m u ∧
    (↑((2 ^ cost (Word.list m u).reverse * z - bias (Word.list m u).reverse) / 3 ^ m) :
      ZMod (3 ^ n)) = digits n v := by
  let a := (Word.list m u).reverse
  let b := (Word.list n v).reverse
  have full := (digits_spec _ _ _).mp hz
  rw [Word.list_join, List.reverse_append, cost_append, bias_append, List.length_reverse,
    Word.length, pow_add 2, mul_assoc, Nat.add_comm n m, pow_add] at full
  -- Reduce the full identity modulo the prefix precision to remove the suffix term.
  have first : 2 ^ cost a * z ≡ bias a [MOD 3 ^ m] := by
    have low := full.of_mul_right (3 ^ n)
    have erase : 3 ^ m * bias b ≡ 0 [MOD 3 ^ m] :=
      Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _)
    have eq := low.trans (erase.add_left (2 ^ cost b * bias a))
    rw [add_zero] at eq
    exact Nat.ModEq.cancel_left_of_coprime
      (((by decide : Nat.Coprime 3 2).pow_left m).pow_right (cost b)) eq
  refine ⟨(digits_spec _ _ _).mpr first, (digits_spec _ _ _).mpr ?_⟩
  have le : bias a ≤ 2 ^ cost a * z := large.trans (Nat.le_mul_of_pos_left _ (Nat.pow_pos (by
      decide)))
  have div : 3 ^ m ∣ 2 ^ cost a * z - bias a := (Nat.modEq_iff_dvd' le).mp first.symm
  let q := (2 ^ cost a * z - bias a) / 3 ^ m
  have eq : 2 ^ cost a * z = bias a + 3 ^ m * q := by
    unfold q
    rw [Nat.mul_div_cancel' div, Nat.add_sub_of_le le]
  change 2 ^ cost b * (2 ^ cost a * z) ≡ 2 ^ cost b * bias a + 3 ^ m * bias b [MOD 3 ^ m * 3 ^ n]
    at full
  rw [eq, mul_add, mul_left_comm (2 ^ cost b) (3 ^ m) q] at full
  exact Nat.ModEq.mul_left_cancel' (Nat.pow_pos (by decide : 0 < 3)).ne'
    (Nat.ModEq.add_left_cancel' _ full)

/-- Both decoders may use the same sufficiently large representative
when comparing two words with equal full residue. -/
theorem decodes (m n : ℕ) : ObservedEntropy.Decodes (digits m) (digits n)
    (fun u => digits (n + m) (Word.join m n u)) := by
  have both (u v : Word m × Word n)
      (e : digits (n + m) (Word.join m n u) = digits (n + m) (Word.join m n v)) :
      ∃ z : ℕ, (z : ZMod (3 ^ (n + m))) = digits (n + m) (Word.join m n u) ∧
        (z : ZMod (3 ^ (n + m))) = digits (n + m) (Word.join m n v) ∧
        bias (Word.list m u.1).reverse ≤ z ∧ bias (Word.list m v.1).reverse ≤ z := by
    let B := bias (Word.list m u.1).reverse + bias (Word.list m v.1).reverse
    let d := digits (n + m) (Word.join m n u)
    let z := d.val + 3 ^ (n + m) * B
    have hz : (z : ZMod (3 ^ (n + m))) = d := by
      unfold z
      rw [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, add_zero, ZMod.natCast_zmod_val]
    have big : B ≤ z := (Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide : 0 < 3))).trans
      (Nat.le_add_left _ _)
    exact ⟨z, hz, hz.trans e, (Nat.le_add_right _ _).trans big, (Nat.le_add_left _ _).trans big⟩
  constructor
  · intro u v e
    obtain ⟨z, a, b, h, k⟩ := both u v e
    exact (split_digits u.1 u.2 z a h).1.symm.trans (split_digits v.1 v.2 z b k).1
  · intro x y w e
    obtain ⟨z, a, b, h, k⟩ := both (x, y) (x, w) e
    exact (split_digits x y z a h).2.symm.trans (split_digits x w z b k).2

/-- Conditional block entropy is subadditive. The two marginals agree
with the shorter stationary word laws, and the decoding property above
allows the entropy inequality even for fully dependent gaps. -/
theorem residual_sub (p : Law) (hp : p ∈ domain) : Subadditive (residual p) := by
  intro n m
  let e := Word.join m n
  let r (u : Word m × Word n) := p (Word.list (n + m) (e u))
  let c (u : Word m × Word n) := digits (n + m) (e u)
  have st := stationary hp
  have mass : HasSum r 1 := e.hasSum_iff.mpr (Word.total st _)
  have ent : HasSum (fun u => Real.negMulLog (r u)) (Word.joint p (n + m)) :=
    e.hasSum_iff.mpr (Word.summable_entropy hp (n + m)).hasSum
  have rows (x : Word m) : HasSum (fun y => r (x, y)) (p (Word.list m x)) := by
    exact (Word.extensions st n (Word.list m x)).congr_fun fun y => by
      unfold r e
      rw [Word.list_join]
  have cols (y : Word n) : HasSum (fun x => r (x, y)) (p (Word.list n y)) := by
    exact (Word.prefixes st m (Word.list n y)).congr_fun fun x => by
      unfold r e
      rw [Word.list_join]
  have labels : ObservedEntropy.dist c r = digitLaw p (n + m) := by
    funext z
    exact e.tsum_eq (fun w => if digits (n + m) w = z then p (Word.list (n + m) w) else 0)
  rw [add_comm (residual p n)]
  unfold residual
  rw [← labels]
  exact ObservedEntropy.split_entropy (decodes m n) (fun u => (st.2.1 _).1) mass rows cols
    (Word.summable_entropy hp m).hasSum (Word.summable_entropy hp n).hasSum ent

/-- All five properties used by the stationary optimization now hold
for the actual gap-word and trit distributions. -/
theorem blocks : Blocks residual := residual_blocks residual_sub

end StationaryWords

namespace Collatz.InverseTree
open StationaryWords

/-- The outstanding upper inputs are finite transfer and the entropy
bound on extreme stationary laws. The lower family is independent. -/
theorem conjectureC_of_residual (finite : FiniteTransfer residual)
    (extreme : ExtremeBound (rate residual)) (lo : LowerBlocks) : ConjectureC :=
  conjectureC_of_blocks blocks finite extreme lo

end Collatz.InverseTree
