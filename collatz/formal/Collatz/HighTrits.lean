module

public import Collatz.SlidingActivity
public import Collatz.PeriodicPrediction
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Splitting off the low ternary digits

Split a residue after m gaps. Use a sufficiently large lift of the
low digits, so that the translation is a natural number even when the
canonical signed translation is negative. The extra multiple vanishes
at the required precision.
-/

@[expose] public section
noncomputable section
namespace StationaryWords.High
open Collatz.GapBias TritStream

variable {m n : ℕ}

/-- The tick total as a natural number, for modular arithmetic. -/
def time (u : Word m) := cost (Word.list m u).reverse

/-- Identify the natural exponent used in arithmetic with the real cost used in averages. -/
theorem time_cast (u : Word m) : (time u : ℝ) = Word.ticks m u := by
  induction m with
  | zero => simp [time, Word.list, cost, Word.ticks]
  | succ m ih =>
    have t := ih u.2
    unfold time at *
    rw [Word.list, List.reverse_cons, cost_append, Nat.cast_add, t, Word.ticks]
    simp [cost, add_comm]

/-- Lift the low m trits by a multiple of the entire modulus.
The lift depends only on the background data (low trits and cost). -/
def lift (n : ℕ) (u : Word m) := (digits m u).val + 3 ^ (n + m) * 2 ^ time u

/-- Remove the prefix bias after scaling the lifted representative, then discard m low
trits. -/
def offset (n : ℕ) (u : Word m) :=
  (2 ^ time u * lift n u - bias (Word.list m u).reverse) / 3 ^ m

/-- Bound the bias by the extra multiple used to lift the residue. -/
theorem bias_le (n : ℕ) (u : Word m) : bias (Word.list m u).reverse ≤ 3 ^ (n + m) * 2 ^ time u := by
  have a := size (Word.list m u).reverse
  rw [List.length_reverse, Word.length] at a
  have le : 3 ^ m * 2 ^ time u ≤ 3 ^ (n + m) * 2 ^ time u := by gcongr; omega
  exact le_trans (by linarith [Nat.zero_le (2 ^ cost (Word.list m u).reverse)] :
    bias (Word.list m u).reverse ≤ 3 ^ m * 2 ^ cost (Word.list m u).reverse) le

/-- The lift keeps natural subtraction from truncating the numerator. -/
theorem large (n : ℕ) (u : Word m) : bias (Word.list m u).reverse ≤ lift n u :=
  (bias_le n u).trans (Nat.le_add_left _ _)

/-- Divisibility makes the offset calculation exact when the factors are restored. -/
theorem offset_eq (n : ℕ) (u : Word m) :
    bias (Word.list m u).reverse + 3 ^ m * offset n u = 2 ^ time u * lift n u := by
  have lo : (↑(lift n u) : ZMod (3 ^ m)) = digits m u := by
    unfold lift
    rw [pow_add, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, ZMod.natCast_self,
      mul_zero, zero_mul, add_zero, ZMod.natCast_zmod_val]
  have le := (large n u).trans (Nat.le_mul_of_pos_left (lift n u)
    (Nat.pow_pos (by decide : 0 < 2) (n := time u)))
  have div := (Nat.modEq_iff_dvd' le).mp ((digits_spec m u _).mp lo).symm
  unfold offset
  rw [Nat.mul_div_cancel' div, Nat.add_sub_of_le le]

/-- Public data, the scaled high digits and the translation. -/
def data (x : Word m × Word n) := (digits m x.1, time x.1)

/-- Drop the prefix trits and multiply the high part by the prefix clock factor. -/
def scaled (x : Word m × Word n) := 2 ^ time x.1 * ((fullLabel m n x).val / 3 ^ m)

/-- The translation in the high digits depends only on the prefix at fixed suffix length. -/
def shift (x : Word m × Word n) := offset n x.1

/-- Separate the lifted low representative from the high part by Euclidean division. -/
theorem decompose (x : Word m × Word n) :
    (fullLabel m n x).val + 3 ^ (n + m) * 2 ^ time x.1 =
      lift n x.1 + 3 ^ m * ((fullLabel m n x).val / 3 ^ m) := by
  let z := (fullLabel m n x).val + 3 ^ (n + m) * 2 ^ time x.1
  have hz : (↑z : ZMod (3 ^ (n + m))) = fullLabel m n x := by
    simp [z, Nat.cast_add, Nat.cast_mul]
  have big : bias (Word.list m x.1).reverse ≤ z := (bias_le n x.1).trans (Nat.le_add_left _ _)
  have first := (split_digits x.1 x.2 z hz big).1
  have zero : (↑(3 ^ (n + m) : ℕ) : ZMod (3 ^ m)) = 0 := by
    rw [pow_add, Nat.cast_mul, ZMod.natCast_self, mul_zero]
  unfold z at first
  rw [Nat.cast_add, Nat.cast_mul, zero, zero_mul, add_zero] at first
  have eq := congrArg ZMod.val first
  rw [ZMod.val_natCast] at eq
  unfold lift
  rw [← eq, add_right_comm _ (3 ^ (n + m) * 2 ^ time x.1), Nat.mod_add_div]

/-- Addition of the two integer streams represents the suffix trits. -/
theorem sum_digits (x : Word m × Word n) :
    (↑(scaled x + shift x) : ZMod (3 ^ n)) = digits n x.2 := by
  let z := lift n x.1 + 3 ^ m * ((fullLabel m n x).val / 3 ^ m)
  have hz : (↑z : ZMod (3 ^ (n + m))) = fullLabel m n x := by
    unfold z
    rw [← decompose]
    simp [Nat.cast_add, Nat.cast_mul]
  have big := (large n x.1).trans (Nat.le_add_right _ (3 ^ m * ((fullLabel m n x).val / 3 ^ m)))
  have eq := (split_digits x.1 x.2 z hz big).2
  have t : 2 ^ time x.1 * z = bias (Word.list m x.1).reverse + 3 ^ m * (scaled x + shift x) := by
    unfold z scaled shift
    rw [mul_add, ← offset_eq]
    ring
  change (↑((2 ^ time x.1 * z - bias (Word.list m x.1).reverse) / 3 ^ m) : ZMod (3 ^ n)) = _ at eq
  rwa [t, Nat.add_sub_cancel_left, Nat.mul_div_cancel_left _ (Nat.pow_pos (by decide))] at eq

/-- Low digits and equal tick totals are exactly the background
needed to undo the scaling of the remaining n digits. -/
theorem scaled_iff {x z : Word m × Word n} (d : data x = data z) :
    low n (scaled x) = low n (scaled z) ↔ fullLabel m n x = fullLabel m n z := by
  obtain ⟨a, b⟩ := Prod.mk.inj d
  unfold scaled
  rw [b]
  constructor
  · intro h
    have div := Nat.ModEq.cancel_left_of_coprime
      (((by decide : Nat.Coprime 3 2).pow_left n).pow_right (time z.1))
      (show 2 ^ time z.1 * ((fullLabel m n x).val / 3 ^ m) ≡
        2 ^ time z.1 * ((fullLabel m n z).val / 3 ^ m) [MOD 3 ^ n] from h)
    have small (v : Word m × Word n) : (fullLabel m n v).val / 3 ^ m < 3 ^ n :=
      (Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide))).mpr (by
        rw [← pow_add]; exact ZMod.val_lt _)
    have q := div.eq_of_lt_of_lt (small x) (small z)
    have e := decompose x
    unfold lift at e
    rw [a, b, q] at e
    exact ZMod.val_injective _ (Nat.add_right_cancel (e.trans (decompose z).symm))
  intro e
  rw [e]

/-- At fixed prefix, equality of a high window is equivalent to
equality of the suffix residue. -/
theorem window_iff (u : Word m) (v t : Word n) :
    block m n (fullLabel m n (u, v)).val = block m n (fullLabel m n (u, t)).val ↔
      digits n v = digits n t := by
  rw [← sum_digits (u, v), ← sum_digits (u, t), Nat.cast_add, Nat.cast_add]
  simp only [shift, scaled, block, Nat.cast_mul, add_left_inj]
  have unit := (ZMod.isUnit_iff_coprime _ _).mpr
    (((by decide : Nat.Coprime 2 3).pow_left (time u)).pow_right n)
  exact (unit.mul_right_inj).symm

/-- At sufficient precision the translation recovers the prefix. -/
theorem recover {x z : Word m × Word n} (d : data x = data z)
    (w : low n (shift x) = low n (shift z)) (fit : time x.1 ≤ n) : x.1 = z.1 := by
  obtain ⟨a, b⟩ := Prod.mk.inj d
  have eq (u : Word m) :
      (bias (Word.list m u).reverse : ℤ) + 3 ^ (Word.list m u).reverse.length * (offset n u : ℤ) =
        2 ^ cost (Word.list m u).reverse * (lift n u : ℤ) := by
    rw [List.length_reverse, Word.length]
    exact_mod_cast offset_eq n u
  have right := eq z.1
  have e : lift n x.1 = lift n z.1 := by unfold lift; rw [a, b]
  rw [← e] at right
  have same := Int.natCast_modEq_iff.mpr (show offset n x.1 ≡ offset n z.1 [MOD 3 ^ n] from w)
  push_cast at same
  have power : 2 ^ time x.1 ≤ 3 ^ n := by gcongr <;> omega
  have lists := Collatz.GapBias.separate
    (by rw [List.length_reverse, List.length_reverse, Word.length, Word.length])
    b (eq x.1) right power same
  exact Word.list_injective m (List.reverse_injective lists)

end StationaryWords.High
