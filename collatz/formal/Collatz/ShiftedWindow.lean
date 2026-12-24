module

public import Collatz.Segments
import Mathlib.Tactic.Linarith

/-!
# Reading a high window from a shifted word

Match a high trit window with the low trits of the suffix after
the intervening gaps. This comparison is conditional on the prefix.
The unconditional high window can have a different distribution.
-/

@[expose] public section
noncomputable section
namespace StationaryWords.High
open TritStream Information
open scoped Classical

variable {m n i k l : ℕ}

/-- The first i trits of a longer label come from the first i gaps. -/
theorem first_digits (u : Word (n + i)) :
    ((digits (n + i) u).val : ZMod (3 ^ i)) = digits i (front i n u) := by
  obtain ⟨x, rfl⟩ := (Word.join i n).surjective u
  have eq := congrArg (fun z : ℕ => (z : ZMod (3 ^ i))) (decompose x)
  have zero : (↑(3 ^ (n + i) : ℕ) : ZMod (3 ^ i)) = 0 := by
    rw [pow_add, Nat.cast_mul, ZMod.natCast_self, mul_zero]
  dsimp only [lift] at eq
  rw [Nat.cast_add, Nat.cast_mul, zero, zero_mul, add_zero, Nat.cast_add, Nat.cast_mul,
    ZMod.natCast_self, zero_mul, add_zero, Nat.cast_add, Nat.cast_mul, zero, zero_mul, add_zero,
    ZMod.natCast_zmod_val] at eq
  unfold front
  rw [Equiv.symm_apply_apply]
  exact eq

/-- All representatives of the suffix trits agree on every complete
window. -/
theorem window_rep (x : Word m × Word (n + i)) :
    block i n (scaled x + shift x) = block i n (digits (n + i) x.2).val ∧
    low i (scaled x + shift x) = (digits i (front i n x.2)).val := by
  have e : low (i + n) (scaled x + shift x) = low (i + n) (digits (n + i) x.2).val := by
    rw [Nat.add_comm i n]
    have a := congrArg ZMod.val (sum_digits x)
    rw [ZMod.val_natCast] at a
    unfold low
    rwa [Nat.mod_eq_of_lt (ZMod.val_lt _)]
  have t := (TritStream.split i n _ _).mp e
  have f := congrArg ZMod.val (first_digits x.2)
  rw [ZMod.val_natCast] at f
  exact ⟨t.2, t.1.trans f⟩

/-- Reduction of a longer trit block to its first k trits commutes
with the multiplication by a power of two and the translation. -/
theorem reduced (u : Word i) (v : Word (l + k)) :
    (↑(2 ^ time u : ℕ) : ZMod (3 ^ k)) * block i k (fullLabel i (l + k) (u, v)).val +
      ↑(offset (l + k) u) = digits k (front k l v) := by
  have a := congrArg ZMod.val (sum_digits (u, v))
  rw [ZMod.val_natCast] at a
  have eq := congrArg (fun z : ℕ => (z : ZMod (3 ^ k))) a
  dsimp only at eq
  have reduce (z : ℕ) : (↑(z % 3 ^ (l + k)) : ZMod (3 ^ k)) = ↑z := by
    rw [← ZMod.natCast_mod (z % 3 ^ (l + k)), Nat.mod_mod_of_dvd _
      (pow_dvd_pow 3 (Nat.le_add_left k l)), ZMod.natCast_mod]
  rw [reduce, first_digits, Nat.cast_add] at eq
  unfold scaled at eq
  rw [Nat.cast_mul] at eq
  exact eq

/-- At fixed intervening gaps the scaled window and suffix digits
are related by an invertible affine map. -/
theorem affine (v : Word (l + k + i)) :
    (↑(2 ^ time (front i (l + k) v) : ℕ) : ZMod (3 ^ k)) * block i k (digits (l + k + i) v).val +
      ↑(offset (l + k) (front i (l + k) v)) = digits k (front k l (back i (l + k) v)) := by
  obtain ⟨⟨u, t⟩, rfl⟩ := (Word.join i (l + k)).surjective v
  unfold front back
  rw [Equiv.symm_apply_apply]
  exact reduced u t

/-- The translated high digits recover the requested suffix window modulo its width. -/
theorem short_rep (x : Word m × Word (l + k + i)) :
    block i k (scaled x + shift x) = block i k (digits (l + k + i) x.2).val := by
  have e := (window_rep x).1
  unfold block at *
  rw [ZMod.natCast_eq_natCast_iff] at e ⊢
  exact e.of_dvd (pow_dvd_pow 3 (Nat.le_add_left _ _))

/-- All four requirements for using the sliding estimate follow from
stationarity, the common prefix and exact ternary decoding. -/
theorem shifted {p : Law} (hp : p ∈ domain) (m n i k : ℕ) (fit : i + k ≤ n) :
    Shifted (paired hp m n) p data scaled shift i k := by
  obtain ⟨l, e⟩ := Nat.exists_eq_add_of_le fit
  rw [Nat.add_comm (i + k), Nat.add_comm i k, ← Nat.add_assoc] at e
  subst n
  let past := fun x : Word m × Word (l + k + i) => Word.join m i (x.1, front i (l + k) x.2)
  let next := fun x : Word m × Word (l + k + i) => front k l (back i (l + k) x.2)
  -- Check the two marginals separately. The conditional estimate uses both.
  have pastLaw := initial_pair hp m i (l + k)
  have nextLaw := ((((margins hp m (l + k + i)).2.split hp).2).split hp).1
  have long : Realizes (paired hp m (l + k + i)) p
      (fun x => Word.join (i + m) k (past x, next x)) := by
    apply (joined hp m (l + k + i)).take hp (by omega)
    intro x
    unfold past next
    rw [Word.list_join, Word.list_join, front_list, front_list, back_list, Word.list_join,
      show k + (i + m) = m + (i + k) by omega, List.take_append, Word.length,
          Nat.add_sub_cancel_left,
      List.append_assoc, ← List.take_add, List.take_of_length_le (show (Word.list m x.1).length ≤ m
          + (i + k) by rw [Word.length]; omega)]
  refine ⟨Word (i + m), inferInstance, past, fun x => digits k (next x), ?_, nextLaw.trits, ?_,
    trit_after hp nextLaw pastLaw long⟩
  · rintro ⟨x, v⟩ ⟨y, t⟩ h
    obtain ⟨a, b⟩ := Prod.mk.inj ((Word.join m i).injective h)
    change x = y at a
    subst y
    have eq := (window_rep (x, v)).2.trans ((congrArg (fun u => (digits i u).val) b).trans
      (window_rep (x, t)).2.symm)
    have cut := Nat.ModEq.add_right_cancel'
      (offset (l + k + i) x) (show scaled (x, v) + offset (l + k + i) x ≡
        scaled (x, t) + offset (l + k + i) x [MOD 3 ^ i] from eq)
    exact Prod.ext rfl (Prod.ext cut rfl)
  intro x y h
  have b := (Prod.mk.inj ((Word.join m i).injective h)).2
  rw [short_rep, short_rep]
  dsimp only [next]
  rw [← affine, ← affine, b, add_left_inj]
  have unit := (ZMod.isUnit_iff_coprime _ _).mpr
    (((by decide : Nat.Coprime 2 3).pow_left (time (front i (l + k) y.2))).pow_right k)
  exact unit.mul_right_inj.symm

end StationaryWords.High
