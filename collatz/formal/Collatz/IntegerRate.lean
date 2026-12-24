module

public import Collatz.Growth
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Integer certificates for rational growth rates

Integer comparisons for growth at any positive rational base a/b.
This formulation can be used with exact computations. A fixed depth check
cannot certify the eventual quantifiers.
-/

@[expose] public section
namespace Growth
open Real Filter

variable {α : Type*} {a b : ℕ}

/-- After raising to power d, allow a factor of two per tick in each direction. -/
def IntegerRate (f : ℕ → α → ℕ) (a b : ℕ) : Prop :=
  ∀ d : ℕ, 0 < d → ∃ K : ℕ, ∀ k ≥ K, ∀ z,
    (a ^ k) ^ d ≤ 2 ^ k * (b ^ k * f k z) ^ d ∧ (b ^ k * f k z) ^ d ≤ 2 ^ k * (a ^ k) ^ d

/-- Taking logs of an integer comparison is safe for positive operands. -/
private theorem compareLog {x y : ℕ} (hx : 0 < x) (hy : 0 < y) :
    x ≤ y ↔ log x ≤ log y := by
  rw [log_le_log_iff (Nat.cast_pos.mpr hx) (Nat.cast_pos.mpr hy), Nat.cast_le]

/-- At fixed depth the tolerance in log rate is exactly log(2)/d. -/
theorem integerWindow (ha : 0 < a) (hb : 0 < b) {d k x : ℕ}
    (hd : 0 < d) (hk : 0 < k) (hx : 0 < x) :
    ((a ^ k) ^ d ≤ 2 ^ k * (b ^ k * x) ^ d ∧ (b ^ k * x) ^ d ≤ 2 ^ k * (a ^ k) ^ d) ↔
      |log x / k - log ((a : ℝ) / b)| ≤ log 2 / d := by
  have A := pow_pos (pow_pos ha k) d
  have B := pow_pos (Nat.mul_pos (pow_pos hb k) hx) d
  have two := pow_pos (by decide : 0 < (2 : ℕ)) k
  rw [compareLog A (Nat.mul_pos two B), compareLog B (Nat.mul_pos two A)]
  push_cast
  have ap := Nat.cast_pos (α := ℝ) |>.mpr ha
  have bp := Nat.cast_pos (α := ℝ) |>.mpr hb
  have xp := Nat.cast_pos (α := ℝ) |>.mpr hx
  have kp := Nat.cast_pos (α := ℝ) |>.mpr hk
  have dp := Nat.cast_pos (α := ℝ) |>.mpr hd
  rw [log_mul (pow_pos (by norm_num : (0 : ℝ) < 2) k).ne'
        (pow_pos (mul_pos (pow_pos bp k) xp) d).ne',
      log_mul (pow_pos (by norm_num : (0 : ℝ) < 2) k).ne' (pow_pos (pow_pos ap k) d).ne']
  simp only [log_pow, log_mul (pow_pos bp k).ne' xp.ne', log_div ap.ne' bp.ne']
  rw [abs_le, ← neg_div, le_sub_iff_add_le, sub_le_iff_le_add,
    le_div_iff₀ kp, div_le_iff₀ kp]
  -- Clear the sole remaining denominator by scaling each comparison.
  conv_rhs =>
    lhs; rw [← mul_le_mul_iff_right₀ dp]
  conv_rhs =>
    rhs; rw [← mul_le_mul_iff_right₀ dp]
  simp only [← mul_assoc, mul_add, mul_div_cancel₀ _ dp.ne']
  constructor <;> rintro ⟨u, v⟩ <;> constructor <;> linarith

/-- The tolerances log(2)/d approach zero, so the integer tests capture
exactly the same uniform limit. -/
theorem integerRate_iff {f : ℕ → α → ℕ} (pos : ∀ k z, 0 < f k z)
    (ha : 0 < a) (hb : 0 < b) :
    IntegerRate f a b ↔ Rate f (log ((a : ℝ) / b)) := by
  rw [rate_iff pos]
  have two := log_pos (by norm_num : (1 : ℝ) < 2)
  constructor
  · intro h ε he
    obtain ⟨d, hd⟩ := exists_nat_gt (log 2 / ε)
    have dp := (div_pos two he).trans hd
    have dpos := Nat.cast_pos.mp dp
    obtain ⟨K, hK⟩ := h d dpos
    filter_upwards [eventually_ge_atTop K, eventually_gt_atTop 0] with k hk kp z
    apply ((integerWindow ha hb dpos kp (pos k z)).mp (hK k hk z)).trans
    exact (div_le_iff₀ dp).mpr (by linarith [(div_lt_iff₀ he).mp hd])
  · intro h d hd
    apply eventually_atTop.mp
    filter_upwards [h _ (div_pos two (Nat.cast_pos.mpr hd)), eventually_gt_atTop 0]
      with k hk kp z
    exact (integerWindow ha hb hd kp (pos k z)).mpr (hk z)

end Growth
