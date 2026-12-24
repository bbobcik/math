module

public import Collatz.GeometricWords
public import Collatz.ScaleGrid
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Averaging the normalized integer numerator

The integer numerator divided by the binary time factor is a
real sum whose mean stays bounded. A single first-moment estimate is
enough to control its contribution to the number of required trits.
-/

@[expose] public section
noncomputable section
namespace StationaryWords.Quarter
open High Collatz.GapBias Real Filter Topology
variable {m : ℕ}

/-- The bias is an ordinary natural number before reduction modulo
a power of three. -/
def numerator (u : Word m) := bias (Word.list m u).reverse

/-- Divide the affine numerator by the power of two paid for by this word. -/
def fraction (u : Word m) : ℝ := numerator u / (2 : ℝ) ^ time u

/-- The normalized offset contributes no negative terms to the expectation. -/
theorem fraction_nonneg (u : Word m) : 0 ≤ fraction u := by unfold fraction; positivity

/-- Adding the first gap scales the rest by three and divides by
the binary factor of this first gap. -/
theorem fraction_step (i : ℕ) (u : Word m) :
    fraction (m := m + 1) (i, u) = (1 + 3 * fraction u) / (2 : ℝ) ^ (i + 1) := by
  unfold fraction numerator time
  simp only [Word.list, List.reverse_cons, bias_append, cost_append]
  simp only [bias, cost, List.length_nil, List.length_singleton, pow_one, pow_zero, mul_zero,
      zero_add, add_zero,
    mul_one, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, pow_add]
  field_simp

/-- Averaging the discount for one gap gives the multiplier for each successive
contribution. -/
theorem inverse_mean : HasSum (fun i => gap i / (2 : ℝ) ^ (i + 1)) (1 / 5) := by
  have t := (hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 3 / 8)
    (by norm_num)).mul_left (1 / 8 : ℝ)
  norm_num at t
  apply t.congr_fun
  intro i
  unfold gap
  rw [pow_succ, show (3 : ℝ) / 8 = 3 / 4 / 2 by norm_num, div_pow (3 / 4 : ℝ) 2]
  ring

/-- If the previous mean is b, the next mean is (1+3b)/5.
One is a convenient invariant upper bound. -/
theorem fraction_mean (m : ℕ) : ∃ b : ℝ, b ≤ 1 ∧
    HasSum (fun u => law (Word.list m u) * fraction u) b := by
  induction m with
  | zero =>
    refine ⟨0, zero_le_one, ?_⟩
    simp [fraction, numerator, Word.list, bias]
  | succ m ih =>
    obtain ⟨b, hb, h⟩ := ih
    refine ⟨1 / 5 * (1 + 3 * b), by linarith, ?_⟩
    apply sum_rows (f := fun u : ℕ × Word m => law (Word.list (m + 1) u) * fraction (m := m + 1) u)
      (fun _ => mul_nonneg (positive _).le (fraction_nonneg _)) _
      (inverse_mean.mul_right (1 + 3 * b))
    intro i
    apply (((Word.total bounded.1 m).add (h.mul_left 3)).mul_left
      (gap i / (2 : ℝ) ^ (i + 1))).congr_fun
    intro u
    rw [fraction_step]
    change gap i * law (Word.list m u) * _ = _
    ring

/-- A moderate total and a moderate real fraction suffice for exact
integer recovery from the chosen number of trits. -/
theorem fits {t : ℕ} (ht : 0 < t) (u : Word (200 * t))
    (small : Word.ticks (200 * t) u ≤ (4 + 1 / 1000) * ↑(200 * t : ℕ))
    (low : fraction u ≤ exp (↑(200 * t : ℕ) / 2000)) : numerator u < 3 ^ (505 * t) := by
  have a := (div_le_iff₀ (by positivity : 0 < (2 : ℝ) ^ time u)).mp low
  have e : exp (↑(200 * t : ℕ) / 2000) * (2 : ℝ) ^ time u < (3 : ℝ) ^ (505 * t) := by
    rw [← log_lt_log_iff (by positivity) (by positivity), log_mul (by positivity) (by positivity),
      log_exp, log_pow, log_pow, time_cast]
    push_cast at *
    linarith [mul_lt_mul_of_pos_right TritPrice.precision_margin (Nat.cast_pos.mpr ht),
      mul_le_mul_of_nonneg_right small (log_nonneg (by norm_num : (1 : ℝ) ≤ 2))]
  exact_mod_cast a.trans_lt e

end StationaryWords.Quarter
