module

public import Collatz.LogScales
public import Mathlib.Analysis.PSeries
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Logarithmic scales for a general grid

A logarithmic scale argument for an arbitrary finite grid. The
translation is w cells. We compare r adjacent groups after dropping
the first one and charge an upper bound B per unit scale. A finer
grid can certify a prescribed exponent with the same signal budget.
-/

@[expose] public section
noncomputable section
namespace TritPrice.Grid
open Filter Real Finset LogScales

/-- Left endpoint divided by the translated right endpoint. -/
def ratio (w j : ℕ) := ((j : ℝ) + 1) / (j + ((w + 2 : ℕ) : ℝ))

/-- The dropped cell ensures every ratio is positive. -/
theorem ratio_pos (w j : ℕ) : 0 < ratio w j := by unfold ratio; positivity

variable (w r : ℕ) (B : ℝ)

/-- The measured ratios on one scale. -/
def measured (d : ℕ → ℝ) (t j : ℕ) := d ((j + (w + 2)) * t) / d ((j + 1) * t)

/-- The coefficient of the logarithmic length after subtracting
the signal budget. -/
def credit := (∑ j ∈ range r, ratio w j * (1 - log (ratio w j))) - B

/-- The coefficient of the terminal log signal including rounding. -/
def cost (T : ℕ) := ∑ j ∈ range r, ratio w j * (-log (ratio w j) + 1 / T)

variable {d : ℕ → ℝ}

/-- The tangent inequality log x ≤ x-1 converts the arithmetic
budget into a lower bound for weighted logarithmic drops. -/
theorem one_scale (pos : ∀ i, 0 < d i) (t : ℕ)
    (bound : ∑ j ∈ range r, measured w d t j ≤ B) :
    credit w r B ≤ ∑ j ∈ range r, ratio w j * (-log (d ((j + (w + 2)) * t)) - -log (d ((j + 1) *
        t))) := by
  have term (j : ℕ) : ratio w j * (1 - log (ratio w j)) - measured w d t j ≤
      ratio w j * (-log (d ((j + (w + 2)) * t)) - -log (d ((j + 1) * t))) := by
    have r := ratio_pos w j
    have m : 0 < measured w d t j := div_pos (pos _) (pos _)
    have h := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos m r)) r.le
    rw [log_div m.ne' r.ne', mul_sub, mul_sub, mul_div_cancel₀ _ r.ne'] at h
    unfold measured at *
    rw [log_div (pos _).ne' (pos _).ne'] at h
    linarith
  unfold credit
  apply le_trans (sub_le_sub_left bound _)
  rw [← sum_sub_distrib]
  exact sum_le_sum fun j _ => term j

/-- The accumulated log drop controls every sufficiently late index U.
No comparison of adjacent signal values is required. -/
theorem accumulated (pos : ∀ i, 0 < d i) (unit : d 0 ≤ 1) (mono : Antitone d)
    {T N U : ℕ} (ht : 0 < T) (hn : T ≤ N) (hu : (r + w + 1) * N ≤ U)
    (bound : ∀ t ≥ T, ∑ j ∈ range r, measured w d t j ≤ B) :
    credit w r B * (log (N : ℝ) - log T) ≤ cost w r T * -log (d U) := by
  let f (i : ℕ) := -log (d i)
  have fm : Monotone f := fun i j h => neg_le_neg (log_le_log (pos j) (mono h))
  have fp : 0 ≤ f 0 := neg_nonneg.mpr (log_nonpos (pos 0).le unit)
  have lo := sum_le_sum (s := Ico T N) fun t h => mul_le_mul_of_nonneg_left
    (one_scale w r B pos t (bound t (mem_Ico.mp h).1)) (weight_pos (ht.trans_le (mem_Ico.mp h).1))
  rw [← sum_mul, show ∑ t ∈ Ico T N, weight t = log (N : ℝ) - log T from
    sum_Ico_sub (fun n => log (n : ℝ)) hn, mul_comm] at lo
  apply lo.trans
  simp only [mul_sum]
  rw [sum_comm]
  unfold cost
  rw [sum_mul]
  apply sum_le_sum
  intro j hj
  have h := average (f := f) fp fm (a := j + 1) (b := j + (w + 2)) (by omega) (by omega)
    ht ((Nat.mul_le_mul_right N (show j + (w + 2) ≤ r + w + 1 by
      have := mem_range.mp hj; omega)).trans hu)
  have a := mul_le_mul_of_nonneg_left h (ratio_pos w j).le
  push_cast at a
  rw [← mul_assoc, mul_sum] at a
  unfold ratio at a ⊢
  push_cast at a ⊢
  simpa only [f, mul_left_comm] using a

/-- Within each group use monotonicity at both endpoints. Each
observed ratio is paid for by a disjoint group of t signal prices. -/
theorem grid_bound (pos : ∀ i, 0 < d i) (mono : Antitone d)
    {t : ℕ} (ht : 0 < t) (e : ℕ → ℝ) (pe : ∀ i, 0 ≤ e i)
    (test : ∀ i, d (w * t + i) ≤ e i * d i)
    (budget : ∑ i ∈ range ((r + 1) * t), e i ≤ B * t) :
    ∑ j ∈ range r, measured w d t j ≤ B := by
  have prefixBound (n : ℕ) :
      (∑ j ∈ range n, measured w d t j) * t ≤ ∑ i ∈ range ((n + 1) * t), e i := by
    induction n with
    | zero => simpa only [range_zero, sum_empty, zero_mul] using
        (sum_nonneg (s := range ((0 + 1) * t)) fun i _ => pe i)
    | succ n ih =>
      rw [sum_range_succ, add_mul, Nat.succ_mul (n + 1), sum_range_add]
      apply add_le_add ih
      rw [mul_comm, ← nsmul_eq_mul, ← card_range t, ← sum_const, card_range]
      apply sum_le_sum
      intro i hi
      have l := mem_range.mp hi
      have a : w * t + ((n + 1) * t + i) ≤ (n + (w + 2)) * t := by
        simp only [Nat.add_mul]
        omega
      exact (div_le_iff₀ (pos _)).mpr ((mono a).trans ((test _).trans
        (mul_le_mul_of_nonneg_left (mono (Nat.le_add_right _ _)) (pe _))))
  exact (mul_le_mul_iff_left₀ (Nat.cast_pos.mpr ht)).mp ((prefixBound r).trans budget)

/-- A grid whose credit pays for exponent a proves the corresponding
pointwise power bound. The threshold absorbs the initial irregularity. -/
theorem power (pos : ∀ i, 0 < d i) (unit : d 0 ≤ 1) (mono : Antitone d)
    {T : ℕ} (ht : 0 < T) (bound : ∀ t ≥ T, ∑ j ∈ range r, measured w d t j ≤ B)
    {a : ℝ} (ha : 0 < a) (pc : 0 < cost w r T) (sl : a * cost w r T ≤ credit w r B) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ i : ℕ in atTop, d i ≤ C * (i : ℝ) ^ (-a) := by
  let L := r + w + 1
  have lp : 0 < L := Nat.succ_pos _
  refine ⟨exp (a * (log (2 * (L : ℝ)) + log T)), exp_pos _, ?_⟩
  filter_upwards [eventually_ge_atTop (T * L)] with U hu
  -- Use complete grid intervals and keep the leftover length in the constant.
  let N := U / L
  have hn : T ≤ N := (Nat.le_div_iff_mul_le lp).mpr hu
  have pn : (0 : ℝ) < N := Nat.cast_pos.mpr (ht.trans_le hn)
  have pu : (0 : ℝ) < U := Nat.cast_pos.mpr ((Nat.mul_pos ht lp).trans_le hu)
  have h := accumulated w r B pos unit mono ht hn (Nat.mul_div_le U L) bound
  have h' := (mul_le_mul_of_nonneg_right sl (sub_nonneg.mpr (log_le_log
    (Nat.cast_pos.mpr ht) (Nat.cast_le.mpr hn)))).trans h
  rw [mul_comm a, mul_assoc] at h'
  have le := (mul_le_mul_iff_right₀ pc).mp h'
  have up : U ≤ 2 * L * N := by
    have u := Nat.lt_mul_div_succ U lp
    have v := Nat.mul_le_mul_left L (show 1 ≤ N from ht.trans_le hn)
    unfold N at *
    rw [Nat.mul_add, Nat.mul_one] at u
    rw [Nat.mul_one] at v
    rw [Nat.mul_assoc]
    omega
  have logU := log_le_log pu (show (U : ℝ) ≤ 2 * L * N by exact_mod_cast up)
  rw [log_mul (by positivity) pn.ne'] at logU
  rw [Real.rpow_def_of_pos pu, ← exp_add, ← log_le_iff_le_exp (pos U)]
  linarith [mul_le_mul_of_nonneg_left logU ha.le]

end TritPrice.Grid
