module

public import Collatz.TritLifts
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Tests for the distribution of the current root

A multiplicative test on the current unit. Its uniform mean
does not increase when another block is prefixed. Its logarithm
dominates the expected cumulative reward minus the reference price.
-/

@[expose] public section
noncomputable section
namespace Collatz.InverseTree
open Finset FiniteMean Real

/-- Concavity of log for a uniform finite sample, via the tangent line. -/
theorem log_uniform {X : Type} {s : Finset X} (hs : s.Nonempty)
    {f : X → ℝ} (pos : ∀ i, 0 < f i) :
    uniform s (fun i => log (f i)) ≤ log (uniform s f) := by
  let a := uniform s f
  have card : (0 : ℝ) < s.card := Nat.cast_pos.mpr (card_pos.mpr hs)
  have ha : 0 < a := div_pos (sum_pos (fun i _ => pos i) hs) card
  have cell (i : X) : log (f i) ≤ log a + f i * a⁻¹ - 1 := by
    have t := log_le_sub_one_of_pos (div_pos (pos i) ha)
    rw [log_div (pos i).ne' ha.ne', div_eq_mul_inv] at t
    linarith
  have eq : ∑ i ∈ s, f i = s.card * a := by
    unfold a uniform
    field_simp
  have t := sum_le_sum (s := s) (fun i _ => cell i)
  rw [sum_sub_distrib, sum_add_distrib, ← sum_mul, eq, mul_assoc, mul_inv_cancel₀ ha.ne',
    sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul] at t
  exact (div_le_iff₀ card).mpr (by change ∑ i ∈ s, log (f i) ≤ log a * _; linarith)

namespace Rule
variable {m K : ℕ} (R : Rule m K) (g : Root → ℝ) (a : ℝ)

/-- The reference price a is paid once per draw. -/
def test : ℕ → Root → ℝ
  | 0, _ => 1
  | t + 1, x => exp (g x - a) * R.jump (test t) x

/-- Strict positivity allows taking the logarithm at every finite horizon. -/
theorem test_pos (t : ℕ) (x : Root) : 0 < R.test g a t x := by
  induction t generalizing x with
  | zero => exact one_pos
  | succ t ih =>
    rw [test]
    exact mul_pos (exp_pos _) (div_pos (sum_pos (fun w _ => ih _) (R.nonempty x))
      (Nat.cast_pos.mpr (card_pos.mpr (R.nonempty x))))

/-- Use the logarithm of the multiplicative test to bound reward above the linear allowance.
-/
theorem test_log (t : ℕ) (x : Root) :
    R.earn g t x ≤ a * t + log (R.test g a t x) := by
  induction t generalizing x with
  | zero => simp [earn, test]
  | succ t ih =>
    have p := R.test_pos g a t
    let f := fun w => R.test g a t (R.start x w).stop
    have h : 0 < R.jump (R.test g a t) x :=
      div_pos (sum_pos (fun w _ => p _) (R.nonempty x))
        (Nat.cast_pos.mpr (card_pos.mpr (R.nonempty x)))
    have e : R.jump (R.earn g t) x ≤ a * t + log (R.jump (R.test g a t) x) := by
      have j := log_uniform (R.nonempty x) (f := f) fun w => p _
      apply le_trans _ (add_le_add_right j (a * t))
      have c : (0 : ℝ) < (R.menu x).card := Nat.cast_pos.mpr (card_pos.mpr (R.nonempty x))
      unfold jump draw uniform
      rw [← sub_le_iff_le_add, ← sub_div, div_le_iff₀ c, mul_comm, ← nsmul_eq_mul,
        ← sum_const, ← sum_sub_distrib]
      exact sum_le_sum fun w _ => sub_le_iff_le_add.mpr (ih _)
    rw [test, earn, log_mul (exp_pos _).ne' h.ne', log_exp, Nat.cast_succ]
    linarith

/-- A fair one-block price yields a fair test at every horizon.
Fix the low m trits of the lift before averaging the rest. -/
theorem test_fair (local_g : Local m g)
    (fair : ∀ x, lifts m x (fun y => exp (g y - a)) ≤ (3 : ℝ) ^ m) (t : ℕ) :
    Local (m * t) (R.test g a t) ∧ ∀ x, lifts (m * t) x (R.test g a t) ≤ (3 : ℝ) ^ (m * t) := by
  induction t with
  | zero =>
    constructor
    · intro x y _; rfl
    intro x; simp only [lifts, test, sum_const, card_univ, ZMod.card, nsmul_eq_mul, Nat.cast_pow,
        Nat.cast_ofNat, mul_one, le_refl]
  | succ t ih =>
    rw [Nat.mul_succ, Nat.add_comm]
    constructor
    · intro x y eq
      rw [test, test, local_g x y (eq.of_dvd (pow_dvd_pow _ (by omega))), R.jump_local ih.1 x y eq]
    intro x
    rw [split_lifts, pow_add]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (fair x) (by positivity))
    unfold lifts
    rw [sum_mul]
    apply sum_le_sum
    intro i _
    simp only [test, fun b => local_g _ _ (raised (m := m) (raiseUnit x i.val) b), ← mul_sum]
    exact mul_le_mul_of_nonneg_left (R.jump_lifts ih.1 ih.2 _) (exp_pos _).le

end Rule
end Collatz.InverseTree
