module

public import Collatz.FiniteEntropy
public import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Entropy deficit of a ternary digit

A rational lower bound on the entropy deficit of one trit.
For mean four the coefficient 8/9 suffices. First bound each relative
entropy term by a rational function using its second derivative.
-/

@[expose] public section
noncomputable section
namespace TritPrice
open Real Set

/-- Rational minorant of x log x - x + 1 at unit mass. -/
def minor (x : ℝ) := 3 * (x - 1) ^ 2 / (2 * (x + 2))

/-- Measure the gap between the entropy integrand and its rational lower estimate. -/
private def error (x : ℝ) := x * log x - x + 1 - minor x

/-- Write the derivative separately to locate the minimum of the error. -/
private def slope (x : ℝ) := log x - 3 / 2 + 27 / (2 * (x + 2) ^ 2)

/-- Differentiate away from zero, where the logarithm is smooth. -/
private theorem error_deriv {x : ℝ} (h : 0 < x) : HasDerivAt error (slope x) x := by
  have a := hasDerivAt_id' x
  have b := (((a.sub_const 1).fun_pow 2).const_mul 3).fun_div
    ((a.add_const 2).const_mul 2) (by dsimp; positivity)
  have e := ((((a.fun_mul (hasDerivAt_log h.ne')).sub a).add_const 1).sub b)
  convert e using 1
  · rfl
  unfold slope
  field_simp
  ring

/-- The squared factor makes the slope increasing on the positive half-line. -/
private theorem slope_deriv {x : ℝ} (h : 0 < x) :
    HasDerivAt slope ((x - 1) ^ 2 * (x + 8) / (x * (x + 2) ^ 3)) x := by
  have b := (hasDerivAt_const x (27 : ℝ)).fun_div
    ((((hasDerivAt_id' x).add_const 2).fun_pow 2).const_mul 2) (by dsimp; positivity)
  convert ((hasDerivAt_log h.ne').sub_const (3 / 2)).add b using 1
  · rfl
  field_simp
  ring

/-- Convexity of the error follows from (x+2)^3 - 27x = (x-1)^2(x+8).
The extension at zero is checked separately. -/
theorem minor_le {x : ℝ} (hx : 0 ≤ x) : minor x ≤ x * log x - x + 1 := by
  rcases hx.eq_or_lt with z | h
  · rw [← z]; norm_num [minor]
  have mono : MonotoneOn slope (Ioi 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ioi _)
    · exact fun _ a => (slope_deriv a).continuousAt.continuousWithinAt
    · exact fun _ a => (slope_deriv (interior_subset a)).differentiableAt.differentiableWithinAt
    intro y a
    have py : 0 < y := interior_subset a
    rw [(slope_deriv py).deriv]
    positivity
  -- The tangent at one is horizontal. Convexity will propagate the bound both ways.
  have zero : slope 1 = 0 := by norm_num [slope]
  have base : error 1 = 0 := by norm_num [error, minor]
  apply sub_nonneg.mp
  change 0 ≤ error x
  rw [← base]
  rcases le_total x 1 with lo | hi
  · have anti : AntitoneOn error (Ioc 0 1) := by
      apply antitoneOn_of_deriv_nonpos (convex_Ioc _ _)
      · exact fun _ a => (error_deriv a.1).continuousAt.continuousWithinAt
      · exact fun _ a => (error_deriv (interior_subset a).1).differentiableAt.differentiableWithinAt
      intro y a
      have hy : y ∈ Ioc (0 : ℝ) 1 := interior_subset a
      rw [(error_deriv hy.1).deriv, ← zero]
      exact mono hy.1 one_pos hy.2
    exact anti ⟨h, lo⟩ ⟨one_pos, le_rfl⟩ lo
  have inc : MonotoneOn error (Ici 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici _)
    · exact fun _ a => (error_deriv (zero_lt_one.trans_le a)).continuousAt.continuousWithinAt
    · exact fun _ a => (error_deriv (zero_lt_one.trans_le (interior_subset
        a))).differentiableAt.differentiableWithinAt
    intro y a
    have hy : 1 ≤ y := interior_subset a
    have py := zero_lt_one.trans_le hy
    rw [(error_deriv py).deriv, ← zero]
    exact mono one_pos py hy
  exact inc le_rfl hi hi

/-- Choose any coordinate x at least one, in units of uniform mass.
Write x = 1+2a and the other coordinates as 1-a ± b. Clearing the
three positive denominators leaves a sum of nonnegative terms. -/
private theorem ordered {x y z : ℝ} (hx : 1 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (total : x + y + z = 3) :
    4 * ((x - 1) ^ 2 + (y - 1) ^ 2 + (z - 1) ^ 2) ≤ 9 * (minor x + minor y + minor z) := by
  let a := (x - 1) / 2
  let b := (y - z) / 2
  have ha : 0 ≤ a := by unfold a; linarith
  have small : 0 ≤ 3 - a := by unfold a; linarith
  have ex : x = 1 + 2 * a := by unfold a; ring
  have ey : y = 1 - a + b := by unfold a b; linarith
  have ez : z = 1 - a - b := by unfold a b; linarith
  let D := (x + 2) * (y + 2) * (z + 2)
  have px : 0 < x := by linarith
  have pd : 0 < D := by unfold D; positivity
  have eq : (9 * (minor x + minor y + minor z) - 4 * ((x - 1) ^ 2 + (y - 1) ^ 2 + (z - 1) ^ 2)) * D
      =
      3 * a ^ 2 * (3 - a) * (4 * a - 3) ^ 2 + b ^ 4 * (16 * a + 24) + b ^ 2 * (32 * a ^ 3 + 144 * a
          ^ 2 + 243 * a + 27) := by
    unfold minor D
    field_simp
    rw [ex, ey, ez]
    ring
  apply sub_nonneg.mp
  apply nonneg_of_mul_nonneg_left _ pd
  rw [eq]
  positivity

/-- Scale three probabilities to sum to three so that uniformity is centered at one. -/
theorem triple {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (total : x + y + z = 3) :
    4 * ((x - 1) ^ 2 + (y - 1) ^ 2 + (z - 1) ^ 2) ≤ 9 * (x * log x + y * log y + z * log z) := by
  have t : 4 * ((x - 1) ^ 2 + (y - 1) ^ 2 + (z - 1) ^ 2) ≤ 9 * (minor x + minor y + minor z) := by
    rcases le_total 1 x with a | a
    · exact ordered a hy hz total
    rcases le_total 1 y with b | b
    · linarith [ordered b hx hz (by linarith)]
    linarith [ordered (show 1 ≤ z by linarith) hx hy (by linarith)]
  linarith [minor_le hx, minor_le hy, minor_le hz]

open Finset

/-- Squared magnitude of the nontrivial Fourier coefficient. It is
zero at the uniform trit and one for a deterministic trit. -/
def signal (p : ZMod 3 → ℝ) := (3 * (∑ i, p i ^ 2) - 1) / 2

/-- Expand a trit sum into its three coordinates for the scalar inequality. -/
theorem sum_three (f : ZMod 3 → ℝ) : ∑ i, f i = f 0 + f 1 + f 2 := by
  rw [show (univ : Finset (ZMod 3)) = {0, 1, 2} by decide]
  simp [show (0 : ZMod 3) ≠ 2 by decide, show (1 : ZMod 3) ≠ 2 by decide, add_assoc]

/-- Entropy deficit and signal are comparable with explicit constants.
Zero cells are allowed throughout. -/
theorem deficit {p : ZMod 3 → ℝ} (pos : ∀ i, 0 ≤ p i) (mass : ∑ i, p i = 1) :
    8 / 9 * signal p ≤ log 3 - FiniteEntropy.H p ∧
    log 3 - FiniteEntropy.H p ≤ 2 * signal p := by
  have term (i : ZMod 3) :
      3 * p i * log (3 * p i) = 3 * p i * log 3 - 3 * negMulLog (p i) := by
    rcases (pos i).eq_or_lt with z | h
    · simp [← z]
    rw [log_mul (by norm_num) h.ne', negMulLog_def]
    ring
  have upper (i : ZMod 3) : 3 * p i * log (3 * p i) ≤ 3 * p i * (3 * p i - 1) := by
    rcases (pos i).eq_or_lt with z | h
    · simp [← z]
    exact mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (by positivity)) (by positivity)
  rw [sum_three] at mass
  have low := triple (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3) (pos 0))
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3) (pos 1))
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3) (pos 2)) (by linarith)
  unfold signal FiniteEntropy.H
  rw [sum_three, sum_three]
  constructor <;> linarith [term 0, term 1, term 2, upper 0, upper 1, upper 2,
    congrArg (fun x : ℝ => x * log 3) mass]

end TritPrice
