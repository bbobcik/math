module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Geometric entropy and the tangent at mean four

Numerical bounds for gap counts, in natural logarithms.
These are inequalities of real functions. They do not assert an entropy
theorem for any stochastic process.
-/

@[expose] public section
noncomputable section
namespace GapEntropy
open Real

/-- Logarithm of the composition growth base Φ at mean gap a. -/
def geometric (a : ℝ) := a * log a - (a - 1) * log (a - 1)

/-- The tangent at any mean u > 1 bounds the geometric entropy.
Apply log x ≤ x - 1 to the two normalized ratios. Their errors cancel. -/
theorem tangent {a u : ℝ} (ha : 1 < a) (hu : 1 < u) :
    geometric a ≤ a * log (u / (u - 1)) + log (u - 1) := by
  have ap : 0 < a := by linarith
  have up : 0 < u := by linarith
  have am : 0 < a - 1 := by linarith
  have um : 0 < u - 1 := by linarith
  have h := log_le_sub_one_of_pos (div_pos ap up)
  have g := log_le_sub_one_of_pos (div_pos (mul_pos ap um) (mul_pos up am))
  rw [log_div ap.ne' up.ne'] at h
  rw [log_div (mul_pos ap um).ne' (mul_pos up am).ne',
    log_mul ap.ne' um.ne', log_mul up.ne' am.ne'] at g
  -- After weighting the two logarithmic inequalities their linear errors sum to zero.
  have cancel : a / u - 1 + (a - 1) * (a * (u - 1) / (u * (a - 1)) - 1) = 0 := by
    field_simp
    ring
  unfold geometric
  rw [log_div up.ne' um.ne']
  linarith [mul_le_mul_of_nonneg_left g am.le]

/-- Piecewise proposed maximum rate per gap. -/
def envelope (a : ℝ) :=
  if a ≤ 3 then (a - 1) * log (3 / 2) else geometric a - log 3

/-- The two formulas coincide at mean three. -/
theorem join : geometric 3 - log 3 = 2 * log (3 / 2) := by
  unfold geometric
  rw [show (3 : ℝ) - 1 = 2 by norm_num, log_div (by norm_num) (by norm_num)]
  ring

/-- Mean four gives the required lower exponent exactly. -/
theorem atFour : geometric 4 - log 3 = 4 * log (4 / 3) := by
  unfold geometric
  rw [show (4 : ℝ) - 1 = 3 by norm_num, log_div (by norm_num) (by norm_num)]
  ring

/-- The price per tick is at most log (4/3) on both branches.
On [1,3] the difference is linear, so checking the endpoints suffices. -/
theorem price {a : ℝ} (ha : 1 ≤ a) : envelope a ≤ a * log (4 / 3) := by
  have bound (x : ℝ) (hx : 1 < x) : geometric x - log 3 ≤ x * log (4 / 3) := by
    have h := tangent hx (by norm_num : (1 : ℝ) < 4)
    rw [show (4 : ℝ) - 1 = 3 by norm_num] at h
    linarith
  unfold envelope
  split
  · next h =>
      have left := log_nonneg (by norm_num : (1 : ℝ) ≤ 4 / 3)
      have right := bound 3 (by norm_num)
      rw [join] at right
      linarith [mul_le_mul_of_nonneg_left right (sub_nonneg.mpr ha),
        mul_nonneg (sub_nonneg.mpr h) left]
  · next h => exact bound a (by linarith)

/-- For a stationary gap law of mean u, the entropy estimate
bounds residual entropy by max(0, geometric u - log 3). Charge each tick
at the slope at v. -/
theorem charged {u v : ℝ} (hu : 1 ≤ u) (hv : 3 ≤ v) :
    max 0 (geometric u - log 3) - log (v / (v - 1)) * u ≤ log (v - 1) - log 3 := by
  have vp : 0 < v - 1 := by linarith
  have slope := log_nonneg ((one_le_div vp).mpr (by linarith))
  rw [sub_le_iff_le_add, max_le_iff]
  have zero : 0 ≤ log (v - 1) - log 3 + log (v / (v - 1)) * u := by
    have h := log_le_log (by norm_num : (0 : ℝ) < 3) hv
    have h' := mul_le_mul_of_nonneg_left hu slope
    rw [log_div (by linarith : v ≠ 0) vp.ne'] at h' ⊢
    linarith
  refine ⟨zero, ?_⟩
  rcases hu.eq_or_lt with h | h
  · subst u
    simp [geometric]
    linarith [log_nonneg (by norm_num : (1 : ℝ) ≤ 3)]
  · linarith [tangent h (by linarith : 1 < v)]

/-- Choose the tangent at three for small means and at a itself above
three. This single choice covers both formulas, including the join. -/
theorem optimize {a u : ℝ} (hu : 1 ≤ u) :
    let v := max 3 a
    log (v / (v - 1)) * a + (max 0 (geometric u - log 3) - log (v / (v - 1)) * u) ≤ envelope a := by
  intro v
  have hv : 3 ≤ v := le_max_left 3 a
  apply (add_le_add_right (charged hu hv) _).trans
  unfold envelope
  split
  · next h =>
      rw [show v = 3 from max_eq_left h, show (3 : ℝ) - 1 = 2 by norm_num,
        log_div (by norm_num) (by norm_num)]
      exact le_of_eq (by ring)
  · next h =>
      rw [show v = a from max_eq_right (by linarith), log_div (by linarith) (by linarith)]
      unfold geometric
      exact le_of_eq (by ring)

end GapEntropy
