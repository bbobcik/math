module

public import Collatz.MarkedControl
public import Collatz.MarkedBudget
public import Collatz.MarkedLow
public import Collatz.MarkedLimits
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! One integrable bound simultaneously controls the errors of all
marked layers at every depth K ≤ k < 2^j. The same positive density
will serve at all depths and for every number of odd ticks. -/

@[expose] public section
noncomputable section
namespace Collatz.InverseTree
open Finset MeasureTheory Real

open Filter StationaryWords Quarter

/-- Power of the lower precision used to balance the two estimates. -/
def markRate (r : ℝ) (l : ℕ) := (l:ℝ)^(-(r:ℝ))

/-- The selected power is positive at all positive precisions. -/
theorem markRate_pos (r : ℝ) {l : ℕ} (hl : 1 ≤ l) : 0 < markRate r l := by
  have p : 0 < l := hl
  unfold markRate
  positivity

/-- Each upper bound on the contribution of high trits is integrable. -/
theorem high_int {l : ℕ} (hl : 1 ≤ l) (j : ℕ) (d : ℝ) :
    Integrable (highCost j l d) uniformUnits :=
  (((integrable_const 6).add (allCost_mean (l := 1) le_rfl j).1).const_mul d).add
    ((allCost_mean hl j).1.div_const d)

/-- The clock signal tail makes the high-trit term small in mean,
uniformly in the upper endpoint of the depth interval. -/
theorem high_mean {r : ℝ} (hr : 0 < r) (d : DigitDecay r) : ∃ A : ℝ, 0 < A ∧ ∀ᶠ l : ℕ in atTop, ∀ j,
    (∫ x, highCost j l (markRate r l) x ∂uniformUnits) ≤ A * ((j:ℝ)+1)^4 * markRate r l := by
  obtain ⟨D,pD,u⟩ := markSignal_bounded
  obtain ⟨C,pC,h⟩ := d.tail hr
  refine ⟨6+20*D+20*C,by positivity,?_⟩
  filter_upwards [h,eventually_ge_atTop 1] with l tail hl j
  have p := markRate_pos r hl
  have eq : (l:ℝ)^(-(2*r:ℝ)) = markRate r l ^ 2 := by
    rw [sq,markRate,← rpow_add (Nat.cast_pos.mpr hl)]
    congr 1
    ring
  have b : markSignal j l ≤ C * markRate r l ^ 2 := by rw [← eq]; exact tail _
  obtain ⟨i1,h1⟩ := allCost_mean (l := 1) le_rfl j
  obtain ⟨il,h2⟩ := allCost_mean hl j
  unfold highCost
  erw [integral_add (((integrable_const 6).add i1).const_mul _) (il.div_const _),
    integral_const_mul,integral_add (integrable_const _) i1,integral_const,
    probReal_univ,one_smul,integral_div]
  have low := h1.trans (mul_le_mul_of_nonneg_left (u j) (by positivity))
  have hi := h2.trans (mul_le_mul_of_nonneg_left b (by positivity))
  apply (add_le_add (mul_le_mul_of_nonneg_left (add_le_add_right low 6) p.le)
    (div_le_div_of_nonneg_right hi p.le)).trans
  have one : 1 ≤ ((j:ℝ)+1)^4 := one_le_pow₀ (by simp)
  have aux : markRate r l ≤ ((j:ℝ)+1)^4 * markRate r l := le_mul_of_one_le_left p.le one
  field_simp
  nlinarith

/-- All costs evaluated at the lower end K of the depth interval.
Only K and the cutoffs j and l appear, so one exception estimate will
be enough for the entire interval. -/
def jointBudget (r : ℝ) (j l K : ℕ) (f : TernaryUnit → ℝ) (x : TernaryUnit) :=
  highCost j l (markRate r l) x + ((1/4:ℝ)^l + 2 * clockRemainder l x +
    20 * clockSpread l x / √(K:ℝ)) + |stationaryMass.level l x - f x|

/-- All summands in the error bound are nonnegative. -/
theorem joint_nonneg (r : ℝ) {l : ℕ} (hl : 1 ≤ l) (j K : ℕ) (f : TernaryUnit → ℝ) (x : TernaryUnit) :
    0 ≤ jointBudget r j l K f x := by
  have a := highCost_nonneg j l (markRate_pos r hl) x
  have b := remainder_nonneg l x
  have c := spread_nonneg l x
  unfold jointBudget
  positivity

/-- The budget is integrable whenever the limiting density is. -/
theorem budget_int (r : ℝ) {l : ℕ} (hl : 1 ≤ l) (j K : ℕ) {f : TernaryUnit → ℝ}
    (p : QuarterProfile f) : Integrable (jointBudget r j l K f) uniformUnits :=
  ((high_int hl j _).add (((integrable_const _).add ((remainder_int l).const_mul _)).add
    (((spread_int l).const_mul _).div_const _))).add
    ((stationaryMass.integrable l).sub p.2.1).abs

/-- At a fixed root, add the errors from the high trits, the remaining
binomial translation and the stationary density approximation. -/
theorem joint_le_budget (r : ℝ) {l j K k : ℕ} (hl : 1 ≤ l) (size : 32*l ≤ K)
    (lo : K ≤ k) (hi : k < 2^j) (f : TernaryUnit → ℝ) (x : TernaryUnit) :
    jointError k f x ≤ jointBudget r j l K f x := by
  let c := stationaryMass.level l x
  have cmp (m : ℕ) :
      |markedLevel k (k+1) m x - binomialQuarter k m * f x| ≤
      |markedLevel k (k+1) m x - markedLevel k l m x| +
      |markedLevel k l m x - binomialQuarter k m * c| + binomialQuarter k m * |c - f x| := by
    have e : binomialQuarter k m * |c - f x| =
        |binomialQuarter k m * c - binomialQuarter k m * f x| := by
      rw [← mul_sub,abs_mul,abs_of_nonneg (binomial_nonneg ..)]
    rw [e]
    apply (abs_sub_le _ (binomialQuarter k m * c) _).trans
    exact add_le_add_left (abs_sub_le _ _ _) _
  have low := marked_low hl (size.trans lo) x
  have high := marked_high hi (by omega : l ≤ k+1) (markRate_pos r hl) x
  have den := div_le_div_of_nonneg_left (mul_nonneg (by norm_num : (0:ℝ) ≤ 20)
    (spread_nonneg l x)) (sqrt_pos_of_pos (Nat.cast_pos.mpr (by omega : 0 < K)))
    (sqrt_le_sqrt (Nat.cast_le.mpr lo))
  unfold jointError
  apply (sum_le_sum (fun m _ => cmp m)).trans
  rw [sum_add_distrib,sum_add_distrib,← sum_mul,binomial_sum le_rfl,one_mul]
  exact add_le_add_left (add_le_add high (low.trans (add_le_add_right den _))) _

/-- Cost of restoring the low trits through the success clock.
The hypothesis balances the standard deviation of that clock
against the width of the final binomial law. -/
theorem clock_cost_mean {r : ℝ} (le : r ≤ 1) {l K : ℕ} (hl : 1 ≤ l)
    (balance : √(l:ℝ) / √(K:ℝ) ≤ markRate r l) :
    (∫ x, ((1/4:ℝ)^l + 2 * clockRemainder l x + 20 * clockSpread l x / √(K:ℝ))
      ∂uniformUnits) ≤ 103 * markRate r l := by
  have inv : 1/(l:ℝ) ≤ markRate r l := by
    rw [one_div,← rpow_neg_one]
    exact rpow_le_rpow_of_exponent_le (by exact_mod_cast hl) (by linarith)
  have tail : (1/4:ℝ)^l ≤ 1/(l:ℝ) := by
    rw [one_div,inv_pow,one_div]
    apply inv_anti₀ (Nat.cast_pos.mpr hl)
    exact_mod_cast Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (by decide : 2 ≤ 4) l)
  have term := div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (spread_mean hl) (by norm_num : (0:ℝ) ≤ 20))
    (sqrt_nonneg (K:ℝ))
  have b : 20 * (5 * √(l:ℝ)) / √(K:ℝ) ≤ 100 * markRate r l := by
    rw [show (20:ℝ) * (5 * √(l:ℝ)) / √(K:ℝ) = 100 * (√(l:ℝ)/√(K:ℝ)) by ring]
    exact mul_le_mul_of_nonneg_left balance (by norm_num)
  have it := (remainder_int l).const_mul (2:ℝ)
  have is := ((spread_int l).const_mul (20:ℝ)).div_const (√(K:ℝ))
  erw [integral_add ((integrable_const _).add it) is,integral_add (integrable_const _) it,
    integral_div,integral_const_mul,integral_const_mul,integral_const,probReal_univ,one_smul]
  linarith [term.trans b,remainder_mean hl]

/-- Joint budget in mean, with one constant for all three scales.
The profile is the very same quarter-law density as before. -/
theorem joint_mean_bound {r : ℝ} (hr : 0 < r) (le : r ≤ 1) (d : DigitDecay r) :
    ∃ f : TernaryUnit → ℝ, QuarterProfile f ∧ ∃ C : ℝ, 0 < C ∧
      ∀ᶠ l : ℕ in atTop, ∀ j K : ℕ, √(l:ℝ) / √(K:ℝ) ≤ markRate r l →
        (∫ x, jointBudget r j l K f x ∂uniformUnits) ≤ C * ((j:ℝ)+1)^4 * markRate r l := by
  obtain ⟨f,p,_,D,pD,decay⟩ := quarter_profile_of_decay hr d
  obtain ⟨A,pA,h⟩ := high_mean hr d
  refine ⟨f,p,A+103+D,by positivity,?_⟩
  filter_upwards [h,decay,eventually_ge_atTop 1] with l high low hl j K bal
  have err := ((stationaryMass.integrable l).sub p.2.1).abs
  have it := ((integrable_const ((1/4:ℝ)^l)).add ((remainder_int l).const_mul (2:ℝ))).add
    (((spread_int l).const_mul (20:ℝ)).div_const (√(K:ℝ)))
  unfold jointBudget
  erw [integral_add ((high_int hl j _).add it) err,integral_add (high_int hl j _) it]
  apply (add_le_add (add_le_add (high j) (clock_cost_mean le hl bal)) low).trans
  have cost : markRate r l ≤ ((j:ℝ)+1)^4 * markRate r l :=
    le_mul_of_one_le_left (markRate_pos r hl).le (one_le_pow₀ (by simp))
  change _ + D * markRate r l ≤ _
  linarith [mul_le_mul_of_nonneg_left cost pD.le]

end Collatz.InverseTree
