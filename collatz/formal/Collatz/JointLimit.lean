module

public import Collatz.MarkedScales
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The normalized group budgets form a summable series in mean.
This proves both the marked mean estimate and a single full-measure
statement for all sufficiently large depths at the same root. -/

@[expose] public section
noncomputable section
namespace Collatz.InverseTree
open Finset MeasureTheory Real

open Filter Topology

/-- Positive geometric threshold for a whole depth interval. -/
theorem dyadic_pos (a : ℝ) (n : ℕ) : 0 < dyadicRate a n := by
  unfold dyadicRate
  positivity

/-- Comparing the error at the left endpoint against the target at
the right endpoint leaves a strictly decaying geometric factor. -/
theorem dyadic_ratio (a b : ℝ) (n : ℕ) :
    dyadicRate b n / dyadicRate a (n+1) = ((2:ℝ)^(-(b-a)))^n / ((2:ℝ)^(-a)) := by
  rw [← dyadic_eq,div_eq_div_iff (dyadic_pos a (n+1)).ne' (by positivity)]
  have step : dyadicRate a (n+1) = dyadicRate a n * 2^(-a) := by
    rw [dyadic_eq,dyadic_eq,pow_succ]
  rw [step,← mul_assoc,dyadic_mul,sub_add_cancel]

/-- A fourth power in the scale index is summable against the
remaining geometric factor whenever the two exponents differ. -/
theorem group_summable {w : ℕ} {a b C : ℝ} (lt : a < b) (p : 0 < C) {v : ℕ → ℝ}
    (pos : ∀ n, 0 ≤ v n)
    (bound : ∀ᶠ n : ℕ in atTop, v n ≤
      C * ((w:ℝ)*(n+1)+1)^4 * dyadicRate b n) :
    Summable (fun n => v n / dyadicRate a (n+1)) := by
  have small : ‖(2:ℝ)^(-(b-a))‖ < 1 := by
    rw [Real.norm_eq_abs,abs_of_pos (by positivity)]
    exact rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  apply Summable.of_norm_bounded_eventually
    ((summable_pow_mul_geometric_of_norm_lt_one 4 small).mul_left (C * (2*w+1)^4 / (2:ℝ)^(-a)))
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [bound,eventually_ge_atTop 1] with n hn one
  rw [Real.norm_eq_abs,abs_of_nonneg (div_nonneg (pos n) (dyadic_pos a _).le)]
  apply (div_le_div_of_nonneg_right hn (dyadic_pos a _).le).trans
  rw [mul_div_assoc,dyadic_ratio]
  have h : ((w:ℝ)*(n+1)+1)^4 ≤ ((2*w+1)*(n:ℝ))^4 :=
    pow_le_pow_left₀ (by positivity) (by nlinarith [show (1:ℝ) ≤ n by exact_mod_cast one, Nat.cast_nonneg (α := ℝ) w]) _
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h p.le) (by positivity)).trans
  exact le_of_eq (by ring)

/-- A density and summable relative budget for all sufficiently large
depths, with the normalization taken at the far end of each group. -/
theorem group_limit {a r : ℝ} (s : MarkScale r)
    (hr : 0 < r) (cap : r ≤ 1) (d : StationaryWords.Quarter.DigitDecay r)
    (lt : s.w*a < s.v*r) :
    ∃ f : TernaryUnit → ℝ, QuarterProfile f ∧
      Summable (fun n => (∫ x, s.groupBudget f n x ∂uniformUnits) /
        dyadicRate (s.w*a) (n+1)) := by
  obtain ⟨f,p,C,hC,h⟩ := joint_mean_bound hr cap d
  refine ⟨f,p,group_summable (w := s.w) lt hC
    (fun n => integral_nonneg (joint_nonneg r (s.markPrecision_one n) _ _ _)) ?_⟩
  filter_upwards [s.precision_grows.eventually h] with n hn
  have b := hn (s.w*(n+1)) (s.depthEdge n) (s.mark_balance n)
  rw [s.markRate_eq] at b
  push_cast at b
  exact b

/-- The sum error of the joint density admits the same power bound
in mean and almost surely. Only the pointwise threshold may depend
on the root. Both limits run through all depths. -/
theorem joint_limit_of_decay {a r : ℝ} (s : MarkScale r)
    (hr : 0 < r) (cap : r ≤ 1) (d : StationaryWords.Quarter.DigitDecay r)
    (lt : s.w*a < s.v*r) (ha : 0 < a) :
    ∃ f : TernaryUnit → ℝ, QuarterProfile f ∧
      (∀ᶠ k : ℕ in atTop, (∫ x, jointError k f x ∂uniformUnits) ≤ (k:ℝ)^(-(a:ℝ))) ∧
      (∀ᵐ x ∂uniformUnits, ∀ᶠ k : ℕ in atTop, jointError k f x ≤ (k:ℝ)^(-(a:ℝ))) := by
  obtain ⟨f,p,sum⟩ := group_limit s hr cap d lt
  have int (n) : Integrable (s.groupBudget f n) uniformUnits :=
    budget_int r (s.markPrecision_one n) _ _ p
  have pos (n x) : 0 ≤ s.groupBudget f n x := joint_nonneg r (s.markPrecision_one n) _ _ _ _
  have ep := ae_eventually_le int pos (fun n => dyadic_pos (s.w*a) (n+1)) sum
  have big := s.edge_tendsto.eventually (eventually_ge_atTop 5)
  refine ⟨f,p,?_,?_⟩
  · have small := sum.tendsto_atTop_zero.eventually_lt_const (by norm_num : (0:ℝ) < 1)
    filter_upwards [s.edge_tendsto.eventually small,big,eventually_ge_atTop 1] with k b hn hk
    obtain ⟨lo,hi⟩ := s.edge_index hk
    have le := (div_lt_one (dyadic_pos _ _)).mp b
    exact (integral_mono (joint_int _ p) (int _)
      (fun x => s.group_bound f x hn lo hi)).trans (le.le.trans (s.edge_rate ha lo hi))
  filter_upwards [ep] with x hx
  filter_upwards [s.edge_tendsto.eventually hx,big,eventually_ge_atTop 1] with k b hn hk
  obtain ⟨lo,hi⟩ := s.edge_index hk
  exact (s.group_bound f x hn lo hi).trans (b.trans (s.edge_rate ha lo hi))

/-- The internal grid gives a saving of 53 per
10106 levels. Any strictly smaller exponent absorbs the logarithms. -/
theorem joint_grid {a : ℝ} (ha : 0 < a) (lt : a < 53/10106) :
    ∃ f : TernaryUnit → ℝ, QuarterProfile f ∧
      (∀ᶠ k : ℕ in atTop, (∫ x, jointError k f x ∂uniformUnits) ≤ (k:ℝ)^(-(a:ℝ))) ∧
      (∀ᵐ x ∂uniformUnits, ∀ᶠ k : ℕ in atTop, jointError k f x ≤ (k:ℝ)^(-(a:ℝ))) := by
  let s : MarkScale (53/10000) := ⟨10000,10106,by decide,by decide,by norm_num⟩
  apply joint_limit_of_decay s (by norm_num) (by norm_num) StationaryWords.Quarter.grid_decay _ ha
  norm_num [s]
  linarith

/-- The rate stated in the paper. -/
theorem joint_limit :
    ∃ f : TernaryUnit → ℝ, QuarterProfile f ∧
      (∀ᶠ k : ℕ in atTop, (∫ x, jointError k f x ∂uniformUnits) ≤ (k:ℝ)^(-(1/191:ℝ))) ∧
      (∀ᵐ x ∂uniformUnits, ∀ᶠ k : ℕ in atTop, jointError k f x ≤ (k:ℝ)^(-(1/191:ℝ))) :=
  joint_grid (by norm_num) (by norm_num)

end Collatz.InverseTree
