module

public import Collatz.MarkedMass
public import Collatz.DepthAlmost

/-! Transfer a joint absolute error for marked densities to the
binomially weighted mean error and to the leaf-count distribution.
The latter divides only by the strictly positive total tree count. -/

@[expose] public section
noncomputable section
namespace Collatz.InverseTree
open Finset MeasureTheory Real Filter Topology
open scoped Classical

/-- Total error of the marked masses against the limiting profile. -/
def jointError (k : ℕ) (f : TernaryUnit → ℝ) (x : TernaryUnit) :=
  ∑ m ∈ range (k+1), |markedLevel k (k+1) m x - binomialQuarter k m * f x|

/-- Each marked density is an integrable finite-level function. -/
theorem marked_integrable (k n m : ℕ) : Integrable (markedLevel k n m) uniformUnits :=
  integrable_level n (fun z => markedMass k n m z * unitScale n) uniformUnits

/-- The finite joint error is integrable. -/
theorem joint_int (k : ℕ) {f : TernaryUnit → ℝ} (p : QuarterProfile f) :
    Integrable (jointError k f) uniformUnits := by
  unfold jointError
  exact integrable_finsetSum _ fun m _ => ((marked_integrable k (k+1) m).sub
    (p.2.1.const_mul _)).abs

/-- The marked layer equals its binomial weight times its normalized
count. This identity includes the zero and full odd-count boundaries. -/
theorem marked_weight {k m : ℕ} (hm : m ≤ k) (x : TernaryUnit) :
    markedLevel k (k+1) m x = binomialQuarter k m * markedProfile k m x := by
  rw [marked_exact le_rfl]
  unfold binomialQuarter markedProfile
  have choose : (k.choose m:ℝ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos hm).ne'
  have pow : (3/4:ℝ)^m * (3/4:ℝ)^(k-m) = (3/4:ℝ)^k := by
    rw [← pow_add,Nat.add_sub_of_le hm]
  have e : (1/4:ℝ)^m * 3^m = (3/4:ℝ)^m := by
    rw [← mul_pow]; norm_num
  field_simp [choose]
  rw [← pow, ← e]
  ring

/-- Integrating the joint error gives exactly the weighted sum of
marked-profile errors, because the binomial weights are nonnegative. -/
theorem marked_mean_of_joint {f : TernaryUnit → ℝ} (p : QuarterProfile f)
    (h : ∃ C : ℝ, 0 < C ∧ ∀ᶠ k : ℕ in atTop,
      (∫ x, jointError k f x ∂uniformUnits) ≤ C * (k:ℝ)^(-(1/191:ℝ))) : MarkedMean f := by
  obtain ⟨C,hC,h⟩ := h
  refine ⟨C,hC,?_⟩
  filter_upwards [h] with k hk
  apply le_trans _ hk
  unfold jointError
  rw [integral_finsetSum (range (k+1)) (f := fun m x =>
    |markedLevel k (k+1) m x - binomialQuarter k m * f x|)
      (fun m _ => ((marked_integrable k (k+1) m).sub (p.2.1.const_mul _)).abs)]
  apply le_of_eq
  apply sum_congr rfl
  intro m hm
  have eq (x : TernaryUnit) : |markedLevel k (k+1) m x - binomialQuarter k m * f x| =
      binomialQuarter k m * |markedProfile k m x - f x| := by
    rw [marked_weight (by have := mem_range.mp hm; omega)]
    rw [← mul_sub,abs_mul,abs_of_nonneg (binomial_nonneg _ _)]
  simp_rw [eq,integral_const_mul]

/-- Summing all marked densities gives the unmarked normalized tree. -/
theorem marked_total (k : ℕ) (x : TernaryUnit) :
    ∑ m ∈ range (k+1), markedLevel k (k+1) m x = treeProfile k x := by
  simp only [markedLevel,← sum_mul,marked_sum (le_refl k)]
  have e := congrFun (level_exact k) x
  exact e

/-- The sum of marked errors also controls the unmarked error. -/
theorem profile_error_le_joint (k : ℕ) (f : TernaryUnit → ℝ) (x : TernaryUnit) :
    |treeProfile k x - f x| ≤ jointError k f x := by
  have e : treeProfile k x - f x =
      ∑ m ∈ range (k+1), (markedLevel k (k+1) m x - binomialQuarter k m * f x) := by
    rw [sum_sub_distrib,← sum_mul,binomial_sum le_rfl,one_mul,marked_total]
  rw [e]
  exact abs_sum_le_sum_abs _ _

/-- At a positive tree total, joint density error controls twice the
leaf-distribution error multiplied by that total. -/
theorem total_odd_error (k : ℕ) (f : TernaryUnit → ℝ) (x : TernaryUnit) :
    treeProfile k x * oddDistance k x ≤ 2 * jointError k f x := by
  have lp : 0 < (leaves k (x.val (k+1)):ℝ) := Nat.cast_pos.mpr (positive _ _)
  have tp : 0 < treeProfile k x := by unfold treeProfile normalized; positivity
  have per (m : ℕ) : treeProfile k x *
      |(gaps k m (x.val (k+1)):ℝ) / leaves k (x.val (k+1)) - binomialQuarter k m| ≤
      |markedLevel k (k+1) m x - binomialQuarter k m * f x| +
        binomialQuarter k m * |f x - treeProfile k x| := by
    have e : treeProfile k x * ((gaps k m (x.val (k+1)):ℝ) / leaves k (x.val (k+1)) -
        binomialQuarter k m) = markedLevel k (k+1) m x - binomialQuarter k m * treeProfile k x := by
      rw [marked_exact le_rfl]
      unfold treeProfile normalized
      field_simp [ne_of_gt lp]
    conv_lhs => rw [← abs_of_pos tp,← abs_mul,e]
    have tri := abs_sub_le (markedLevel k (k+1) m x)
      (binomialQuarter k m * f x) (binomialQuarter k m * treeProfile k x)
    rw [← mul_sub,abs_mul,abs_of_nonneg (binomial_nonneg _ _)] at tri
    exact tri
  unfold oddDistance
  rw [mul_sum]
  calc
    _ ≤ ∑ m ∈ range (k+1), (|markedLevel k (k+1) m x - binomialQuarter k m * f x| +
      binomialQuarter k m * |f x - treeProfile k x|) := sum_le_sum fun m _ => per m
    _ = jointError k f x + |f x - treeProfile k x| := by
      rw [sum_add_distrib,← sum_mul,binomial_sum le_rfl,one_mul]
      rfl
    _ ≤ 2 * jointError k f x := by
      rw [abs_sub_comm]
      linarith [profile_error_le_joint k f x]

/-- A root-dependent lower bound for the total mass turns a
joint error rate into the same rate for the odd-count distribution. -/
theorem odd_power_of_joint {u : ℝ} {f : TernaryUnit → ℝ} (_p : QuarterProfile f)
    (h : ∀ᵐ x ∂uniformUnits, ∀ᶠ k : ℕ in atTop,
      jointError k f x ≤ (k:ℝ)^(-(u:ℝ))) :
    ∀ᵐ x ∂uniformUnits, ∃ C : ℝ, 0 < C ∧ ∀ᶠ k : ℕ in atTop,
      oddDistance k x ≤ C * (k:ℝ)^(-(u:ℝ)) := by
  filter_upwards [h,root_bounds] with x hx bounds
  obtain ⟨c,_,hc,lower⟩ := bounds
  refine ⟨2/c,by positivity,?_⟩
  filter_upwards [hx] with k hk
  have nn : 0 ≤ oddDistance k x := sum_nonneg fun _ _ => abs_nonneg _
  have cap := (mul_le_mul_of_nonneg_right (lower k).1 nn).trans (total_odd_error k f x)
  have q : c * oddDistance k x ≤ 2 * (k:ℝ)^(-(u:ℝ)) := by linarith
  have q' : oddDistance k x ≤ 2 * (k:ℝ)^(-(u:ℝ)) / c :=
    (le_div_iff₀ hc).mpr (by nlinarith)
  calc
    oddDistance k x ≤ 2 * (k:ℝ)^(-(u:ℝ)) / c := q'
    _ = (2/c) * (k:ℝ)^(-(u:ℝ)) := by ring

/-- The pointwise power bound implies the weaker logarithmic
bound, with the same root-dependent constant. -/
theorem binomial_of_joint {f : TernaryUnit → ℝ} (p : QuarterProfile f)
    (h : ∀ᵐ x ∂uniformUnits, ∀ᶠ k : ℕ in atTop,
      jointError k f x ≤ (k:ℝ)^(-(1/191:ℝ))) : BinomialAlmost := by
  filter_upwards [odd_power_of_joint p h] with x hx
  obtain ⟨C,hC,hx⟩ := hx
  refine ⟨C,hC,?_⟩
  have big := tendsto_log_atTop.comp
    (tendsto_atTop_add_const_left atTop (2:ℝ) tendsto_natCast_atTop_atTop)
  filter_upwards [hx,big.eventually (eventually_ge_atTop 1)] with k b hk
  exact b.trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hk))

end Collatz.InverseTree
