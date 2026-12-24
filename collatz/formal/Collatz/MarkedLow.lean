module

public import Collatz.MarkedEnergy
public import Collatz.BinomialShift
public import Collatz.ClockTruncation
public import Collatz.DepthMean
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Compare all marked counts at a low trit precision. First retain clocks
up to eight ticks per gap, then bound their binomial shift and the discarded
stationary and tree masses separately. -/

@[expose] public section
noncomputable section
namespace Collatz.InverseTree
open Finset Real MeasureTheory

/-- The selected clock contribution to one marked density. -/
private def good (k l m : ℕ) (x : TernaryUnit) :=
  markBlock k l m (range (8*l+1)) (x.val l) * unitScale l

/-- The retained clock density before the final count is selected. -/
private def clockTotal (l : ℕ) (x : TernaryUnit) :=
  ∑ s ∈ range (8*l+1), clockProfile l s x

/-- A retained marked block is a nonnegative part of the full marked mass. -/
private theorem good_bounds {k l : ℕ} (size : 32*l ≤ k) (m : ℕ) (x : TernaryUnit) :
    0 ≤ good k l m x ∧ good k l m x ≤ markedLevel k l m x := by
  have sub : range (8*l+1) ⊆ range (k+1) := range_mono (by omega)
  unfold good markedLevel
  exact ⟨mul_nonneg (markBlock_nonneg ..) (scale_pos _).le,
    mul_le_mul_of_nonneg_right (markBlock_le k l m sub _) (scale_pos _).le⟩

/-- The selected marked block is a mixture of shifted binomial laws. -/
private theorem good_mixture (k l m : ℕ) (x : TernaryUnit) :
    good k l m x = ∑ s ∈ range (8*l+1), clockProfile l s x * shiftedBin (k-s) l m := by
  unfold good markBlock clockProfile markWeight shiftedBin
  rw [sum_mul]
  apply sum_congr rfl
  intro s _
  split <;> ring

/-- Summing all selected marked counts recovers the retained clock mass. -/
private theorem good_total {k l : ℕ} (size : 32*l ≤ k) (x : TernaryUnit) :
    (∑ m ∈ range (k+1), good k l m x) = clockTotal l x := by
  simp_rw [good_mixture]
  rw [sum_comm]
  unfold clockTotal
  apply sum_congr rfl
  intro s hs
  rw [← mul_sum]
  by_cases h : s < l
  · have z : clockProfile l s x = 0 := by simp [clockProfile,clock_short h]
    simp [z]
  · have support : l+(k-s) ≤ k := by omega
    have e : (∑ m ∈ range (k+1), shiftedBin (k-s) l m) = 1 := by
      simpa [shiftedBin,markWeight] using (markWeight_sum (k := k) (n := l) (s := s) support)
    rw [e,mul_one]

/-- Full marked layers sum to the unmarked density at the same precision. -/
private theorem marked_total (k l : ℕ) (x : TernaryUnit) :
    (∑ m ∈ range (k+1), markedLevel k l m x) = (treeMass k).level l x := by
  unfold markedLevel TernaryMass.level
  rw [← sum_mul,marked_sum le_rfl]

/-- The retained mixture is close to the binomial law scaled by the
retained mass; clockSpread sums the bias and square-root costs. -/
private theorem good_error {k l : ℕ} (hl : 1 ≤ l) (size : 32*l ≤ k) (x : TernaryUnit) :
    (∑ m ∈ range (k+1), |good k l m x-binomialQuarter k m*clockTotal l x|) ≤
      20*clockSpread l x/Real.sqrt k := by
  let S := range (8*l+1)
  let p (s : ℕ) := clockProfile l s x
  have pn (s : ℕ) : 0 ≤ p s := mul_nonneg (clock_nonneg ..) (scale_pos _).le
  have mix (m : ℕ) : good k l m x-binomialQuarter k m*clockTotal l x =
      ∑ s ∈ S, p s * (shiftedBin (k-s) l m-binomialQuarter k m) := by
    rw [good_mixture]
    dsimp [clockTotal,S,p]
    rw [mul_sum,← sum_sub_distrib]
    apply sum_congr rfl
    intro s _
    ring
  have point (m : ℕ) : |good k l m x-binomialQuarter k m*clockTotal l x| ≤
      ∑ s ∈ S, p s * |shiftedBin (k-s) l m-binomialQuarter k m| := by
    rw [mix]
    apply le_trans (abs_sum_le_sum_abs _ _)
    apply sum_le_sum
    intro s _
    rw [abs_mul,abs_of_nonneg (pn s)]
  have mult (s : ℕ) (hs : s ∈ S) :
      (∑ m ∈ range (k+1), p s * |shiftedBin (k-s) l m-binomialQuarter k m|) ≤
        p s * (20 * (|(l:ℝ)-(s:ℝ)/4| + Real.sqrt s)/Real.sqrt k) := by
    rw [← mul_sum]
    by_cases small : s < l
    · have zero : p s = 0 := by simp [p,clockProfile,clock_short small]
      simp [zero]
    · apply mul_le_mul_of_nonneg_left _ (pn s)
      apply shift_distance (N := k)
      · have : s ≤ 8*l := by dsimp [S] at hs; simp only [mem_range] at hs; omega
        omega
      · omega
      · omega
      · exact le_rfl
  calc
    _ ≤ ∑ m ∈ range (k+1), ∑ s ∈ S,
        p s * |shiftedBin (k-s) l m-binomialQuarter k m| := sum_le_sum fun m _ => point m
    _ = ∑ s ∈ S, ∑ m ∈ range (k+1),
        p s * |shiftedBin (k-s) l m-binomialQuarter k m| := sum_comm
    _ ≤ ∑ s ∈ S, p s * (20 * (|(l:ℝ)-(s:ℝ)/4| + Real.sqrt s)/Real.sqrt k) :=
      sum_le_sum mult
    _ = 20*clockSpread l x/Real.sqrt k := by
      unfold clockSpread
      dsimp [S,p]
      rw [mul_sum,sum_div]
      apply sum_congr rfl
      intro s _
      ring

/-- On low trits, the total marked-count error is bounded by the short
clock shift error plus the discarded clock and tree masses. -/
theorem marked_low {l k : ℕ} (hl : 1 ≤ l) (size : 32*l ≤ k) (x : TernaryUnit) :
    (∑ m ∈ range (k+1), |markedLevel k l m x - binomialQuarter k m * stationaryMass.level l x|) ≤
      (1/4:ℝ)^l + 2 * clockRemainder l x + 20 * clockSpread l x / Real.sqrt k := by
  have rem : 0 ≤ clockRemainder l x := remainder_nonneg l x
  have point (m : ℕ) :
      |markedLevel k l m x-binomialQuarter k m*stationaryMass.level l x| ≤
        |good k l m x-binomialQuarter k m*clockTotal l x| +
          (markedLevel k l m x-good k l m x) + binomialQuarter k m*clockRemainder l x := by
    have a : 0 ≤ markedLevel k l m x-good k l m x := sub_nonneg.mpr (good_bounds size m x).2
    have b : 0 ≤ binomialQuarter k m*clockRemainder l x := mul_nonneg (binomial_nonneg ..) rem
    have tr := abs_add_le (good k l m x-binomialQuarter k m*clockTotal l x)
      ((markedLevel k l m x-good k l m x)-binomialQuarter k m*clockRemainder l x)
    have tr' := abs_sub (markedLevel k l m x-good k l m x) (binomialQuarter k m*clockRemainder l x)
    rw [abs_of_nonneg a,abs_of_nonneg b] at tr'
    have eq : markedLevel k l m x-binomialQuarter k m*stationaryMass.level l x =
        (good k l m x-binomialQuarter k m*clockTotal l x) +
          ((markedLevel k l m x-good k l m x)-binomialQuarter k m*clockRemainder l x) := by
      unfold clockRemainder clockTotal
      ring
    rw [eq]
    linarith
  have bound := sum_le_sum (s := range (k+1)) (fun m _ => point m)
  simp only [sum_add_distrib,sum_sub_distrib,← sum_mul,binomial_sum le_rfl,one_mul,
    marked_total,good_total size] at bound
  have small := (abs_le.mp (low_trits size x)).2
  have err := good_error hl size x
  unfold clockRemainder at *
  unfold clockTotal at *
  linarith

end Collatz.InverseTree
