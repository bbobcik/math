module

public import Collatz.DyadicPrefix
public import Collatz.ClippedEnergy
import Mathlib.Tactic.Ring

/-! A single integrable upper bound for every prefix of a time block.
The pointwise splitting incurs one factor j+1. The disjoint sums at
each of the j+1 scales cost just one total energy per scale. -/

@[expose] public section
noncomputable section
namespace Collatz.InverseTree
open Finset MeasureTheory StationaryWords Quarter

/-- Rademacher–Menshov upper bound for the squared maximal partial sum.
It is a finite sum of squares and contains no measurable choice of a
maximizing index. -/
def prefixBound {X : Type} (j : ℕ) (g : ℕ → X → ℝ) (x : X) :=
  ((j:ℝ)+1) * ∑ d ∈ range (j+1), ∑ b ∈ range (2^(j-d)),
    (∑ s ∈ Ico (b*2^d) ((b+1)*2^d), g s x)^2

/-- Every partial sum is covered, including the complete interval. -/
theorem prefix_le {X : Type} (g : ℕ → X → ℝ) (x : X) {k j : ℕ} (h : k ≤ 2^j) :
    (∑ s ∈ range k, g s x)^2 ≤ prefixBound j g x :=
  dyadic_prefix (fun s => g s x) h

/-- Positivity follows also from the empty prefix. -/
theorem prefix_nonneg {X : Type} (j : ℕ) (g : ℕ → X → ℝ) (x : X) :
    0 ≤ prefixBound j g x := (sq_nonneg _).trans (prefix_le g x (Nat.zero_le _))

/-- Integrating the bound pays quadratically in the number of scales. -/
theorem prefix_integral {X : Type} [MeasurableSpace X] {μ : Measure X}
    (j : ℕ) (g : ℕ → X → ℝ) (cost : ℕ → ℝ)
    (ig : ∀ S : Finset ℕ, Integrable (fun x => (∑ s ∈ S, g s x)^2) μ)
    (h : ∀ S : Finset ℕ, (∫ x, (∑ s ∈ S, g s x)^2 ∂μ) ≤ ∑ s ∈ S, cost s) :
    Integrable (prefixBound j g) μ ∧
      (∫ x, prefixBound j g x ∂μ) ≤ ((j:ℝ)+1)^2 * ∑ s ∈ range (2^j), cost s := by
  let B (d b : ℕ) := Ico (b*2^d) ((b+1)*2^d)
  let F (d : ℕ) (x : X) := ∑ b ∈ range (2^(j-d)), (∑ s ∈ B d b, g s x)^2
  have int (d) : Integrable (F d) μ := integrable_finsetSum _ fun _ _ => ig _
  have level (d) (hd : d ∈ range (j+1)) :
      (∫ x, F d x ∂μ) ≤ ∑ s ∈ range (2^j), cost s := by
    unfold F
    rw [integral_finsetSum _ (fun b _ => ig (B d b))]
    rw [← dyadic_sum cost (show d ≤ j from Nat.le_of_lt_succ (mem_range.mp hd))]
    exact sum_le_sum fun _ _ => h _
  refine ⟨(integrable_finsetSum _ (fun d _ => int d)).const_mul _,?_⟩
  change (∫ x, ((j:ℝ)+1) * ∑ d ∈ range (j+1), F d x ∂μ) ≤ _
  rw [integral_const_mul,integral_finsetSum _ (fun d _ => int d),sq,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have a := sum_le_sum level
  rw [sum_const,card_range,nsmul_eq_mul] at a
  push_cast at a
  exact a

/-- Total contribution at one clock from the selected trit levels. -/
def clockSum (r : ℕ → ℕ) (M : ℝ) (I : Finset ℕ) (s : ℕ) (x : TernaryUnit) :=
  ∑ i ∈ I, timedDelta r M i s x

/-- The mask on each parent preserves orthogonality across all trits. -/
theorem clock_sum_square (r : ℕ → ℕ) {M : ℝ} (hm : 0 ≤ M) (I : Finset ℕ)
    (hi : ∀ i ∈ I, 1 ≤ i) (S : Finset ℕ) :
    Integrable (fun x => (∑ s ∈ S, clockSum r M I s x)^2) uniformUnits ∧
    (∫ x, (∑ s ∈ S, clockSum r M I s x)^2 ∂uniformUnits) ≤
      ∑ s ∈ S, M * ∑ i ∈ I, timeEnergy i s := by
  let u (i : ℕ) (x : TernaryUnit) := ∑ s ∈ S, timedDelta r M i s x
  have hu (i) (h : i ∈ I) : TritDiff i (u i) := timed_diff _ _ (hi _ h) _
  have hl : OnLevel (I.sup id + 1) (fun x => ∑ i ∈ I, u i x) := by
    refine OnLevel.sum I u ?_
    intro i h
    exact (hu i h).level.mono (Nat.add_le_add_right (le_sup (f := id) h) 1)
  have eq (x) : ∑ s ∈ S, clockSum r M I s x = ∑ i ∈ I, u i x := sum_comm
  simp_rw [eq]
  refine ⟨hl.square,?_⟩
  rw [TritDiff.squares u I hu,← mul_sum,sum_comm (s := S),mul_sum]
  exact sum_le_sum fun i h => timed_square r hm (hi _ h) _

/-- A bound for the maximum over all times up to 2^j, paid for
using only the trit signal tail and the fixed mask height. -/
theorem maximal_energy (r : ℕ → ℕ) {M : ℝ} (hm : 0 ≤ M) (I : Finset ℕ)
    (hi : ∀ i ∈ I, 1 ≤ i) (j : ℕ) :
    Integrable (prefixBound j (clockSum r M I)) uniformUnits ∧
    (∫ x, prefixBound j (clockSum r M I) x ∂uniformUnits) ≤
      ((j:ℝ)+1)^2 * (M * (2 * ∑ i ∈ I, source.clockNoise i)) := by
  obtain ⟨int,le⟩ := prefix_integral j (clockSum r M I) (fun s => M * ∑ i ∈ I, timeEnergy i s)
    (fun S => (clock_sum_square r hm I hi S).1) (fun S => (clock_sum_square r hm I hi S).2)
  refine ⟨int,le.trans ?_⟩
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  rw [← mul_sum,sum_comm]
  apply mul_le_mul_of_nonneg_left _ hm
  rw [mul_sum]
  exact sum_le_sum fun i _ => time_energy_sum _ _

end Collatz.InverseTree
