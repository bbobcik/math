module

public import Collatz.SignalGrid
import Mathlib.Analysis.PSeries
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Summability from decay on a finite grid

A finite grid criterion for summability of a decreasing signal.
Compare the logarithm of each observed ratio with the logarithm of
its grid ratio. After averaging, the strict grid margin forces a
power law with exponent greater than one.
-/

@[expose] public section
noncomputable section
namespace TritPrice
open Filter Real Finset LogScales

/-- The measured ratios on one scale. -/
def measured (d : ℕ → ℝ) (t j : ℕ) := d ((j + 202) * t) / d ((j + 1) * t)

/-- The coefficient of the logarithmic length after subtracting
the signal budget. -/
def credit := (∑ j ∈ range 304, ratio j * (1 - log (ratio j))) - 592 / 5

/-- The coefficient of the terminal log signal including rounding. -/
def cost (T : ℕ) := ∑ j ∈ range 304, ratio j * (-log (ratio j) + 1 / T)

/-- Beyond the cutoff, the cost is positive and leaves a strict margin below the credit. -/
theorem slack {T : ℕ} (ht : 1000 ≤ T) : 0 < cost T ∧ cost T < credit := by
  have big : (1000 : ℝ) ≤ T := by exact_mod_cast ht
  have pos : 0 < (T : ℝ) := by linarith
  constructor
  · apply sum_pos _ (nonempty_range_iff.mpr (by decide))
    intro j _
    have a := neg_pos.mpr (log_neg (ratio_pos j) (ratio_lt j))
    exact mul_pos (ratio_pos _) (by positivity)
  have diff : credit - cost T = (1 - 1 / (T : ℝ)) * (∑ j ∈ range 304, ratio j) - 592 / 5 := by
    unfold credit cost
    rw [sub_right_comm, ← sum_sub_distrib, mul_sum]
    congr 1
    apply sum_congr rfl
    intro i _
    ring
  apply sub_pos.mp
  rw [diff]
  have small := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1000) big
  have h := mul_le_mul (show (999 : ℝ) / 1000 ≤ 1 - 1 / (T : ℝ) by linarith)
    grid_margin.le (by norm_num) (by linarith)
  linarith

variable {d : ℕ → ℝ}

/-- The original comparison is the width-200 instance of the general
grid estimate used for both stationary and time-conditioned signals. -/
private theorem grid_ratio : Grid.ratio 200 = ratio := by
  funext j
  norm_num [Grid.ratio, ratio]

/-- The tangent inequality log x ≤ x-1 converts the arithmetic
budget into a lower bound for weighted logarithmic drops. -/
theorem one_scale (pos : ∀ i, 0 < d i) (t : ℕ)
    (bound : ∑ j ∈ range 304, measured d t j ≤ 592 / 5) :
    credit ≤ ∑ j ∈ range 304, ratio j * (-log (d ((j + 202) * t)) - -log (d ((j + 1) * t))) := by
  simpa only [Grid.credit, grid_ratio, credit] using Grid.one_scale 200 304 (592 / 5) pos t bound

/-- The accumulated log drop controls every sufficiently late index U.
No comparison of adjacent signal values is required. -/
theorem accumulated (pos : ∀ i, 0 < d i) (unit : d 0 ≤ 1) (mono : Antitone d)
    {T N U : ℕ} (ht : 0 < T) (hn : T ≤ N) (hu : 505 * N ≤ U)
    (bound : ∀ t ≥ T, ∑ j ∈ range 304, measured d t j ≤ 592 / 5) :
    credit * (log (N : ℝ) - log T) ≤ cost T * -log (d U) := by
  simpa only [Grid.credit, Grid.cost, grid_ratio, credit, cost] using
    Grid.accumulated 200 304 (592 / 5) pos unit mono ht hn hu bound

/-- A positive signal satisfying the scale test is bounded eventually
by a constant times a summable power of its index. -/
theorem decay (pos : ∀ i, 0 < d i) (unit : d 0 ≤ 1) (mono : Antitone d)
    (bound : ∀ᶠ t in atTop, ∑ j ∈ range 304, measured d t j ≤ 592 / 5) :
    Summable d := by
  obtain ⟨T, ok⟩ := eventually_atTop.mp (bound.and (eventually_ge_atTop 1000))
  have ht := (ok T le_rfl).2
  obtain ⟨pc, sl⟩ := slack ht
  let k := credit / cost T
  have large : 1 < k := (one_lt_div pc).mpr sl
  have kp := zero_lt_one.trans large
  have pc' : 0 < Grid.cost 200 304 T := by simpa only [Grid.cost, grid_ratio, cost] using pc
  have fit : k * Grid.cost 200 304 T ≤ Grid.credit 200 304 (592 / 5) := by
    rw [show Grid.cost 200 304 T = cost T by simp only [Grid.cost, grid_ratio, cost]]
    unfold k
    rw [div_mul_cancel₀ _ pc.ne']
    simp only [Grid.credit, credit, grid_ratio, le_refl]
  obtain ⟨C, _, cap⟩ := Grid.power 200 304 (592 / 5) pos unit mono (by omega : 0 < T)
    (fun t h => (ok t h).1) kp pc' fit
  apply Summable.of_norm_bounded_eventually
    ((Real.summable_one_div_nat_rpow.mpr large).mul_left C)
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [cap] with i hi
  rw [Real.norm_eq_abs, abs_of_pos (pos i), one_div, ← Real.rpow_neg (Nat.cast_nonneg _)]
  exact hi

/-- A zero signal propagates by monotonicity and terminates the series. -/
theorem summable_signal (pos : ∀ i, 0 ≤ d i) (unit : d 0 ≤ 1) (mono : Antitone d)
    (bound : (∀ i, 0 < d i) → ∀ᶠ t in atTop, ∑ j ∈ range 304, measured d t j ≤ 592 / 5) :
    Summable d := by
  by_cases h : ∀ i, 0 < d i
  · exact decay h unit mono (bound h)
  push Not at h
  obtain ⟨i, hi⟩ := h
  apply summable_of_ne_finset_zero (s := range i)
  intro j hj
  exact le_antisymm ((mono (le_of_not_gt (mt mem_range.mpr hj))).trans hi) (pos j)

/-- Within each group use monotonicity at both endpoints. Each
observed ratio is paid for by a disjoint group of t signal prices. -/
theorem grid_bound (pos : ∀ i, 0 < d i) (mono : Antitone d)
    {t : ℕ} (ht : 0 < t) (e : ℕ → ℝ) (pe : ∀ i, 0 ≤ e i)
    (test : ∀ i, d (200 * t + i) ≤ e i * d i)
    (budget : ∑ i ∈ range (305 * t), e i ≤ 592 / 5 * t) :
    ∑ j ∈ range 304, measured d t j ≤ 592 / 5 := by
  exact Grid.grid_bound 200 304 (592 / 5) pos mono ht e pe test budget

/-- The trit smoothing criterion with all numeric margins fixed. -/
theorem smoothing {e : ℕ → ℕ → ℝ} (pos : ∀ i, 0 ≤ d i) (unit : d 0 ≤ 1)
    (pe : ∀ m i, 0 ≤ e m i) (cap : ∀ m i, e m i ≤ 1)
    (test : ∀ m i, d (m + i) ≤ e m i * d i)
    (budget : ∀ᶠ t : ℕ in atTop, ∑ i ∈ range (305 * t), e (200 * t) i ≤ 592 / 5 * t) :
    Summable d := by
  have mono : Antitone d := by
    intro i j h
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [Nat.add_comm]
    exact (test m i).trans (mul_le_of_le_one_left (pos i) (cap m i))
  apply summable_signal pos unit mono
  intro live
  filter_upwards [eventually_gt_atTop 0, budget] with t ht b
  exact grid_bound live mono ht _ (pe _) (test _) b

end TritPrice
