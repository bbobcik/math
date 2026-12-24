module

public import Collatz.BiasCoverage
public import Collatz.ConditionalSignal
public import Collatz.LinearBlocks
public import Collatz.CostTail
import Mathlib.Tactic.Linarith

/-!
# The entropy budget for successive ternary digits

Charge successive trits of the numerator against its joint entropy
with the time. The strict numerical margin absorbs all sublinear costs.
-/

@[expose] public section
noncomputable section
namespace StationaryWords.Quarter
open High Information Real Filter Topology Finset TritStream

/-- Predict trit j after reading the clock and the lower trits. -/
def nextTrit {m : ℕ} (j : ℕ) (u : Word m) : ZMod 3 := block j 1 (numerator u)

end StationaryWords.Quarter

namespace StationaryWords.GeometricSource
open Quarter High Information Real Filter Topology Finset TritStream

variable (G : GeometricSource)

/-- Sample a full word of gaps at a fixed length. All the observations
below use this same sample, including the clock and the numerator. -/
def sample (m : ℕ) : Sample (Word m) where
  p u := G.law (Word.list m u)
  pos _ := (G.positive _).le
  total := Word.total (stationary G.member) m
  finite := Word.summable_entropy G.member m

/-- Squared signal of the next trit after revealing time and the first m+i numerator trits.
-/
def factor (m i : ℕ) := (G.sample m).strength (record (m + i)) (nextTrit (m + i))

/-- Revealing one more trit turns conditional entropy into a telescoping difference. -/
theorem increment (m j : ℕ) :
    (G.sample m).after (record j) (nextTrit j) =
    (G.sample m).H (record (j + 1)) - (G.sample m).H (record j) := by
  unfold Sample.after
  congr 1
  apply le_antisymm <;> apply Sample.mono <;> intro x y h <;>
    simpa only [record, nextTrit, Prod.mk.injEq, TritStream.split, and_assoc] using h

/-- Starting at any precision, sum all the prices without a rounding loss. -/
theorem bill (m j n : ℕ) :
    8 / 9 * (∑ i ∈ range n, (G.sample m).strength (record (j + i)) (nextTrit (j + i))) ≤
      n * log 3 - ((G.sample m).H (record (j + n)) - (G.sample m).H (record j)) := by
  rw [mul_sum]
  have h := sum_le_sum (s := range n) fun i _ =>
    (Sample.strength_price (G.sample m) (record (j + i)) (nextTrit (j + i))).1
  simp_rw [G.increment, Nat.add_assoc] at h
  rw [sum_sub_distrib, sum_range_sub (fun i => (G.sample m).H (record (j + i))),
    sum_const, card_range, nsmul_eq_mul, Nat.add_zero] at h
  exact h

/-- The initial record costs at most m unrestricted trits plus the entropy of elapsed time.
-/
theorem initial (m : ℕ) :
    (G.sample m).H (record m) ≤ m * log 3 + clockEntropy G.law m := by
  have eq : (G.sample m).H (record 0) = (G.sample m).H time := by
    apply le_antisymm <;> apply Sample.mono <;> intro x y h <;>
      simpa [record, low, Nat.mod_one] using h
  have base : (G.sample m).H time = clockEntropy G.law m := ((G.sample m).output time).tsum_eq.symm
  have h := G.bill m 0 m
  rw [Nat.zero_add, eq, base] at h
  exact (sub_le_iff_le_add.mp (sub_nonneg.mp
    (le_trans (mul_nonneg (by norm_num) (sum_nonneg fun i _ =>
      ((G.sample m).strength_bounds (record (0 + i)) (nextTrit (0 + i))).1)) h)))

end StationaryWords.GeometricSource

namespace StationaryWords.Quarter
open High Information Real Filter Topology Finset TritStream

/-- Squared signal of the next trit after revealing time and the first m+i numerator trits.
-/
def factor (m i : ℕ) := (sample m).strength (record (m + i)) (nextTrit (m + i))

/-- Revealing one more trit turns conditional entropy into a telescoping difference. -/
theorem increment (m j : ℕ) :
    (sample m).after (record j) (nextTrit j) =
    (sample m).H (record (j + 1)) - (sample m).H (record j) :=
  source.increment m j

/-- Starting at any precision, sum all the prices without a rounding loss. -/
theorem bill (m j n : ℕ) :
    8 / 9 * (∑ i ∈ range n, (sample m).strength (record (j + i)) (nextTrit (j + i))) ≤
      n * log 3 - ((sample m).H (record (j + n)) - (sample m).H (record j)) :=
  source.bill m j n

/-- The initial record costs at most m unrestricted trits plus the entropy of elapsed time.
-/
theorem initial (m : ℕ) :
    (sample m).H (record m) ≤ m * log 3 + clockEntropy law m :=
  source.initial m

/-- The expected signal of the high trits satisfies the discrete
smoothing criterion for every sufficiently large scale. -/
theorem budget : ∀ᶠ t : ℕ in atTop, ∑ i ∈ range (305 * t), factor (200 * t) i ≤ 592 / 5 * t := by
  have c := linear_limit (clock_limit member) (show 0 < 200 by decide)
  have tail := linear_limit (f := tailCost law (4 + 1 / 1000))
    (entropy_tail member extreme (show mean law < 4 + 1 / 1000 by rw [mean_four]; norm_num))
    (show 0 < 200 by decide)
  have k : Tendsto (fun n : ℕ => (20001 : ℝ) / n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have lim := (c.add tail).add k
  simp only [mul_zero, add_zero] at lim
  filter_upwards [lim.eventually (gt_mem_nhds (sub_pos.mpr TritPrice.signal_margin)),
    eventually_gt_atTop 0] with t small ht
  simp only [← add_div] at small
  have room := (div_lt_iff₀ (by exact_mod_cast ht : (0 : ℝ) < t)).mp small
  have a := initial (200 * t)
  have b := bill (200 * t) (200 * t) (305 * t)
  rw [← Nat.add_mul, show 200 + 305 = 505 by decide] at b
  have d := coverage ht
  rw [joint] at d
  push_cast at a b d
  unfold factor
  linarith

end StationaryWords.Quarter
