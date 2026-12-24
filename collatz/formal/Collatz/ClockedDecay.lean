module

public import Collatz.SignalGrid
public import Collatz.FineGrid
public import Collatz.ClockedNoise
public import Collatz.PowerTail
import Mathlib.Tactic.Linarith

/-! The estimate in mean needs a numerical exponent. The same 200-to-305
budget as in Conjecture C is used at four times the scale, allowing
a more accurate comparison of the two ends of each group. -/

@[expose] public section
noncomputable section
namespace StationaryWords.Quarter
open High Information Real TritStream Filter Topology Finset TritPrice

/-- The expected signal at any clocked digit lies between zero and one. -/
theorem clock_bounds (i : ℕ) : source.clockNoise i ∈ Set.Icc (0:ℝ) 1 :=
  (source.sample (i+1)).strength_bounds (timed i) (digit i)

/-- The clocked noise is decreasing by the product estimate. -/
theorem clock_mono : Antitone source.clockNoise := by
  intro i j h
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.add_comm]
  exact (source.clock_contraction m i).trans (mul_le_of_le_one_left (clock_bounds i).1
    ((source.sample m).strength_bounds (record (m+i)) (nextTrit (m+i))).2)

/-- The coarse information bound also pays for four times as many
grid intervals when all lengths are multiplied by four. -/
theorem fine_budget (live : ∀ i, 0 < source.clockNoise i) :
    ∀ᶠ t : ℕ in atTop, ∑ j ∈ range 1219, Grid.measured 800 source.clockNoise t j ≤ 2368/5 := by
  have grow : Tendsto (fun t : ℕ => 4*t) atTop atTop :=
    tendsto_atTop_mono (fun n => show n ≤ 4*n by omega) tendsto_id
  filter_upwards [grow.eventually budget,eventually_gt_atTop 0] with t b ht
  apply Grid.grid_bound 800 1219 (2368/5) live clock_mono ht (source.factor (800*t)) _
    (source.clock_contraction _)
  · rw [← Nat.mul_assoc,← Nat.mul_assoc] at b
    change ∑ i ∈ range (1220*t), factor (800*t) i ≤ (2368:ℝ)/5*t
    push_cast at b
    linarith
  intro i
  exact ((source.sample _).strength_bounds (record (800*t+i)) (nextTrit (800*t+i))).1

/-- Power decay with exponent 1.0106, including the case
where the signal becomes identically zero at finite precision. -/
theorem clock_power :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ i : ℕ in atTop,
      source.clockNoise i ≤ C * (i:ℝ)^(-(5053/5000:ℝ)) := by
  by_cases live : ∀ i, 0 < source.clockNoise i
  · obtain ⟨T,ok⟩ := eventually_atTop.mp ((fine_budget live).and (eventually_ge_atTop 100000))
    have ht := (ok T le_rfl).2
    have slack := Fine.slack ht
    have eq : Fine.ratio = Grid.ratio 800 := by
      funext j
      norm_num [Fine.ratio,Grid.ratio]
    unfold Fine.credit Fine.cost at slack
    rw [eq] at slack
    exact Grid.power 800 1219 (2368/5) live (clock_bounds 0).2 clock_mono (by omega : 0 < T)
      (fun t h => (ok t h).1) (by norm_num) slack.1 slack.2.le
  push Not at live
  obtain ⟨i,hi⟩ := live
  refine ⟨1,one_pos,?_⟩
  filter_upwards [eventually_ge_atTop i] with j hj
  exact (clock_mono hj).trans (hi.trans (by positivity))

/-- A digit exponent of 1 + 2a gives a tail exponent of 2a.
The parameter a measures the saving after taking the square root. -/
def DigitDecay (a : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ i : ℕ in atTop,
    source.clockNoise i ≤ C * (i:ℝ)^(-(1+2*a))

/-- The internal grid estimate supplies the baseline input. -/
theorem grid_decay : DigitDecay (53/10000) := by
  unfold DigitDecay
  rw [show (1:ℝ)+2*(53/10000)=5053/5000 by norm_num]
  exact clock_power

/-- Summing the digit hypothesis costs one power of the precision. -/
theorem DigitDecay.tail {a : ℝ} (d : DigitDecay a) (ha : 0 < a) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ l : ℕ in atTop, ∀ n : ℕ,
      (∑ i ∈ Ico l n, source.clockNoise i) ≤ C * (l:ℝ)^(-(2*a)) := by
  rw [show -(2*a) = 1 - (1+2*a) by ring]
  exact power_tail (by linarith) d

/-- A smaller exponent uses the same constant beyond the first digit. -/
theorem DigitDecay.weaken {a b : ℝ} (d : DigitDecay b) (le : a ≤ b) : DigitDecay a := by
  obtain ⟨C,p,t⟩ := d
  refine ⟨C,p,?_⟩
  filter_upwards [t,eventually_ge_atTop 1] with i hi one
  exact hi.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le
    (by exact_mod_cast one) (by linarith)) p.le)

/-- Uniform power bound on every finite tail of the clocked signal. -/
theorem clock_tail {δ : ℝ} (hd : 0 < δ) (le : δ ≤ 101/10000) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ l : ℕ in atTop, ∀ n : ℕ,
      (∑ i ∈ Ico l n, source.clockNoise i) ≤ C * (l:ℝ)^(-δ) := by
  have t := (grid_decay.weaken (a := δ/2) (by linarith)).tail (by linarith)
  rwa [show 2*(δ/2) = δ by ring] at t

end StationaryWords.Quarter
