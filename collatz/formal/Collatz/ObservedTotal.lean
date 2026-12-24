module

public import Collatz.ClockedDecay
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The observed total in Garcia-Labiad, Quantitative limit laws,
Lemma 3.1, uses one-based positions and the uniform three-symbol law.
The strength used by the tree estimates is half this divergence.
The first trit here also has three reference symbols. The separate
tree-energy identity only uses the comparison starting at i = 1. -/

@[expose] public section
noncomputable section
namespace StationaryWords.Quarter
open High Information Real Filter Finset

/-- Mean chi-square divergence of the last trit in a word of h gaps,
conditional on the elapsed time and the preceding h-1 trits. -/
def observedChi (h : ℕ) : ℝ :=
  let s := source.sample h
  let e := timed (n := h) (h-1)
  ∑' y, s.weight e y *
    (∑ z : ZMod 3, 3 * (s.cond e (digit (h-1)) y z - 1/3)^2)

/-- The factor two holds on every positive-mass history. Zero-mass
histories disappear on both sides without division by zero. -/
theorem observedChi_eq (i : ℕ) : observedChi (i+1) = 2 * source.clockNoise i := by
  let s := source.sample (i+1)
  let e := timed (n := i+1) i
  let a := digit (n := i+1) i
  unfold observedChi
  simp only [Nat.add_sub_cancel]
  rw [GeometricSource.clockNoise, Sample.strength, ← tsum_mul_left]
  apply tsum_congr
  intro y
  change s.weight e y * (∑ z : ZMod 3, 3 * (s.cond e a y z - 1/3)^2) =
    2 * (s.weight e y * TritPrice.signal (s.cond e a y))
  rcases (s.weight_pos e y).eq_or_lt with zero | hp
  · rw [← zero,zero_mul,zero_mul,mul_zero]
  have mass := s.cond_sum e a hp
  rw [mul_left_comm, TritPrice.signal]
  congr 1
  rw [TritPrice.sum_three,TritPrice.sum_three]
  rw [TritPrice.sum_three] at mass
  linarith

/-- Convert the one-based decay hypothesis to the precise input of the
maximal inequalities. No estimate for the unseen total is substituted. -/
theorem decay_of_observed
    (bound : ∃ C : ℝ, 0 < C ∧ ∀ᶠ h : ℕ in atTop,
      observedChi h ≤ C * (h:ℝ)^(-(27/25:ℝ))) :
    DigitDecay (1/25) := by
  obtain ⟨C,p,t⟩ := bound
  refine ⟨C/2, by positivity, ?_⟩
  have grow : Tendsto (fun i : ℕ => i+1) atTop atTop :=
    tendsto_atTop_mono (fun i => Nat.le_succ i) tendsto_id
  filter_upwards [grow.eventually t, eventually_gt_atTop 0] with i b pos
  rw [observedChi_eq] at b
  rw [show (1:ℝ)+2*(1/25)=27/25 by norm_num]
  have le := rpow_le_rpow_of_nonpos (Nat.cast_pos.mpr pos)
    (Nat.cast_le.mpr (Nat.le_succ i)) (by norm_num : -(27/25:ℝ) ≤ 0)
  linarith [mul_le_mul_of_nonneg_left le p.le]

end StationaryWords.Quarter
