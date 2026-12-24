module

public import Collatz.DyadicLimits
public import Collatz.LevelMaximum
public import Collatz.PositiveProfile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A dyadic block of tick depths uses one common range of high trits.
The maximum estimate for two clock prefixes controls the unfinished
boundary as well, by differencing adjacent prefixes. The parent cutoff
can be removed simultaneously for every large depth at a typical root. -/

@[expose] public section
noncomputable section
namespace Collatz.InverseTree
open Finset MeasureTheory Real Filter Topology

/-- An unshifted last-success clock. -/
def plusShift (_s : ℕ) := 0

/-- Offset for the other final trit. The value at s = 0 is immaterial
since no nonempty prefix finishes there. -/
def minusShift (s : ℕ) := phaseTrit (s-1)

/-- The trit sum telescopes from the common low level to the high
level. At the final time k+1 each sign has coefficient two. -/
theorem depth_split (x : TernaryUnit) {M : ℝ}
    (good : ∀ i : ℕ, 1 ≤ i → stationaryMass.level i x ≤ M) (j k : ℕ) :
    (treeMass k).level (2^(j+6)) x - (treeMass k).level (2^j) x =
      (∑ s ∈ range (k+1), clockSum plusShift M (highLevels j) s x) +
        2*(clockSum plusShift M (highLevels j) (k+1) x +
          clockSum minusShift M (highLevels j) (k+1) x) := by
  have le : (2:ℕ)^j ≤ 2^(j+6) := by gcongr; omega
  rw [← sum_Ico_sub (fun n => (treeMass k).level n x) le]
  unfold clockSum
  rw [sum_comm (s := range (k+1)),← sum_add_distrib, mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro i hi
  have h : gate M i (x.val i) = 1 := ite_eq_left (good i (high_pos j i hi))
  have p (s) : clockChoice plusShift i s = clockMass s (i+1) := by
    funext z; simp [clockChoice,plusShift]
  have m : clockChoice minusShift i (k+1) = otherMass k (i+1) := by
    funext z; simp [clockChoice,minusShift,otherMass]
  simp only [delta_tree,timedDelta,h,mul_one,p,m]

/-- At sufficiently fine precision the normalized count is read
from the actual k+1 trits needed for the final unit test. -/
theorem level_tree {k n : ℕ} (size : k+1 ≤ n) (x : TernaryUnit) :
    (treeMass k).level n x = treeProfile k x := by
  have hu : x.val n % 3 ≠ 0 := by
    cases n with
    | zero => omega
    | succ i => exact x.unit i
  rw [tree_level,quotient_exact size _ hu,treeProfile,normalized,normalized,
    leaves_congr (k := k) (x := x.val n) (y := x.val (k+1))
      ((x.project size).trans (Nat.mod_eq_of_lt (x.lt _)).symm)]

/-- A bound for partial sums controls a single entry by taking the
difference between two consecutive endpoints. -/
theorem entry_le {u : ℕ → ℝ} {a : ℝ} {N k : ℕ} (h : ∀ n ≤ N, |∑ s ∈ range n, u s| ≤ a)
    (size : k+1 ≤ N) : |u k| ≤ 2*a := by
  have b := h _ size
  have c := h k (by omega)
  rw [sum_range_succ,abs_le] at b
  rw [abs_le] at c ⊢
  constructor <;> linarith

/-- On a full-measure set, all large blocks satisfy the high-trit
estimate simultaneously for all the tick depths in that block. -/
theorem ae_high {a b : ℝ} (ha : 0 < a) (lt : a < b)
    (d : StationaryWords.Quarter.DigitDecay b) :
    ∀ᵐ x ∂uniformUnits, ∀ᶠ j : ℕ in atTop, ∀ k < 2^(j+6),
      |treeProfile k x - (treeMass k).level (2^j) x| ≤ 9 * dyadicRate a j := by
  have every (r : ℕ → ℕ) := ae_all_iff.mpr fun M : ℕ => ae_prefix ha lt d r (Nat.cast_nonneg M)
  filter_upwards [stationaryMass.level_bounded,every plusShift,every minusShift] with x hx hp hm
  obtain ⟨M,_,good⟩ := hx
  filter_upwards [hp M,hm M] with j p m k hk
  have h : k+2 ≤ 2^(j+7) := by rw [pow_succ 2 (j+6)]; omega
  have a := p (k+1) (by omega)
  have b := entry_le (u := fun s => clockSum plusShift M (highLevels j) s x) p h
  have c := entry_le (u := fun s => clockSum minusShift M (highLevels j) s x) m h
  rw [← level_tree hk,depth_split x good,abs_le]
  rw [abs_le] at a b c
  constructor <;> linarith

/-- Along dyadic precisions the stationary tables approach the
infinite density pointwise, using the small extra power margin. -/
theorem ae_stationary {a b : ℝ} (ha : 0 < a) (lt : a < b)
    (d : StationaryWords.Quarter.DigitDecay b) :
    ∃ f : TernaryUnit → ℝ, QuarterProfile f ∧ (∀ x, 0 ≤ f x) ∧
      (∀ᵐ x ∂uniformUnits, ∀ᶠ j : ℕ in atTop,
        |stationaryMass.level (2^j) x - f x| ≤ dyadicRate a j) := by
  obtain ⟨f,p,n,C,hC,t⟩ := quarter_profile_of_decay (ha.trans lt) d
  refine ⟨f,p,n,?_⟩
  let g (j : ℕ) (x : TernaryUnit) := |stationaryMass.level (2^j) x - f x|
  have ig (j) : Integrable (g j) uniformUnits := ((stationaryMass.integrable _).sub p.2.1).abs
  apply dyadic_ae ig (fun _ _ => abs_nonneg _) (b := b) (C := C) lt
  filter_upwards [(tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < (2:ℕ))).eventually t]
    with j h
  apply h.trans
  push_cast
  unfold dyadicRate
  exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hC.le (by
    nlinarith [Nat.cast_nonneg (α := ℝ) j])) (by positivity)

/-- Below the low-trit cutoff use the deterministic transfer estimate.
This part requires no exceptional set. -/
theorem dyadic_low {a : ℝ} (le : a ≤ 1) {j k : ℕ} (size : 2^(j+5) ≤ k) (x : TernaryUnit) :
    |(treeMass k).level (2^j) x - stationaryMass.level (2^j) x| ≤ dyadicRate a j := by
  have size32 : 32*2^j ≤ k := by rw [pow_add,mul_comm] at size; exact size
  refine (low_trits size32 x).trans ?_
  have h := rpow_le_rpow_of_exponent_le (x := (2:ℝ)^j) (one_le_pow₀ (by norm_num))
    (show (-1:ℝ) ≤ -a by linarith)
  rw [rpow_neg_one] at h
  apply le_trans _ h
  rw [one_div,inv_pow]
  apply inv_anti₀ (by positivity)
  have e : (2:ℝ)^j ≤ ((2:ℕ)^j:ℝ) := by norm_cast
  have bound : (2:ℕ)^j ≤ 4^((2:ℕ)^j) :=
    Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (by decide : 2 ≤ 4) _)
  exact e.trans (by exact_mod_cast bound)

/-- The block of depths [2^(j+5), 2^(j+6)) uses only the first 2^j
low trits in the comparison with the stationary table. -/
theorem ae_blocks {a b : ℝ} (ha : 0 < a) (lt : a < b)
    (le : a ≤ 1) (d : StationaryWords.Quarter.DigitDecay b) :
    ∃ f : TernaryUnit → ℝ, QuarterProfile f ∧
      (∀ᵐ x ∂uniformUnits, ∀ᶠ j : ℕ in atTop, ∀ k : ℕ, 2^(j+5) ≤ k → k < 2^(j+6) →
        |treeProfile k x - f x| ≤ 11 * dyadicRate a j) := by
  obtain ⟨f,p,_,s⟩ := ae_stationary ha lt d
  refine ⟨f,p,?_⟩
  filter_upwards [s,ae_high ha lt d] with x hx hy
  filter_upwards [hx,hy] with j hj h k lo hi
  have a := h k hi
  have b := dyadic_low le lo x
  rw [abs_le] at a b hj ⊢
  constructor <;> linarith

end Collatz.InverseTree
