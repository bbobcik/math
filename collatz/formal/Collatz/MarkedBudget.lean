module

public import Collatz.MarkedMaximal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! At each dyadic scale, completed time windows are disjoint.
The last sign has a different auxiliary time at each depth. Hence
summing even the squared maximal costs only charges the signal tail
a polynomial number of times in the scale index. -/

@[expose] public section
noncomputable section
namespace Collatz.InverseTree
open Finset MeasureTheory Real

open StationaryWords Quarter

/-- Truncated signal tail, with the index j naming the upper power of two. -/
def markSignal (j l : ℕ) := ∑ i ∈ Ico l (2^j), source.clockNoise i

/-- The signal is a sum of nonnegative terms. -/
theorem markSignal_nonneg (j l : ℕ) : 0 ≤ markSignal j l :=
  sum_nonneg fun i _ => (clock_bounds i).1

/-- The cost for all windows at one length. -/
def scaleCost (j l d : ℕ) (x : TernaryUnit) :=
  ∑ b ∈ range (2^(j-d)), windowCost j l d b x

/-- The window cost is paid at its rightmost time, ensuring that
every contributing success has already occurred. -/
theorem window_mean {l : ℕ} (hl : 1 ≤ l) (j d b : ℕ) :
    Integrable (windowCost j l d b) uniformUnits ∧
    (∫ x, windowCost j l d b x ∂uniformUnits) ≤
      ((j:ℝ)+1)^2 * ∑ i ∈ Ico l (2^j), ∑ s ∈ timeWindow d b, timeEnergy i s := by
  obtain ⟨int,h⟩ := markCost_integral j (windowEnd d b) hl
    (timePart (windowEnd d b) (timeWindow d b)) (fun _ _ _ => markBlock_nonneg ..)
    (fun m i => markBlock_le _ (i+1) m (window_subset d b))
  exact ⟨int,h.trans (mul_le_mul_of_nonneg_left (sum_le_sum
    fun _ _ => timePart_sum ..) (sq_nonneg _))⟩

/-- At each scale the sum over time blocks costs just one total signal
for each included trit. -/
theorem scale_mean {l : ℕ} (hl : 1 ≤ l) (j d : ℕ) (hd : d ≤ j) :
    Integrable (scaleCost j l d) uniformUnits ∧
    (∫ x, scaleCost j l d x ∂uniformUnits) ≤ ((j:ℝ)+1)^2 * (2 * markSignal j l) := by
  have int (b) := (window_mean hl j d b).1
  refine ⟨integrable_finsetSum _ (fun b _ => int b),?_⟩
  unfold scaleCost
  rw [integral_finsetSum _ fun b _ => int b]
  apply (sum_le_sum (fun b _ => (window_mean hl j d b).2)).trans
  rw [← mul_sum,sum_comm,markSignal]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  rw [mul_sum]
  apply sum_le_sum
  intro i _
  unfold timeWindow
  rw [dyadic_sum (timeEnergy i) hd]
  exact time_energy_sum ..

/-- The signs in all possible last positions may also be summed.
Each uses a distinct success time and costs a factor of four. -/
theorem signs_mean {l : ℕ} (hl : 1 ≤ l) (j : ℕ) :
    Integrable (fun x => ∑ k ∈ range (2^j), signCost j l k x) uniformUnits ∧
    (∫ x, ∑ k ∈ range (2^j), signCost j l k x ∂uniformUnits) ≤
      ((j:ℝ)+1)^2 * (8 * markSignal j l) := by
  have a (k) := markCost_integral j k hl (signPart k) (fun _ _ _ => markLast_nonneg ..)
    (fun _ _ _ => markLast_le ..)
  refine ⟨integrable_finsetSum _ (fun k _ => (a k).1),?_⟩
  unfold signCost
  rw [integral_finsetSum _ fun k _ => (a k).1]
  apply (sum_le_sum (fun k _ => (a k).2)).trans
  rw [← mul_sum,sum_comm,markSignal]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  rw [mul_sum]
  apply sum_le_sum
  intro i _
  apply (sum_le_sum (fun k _ => signPart_sum k (2^j) i)).trans
  rw [← mul_sum]
  have h := time_energy_sum i (range (2^j+1))
  rw [sum_range_succ'] at h
  linarith [time_nonneg i 0]

/-- Both maximal inequalities together cost at most a fourth power
of the number of scales multiplied by the signal tail. -/
theorem allCost_mean {l : ℕ} (hl : 1 ≤ l) (j : ℕ) :
    Integrable (allCost j l) uniformUnits ∧
    (∫ x, allCost j l x ∂uniformUnits) ≤ 20 * ((j:ℝ)+1)^4 * markSignal j l := by
  let T (x) := ∑ d ∈ range (j+1), scaleCost j l d x
  have int (d) (h : d ∈ range (j+1)) :=
    (scale_mean hl j d (Nat.le_of_lt_succ (mem_range.mp h))).1
  have it : Integrable T uniformUnits := integrable_finsetSum _ int
  have mt : (∫ x, T x ∂uniformUnits) ≤
      ((j:ℝ)+1) * (((j:ℝ)+1)^2 * (2 * markSignal j l)) := by
    unfold T
    rw [integral_finsetSum _ int]
    have b := sum_le_sum (s := range (j+1)) (fun d h =>
      (scale_mean hl j d (Nat.le_of_lt_succ (mem_range.mp h))).2)
    simpa [sum_const] using b
  obtain ⟨is,ms⟩ := signs_mean hl j
  refine ⟨((it.const_mul ((j:ℝ)+1)).add is).const_mul 2,?_⟩
  unfold allCost
  erw [integral_const_mul,integral_add (it.const_mul _) is,integral_const_mul]
  apply le_trans (mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_left mt (by positivity : 0 ≤ (j:ℝ)+1)) ms) (by norm_num))
  have a : ((j:ℝ)+1)^2 ≤ ((j:ℝ)+1)^4 :=
    pow_le_pow_right₀ (by simp) (by decide)
  linarith [mul_le_mul_of_nonneg_right a (markSignal_nonneg j l)]

open Filter

/-- All the weights together have bounded cost before applying the
high-trit cutoff. A fixed finite initial segment is harmless. -/
theorem markSignal_bounded : ∃ D : ℝ, 0 < D ∧ ∀ j, markSignal j 1 ≤ D := by
  obtain ⟨C,p,h⟩ := clock_tail (δ := 101/10000) (by norm_num) le_rfl
  obtain ⟨L,hL,one⟩ := (h.and (eventually_ge_atTop 1)).exists
  have pos : 0 < (L:ℝ) := Nat.cast_pos.mpr one
  have lo : 0 ≤ ∑ i ∈ range L, source.clockNoise i := sum_nonneg fun i _ => (clock_bounds i).1
  refine ⟨(∑ i ∈ range L, source.clockNoise i) + C * (L:ℝ)^(-(101/10000:ℝ)),by positivity,?_⟩
  intro j
  have sub : Ico 1 (2^j) ⊆ range L ∪ Ico L (2^j) := by
    intro i hi
    simp only [mem_Ico,mem_union,mem_range] at hi ⊢
    omega
  have dis : Disjoint (range L) (Ico L (2^j)) := by
    rw [disjoint_left]
    intro i a b
    exact (not_lt.mpr (mem_Ico.mp b).1) (mem_range.mp a)
  unfold markSignal
  apply (sum_le_sum_of_subset_of_nonneg sub (fun i _ _ => (clock_bounds i).1)).trans
  rw [sum_union dis]
  exact add_le_add_right (hL _) _

end Collatz.InverseTree
