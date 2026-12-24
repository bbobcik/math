module

public import Collatz.WeightedSquares
public import Collatz.MarkedClock
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Positive running weights for the marked trit increments.
The floor 1/(N+1) costs one unit after summing over counts.
It avoids all special conventions for zero denominators. -/

@[expose] public section
noncomputable section
namespace Collatz.InverseTree
open Finset MeasureTheory Real

open TritPrice

/-- Running maximum of the marked density from level one onwards,
started with the same small floor for each of the N+1 counts. -/
def running (N k m : ℕ) : ℕ → TernaryUnit → ℝ
  | 0, _ => 1/((N:ℝ)+1)
  | i+1, x => max (running N k m i x) (markedLevel k (i+1) m x)

/-- Every value of the running weight can be read on the parent. -/
theorem running_weight (N k m : ℕ) : ParentWeight (running N k m) where
  level i := by
    induction i with
    | zero => exact ⟨fun _ => 1/((N:ℝ)+1),fun _ => rfl⟩
    | succ i ih =>
      have lev : OnLevel (i+1) (markedLevel k (i+1) m) :=
        ⟨fun z => markedMass k (i+1) m z * unitScale (i+1),fun _ => rfl⟩
      exact (ih.mono (Nat.le_succ i)).map₂ lev max
  pos i x := by
    induction i with
    | zero => rw [running]; positivity
    | succ i ih => exact lt_max_of_lt_left ih
  mono h x := by
    induction h with
    | refl => exact le_rfl
    | step _ ih => exact ih.trans (le_max_left _ _)

/-- Increasing the denominator to the current running maximum
bounds the mean square by the unnormalized energy of a subcomponent.
Only the parent bound is used after centering. -/
theorem running_square (N k m : ℕ) {i : ℕ} (hi : 1 ≤ i)
    (f : ℕ → ℝ) (hf : ∀ z, 0 ≤ f z) (dom : ∀ z, f z ≤ markedMass k (i+1) m z) :
    (∫ x, (tritDelta i f x)^2 / running N k m i x ∂uniformUnits) ≤ tritEnergy i f := by
  obtain ⟨g,e⟩ := (running_weight N k m).level i
  simp_rw [e,tritDelta]
  erw [integral_children hi (fun z y =>
    ((f y - (∑ a, children i f z a)/3)*unitScale (i+1))^2 / g z)]
  have en (z) := energy_nonneg (children i f z) (fun _ => hf _)
  rw [sum_div]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
    (show unitTable i ⊆ range (3^i) from filter_subset _ _) (fun z _ _ => en z))
  apply sum_le_sum
  intro z hz
  obtain ⟨hz,hu⟩ := mem_filter.mp hz
  let x := TernaryUnit.ofNat z hu
  have xz : x.val i = z := Nat.mod_eq_of_lt (mem_range.mp hz)
  have eg := e x
  rw [xz] at eg
  have p := (running_weight N k m).pos i x
  have d : markedLevel k i m x ≤ running N k m i x := by
    cases i with
    | zero => omega
    | succ i => exact le_max_right _ _
  rw [markedLevel,xz] at d
  have u : (∑ a, children i f z a)/3 * unitScale (i+1) ≤ g z := by
    have le : ∑ a, children i f z a ≤ markedMass k i m z := by
      rw [← marked_children]
      exact sum_le_sum fun _ _ => dom _
    have c := mul_le_mul_of_nonneg_right le (scale_pos i).le
    rw [show unitScale (i+1) = unitScale i * 3 by unfold unitScale; rw [pow_succ]; ring]
    linarith
  rw [← sum_div,div_right_comm]
  apply (div_le_iff₀ (eg ▸ p : 0 < g z)).mpr
  rw [mul_comm (energy _)]
  exact (child_square (children i f z) (fun _ => hf _) (scale_pos (i+1))).trans_le
    (mul_le_mul_of_nonneg_right u (en _))

/-- The selected contribution at a trit, dropping everything before l.
The argument F m i z is a mass at child precision i+1. -/
def markDelta (l : ℕ) (F : ℕ → ℕ → ℕ → ℝ) (m i : ℕ) (x : TernaryUnit) :=
  if l ≤ i then tritDelta i (F m i) x else 0

/-- Each contribution retains the cancellation against lower digits. -/
theorem mark_diff {l : ℕ} (hl : 1 ≤ l) (F : ℕ → ℕ → ℕ → ℝ) (m i : ℕ) :
    TritDiff i (markDelta l F m i) := by
  unfold markDelta
  by_cases h : l ≤ i
  · simpa only [h,↓reduceIte] using delta_diff (hl.trans h) (F m i)
  refine ⟨by simpa only [h,↓reduceIte] using OnLevel.zero (i+1),?_⟩
  intro v _
  simp [h]

/-- Sum of the maximal square costs of each count, using that
count's own running denominator. -/
def markCost (j l k : ℕ) (F : ℕ → ℕ → ℕ → ℝ) (x : TernaryUnit) :=
  ∑ m ∈ range (2^j+1), weightedBound j (markDelta l F m) (running (2^j) k m) x

/-- Total denominator on the terminal partition. -/
def runningTotal (j k : ℕ) (x : TernaryUnit) :=
  ∑ m ∈ range (2^j+1), running (2^j) k m (2^j) x

/-- All costs are sums of nonnegative terms. -/
theorem markCost_nonneg (j l k : ℕ) (F : ℕ → ℕ → ℕ → ℝ) (x : TernaryUnit) :
    0 ≤ markCost j l k F x := sum_nonneg fun _ _ => prefix_nonneg ..

/-- Any independently chosen prefix for each count is allowed.
Cauchy pays only the sum of the terminal weights. -/
theorem markCost_bound (j l k : ℕ) (F : ℕ → ℕ → ℕ → ℝ) (x : TernaryUnit)
    (u : ℕ → ℕ) (hu : ∀ m, u m ≤ 2^j) :
    (∑ m ∈ range (2^j+1), |∑ i ∈ range (u m), markDelta l F m i x|)^2 ≤
      runningTotal j k x * markCost j l k F x := by
  apply sum_sq_le_sum_mul_sum_of_sq_le_mul
  · intro m _
    exact ((running_weight ..).pos _ _).le
  · intro m _
    exact prefix_nonneg ..
  intro m _
  rw [sq_abs,mul_comm]
  exact (div_le_iff₀ ((running_weight ..).pos _ _)).mp
    ((running_weight ..).prefix_le_sq _ x (hu m))

/-- Each trit uses its own denominator. The trit sum starts at l
because the preceding terms of the selected sequence are zero. -/
theorem markCost_integral (j k : ℕ) {l : ℕ} (hl : 1 ≤ l) (F : ℕ → ℕ → ℕ → ℝ)
    (hf : ∀ m i z, 0 ≤ F m i z) (dom : ∀ m i z, F m i z ≤ markedMass k (i+1) m z) :
    Integrable (markCost j l k F) uniformUnits ∧
    (∫ x, markCost j l k F x ∂uniformUnits) ≤
      ((j:ℝ)+1)^2 * ∑ i ∈ Ico l (2^j), ∑ m ∈ range (2^j+1), tritEnergy i (F m i) := by
  have b (m) := (running_weight (2^j) k m).prefix_cost (mark_diff hl F m) j
  refine ⟨integrable_finsetSum _ (fun m _ => (b m).1),?_⟩
  unfold markCost
  rw [integral_finsetSum _ fun m _ => (b m).1]
  apply le_trans (sum_le_sum (fun m _ => (b m).2))
  rw [← mul_sum,sum_comm]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  have he : Ico l (2^j) = (range (2^j)).filter (fun i => l ≤ i) := by
    ext i
    simp [and_comm]
  rw [he,sum_filter]
  apply sum_le_sum
  intro i _
  by_cases a : l ≤ i
  · rw [ite_eq_left a]
    apply sum_le_sum
    intro m _
    simp only [markDelta,a,↓reduceIte]
    exact running_square _ _ _ (hl.trans a) _ (hf m i) (dom m i)
  simp [markDelta,a]

end Collatz.InverseTree
