module

public import Collatz.MarkedTransport
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Two applications of dyadic splitting. The first, inside markCost,
handles every trit endpoint. The second handles every time endpoint,
charging each completed block at its own last tick. -/

@[expose] public section
noncomputable section
namespace Collatz.InverseTree
open Finset MeasureTheory Real

/-- Aligned time interval at scale d. It may include the empty
clock zero, whose positive-precision contribution vanishes. -/
def timeWindow (d b : ℕ) := Ico (b*2^d) ((b+1)*2^d)

/-- Last available tick of an aligned block. -/
def windowEnd (d b : ℕ) := (b+1)*2^d-1

/-- All times inside a block have been completed at its last tick. -/
theorem window_subset (d b : ℕ) : timeWindow d b ⊆ range (windowEnd d b+1) := by
  intro s hs
  have t := (mem_Ico.mp hs).2
  rw [mem_range,windowEnd]
  omega

/-- The expected cost at this clock will be paid only once at this scale. -/
def windowCost (j l d b : ℕ) :=
  markCost j l (windowEnd d b) (timePart (windowEnd d b) (timeWindow d b))

/-- The expense for the last two signs, one term for each depth. -/
def signCost (j l k : ℕ) := markCost j l k (signPart k)

/-- Dyadic cost over all time prefixes and costs of all possible
final signs. The outer factor two is from adding two errors. -/
def allCost (j l : ℕ) (x : TernaryUnit) :=
  2 * ((((j:ℝ)+1) * ∑ d ∈ range (j+1), ∑ b ∈ range (2^(j-d)), windowCost j l d b x)
    + ∑ k ∈ range (2^j), signCost j l k x)

/-- Every term is nonnegative. -/
theorem allCost_nonneg (j l : ℕ) (x : TernaryUnit) : 0 ≤ allCost j l x :=
  mul_nonneg (by norm_num) (add_nonneg
    (mul_nonneg (by positivity) (sum_nonneg fun _ _ => sum_nonneg fun _ _ => markCost_nonneg ..))
    (sum_nonneg fun _ _ => markCost_nonneg ..))

/-- A common upper bound R on all running totals controls the sum
of absolute readings at every earlier depth. Taking differences of
the prefix norms lets us use the scalar dyadic inequality directly. -/
theorem prefix_times {j k : ℕ} (hk : k < 2^j) (l : ℕ) (x : TernaryUnit) {R : ℝ} (p : 0 ≤ R)
    (r : ∀ t < 2^j, runningTotal j t x ≤ R) (u : ℕ → ℕ) (hu : ∀ m, u m ≤ 2^j) :
    (readNorm (2^j) l (timePart k (range (k+1))) x u)^2 ≤
      ((j:ℝ)+1) * ∑ d ∈ range (j+1), ∑ b ∈ range (2^(j-d)), R * windowCost j l d b x := by
  let v (t) := readNorm (2^j) l (timePart k (range t)) x u
  let f (s) := v (s+1) - v s
  have eq : ∑ s ∈ range (k+1), f s = v (k+1) := by
    unfold f
    rw [sum_range_sub]
    simp [v,norm_empty]
  change v (k+1)^2 ≤ _
  rw [← eq]
  apply dyadic_prefix_of_block f hk (fun d b => R * windowCost j l d b x)
    (fun _ _ => mul_nonneg p (markCost_nonneg ..))
  intro d b h
  have a : b*2^d ≤ (b+1)*2^d := Nat.mul_le_mul_right _ (Nat.le_succ _)
  have he : windowEnd d b ≤ k := by unfold windowEnd; omega
  unfold f
  rw [sum_Ico_sub v a,← sq_abs]
  apply (pow_le_pow_left₀ (abs_nonneg _) (norm_interval (2^j) k l a x u) 2).trans
  apply transport_square (window_subset d b) he x _ u hu
  intro w hw
  apply (markCost_bound j l (windowEnd d b) _ x w hw).trans
  exact mul_le_mul_of_nonneg_right (r _ (lt_of_le_of_lt he hk)) (markCost_nonneg ..)

/-- The marked increment is its completed part plus the last sign.
For too few odd ticks, both sides vanish on centering. -/
theorem split_marked (k m i : ℕ) (x : TernaryUnit) :
    markedLevel k (i+1) m x - markedLevel k i m x =
      tritDelta i (timePart k (range (k+1)) m i) x +
      tritDelta i (signPart k m i) x := by
  have h : markedLevel k (i+1) m x - markedLevel k i m x =
      tritDelta i (markedMass k (i+1) m) x := by
    rw [tritDelta,marked_children]
    unfold markedLevel unitScale
    rw [pow_succ]
    ring
  rw [h]
  have zero : tritDelta i (fun _ => 0) x = 0 := by simp [tritDelta,children]
  rcases le_or_gt m i with a|a
  · have eq : timePart k (range (k+1)) m i = fun _ => 0 := by
      funext z
      simp [timePart,markBlock,markWeight,show ¬ i+1 ≤ m by omega]
    rw [eq,zero,zero_add]
    rcases a.eq_or_lt with e|e
    · subst m
      have eq : markedMass k (i+1) i = signPart k i i := by
        funext z
        simp [signPart,markLast,marked_last]
      rw [eq]
    have eq : signPart k m i = fun _ => 0 := by funext z; simp [signPart,markLast,e.ne]
    rw [eq,zero,delta_flat _ _ (marked_flat e k)]
  have eq : signPart k m i = fun _ => 0 := by funext z; simp [signPart,markLast,a.ne']
  rw [eq,zero,add_zero]
  exact congrArg (fun f => tritDelta i f x) (funext (marked_ready a k))

/-- Sum over a chosen interval of trits. The lower limit is enforced
by zeroing the earlier increments, so the endpoint can still vary. -/
theorem mark_difference {l u : ℕ} (le : l ≤ u) (k m : ℕ) (x : TernaryUnit) :
    markedLevel k u m x - markedLevel k l m x =
      markRead l (timePart k (range (k+1))) x m u + markRead l (signPart k) x m u := by
  rw [← sum_Ico_sub (fun i => markedLevel k i m x) le]
  have he : Ico l u = (range u).filter (fun i => l ≤ i) := by ext i; simp [and_comm]
  unfold markRead
  rw [he,sum_filter,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  by_cases a : l ≤ i <;> simp only [markDelta,a,↓reduceIte,split_marked,add_zero]

/-- Sum of changes from the first selected level. Each count has
its own endpoint, enabling the later choice of its running maximum. -/
def selectedChange (N l k : ℕ) (x : TernaryUnit) (u : ℕ → ℕ) :=
  ∑ m ∈ range (N+1), |markedLevel k (u m) m x - markedLevel k l m x|

/-- Simultaneous estimate in time and trit precision, with the
denominator bound R still to be supplied by the same estimate. -/
theorem change_square {j k : ℕ} (hk : k < 2^j) (l : ℕ) (x : TernaryUnit) {R : ℝ}
    (p : 0 ≤ R) (r : ∀ t < 2^j, runningTotal j t x ≤ R)
    (u : ℕ → ℕ) (hu : ∀ m, l ≤ u m ∧ u m ≤ 2^j) :
    (selectedChange (2^j) l k x u)^2 ≤ R * allCost j l x := by
  let a := readNorm (2^j) l (timePart k (range (k+1))) x u
  let b := readNorm (2^j) l (signPart k) x u
  have up (m) := (hu m).2
  have h : selectedChange (2^j) l k x u ≤ a+b := by
    unfold selectedChange a b readNorm
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro m _
    rw [mark_difference (hu m).1]
    exact abs_add_le ..
  have hb : b^2 ≤ R * ∑ t ∈ range (2^j), signCost j l t x := by
    apply (markCost_bound j l k (signPart k) x u up).trans
    exact mul_le_mul (r _ hk) (single_le_sum (f := fun t => signCost j l t x)
      (fun _ _ => markCost_nonneg ..) (mem_range.mpr hk)) (markCost_nonneg ..) p
  have ha := prefix_times hk l x p r u up
  simp_rw [← mul_sum] at ha
  change a^2 ≤ _ at ha
  apply (pow_le_pow_left₀ (sum_nonneg fun _ _ => abs_nonneg _) h 2).trans
  unfold allCost
  nlinarith [sq_nonneg (a-b)]

end Collatz.InverseTree
