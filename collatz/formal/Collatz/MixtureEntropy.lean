module

public import Collatz.ObservedEntropy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Entropy cost of forgetting a mixture component

Entropy cost of mixing two countable laws. Forgetting the mixture
label costs at most its binary entropy, regardless of the alphabet size.
-/

@[expose] public section
noncomputable section
namespace ObservedEntropy
open Real

/-- Combining two cells can only reduce the sum of their entropies. -/
theorem merge {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    negMulLog (a + b) ≤ negMulLog a + negMulLog b := by
  rcases ha.eq_or_lt with h | h
  · simp [← h]
  rcases hb.eq_or_lt with k | k
  · simp [← k]
  have x := mul_le_mul_of_nonneg_left (log_le_log h (le_add_of_nonneg_right hb)) ha
  have y := mul_le_mul_of_nonneg_left (log_le_log k (le_add_of_nonneg_left ha)) hb
  simp only [negMulLog_def]
  linarith

variable {X Y : Type*} {p q r : X → ℝ} {t : ℝ}

/-- Bound both sides using only summable series. The same proof works
for a countable block and for a finite set of observed digits. -/
theorem mix_bounds {P Q R : ℝ} (ht : 0 < t) (ht' : t < 1)
    (pq : ∀ i, 0 ≤ q i) (pr : ∀ i, 0 ≤ r i)
    (mq : HasSum q 1) (mr : HasSum r 1)
    (hp : HasSum (fun i => negMulLog (p i)) P)
    (hq : HasSum (fun i => negMulLog (q i)) Q)
    (hr : HasSum (fun i => negMulLog (r i)) R)
    (mix : ∀ i, p i = t * q i + (1 - t) * r i) :
    t * Q + (1 - t) * R ≤ P ∧ P ≤ t * Q + (1 - t) * R + (negMulLog t + negMulLog (1 - t)) := by
  have pos := sub_pos.mpr ht'
  have avg := (hq.mul_left t).add (hr.mul_left (1 - t))
  constructor
  · apply hasSum_le _ avg hp
    intro i
    rw [mix]
    exact concaveOn_negMulLog.2 (Set.mem_Ici.mpr (pq i)) (Set.mem_Ici.mpr (pr i))
      ht.le pos.le (by linarith)
  · have fee := (mq.mul_right (negMulLog t)).add (mr.mul_right (negMulLog (1 - t)))
    rw [one_mul, one_mul] at fee
    apply hasSum_le _ hp (avg.add fee)
    intro i
    rw [mix]
    apply (merge (mul_nonneg ht.le (pq i)) (mul_nonneg pos.le (pr i))).trans
    rw [negMulLog_mul, negMulLog_mul]
    exact le_of_eq (by ring)

variable [DecidableEq Y] (tag : X → Y)

/-- Deterministic labels preserve the mixture weights exactly. -/
theorem mix_dist (mq : Summable q) (mr : Summable r)
    (mix : ∀ i, p i = t * q i + (1 - t) * r i) (y : Y) :
    dist tag p y = t * dist tag q y + (1 - t) * dist tag r y := by
  apply HasSum.tsum_eq
  apply (((fiber tag mq y).mul_left t).add ((fiber tag mr y).mul_left (1 - t))).congr_fun
  intro i
  split <;> simp [mix]

/-- Every input has exactly one label. -/
theorem total_dist [Fintype Y] (mass : HasSum p 1) : HasSum (dist tag p) 1 := by
  have h := hasSum_sum (s := Finset.univ) (fun y _ => fiber tag mass.summable y)
  have e : HasSum p (∑ y, dist tag p y) := h.congr_fun (fun i => by simp)
  rw [← e.unique mass]
  exact hasSum_fintype _

end ObservedEntropy
