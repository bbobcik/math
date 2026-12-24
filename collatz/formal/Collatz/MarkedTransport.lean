module

public import Collatz.MarkedEnergy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Moving completed histories to a later clock adds independent
Bernoulli ticks. A separate trit prefix may be chosen at each odd
count. After a successful tick the earlier count uses the next
count's chosen prefix, so the sum norm still contracts. -/

@[expose] public section
noncomputable section
namespace Collatz.InverseTree
open Finset MeasureTheory Real

/-- The extra tick can be added after any fixed known success time. -/
theorem markWeight_step {s k : ℕ} (h : s ≤ k) (n m : ℕ) :
    markWeight (k+1) n m s = 3/4 * markWeight k n m s +
      (if m = 0 then 0 else 1/4 * markWeight k n (m-1) s) := by
  unfold markWeight
  rw [show k+1-s = k-s+1 by omega]
  rcases lt_trichotomy n m with a|a|a
  · have hm : m ≠ 0 := by omega
    rw [ite_eq_left a.le,ite_eq_left a.le,ite_eq_right hm,ite_eq_left (by omega : n ≤ m-1),
      binomial_step,ite_eq_right (by omega : m-n ≠ 0),show m-n-1 = m-1-n by omega]
  · subst m
    cases n <;> simp [binomial_step]
  simp [a.not_ge,show ¬ n ≤ m-1 by omega]

/-- At fixed m and u, read all contributions for trits l through u−1. -/
def markRead (l : ℕ) (F : ℕ → ℕ → ℕ → ℝ) (x : TernaryUnit) (m u : ℕ) :=
  ∑ i ∈ range u, markDelta l F m i x

/-- Sum of absolute readings for an arbitrary choice of each endpoint. -/
def readNorm (N l : ℕ) (F : ℕ → ℕ → ℕ → ℝ) (x : TernaryUnit) (u : ℕ → ℕ) :=
  ∑ m ∈ range (N+1), |markRead l F x m (u m)|

/-- Separate the clocks before taking a centered reading. -/
theorem time_delta (k i m : ℕ) (S : Finset ℕ) (x : TernaryUnit) :
    tritDelta i (timePart k S m i) x =
      ∑ s ∈ S, markWeight k (i+1) m s * tritDelta i (clockMass s (i+1)) x := by
  unfold timePart markBlock
  rw [delta_sum i S (fun s z => markWeight k (i+1) m s * clockMass s (i+1) z)]
  simp_rw [delta_scale]

/-- Each trit increment obeys the same binomial recurrence as the mass. -/
theorem transport_delta {S : Finset ℕ} {k : ℕ} (hs : S ⊆ range (k+1))
    (l m i : ℕ) (x : TernaryUnit) :
    markDelta l (timePart (k+1) S) m i x =
      3/4 * markDelta l (timePart k S) m i x +
        (if m = 0 then 0 else 1/4 * markDelta l (timePart k S) (m-1) i x) := by
  by_cases a : l ≤ i
  · have w (s) (p : s ∈ S) := markWeight_step (Nat.le_of_lt_succ (mem_range.mp (hs p))) (i+1) m
    simp only [markDelta,a,↓reduceIte,time_delta]
    by_cases hm : m = 0
    · simp only [hm,↓reduceIte,add_zero,mul_sum]
      apply sum_congr rfl
      intro s p
      subst m
      rw [w s p]
      simp [mul_assoc]
    simp only [hm,↓reduceIte,mul_sum,← sum_add_distrib]
    apply sum_congr rfl
    intro s p
    rw [w s p,ite_eq_right hm]
    ring
  simp [markDelta,a]

/-- Transport can precede or follow the choice of a trit endpoint. -/
theorem transport_read {S : Finset ℕ} {k : ℕ} (hs : S ⊆ range (k+1))
    (l m u : ℕ) (x : TernaryUnit) :
    markRead l (timePart (k+1) S) x m u =
      3/4 * markRead l (timePart k S) x m u +
        (if m = 0 then 0 else 1/4 * markRead l (timePart k S) x (m-1) u) := by
  unfold markRead
  by_cases hm : m = 0 <;> simp only [transport_delta hs,hm,↓reduceIte,sum_add_distrib,
    ← mul_sum,sum_const_zero]

/-- A new tick cannot increase a bound valid for all choices of
prefixes. For the success branch, shift the choice by one count. -/
theorem transport_norm {S : Finset ℕ} {k N l : ℕ} (hs : S ⊆ range (k+1))
    (x : TernaryUnit) (u : ℕ → ℕ) :
    readNorm N l (timePart (k+1) S) x u ≤
      3/4 * readNorm N l (timePart k S) x u +
      1/4 * readNorm N l (timePart k S) x (fun m => u (m+1)) := by
  let v (m : ℕ) := |markRead l (timePart k S) x m (u (m+1))|
  have e : (∑ m ∈ range (N+1), if m = 0 then (0:ℝ) else v (m-1)) ≤
      ∑ m ∈ range (N+1), v m := by
    conv_lhs => rw [sum_range_succ']
    simp only [Nat.succ_ne_zero,↓reduceIte,Nat.add_sub_cancel,add_zero]
    rw [sum_range_succ]
    exact le_add_of_nonneg_right (abs_nonneg _)
  apply le_trans _ (add_le_add (le_refl _) (mul_le_mul_of_nonneg_left e
    (by norm_num : (0:ℝ) ≤ 1/4)))
  unfold readNorm
  rw [mul_sum,mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro m _
  rw [transport_read hs]
  apply (abs_add_le ..).trans
  cases m <;> norm_num [v,abs_mul,abs_div]

/-- At every later depth the same bound works on the squared sum. -/
theorem transport_square {S : Finset ℕ} {t k N l : ℕ} (hs : S ⊆ range (t+1))
    (ht : t ≤ k) (x : TernaryUnit) {B : ℝ}
    (h : ∀ u : ℕ → ℕ, (∀ m, u m ≤ N) → (readNorm N l (timePart t S) x u)^2 ≤ B)
    (u : ℕ → ℕ) (hu : ∀ m, u m ≤ N) :
    (readNorm N l (timePart k S) x u)^2 ≤ B := by
  induction ht generalizing u with
  | refl => exact h u hu
  | @step k hk ih =>
    have a := ih u hu
    have b := ih (fun m => u (m+1)) (fun _ => hu _)
    have c := transport_norm (N := N) (l := l)
      (hs.trans (range_mono (Nat.succ_le_succ hk))) x u
    apply (pow_le_pow_left₀ (sum_nonneg (fun _ _ => abs_nonneg _)) c 2).trans
    nlinarith [sq_nonneg (readNorm N l (timePart k S) x u -
      readNorm N l (timePart k S) x (fun m => u (m+1)))]

/-- Consecutive time intervals add before taking absolute values. -/
theorem read_interval (k l m u : ℕ) {a b : ℕ} (le : a ≤ b) (x : TernaryUnit) :
    markRead l (timePart k (range b)) x m u =
      markRead l (timePart k (range a)) x m u + markRead l (timePart k (Ico a b)) x m u := by
  unfold markRead
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  by_cases h : l ≤ i
  · simp only [markDelta,h,↓reduceIte,time_delta]
    exact (sum_range_add_sum_Ico _ le).symm
  simp [markDelta,h]

/-- Variation of the selected sum norm over an interval is bounded
by the selected norm of that interval. -/
theorem norm_interval (N k l : ℕ) {a b : ℕ} (le : a ≤ b) (x : TernaryUnit) (u : ℕ → ℕ) :
    |readNorm N l (timePart k (range b)) x u - readNorm N l (timePart k (range a)) x u| ≤
      readNorm N l (timePart k (Ico a b)) x u := by
  unfold readNorm
  rw [← sum_sub_distrib]
  apply (abs_sum_le_sum_abs ..).trans
  apply sum_le_sum
  intro m _
  apply (abs_abs_sub_abs_le ..).trans
  rw [read_interval k l _ _ le,add_sub_cancel_left]

/-- Empty sets of times contribute no variation. -/
theorem norm_empty (N k l : ℕ) (x : TernaryUnit) (u : ℕ → ℕ) :
    readNorm N l (timePart k (range 0)) x u = 0 := by
  simp [readNorm,markRead,markDelta,time_delta]

end Collatz.InverseTree
