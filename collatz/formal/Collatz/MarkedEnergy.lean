module

public import Collatz.MarkedWeights
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Splitting a clock among all possible odd counts costs at most
the original energy, by homogeneity. The final choice belongs to
one count only. This avoids a loss growing with the number of counts. -/

@[expose] public section
noncomputable section
namespace Collatz.InverseTree
open Finset MeasureTheory Real

open TritPrice

/-- All remaining counts are represented when N covers the support. -/
theorem markWeight_sum {N k n s : ℕ} (h : n+(k-s) ≤ N) :
    ∑ m ∈ range (N+1), markWeight k n m s = 1 := by
  have e : N+1 = n+(N-n+1) := by omega
  rw [e,sum_range_add]
  have zero : ∑ m ∈ range n, markWeight k n m s = 0 := by
    apply sum_eq_zero
    intro m hm
    simp [markWeight,not_le_of_gt (mem_range.mp hm)]
  rw [zero,zero_add]
  simpa [markWeight] using (binomial_sum (k := k-s) (N := N-n) (by omega))

/-- Truncating the support can only decrease the total. -/
theorem markWeight_le (N k n s : ℕ) :
    ∑ m ∈ range (N+1), markWeight k n m s ≤ 1 := by
  let L := max N (n+(k-s))
  apply le_trans _ (markWeight_sum (k := k) (s := s) (n := n) (N := L) (le_max_right ..)).le
  exact sum_le_sum_of_subset_of_nonneg (range_mono (Nat.succ_le_succ (le_max_left ..)))
    (fun _ _ _ => markWeight_nonneg ..)

/-- Time energies are nonnegative, including on impossible clocks. -/
theorem time_nonneg (i s : ℕ) : 0 ≤ timeEnergy i s := by
  unfold timeEnergy tritEnergy
  exact sum_nonneg fun z _ => energy_nonneg (children i (clockMass s (i+1)) z)
    (fun _ => clock_nonneg ..)

/-- The marked block for the m-th count at trit i. -/
def timePart (k : ℕ) (S : Finset ℕ) (m i : ℕ) := markBlock k (i+1) m S

/-- The extra contribution at time k+1, in the same argument order. -/
def signPart (k m i : ℕ) := markLast k i m

/-- A single count pays only its remaining binomial mass at each time. -/
theorem timePart_energy (k : ℕ) (S : Finset ℕ) (m i : ℕ) :
    tritEnergy i (timePart k S m i) ≤
      ∑ s ∈ S, markWeight k (i+1) m s * timeEnergy i s := by
  unfold timeEnergy tritEnergy
  simp_rw [mul_sum]
  rw [sum_comm (s := S)]
  apply sum_le_sum
  intro z _
  have h := energy_sum S
    (fun s a => markWeight k (i+1) m s * children i (clockMass s (i+1)) z a)
    (fun _ _ => mul_nonneg (markWeight_nonneg ..) (clock_nonneg ..))
  simp_rw [energy_scale] at h
  exact h

/-- All marks together cost no more than the clocks before marking. -/
theorem timePart_sum (k : ℕ) (S : Finset ℕ) (N i : ℕ) :
    ∑ m ∈ range (N+1), tritEnergy i (timePart k S m i) ≤ ∑ s ∈ S, timeEnergy i s := by
  apply (sum_le_sum (fun m _ => timePart_energy k S m i)).trans
  rw [sum_comm]
  apply sum_le_sum
  intro s _
  rw [← sum_mul]
  exact mul_le_of_le_one_left (time_nonneg ..) (markWeight_le ..)

/-- Both signs together cost four times the auxiliary last success,
and only the count i can contribute at this trit. -/
theorem signPart_energy (k i m : ℕ) :
    tritEnergy i (signPart k m i) ≤ if m = i then 4*timeEnergy i (k+1) else 0 := by
  by_cases e : m = i
  · subst m
    rw [ite_eq_left rfl,timeEnergy,tritEnergy,tritEnergy,mul_sum]
    apply sum_le_sum
    intro z _
    let v := children i (clockMass (k+1) (i+1)) z
    let w := children i (otherMass k (i+1)) z
    have eq : children i (signPart k i i) z = fun a => 2 * (v a + w a) := by
      funext a
      simp only [signPart,markLast,children,↓reduceIte,v,w]
    have b := energy_add v w (fun _ => clock_nonneg ..) (fun _ => clock_nonneg ..)
    have h : energy w = energy v := by
      unfold w v
      rw [other_children,energy_shift]
    rw [h] at b
    rw [eq,energy_scale]
    change _ ≤ 4 * energy v
    linarith
  have z (y) : children i (signPart k m i) y = fun _ => 0 := by
    funext a
    simp [signPart,markLast,children,e]
  simp [tritEnergy,z,e,energy_const]

/-- Summing over marks leaves the single last-success charge. -/
theorem signPart_sum (k N i : ℕ) :
    ∑ m ∈ range (N+1), tritEnergy i (signPart k m i) ≤ 4*timeEnergy i (k+1) := by
  apply (sum_le_sum (fun m _ => signPart_energy k i m)).trans
  rw [sum_ite_eq']
  split <;> [exact le_rfl;exact mul_nonneg (by norm_num) (time_nonneg ..)]

end Collatz.InverseTree
