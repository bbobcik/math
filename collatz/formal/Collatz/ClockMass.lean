module

public import Collatz.ClockedNoise
public import Collatz.CylinderStep
public import Collatz.TritEnergy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The subprobability at a prescribed last success time s. The next
digit is distributed over three children of each clocked history.
Keeping the probability of the history in these vectors avoids any
division by the small probability of a particular value of s. -/

@[expose] public section
noncomputable section
namespace Collatz.InverseTree
open StationaryWords Quarter High Information TritStream TritPrice Finset

/-- Probability of the trit cylinder together with the event S_n = s. -/
def clockMass (s n z : ℕ) :=
  (source.sample n).weight (fun v => (time v,digits n v)) (s,(z : ZMod (3^n)))

/-- Clock masses are nonnegative even for unattainable observations. -/
theorem clock_nonneg (s n z : ℕ) : 0 ≤ clockMass s n z :=
  (source.sample n).weight_pos _ _

/-- At fixed precision the observation uses only the canonical residue. -/
theorem clock_digits (s n : ℕ) : OnDigits n (clockMass s n) := by
  intro x y he
  unfold clockMass
  rw [(ZMod.natCast_eq_natCast_iff ..).mpr he]

/-- At zero gaps only time zero has positive mass. -/
theorem clock_start (s z : ℕ) : clockMass s 0 z = if s = 0 then 1 else 0 := by
  have zero (u : Word 0) : time u = 0 := rfl
  have eq (w : Word 0) : digits 0 w = (z : ZMod (3^0)) := Subsingleton.elim (α := ZMod 1) _ _
  unfold clockMass Sample.weight ObservedEntropy.dist
  simp only [Prod.mk.injEq,zero,eq,and_true]
  by_cases h : s = 0
  · simpa [h] using (source.sample 0).total.tsum_eq
  simp [h,Ne.symm h]

/-- The gap indexed by g contributes exactly g+1 to the clock. -/
theorem time_head {n : ℕ} (g : ℕ) (u : Word n) :
    time (m := n+1) (g,u) = time u + (g+1) := by
  change GapBias.cost (g :: Word.list n u).reverse = _
  rw [List.reverse_cons,GapBias.cost_append]
  simp [time,GapBias.cost]

/-- No positive-length prefix is complete at time zero. -/
theorem clock_initial (n z : ℕ) : clockMass 0 (n+1) z = 0 := by
  unfold clockMass Sample.weight ObservedEntropy.dist
  rw [← tsum_zero (α := ℝ) (β := Word (n+1))]
  apply tsum_congr
  rintro ⟨g,u⟩
  simp [time_head]

/-- There are three possible lifts above a canonical lower residue,
indexed by their next trit. The order here is low digits first. -/
def children (n : ℕ) (f : ℕ → ℝ) (z : ℕ) (x : ZMod 3) := f (z+3^n*x.val)

/-- Record a full class by its low representative and one more trit. -/
theorem child_eq {i z : ℕ} (hz : z < 3^i) (v : Word (i+1)) (x : ZMod 3) :
    digits (i+1) v = (↑(z+3^i*x.val:ℕ) : ZMod (3^(i+1))) ↔
      lowerDigits i v = z ∧ digit i v = x := by
  have a : low i (z+3^i*x.val) = z := by simp [low,Nat.mod_eq_of_lt hz]
  have b : block i 1 (z+3^i*x.val) = x := by
    unfold block
    rw [Nat.add_mul_div_left _ _ (by positivity),Nat.div_eq_of_lt hz,zero_add]
    exact ZMod.natCast_zmod_val _
  rw [← ZMod.natCast_zmod_val (digits (i+1) v),ZMod.natCast_eq_natCast_iff]
  change low (i+1) (value v) = low (i+1) (z+3^i*x.val) ↔ _
  rw [TritStream.split,a,b]
  rfl

/-- The three masses are the history weight times the conditional trit law. -/
theorem clock_children (s i z : ℕ) (hz : z < 3^i) :
    children i (clockMass s (i+1)) z = fun x =>
      (source.sample (i+1)).weight (timed i) (s,z) *
        (source.sample (i+1)).cond (timed i) (digit i) (s,z) x := by
  funext x
  rw [Sample.factor]
  unfold children clockMass Sample.weight ObservedEntropy.dist
  apply tsum_congr
  intro v
  simp only [Prod.mk.injEq,timed,child_eq hz,and_assoc]

/-- Sum the energies over any finite set of clocks, without a loss
depending on its size. Each cell has the same factor two. -/
theorem clock_energy (i : ℕ) (S : Finset ℕ) :
    ∑ s ∈ S, ∑ z ∈ range (3^i), energy (children i (clockMass s (i+1)) z) ≤
      2 * source.clockNoise i := by
  let d := source.sample (i+1)
  have bound := (d.strength_sum (timed i) (digit i)).summable.sum_le_tsum
    (S ×ˢ range (3^i)) (fun y _ => (d.signal_cell (timed i) (digit i) y).1)
  rw [sum_product] at bound
  apply le_trans _ (mul_le_mul_of_nonneg_left bound (show (0:ℝ) ≤ 2 by norm_num))
  rw [mul_sum]
  apply sum_le_sum
  intro s _
  rw [mul_sum]
  apply sum_le_sum
  intro z hz
  rw [clock_children _ _ _ (mem_range.mp hz),energy_scale]
  rcases (d.weight_pos (timed i) (s,z)).eq_or_lt with h|h
  · simp [d] at h
    simp [d,← h]
  rw [energy_signal _ (d.cond_sum (timed i) (digit i) h)]
  unfold d
  exact (mul_left_comm _ _ _).le

/-- Split the first gap at one tick. Removing an odd tick consumes
one trit. The remaining clock is s on either branch. -/
theorem clock_step (s n z : ℕ) :
    clockMass (s+1) (n+1) z = 3/4*clockMass s (n+1) (2*z) +
      1/4*oddPull (clockMass s n) z := by
  let f (t y g : ℕ) (u : Word n) := if time (m := n+1) (g,u) = t ∧
      digits (n+1) (g,u) = (y : ZMod (3^(n+1))) then law (g::Word.list n u) else 0
  have full (t y) : HasSum (Function.uncurry (f t y)) (clockMass t (n+1) y) := by
    have h := ObservedEntropy.fiber (fun v : Word (n+1) => (time v,digits (n+1) v))
      (source.sample (n+1)).total.summable (t,(y : ZMod (3^(n+1))))
    refine h.congr_fun ?_
    rintro ⟨g,u⟩
    simp only [f,Function.uncurry,Prod.mk.injEq]
    rfl
  have rows (t y) : HasSum (fun g => ∑' u, f t y g u) (clockMass t (n+1) y) :=
    (full t y).prod_fiberwise (fun i => ((full t y).summable.prod_factor i).hasSum)
  have first : (∑' u, f (s+1) z 0 u) = 1/4*oddPull (clockMass s n) z := by
    unfold f oddPull clockMass Sample.weight ObservedEntropy.dist
    by_cases h : z%3 = 2
    · rw [ite_eq_left h,← tsum_mul_left]
      apply tsum_congr
      intro u
      simp only [time_head,Nat.zero_add,Nat.add_right_cancel_iff,digit_odd,h,true_and,
        Prod.mk.injEq,mul_ite,mul_zero]
      split
      · change law (0 :: _) = 1/4 * law _
        simp [law,gap]
      rfl
    simp [digit_odd,h]
  have next (g : ℕ) : (∑' u, f (s+1) z (g+1) u) = 3/4*(∑' u, f s (2*z) g u) := by
    rw [← tsum_mul_left]
    apply tsum_congr
    intro u
    simp only [f,time_head,← Nat.add_assoc,Nat.add_right_cancel_iff,digit_double,
      mul_ite,mul_zero]
    split <;> simp [law,gap,pow_succ]
    ring
  have all := rows (s+1) z
  rw [← all.tsum_eq,all.summable.tsum_eq_zero_add,first]
  simp_rw [next]
  rw [tsum_mul_left,(rows s (2*z)).tsum_eq,add_comm]

end Collatz.InverseTree
