module

public import Collatz.UnseenTrit
public import Collatz.ClockedDecay
import Mathlib.Tactic.Linarith

/-! A mixture of completed clocks pays at most the sum of
their trit energies. The final choice costs a factor 1/p = 4, once,
while the remaining histories contribute uniform trits. -/

@[expose] public section
noncomputable section
namespace Collatz.InverseTree
open StationaryWords Quarter TritPrice Finset

/-- Trit energy of a nonnegative vector, summed over all parents. -/
def tritEnergy (n : ℕ) (f : ℕ → ℝ) :=
  ∑ z ∈ range (3^n), energy (children n f z)

/-- The last sign change is a permutation of the three children of
the same parent, with a rotation independent of the lower digits. -/
theorem other_children (k i z : ℕ) :
    children i (otherMass k (i+1)) z = fun x =>
      children i (clockMass (k+1) (i+1)) z (x + (phaseTrit k : ZMod 3)) := by
  funext x
  unfold children
  rw [otherMass]
  apply clock_digits
  rw [pow_succ,add_assoc,← mul_add]
  apply Nat.ModEq.add_left
  apply Nat.ModEq.mul_left'
  apply (ZMod.natCast_eq_natCast_iff ..).mp
  rw [Nat.cast_add,ZMod.natCast_zmod_val,ZMod.natCast_zmod_val]

/-- At each parent the known part costs at most the sum over clocks,
plus the last clock weighted by the reciprocal success probability. -/
theorem parent_energy (k i z : ℕ) :
    energy (children i ((treeMass k).mass (i+1)) z) ≤
      4 * ∑ s ∈ range (k+2), energy (children i (clockMass s (i+1)) z) := by
  let v (s) := children i (clockMass s (i+1)) z
  let w := children i (otherMass k (i+1)) z
  have hn (s x) : 0 ≤ v s x := clock_nonneg _ _ _
  have wn (x) : 0 ≤ w x := clock_nonneg _ _ _
  have shift : energy w = energy (v (k+1)) := by
    unfold w v
    rw [other_children,energy_shift]
  have eq : children i ((treeMass k).mass (i+1)) z = fun x =>
      ((∑ s ∈ range (k+1), v s x) + 2 * (v (k+1) x + w x)) + unseen k (i+1) z := by
    funext x
    have e : unseen k (i+1) (z+3^i*x.val) = unseen k (i+1) z :=
      (unseen_flat k i).2 (by simp [Nat.ModEq])
    rw [← e]
    unfold v w children unseen knownMass readyMass
    rw [add_sub_cancel]
  have pn (x) : 0 ≤ ∑ s ∈ range (k+1), v s x := sum_nonneg fun s _ => hn s x
  have endp (x) := mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (add_nonneg (hn (k+1) x) (wn x))
  rw [eq,sum_range_succ (n := k+1)]
  refine (energy_add _ _ (fun x => add_nonneg (pn x) (endp x))
    (fun _ => (unseen_flat k i).1 z)).trans ?_
  rw [energy_const,add_zero]
  refine (energy_add _ _ pn endp).trans ?_
  rw [energy_scale]
  have pos := sum_nonneg (s := range (k+1)) (fun s _ => energy_nonneg (v s) (hn s))
  have b := energy_add _ w (hn (k+1)) wn
  rw [shift] at b
  change _ ≤ 4*((∑ s ∈ range (k+1), energy (v s)) + energy (v (k+1)))
  linarith [energy_sum (range (k+1)) v hn]

/-- Uniform in the tick depth. The bound also covers trits beyond the
last possible success, where the left side vanishes. -/
theorem tree_energy (k i : ℕ) :
    tritEnergy i ((treeMass k).mass (i+1)) ≤ 8*source.clockNoise i := by
  apply (sum_le_sum (s := range (3^i)) fun z _ => parent_energy k i z).trans
  rw [← mul_sum,sum_comm]
  linarith [clock_energy i (range (k+2))]

end Collatz.InverseTree
