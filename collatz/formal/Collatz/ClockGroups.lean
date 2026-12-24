module

public import Collatz.TritDifferences
import Mathlib.Tactic.Linarith

/-! Any collection of last-success times carries at most the full
mass of its parent. At each time the next trit can be rotated by an
arbitrary amount without changing either the parent mass or the energy.
This covers both choices of sign in the tree identity. -/

@[expose] public section
noncomputable section
namespace Collatz.InverseTree
open StationaryWords Quarter High Information Finset TritPrice

/-- Different exact totals describe disjoint sets of gap words. -/
theorem clock_domination (S : Finset ℕ) (n z : ℕ) :
    ∑ s ∈ S, clockMass s n z ≤ cylinderMass n z := by
  let d := source.sample n
  let f (s) (v : Word n) := if (time v,digits n v) = (s,(z : ZMod (3^n))) then d.p v else 0
  have h (s) : HasSum (f s) (clockMass s n z) :=
    ObservedEntropy.fiber (fun v => (time v,digits n v)) d.total.summable _
  have g : HasSum (fun v : Word n => if digits n v = (z : ZMod (3^n)) then d.p v else 0)
      (cylinderMass n z) := ObservedEntropy.fiber (digits n) d.total.summable _
  apply hasSum_le _ (hasSum_sum (s := S) fun s _ => h s) g
  intro v
  by_cases a : digits n v = (z : ZMod (3^n))
  · simp only [f,Prod.mk.injEq,a,and_true,↓reduceIte,sum_ite_eq]
    split <;> [exact le_rfl;exact d.pos _]
  simp [f,a]

/-- Rotate the top trit by the clock-dependent offset r(s). -/
def clockChoice (r : ℕ → ℕ) (i s z : ℕ) := clockMass s (i+1) (z+3^i*r s)

/-- Group a finite set of clocks before taking a centered increment. -/
def clockGroup (r : ℕ → ℕ) (i : ℕ) (S : Finset ℕ) (z : ℕ) :=
  ∑ s ∈ S, clockChoice r i s z

/-- Unrotated energy at time s and trit i. -/
def timeEnergy (i s : ℕ) := tritEnergy i (clockMass s (i+1))

/-- The operation only permutes the three siblings, even if the offset
is larger than the canonical trit range. -/
theorem choice_children (r : ℕ → ℕ) (i s z : ℕ) :
    children i (clockChoice r i s) z = fun a =>
      children i (clockMass s (i+1)) z (a + (r s : ZMod 3)) := by
  funext a
  unfold children clockChoice
  apply clock_digits
  rw [pow_succ,add_assoc,← mul_add]
  apply Nat.ModEq.add_left
  apply Nat.ModEq.mul_left'
  apply (ZMod.natCast_eq_natCast_iff ..).mp
  rw [Nat.cast_add,ZMod.natCast_zmod_val,ZMod.natCast_zmod_val]

/-- The group retains at most the stationary mass of each parent. -/
theorem group_parent (r : ℕ → ℕ) (i : ℕ) (S : Finset ℕ) {z : ℕ} (hz : z < 3^i) :
    (∑ a, children i (clockGroup r i S) z a) ≤ stationaryMass.mass i z := by
  have same (s) : ∑ a, children i (clockChoice r i s) z a =
      ∑ a, children i (clockMass s (i+1)) z a := by
    rw [choice_children]
    exact Equiv.sum_comp (Equiv.addRight _) _
  rw [← stationaryMass.children_sum _ _ hz]
  change (∑ a, ∑ s ∈ S, children i (clockChoice r i s) z a) ≤ _
  rw [sum_comm]
  simp_rw [same]
  rw [sum_comm]
  exact sum_le_sum fun _ _ => clock_domination _ _ _

/-- Grouping does not cost more energy than charging each clock
separately. The bound is independent of the chosen rotations. -/
theorem group_energy (r : ℕ → ℕ) (i : ℕ) (S : Finset ℕ) :
    tritEnergy i (clockGroup r i S) ≤ ∑ s ∈ S, timeEnergy i s := by
  unfold timeEnergy tritEnergy
  rw [sum_comm (s := S)]
  apply sum_le_sum
  intro z _
  have h := energy_sum S (fun s => children i (clockChoice r i s) z)
    (fun s _ => clock_nonneg _ _ _)
  apply h.trans
  apply sum_le_sum
  intro s _
  rw [choice_children,energy_shift]

/-- The complete bill over any finite set of times is bounded by the
single clock-conditioned signal for this trit. -/
theorem time_energy_sum (i : ℕ) (S : Finset ℕ) :
    ∑ s ∈ S, timeEnergy i s ≤ 2*source.clockNoise i := clock_energy i S

end Collatz.InverseTree
