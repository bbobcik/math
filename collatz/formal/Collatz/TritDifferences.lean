module

public import Collatz.OrthogonalTrits
public import Collatz.QuarterRates
import Mathlib.Tactic.Ring

/-! Difference operators on finite trit tables. The arguments of
an increment are probabilities. Its output is a difference of densities,
and hence can be paired directly with a function of the ternary root. -/

@[expose] public section
noncomputable section
namespace Collatz.InverseTree
open Finset MeasureTheory TritPrice

/-- Average a function of a parent and its chosen child. Only units
are included and each child has the same reference mass. -/
theorem integral_children {i : ℕ} (hi : 1 ≤ i) (g : ℕ → ℕ → ℝ) :
    (∫ x : TernaryUnit, g (x.val i) (x.val (i+1)) ∂uniformUnits) =
      (∑ z ∈ unitTable i, ∑ a : ZMod 3, g z (z+3^i*a.val)) / unitScale (i+1) := by
  let f (z : ℕ) := if z%3 = 0 then 0 else g (z%3^i) z
  have zero (z) (h : z%3 = 0) : f z = 0 := ite_eq_left h
  have eq (x : TernaryUnit) : g (x.val i) (x.val (i+1)) = f (x.val (i+1)) := by
    simp [f,x.unit i,x.next]
  simp_rw [eq]
  rw [uniform_level (by omega) f zero,sum_children,unitTable,sum_filter]
  congr 1
  apply sum_congr rfl
  intro z hz
  have low (x : ZMod 3) : (z+3^i*x.val)%3 = z%3 :=
    Nat.ModEq.of_dvd (dvd_pow_self _ (by omega)) (show z+3^i*x.val ≡ z [MOD 3^i] by
      simp [Nat.ModEq])
  by_cases hu : z%3 = 0 <;> simp [f,low,hu,Nat.mod_eq_of_lt (mem_range.mp hz)]

/-- Center the probability of the chosen child against its three
siblings and express the difference on the density scale. -/
def tritDelta (i : ℕ) (f : ℕ → ℝ) (x : TernaryUnit) :=
  (f (x.val (i+1)) - (∑ a, children i f (x.val i) a)/3) * unitScale (i+1)

/-- The increment is completely determined after reading trit i. -/
theorem delta_level (i : ℕ) (f : ℕ → ℝ) : OnLevel (i+1) (tritDelta i f) := by
  refine ⟨fun z => (f z - (∑ a, children i f (z%3^i) a)/3) * unitScale (i+1),?_⟩
  intro x
  simp only [tritDelta,x.next]

/-- Every increment is orthogonal to the preceding partition. -/
theorem delta_diff {i : ℕ} (hi : 1 ≤ i) (f : ℕ → ℝ) : TritDiff i (tritDelta i f) := by
  refine ⟨delta_level _ _,?_⟩
  rintro v ⟨g,e⟩
  simp_rw [e,tritDelta]
  erw [integral_children hi (fun z y =>
    (f y - (∑ a, children i f z a)/3) * unitScale (i+1) * g z)]
  apply div_eq_zero_iff.mpr
  left
  apply sum_eq_zero
  intro z _
  rw [sum_three,sum_three]
  unfold children
  ring

/-- Coherent masses telescope on the density scale. -/
theorem delta_density (W : TernaryMass) (i : ℕ) (x : TernaryUnit) :
    tritDelta i (W.mass (i+1)) x = W.level (i+1) x - W.level i x := by
  rw [tritDelta,W.children_sum _ _ (x.lt _)]
  unfold TernaryMass.level unitScale
  rw [pow_succ]
  ring

/-- Centering is additive. -/
theorem delta_add (i : ℕ) (u v : ℕ → ℝ) (x : TernaryUnit) :
    tritDelta i (fun z => u z + v z) x = tritDelta i u x + tritDelta i v x := by
  simp only [tritDelta,children,sum_add_distrib]
  ring

/-- Centering commutes with scaling. -/
theorem delta_scale (i : ℕ) (c : ℝ) (f : ℕ → ℝ) (x : TernaryUnit) :
    tritDelta i (fun z => c * f z) x = c * tritDelta i f x := by
  simp only [tritDelta,children,← mul_sum]
  ring

/-- Each time can be centered before summing a block of clocks. -/
theorem delta_sum (i : ℕ) (S : Finset ℕ) (f : ℕ → ℕ → ℝ) (x : TernaryUnit) :
    tritDelta i (fun z => ∑ s ∈ S, f s z) x = ∑ s ∈ S, tritDelta i (f s) x := by
  induction S using Finset.induction_on with
  | empty => simp [tritDelta,children]
  | @insert s S hs ih => simp only [sum_insert hs,delta_add,ih]

/-- A function of the lower digits vanishes after centering. -/
theorem delta_flat (i : ℕ) (g : ℕ → ℝ) (h : OnDigits i g) (x : TernaryUnit) :
    tritDelta i g x = 0 := by
  have e (a) : children i g (x.val i) a = g (x.val i) := h (by simp [Nat.ModEq])
  have y : g (x.val (i+1)) = g (x.val i) :=
    h ((x.next _).trans (Nat.mod_eq_of_lt (x.lt _)).symm)
  rw [tritDelta,y,sum_three,e,e,e]
  ring

/-- Identify the difference of two successive tree levels by the times
of completed trits and the two choices on the last clock. -/
theorem delta_tree (k i : ℕ) (x : TernaryUnit) :
    (treeMass k).level (i+1) x - (treeMass k).level i x =
      (∑ s ∈ range (k+1), tritDelta i (clockMass s (i+1)) x) +
        2*(tritDelta i (clockMass (k+1) (i+1)) x +
          tritDelta i (otherMass k (i+1)) x) := by
  have eq : (treeMass k).mass (i+1) =
      fun z => knownMass k (i+1) z + unseen k (i+1) z := by
    funext z
    rw [unseen,add_sub_cancel]
  rw [← delta_density,eq,delta_add,delta_flat _ _ (unseen_flat k i).2,add_zero]
  unfold knownMass readyMass
  rw [delta_add,delta_scale,delta_add,delta_sum i _ (fun s => clockMass s (i+1))]

end Collatz.InverseTree
