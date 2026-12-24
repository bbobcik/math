module

public import Collatz.TreeEnergy
public import Collatz.TriangularDistance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Control the cost of replacing all digits above a cutoff by
independent uniform trits. The comparison uses triangular discrimination,
which is finite at zero masses and telescopes along the ternary tree. -/

@[expose] public section
noncomputable section
namespace Collatz.InverseTree
open Finset TritPrice

/-- Decompose the complete residue sum into its triples of children. -/
theorem sum_children (n : ℕ) (g : ℕ → ℝ) :
    (∑ z ∈ range (3^(n+1)), g z) =
      ∑ z ∈ range (3^n), ∑ x : ZMod 3, g (z+3^n*x.val) := by
  have t : 3^(n+1) = 3^n + 3^n + 3^n := by rw [pow_succ]; omega
  rw [t,sum_range_add,sum_range_add,← sum_add_distrib,← sum_add_distrib]
  apply sum_congr rfl
  intro z _
  rw [sum_three,show (0 : ZMod 3).val = 0 by decide,
    show (1 : ZMod 3).val = 1 by decide,show (2 : ZMod 3).val = 2 by decide,
    Nat.mul_zero,Nat.add_zero,Nat.mul_one,Nat.add_comm (3^n) z]
  rw [show 3^n+3^n+z = z+3^n*2 by omega]

/-- Every named child of a canonical parent is itself canonical. -/
theorem child_lt {n z : ℕ} (h : z < 3^n) (x : ZMod 3) : z+3^n*x.val < 3^(n+1) := by
  have a := Nat.mul_le_mul_left (3^n) (show x.val ≤ 2 from Nat.le_of_lt_succ (x.val_lt))
  rw [pow_succ]
  omega

namespace TernaryMass
variable (W : TernaryMass)

/-- Summing the three child probabilities gives their parent. -/
theorem children_sum (n z : ℕ) (hz : z < 3^n) :
    ∑ x, children n (W.mass (n+1)) z x = W.mass n z := by
  rw [sum_three]
  unfold children
  rw [show (0 : ZMod 3).val = 0 by decide,show (1 : ZMod 3).val = 1 by decide,
    show (2 : ZMod 3).val = 2 by decide,Nat.mul_zero,Nat.add_zero,Nat.mul_one,Nat.mul_comm _ 2]
  exact W.split _ _ hz

/-- Every finite quotient is a probability vector. -/
theorem mass_total (n : ℕ) : ∑ z ∈ range (3^n), W.mass n z = 1 := by
  induction n with
  | zero => simp [W.start]
  | succ n ih =>
    rw [sum_children,← ih]
    exact sum_congr rfl fun z hz => W.children_sum n z (mem_range.mp hz)

/-- Redistribute the mass of each l-trit cylinder uniformly above it.
Used only when l ≤ n. -/
def flat (l n z : ℕ) := W.mass l (z%3^l) * unitScale l / unitScale n

/-- A flat extension has nonnegative entries. -/
theorem flat_nonneg (l n z : ℕ) : 0 ≤ W.flat l n z :=
  div_nonneg (mul_nonneg (W.nonneg _ _ (Nat.mod_lt _ (by positivity))) (scale_pos _).le)
    (scale_pos _).le

/-- The extension is exact at its initial precision. -/
theorem flat_self {l z : ℕ} (h : z < 3^l) : W.flat l l z = W.mass l z := by
  rw [flat,Nat.mod_eq_of_lt h,mul_div_cancel_right₀ _ (scale_pos l).ne']

/-- Each child receives one third, including when its parent is empty. -/
theorem flat_child {l n : ℕ} (h : l ≤ n) (z : ℕ) (x : ZMod 3) :
    W.flat l (n+1) (z+3^n*x.val) = W.flat l n z / 3 := by
  have e : (z+3^n*x.val)%3^l = z%3^l := Nat.ModEq.of_dvd (pow_dvd_pow _ h)
    (show z+3^n*x.val ≡ z [MOD 3^n] by simp [Nat.ModEq])
  have scale : unitScale (n+1) = unitScale n * 3 := by unfold unitScale; rw [pow_succ]; ring
  rw [flat,flat,e,scale,div_mul_eq_div_div]

/-- Redistributing probability keeps its total equal to one. -/
theorem flat_total {l n : ℕ} (h : l ≤ n) : ∑ z ∈ range (3^n), W.flat l n z = 1 := by
  induction n, h using Nat.le_induction with
  | base =>
    rw [← W.mass_total l]
    exact sum_congr rfl fun _ hz => W.flat_self (mem_range.mp hz)
  | succ n hn ih =>
    rw [sum_children,← ih]
    apply sum_congr rfl
    intro z _
    rw [sum_three,W.flat_child hn,W.flat_child hn,W.flat_child hn]
    ring

/-- The comparison at one parent is charged to that parent's energy.
Summing over parents and then telescoping pays once for each level. -/
theorem flat_cost {l n : ℕ} (h : l ≤ n) :
    (∑ z ∈ range (3^n), triangleCost (W.mass n z) (W.flat l n z)) ≤
      ∑ i ∈ Ico l n, tritEnergy i (W.mass (i+1)) := by
  induction n, h using Nat.le_induction with
  | base =>
    rw [Ico_self,sum_empty]
    apply le_of_eq
    apply sum_eq_zero
    intro z hz
    simp [W.flat_self (mem_range.mp hz),triangleCost]
  | succ n hn ih =>
    rw [sum_children,sum_Ico_succ_top hn]
    refine le_trans ?_ (add_le_add_left ih _)
    unfold tritEnergy
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro z hz
    simp_rw [W.flat_child hn]
    have bound := triangle_split (children n (W.mass (n+1)) z)
      (fun x => W.nonneg _ _ (child_lt (mem_range.mp hz) x)) _ (W.flat_nonneg l n z)
    change _ ≤ triangleCost (∑ x, children n (W.mass (n+1)) z x) _ +
      energy (children n (W.mass (n+1)) z) at bound
    rw [W.children_sum n z (mem_range.mp hz)] at bound
    exact bound

/-- An L¹ error estimate for dropping all high trits of an arbitrary
consistent probability law. Both vectors are normalized. -/
theorem flat_error {l n : ℕ} (h : l ≤ n) :
    (∑ z ∈ range (3^n), |W.mass n z - W.flat l n z|)^2 ≤
      2 * ∑ i ∈ Ico l n, tritEnergy i (W.mass (i+1)) := by
  have b := triangle_sum (range (3^n)) (W.mass n) (W.flat l n)
    (fun z hz => W.nonneg _ z (mem_range.mp hz)) (fun _ _ => W.flat_nonneg _ _ _)
  rw [sum_add_distrib,W.mass_total,W.flat_total h,one_add_one_eq_two] at b
  exact b.trans (mul_le_mul_of_nonneg_left (W.flat_cost h) (by norm_num))

end TernaryMass
end Collatz.InverseTree
