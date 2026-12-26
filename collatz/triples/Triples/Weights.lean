module

public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Summing over ages without an infinite series (Section 5)

The test indexed by i uses age h = i+1. We weight it by the drop
from h^(β−1) to (h+1)^(β−1). The tail then telescopes exactly. After
multiplying by h these weights are comparable to h^(β−1), uniformly
in h for each fixed exponent 0 < β < 1.
-/

@[expose] public section
noncomputable section
namespace Collatz.Triples
open Finset

/-- Value of the tail starting at age i+1. -/
def tailWeight (β : ℝ) (i : ℕ) := ((i : ℝ)+1) ^ (β-1)

/-- Difference of successive tails. -/
def weight (β : ℝ) (i : ℕ) := tailWeight β i - tailWeight β (i+1)

/-- Nonnegative weights allow the row inequalities to be summed without reversing
their direction. -/
theorem weight_nonneg {β : ℝ} (hb : β ≤ 1) (i : ℕ) : 0 ≤ weight β i := by
  unfold weight tailWeight
  exact sub_nonneg.mpr (Real.rpow_le_rpow_of_nonpos (by positivity)
    (by push_cast; linarith) (by linarith))

/-- The elementary tangent inequality for t^p at t=1, rescaled to
two consecutive arguments. The case x=0 includes the first term. -/
private theorem increment {p x : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) (hx : 0 ≤ x) :
    p * (x+1) ^ (p-1) ≤ (x+1)^p - x^p := by
  have pos : 0 < x+1 := by linarith
  have e : -1 ≤ -1 / (x+1) := by rw [le_div_iff₀ pos]; linarith
  have cmp := rpow_one_add_le_one_add_mul_self e hp.le hp1
  rw [show 1 + -1/(x+1) = x/(x+1) by field_simp; ring,
    Real.div_rpow hx pos.le, div_le_iff₀ (Real.rpow_pos_of_pos pos p)] at cmp
  rw [Real.rpow_sub_one pos.ne']
  field_simp at cmp ⊢
  linarith

/-- Bound all weights charged to one chain by telescoping increments. -/
theorem sum_tail {β : ℝ} (hb : 0 < β) (hb1 : β ≤ 1) (n : ℕ) :
    β * ∑ i ∈ range n, tailWeight β i ≤ (n : ℝ)^β := by
  rw [mul_sum]
  calc
    _ ≤ ∑ i ∈ range n, (((i+1 : ℕ) : ℝ)^β - (i : ℝ)^β) := by
      exact sum_le_sum fun i _ => by
        rw [Nat.cast_add, Nat.cast_one]
        exact increment hb hb1 (Nat.cast_nonneg _)
    _ = _ := by
      rw [sum_range_sub (fun i => (i : ℝ)^β), Nat.cast_zero, Real.zero_rpow hb.ne', sub_zero]

/-- At each test h, multiplying by h costs at most one tail term. -/
theorem weight_upper {β : ℝ} (hb : 0 < β) (i : ℕ) :
    ((i : ℝ)+1) * weight β i ≤ tailWeight β i := by
  have aux : ∀ x : ℝ, 1 ≤ x → x * (x^(β-1) - (x+1)^(β-1)) ≤ x^(β-1) := by
    intro x hx
    have pos : 0 < x := by linarith
    have mono := Real.rpow_le_rpow pos.le (show x ≤ x+1 by linarith) hb.le
    rw [Real.rpow_sub_one pos.ne', Real.rpow_sub_one (by linarith : x+1 ≠ 0)]
    field_simp
    nlinarith [mul_le_mul_of_nonneg_right mono (sq_nonneg x), Real.rpow_pos_of_pos pos β]
  unfold weight tailWeight
  push_cast
  exact aux _ (by simp)

/-- The factor 1/2 is uniform down to h=1. It is the price of using
h/(h+1) rather than one in the concavity estimate. -/
theorem weight_lower {β : ℝ} (hb : 0 < β) (hb1 : β < 1) (i : ℕ) :
    (1-β)/2 * tailWeight β i ≤ ((i : ℝ)+1) * weight β i := by
  have aux : ∀ x : ℝ, 1 ≤ x →
      (1-β)/2 * x^(β-1) ≤ x * (x^(β-1) - (x+1)^(β-1)) := by
    intro x hx
    have pos : 0 < x := by linarith
    have pos' : 0 < x+1 := by linarith
    have e := increment (p := 1-β) (by linarith) (by linarith) pos.le
    rw [Real.rpow_sub_one pos'.ne'] at e
    rw [show β-1 = -(1-β) by ring, Real.rpow_neg pos.le, Real.rpow_neg pos'.le]
    have a := Real.rpow_pos_of_pos pos (1-β)
    have b := Real.rpow_pos_of_pos pos' (1-β)
    field_simp at e ⊢
    nlinarith [mul_le_mul_of_nonneg_left e pos.le,
      mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr (Real.rpow_le_rpow pos.le
        (show x ≤ x+1 by linarith) (by linarith : 0 ≤ 1-β)))]
  unfold weight tailWeight
  push_cast
  exact aux _ (by simp)

end Collatz.Triples
