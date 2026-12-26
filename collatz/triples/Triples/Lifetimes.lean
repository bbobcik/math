module

public import Triples.WeightedRows
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# From individual ages to the lifetime of a run (Section 5)

A chain with n occurrences visits the ages 0 through n−1. Its summed
age moment controls n^(1+β), at the price of an additive constant per
chain. The expense of the same chain depends on its final width as well.
All bounds below are for finite sums.
-/

@[expose] public section
noncomputable section
namespace Collatz.Triples
open Finset

/-- A lifetime's contribution to the moment of order 1+β. Writing the
extra factor explicitly also makes the zero-length convention transparent. -/
def mass (β : ℝ) (n : ℕ) : ℝ := (n : ℝ)^β * n

/-- Each positive age j ≤ n contributes at least j times n^(β−1).
Summing this linear minorant accounts for the missing initial age. -/
theorem lifetime_lower {β : ℝ} (hb : 0 < β) (hb1 : β ≤ 1) (n : ℕ) :
    mass β n ≤ 2 * (∑ i ∈ range n, (i : ℝ)^β) + n := by
  by_cases zero : n = 0
  · simp [zero, mass]
  have pos : (0 : ℝ) < n := by positivity
  have e : (∑ i ∈ range n, (i : ℝ)) * 2 = (n : ℝ) * (n - 1 : ℝ) := by
    have big : 1 ≤ n := by omega
    have cast := congrArg (fun x : ℕ => (x : ℝ)) (sum_range_id_mul_two n)
    simpa [Nat.cast_sub big] using cast
  have minor : ∑ i ∈ range n, (i : ℝ) * (n : ℝ)^(β-1) ≤
      ∑ i ∈ range n, (i : ℝ)^β := by
    refine sum_le_sum fun i hi => ?_
    by_cases z : i = 0
    · simp [z, Real.zero_rpow hb.ne']
    have ip : (0 : ℝ) < i := by positivity
    have le : (i : ℝ) ≤ n := by exact_mod_cast (mem_range.mp hi).le
    apply (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos ip le
      (sub_nonpos.mpr hb1)) ip.le).trans
    rw [Real.rpow_sub_one ip.ne']
    exact le_of_eq (by field_simp)
  rw [← sum_mul, Real.rpow_sub_one pos.ne'] at minor
  have small : (n : ℝ)^β ≤ n := by
    simpa using Real.rpow_le_rpow_of_exponent_le
      (by exact_mod_cast (show 1 ≤ n by omega) : (1 : ℝ) ≤ n) hb1
  unfold mass
  have key : 2 * ((∑ i ∈ range n, (i : ℝ)) * ((n : ℝ)^β / n)) =
      (n : ℝ)^β * (n-1 : ℝ) := by
    field_simp
    linear_combination e
  linarith

/-- Bound every width by three times the larger of the lifetime and
the final width. Using this common majorant leaves just one tail sum. -/
theorem lifetime_expense {β ε δ : ℝ} (hb : 0 < β) (hb1 : β ≤ 1)
    (he : 0 < ε) (hd : 0 < δ) (n g : ℕ) (w : ℕ → ℕ)
    (sizes : ∀ i < n, w i ≤ g + 2*n) :
    (∑ i ∈ range n, expense β ε δ ⟨w i, i⟩) ≤
      3 * (δ^(1-β) + ε / β) * (mass β n + mass β g) := by
  let m := max n g
  have nm : n ≤ m := le_max_left _ _
  have gm : g ≤ m := le_max_right _ _
  have nr : (n : ℝ) ≤ m := by exact_mod_cast nm
  have mp : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have np := Real.rpow_le_rpow (Nat.cast_nonneg _) nr hb.le
  have factor : (3 : ℝ)^β ≤ 3 := by
    simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 3) hb1
  have point (i : ℕ) (hi : i ∈ range n) :
      expense β ε δ ⟨w i, i⟩ ≤ δ^(1-β) * (3 * (m : ℝ)^β) +
        ε * (tailWeight β i * (3*m)) := by
    have bound : (w i : ℝ) ≤ 3*m := by
      exact_mod_cast (show w i ≤ 3*m by have := sizes i (mem_range.mp hi); omega)
    have power := Real.rpow_le_rpow (Nat.cast_nonneg _) bound hb.le
    rw [Real.mul_rpow (by norm_num) mp] at power
    exact add_le_add (mul_le_mul_of_nonneg_left
      (power.trans (mul_le_mul_of_nonneg_right factor (by positivity))) (by positivity))
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left bound
        (by unfold tailWeight; positivity)) he.le)
  have tail : ∑ i ∈ range n, tailWeight β i ≤ (m : ℝ)^β / β := by
    rw [le_div_iff₀ hb, mul_comm]
    exact (sum_tail hb hb1 n).trans np
  have either : mass β m ≤ mass β n + mass β g := by
    rcases max_choice n g with h | h <;> unfold m <;> rw [h] <;> unfold mass <;>
      first | exact le_add_of_nonneg_right (by positivity) | exact le_add_of_nonneg_left (by positivity)
  apply (sum_le_sum point).trans
  rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul, ← mul_sum, ← sum_mul]
  apply le_trans (add_le_add (mul_le_mul_of_nonneg_right nr (by positivity))
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right tail (by positivity)) he.le))
  apply le_trans _ (mul_le_mul_of_nonneg_left either (by positivity :
    (0 : ℝ) ≤ 3 * (δ^(1-β) + ε / β)))
  unfold mass
  exact le_of_eq (by ring)

end Collatz.Triples
