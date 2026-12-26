module

public import Triples.Weights
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Three estimates for a single occurrence (Section 5)

An occurrence of age j counts as old for tests 1 through j and as
young for every subsequent test. Its width g counts as short only
above the real threshold g/δ. We sum these predicates separately so
that the finite upper cutoff on ages can be chosen row by row.
-/

@[expose] public section
noncomputable section
namespace Collatz.Triples
open Finset

/-- Weight received by the old runs in test i+1. -/
def award (β : ℝ) (i : ℕ) := ((i : ℝ)+1) * weight β i

/-- The sum over all tests up to n controls the loss for a missing
neighbor at the edge of the strip. -/
theorem awards_upper {β : ℝ} (hb : 0 < β) (hb1 : β ≤ 1) (n : ℕ) :
    β * (∑ i ∈ range n, award β i) ≤ (n : ℝ)^β :=
  (mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => weight_upper hb i) hb.le).trans
    (sum_tail hb hb1 n)

/-- An occurrence gets at least a constant times its age to power β.
For zero age the right side is the empty sum. -/
theorem awards_lower {β : ℝ} (hb : 0 < β) (hb1 : β < 1) (j : ℕ) :
    (1-β)/2 * (j : ℝ)^β ≤ ∑ i ∈ range j, award β i := by
  by_cases zero : j = 0
  · simp [zero, Real.zero_rpow hb.ne']
  have pos : (0 : ℝ) < j := by positivity
  calc
    _ = ∑ _i ∈ range j, (1-β)/2 * (j : ℝ)^(β-1) := by
      rw [sum_const, card_range, nsmul_eq_mul, Real.rpow_sub_one pos.ne']
      field_simp
    _ ≤ _ := by
      refine sum_le_sum fun i hi => le_trans ?_ (weight_lower hb hb1 i)
      apply mul_le_mul_of_nonneg_left _ (by linarith)
      exact Real.rpow_le_rpow_of_nonpos (by positivity)
        (by exact_mod_cast (show i + 1 ≤ j from mem_range.mp hi)) (by linarith)

/-- A finite tail beginning just above a real cutoff. The assumption
on the selected indices is one-sided, so further exclusions are free. -/
theorem weight_tail {β : ℝ} (hb : β ≤ 1) (n j : ℕ)
    (test : ℕ → Prop) [DecidablePred test] (start : ∀ i, test i → j ≤ i) :
    (∑ i ∈ range n, if test i then weight β i else 0) ≤ tailWeight β j := by
  by_cases le : j ≤ n
  · rw [← sum_range_add_sum_Ico _ le, sum_ite_of_false
      (fun i hi h => (Nat.not_le_of_lt (mem_range.mp hi)) (start i h)), sum_const_zero, zero_add]
    calc
      _ ≤ ∑ i ∈ Ico j n, weight β i := by
        refine sum_le_sum fun i _ => ?_
        split
        · exact le_rfl
        · exact weight_nonneg hb _
      _ = tailWeight β j - tailWeight β n := by
        have a := sum_range_add_sum_Ico (weight β) le
        unfold weight at a ⊢
        rw [sum_range_sub', sum_range_sub'] at a
        linarith
      _ ≤ _ := sub_le_self _ (by unfold tailWeight; positivity)
  · rw [sum_ite_of_false (fun i hi h => by have := start i h; simp at hi; omega),
      sum_const_zero]
    unfold tailWeight
    positivity

/-- Short occurrences cost at most δ^(1−β) times the β-power of
their width. The strict comparison is needed at an integer cutoff. -/
theorem short_weight {β δ : ℝ} (hb : 0 < β) (hb1 : β < 1) (hd : 0 < δ)
    (n g : ℕ) :
    (∑ i ∈ range n, if (g : ℝ) < δ * ((i : ℝ)+1) then weight β i else 0) * g ≤
      δ^(1-β) * (g : ℝ)^β := by
  by_cases zero : g = 0
  · simp [zero, Real.zero_rpow hb.ne']
  have pos : (0 : ℝ) < g := by positivity
  let j := ⌊(g : ℝ)/δ⌋₊
  have cmp : (g : ℝ)/δ < (j : ℝ)+1 := Nat.lt_floor_add_one _
  have start (i : ℕ) (h : (g : ℝ) < δ * ((i : ℝ)+1)) : j ≤ i := by
    have e : j < i+1 := (Nat.floor_lt (by positivity : 0 ≤ (g : ℝ)/δ)).mpr
      (by push_cast; rw [div_lt_iff₀ hd]; rwa [mul_comm])
    omega
  calc
    _ ≤ tailWeight β j * g :=
      mul_le_mul_of_nonneg_right (weight_tail hb1.le n j _ start) pos.le
    _ ≤ ((g : ℝ)/δ)^(β-1) * g := mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_nonpos (by positivity) cmp.le (by linarith)) pos.le
    _ = _ := by
      rw [Real.div_rpow pos.le hd.le, show 1-β = -(β-1) by ring, Real.rpow_neg hd.le,
        Real.rpow_sub_one pos.ne']
      field_simp

end Collatz.Triples
