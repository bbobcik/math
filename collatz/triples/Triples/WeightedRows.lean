module

public import Triples.Rows
public import Triples.WeightSums
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The age moment of a row (Section 5)

Sum the disjoint-interval estimate over all positive ages up to n.
The short-run and young-run charges are summed per occurrence. Small
thresholds for which the Diophantine estimate is unavailable cost a
constant per occurrence. The unmatched old run costs only n^β/β for
the entire row, independent of the number of occurrences.
-/

@[expose] public section
noncomputable section
namespace Collatz.Triples
open Finset

/-- Left side of the age estimate, accumulated through test n. -/
def earned (β : ℝ) (n : ℕ) (rs : List Run) : ℝ :=
  ∑ i ∈ range n, award β i * countOld (i+1) rs

/-- The β-moment of the ages is the lower bound we need. -/
def moment (β : ℝ) (rs : List Run) : ℝ :=
  (rs.map fun r => (r.age : ℝ)^β).sum

/-- The weighted contributions up to age n control the age moment. The exponent
between zero and one makes earlier weights at least as large as the final weight. -/
theorem earned_lower {β : ℝ} (hb : 0 < β) (hb1 : β < 1)
    {n : ℕ} {rs : List Run} (ages : ∀ r ∈ rs, r.age ≤ n) :
    (1-β)/2 * moment β rs ≤ earned β n rs := by
  induction rs with
  | nil => simp [moment, earned, countOld]
  | cons r rs ih =>
    have le := ages r (by simp)
    have tail := ih (fun s hs => ages s (by simp [hs]))
    have eq : earned β n (r :: rs) = (∑ i ∈ range r.age, award β i) + earned β n rs := by
      unfold earned
      have aux : ∀ i, award β i * countOld (i+1) (r :: rs) =
          (if i < r.age then award β i else 0) + award β i * countOld (i+1) rs := by
        intro i
        by_cases e : i+1 ≤ r.age
        · simp [countOld, show i < r.age from e]; ring
        · simp [countOld, show ¬i < r.age from e]
      simp_rw [aux]
      rw [sum_add_distrib, ← sum_range_add_sum_Ico _ le,
        sum_ite_of_true (fun i hi => mem_range.mp hi),
        sum_ite_of_false (fun i hi => Nat.not_lt_of_ge (mem_Ico.mp hi).1), sum_const_zero,
        add_zero]
    rw [eq, show moment β (r :: rs) = (r.age : ℝ)^β + moment β rs by simp [moment], mul_add]
    exact add_le_add (awards_lower hb hb1 _) tail

/-- Charge for a single occurrence, summed over all test ages. -/
def expense (β ε δ : ℝ) (r : Run) : ℝ :=
  δ^(1-β) * (r.width : ℝ)^β + ε * (tailWeight β r.age * r.width)

/-- The right side splits because the same run may be both short and
young. There is no disjointness assumption between these two tests. -/
theorem charges_upper {β ε δ : ℝ} (hb : 0 < β) (hb1 : β < 1)
    (he : 0 < ε) (hd : 0 < δ) (n : ℕ) (rs : List Run) :
    (∑ i ∈ range n, weight β i * charge ε δ (i+1) rs) ≤
      (rs.map (expense β ε δ)).sum := by
  induction rs with
  | nil => simp [charge, short, width]
  | cons r rs ih =>
    have eq (i : ℕ) :
        weight β i * charge ε δ (i+1) (r :: rs) =
        ((if (r.width : ℝ) < δ * ((i : ℝ)+1) then weight β i else 0) * r.width +
        ε * ((if r.age ≤ i then weight β i else 0) * r.width)) +
          weight β i * charge ε δ (i+1) rs := by
      by_cases y : r.age < i+1 <;> by_cases s : (r.width : ℝ) < δ * ((i : ℝ)+1) <;>
        simp [charge, short, width, s, Nat.lt_succ_iff.mp,
          show (r.age ≤ i) = (r.age < i+1) by simp, y] <;> ring
    simp_rw [eq]
    rw [sum_add_distrib, sum_add_distrib, ← sum_mul, ← mul_sum, ← sum_mul,
      List.map_cons, List.sum_cons]
    refine add_le_add (add_le_add (short_weight hb hb1 hd n r.width) ?_) ih
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (weight_tail hb1.le n r.age _ (fun _ h => h)) (Nat.cast_nonneg _)) he.le

/-- Uniform age estimate, including thresholds too small for the
Subspace Theorem argument. Their weights sum to at most one. -/
private theorem weighted_aux {β ε δ : ℝ} (hb : 0 < β) (hb1 : β < 1)
    (he : 0 < ε) (hd : 0 < δ) :
    ∃ H : ℕ, ∀ (x : ℕ → ℤ) (t b n : ℕ) (rs : List Run), Row x t b rs →
      (∀ r ∈ rs, r.age ≤ n) → ∀ loss : ℝ, 0 ≤ loss →
      (1 ≤ loss ∨ upper (x t) (b + width rs) = 0) →
      (1-β)/2 * moment β rs ≤
        (rs.map (expense β ε δ)).sum + (n : ℝ)^β / β * loss + H * (rs.length : ℝ) := by
  obtain ⟨H, gap⟩ := row_age he hd
  refine ⟨H, ?_⟩
  intro x t b n rs row ages loss hl top
  have point (i : ℕ) :
      award β i * countOld (i+1) rs ≤ weight β i * charge ε δ (i+1) rs +
        award β i * loss + weight β i * (H * (rs.length : ℝ)) := by
    have coarse : ((i+1 : ℕ) : ℝ) * countOld (i+1) rs ≤
        charge ε δ (i+1) rs + ((i+1 : ℕ) : ℝ) * loss + H * (rs.length : ℝ) := by
      by_cases good : H ≤ i+1
      · exact (gap _ good x t b rs row loss hl top).trans (le_add_of_nonneg_right (by positivity))
      have few : countOld (i+1) rs ≤ rs.length := List.length_filter_le _ _
      have bound : (i+1)*countOld (i+1) rs ≤ H * rs.length :=
        Nat.mul_le_mul (by omega) few
      apply le_trans _ (le_add_of_nonneg_left (by unfold charge; positivity))
      exact_mod_cast bound
    push_cast at coarse
    unfold award
    linarith only [mul_le_mul_of_nonneg_left coarse (weight_nonneg hb1.le i)]
  -- The total weight is bounded independently of the row length. Thus the fixed loss
  -- in the age estimate is paid just once.
  have total : ∑ i ∈ range n, weight β i ≤ 1 := by
    unfold weight
    rw [sum_range_sub']
    have first : tailWeight β 0 = 1 := by simp [tailWeight]
    rw [first]
    exact sub_le_self _ (by unfold tailWeight; positivity)
  have last : ∑ i ∈ range n, award β i ≤ (n : ℝ)^β / β := by
    rw [le_div_iff₀ hb, mul_comm]
    exact awards_upper hb hb1.le n
  apply (earned_lower hb hb1 ages).trans
  apply (sum_le_sum (s := range n) (fun i _ => point i)).trans
  rw [sum_add_distrib, sum_add_distrib, ← sum_mul, ← sum_mul]
  exact add_le_add (add_le_add (charges_upper hb hb1 he hd n rs)
    (mul_le_mul_of_nonneg_right last hl))
    (mul_le_of_le_one_left (by positivity) total)

/-- The parameter n is needed only for a row cut off above. For a
complete leading word, the final gap pays for the last old run at
every threshold. In that case the error can be taken to be zero. -/
theorem weighted_row {β ε δ : ℝ} (hb : 0 < β) (hb1 : β < 1)
    (he : 0 < ε) (hd : 0 < δ) :
    ∃ H : ℕ, ∀ (x : ℕ → ℤ) (t b n : ℕ) (rs : List Run), Row x t b rs →
      ((∀ r ∈ rs, r.age ≤ n) ∨ upper (x t) (b + width rs) = 0) →
      (1-β)/2 * moment β rs ≤
        (rs.map (expense β ε δ)).sum + (n : ℝ)^β / β + H * (rs.length : ℝ) := by
  obtain ⟨H, aux⟩ := weighted_aux hb hb1 he hd
  refine ⟨H, ?_⟩
  intro x t b n rs row test
  rcases test with ages | clean
  · simpa using aux x t b n rs row ages 1 zero_le_one (Or.inl le_rfl)
  classical
  let m := rs.toFinset.image Run.age
  have large : ∀ r ∈ rs, r.age ≤ m.sup id := by
    intro r hr
    exact Finset.le_sup (f := id) (show r.age ∈ m from
      Finset.mem_image.mpr ⟨r, List.mem_toFinset.mpr hr, rfl⟩)
  have e := aux x t b _ rs row large 0 le_rfl (Or.inr clean)
  rw [mul_zero, add_zero] at e
  exact e.trans (add_le_add (le_add_of_nonneg_right (by positivity)) le_rfl)

end Collatz.Triples
