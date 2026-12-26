module

public import Triples.Multiplicity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# An interior change forces many measured triples (Section 6)

Apply the pure estimate at the aligned terminal cut. Remove the first
25 rows and the first ten columns before assigning witnesses. These
losses are linear, whereas the lower bound is superlinear. All bounds
on the initial and final columns refer to the unscaled odd inputs.
-/

@[expose] public section
noncomputable section
namespace Collatz.Triples
open Finset
open scoped Classical

/-- Only ten low columns are lost in a retained row. -/
private theorem remove_low (z : ℤ) (m : ℕ) :
    (changes z 1 (6*m)).card ≤ 10 + (changes z 11 (6*m)).card := by
  have sub : changes z 1 (6*m) ⊆ Icc 1 10 ∪ changes z 11 (6*m) := by
    intro j h
    obtain ⟨le,hi,mark⟩ := mem_changes.mp h
    by_cases small : j ≤ 10
    · exact mem_union_left _ (mem_Icc.mpr ⟨le,small⟩)
    · exact mem_union_right _ (mem_changes.mpr ⟨by omega,hi,mark⟩)
  apply (card_le_card sub).trans
  simpa [Nat.card_Icc] using card_union_le (Icc 1 10) (changes z 11 (6*m))

/-- The excluded initial rows contain at most 6m changes apiece. -/
theorem margins (y : ℕ → ℤ) (m : ℕ) (size : 26 ≤ m) :
    census y 1 (6*m) (m+1) ≤ 160*m + (centres y m).card := by
  let f := fun i => (changes (y i) 1 (6*m)).card
  -- Before row 25 we may lose every cut. This costs only a constant times m and will
  -- be absorbed in the interior count.
  have first : ∑ i ∈ range 25, f i ≤ 25*(6*m) := by
    apply le_trans (sum_le_card_nsmul _ _ (6*m) ?_) (by simp)
    intro i _
    unfold f changes
    simpa [Nat.card_Icc] using card_filter_le (Icc 1 (6*m)) (Mark (y i))
  have rest : ∑ i ∈ Icc 25 m, f i ≤ (Icc 25 m).card*10 + (centres y m).card := by
    have h := sum_le_sum (s := Icc 25 m) (fun i _ => remove_low (y i) m)
    simpa [centres,card_sigma,sum_add_distrib,f] using h
  have split : range (m+1) = range 25 ∪ Icc 25 m := by
    ext i
    simp only [mem_range,mem_union,mem_Icc]
    omega
  have dis : Disjoint (range 25) (Icc 25 m) := by
    exact disjoint_left.mpr fun i a b =>
      (not_lt.mpr (mem_Icc.mp b).1) (mem_range.mp a)
  change ∑ i ∈ range (m+1), f i ≤ _
  rw [split,sum_union dis]
  rw [Nat.card_Icc] at rest
  omega

/-- Choose a uniform onset for absorbing the discarded boundary.
No effective bound on the earlier arithmetic constant is assumed. -/
private theorem absorb {β c : ℝ} (hb : 0 < β) (hc : 0 < c) :
    ∃ M : ℕ, ∀ m : ℕ, M ≤ m → 160*(m : ℝ) ≤ c/2 * mass β m := by
  obtain ⟨M,lt⟩ := exists_nat_gt ((320/c)^(β⁻¹))
  refine ⟨M,fun m h => ?_⟩
  have big := Real.rpow_le_rpow (by positivity)
    (lt.le.trans (Nat.cast_le.mpr h)) hb.le
  rw [Real.rpow_inv_rpow (by positivity) hb.ne',div_le_iff₀ hc] at big
  unfold mass
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)

/-- Main local transfer theorem. The endpoint supplies the mark but
does not contribute to the cost. The division count is relative to
the beginning of this block. -/
theorem window_count {β : ℝ} (hb : 0 < β) (hb1 : β < 1) :
    ∃ (M : ℕ) (c : ℝ), 0 < c ∧ ∀ (m K i : ℕ) (x s : ℕ → ℕ),
      M ≤ m → Diagram x s (2*m) → s 0 = 0 →
      5*m ≤ i → i+3*m+s (2*m) ≤ K → Mark (805*(x (2*m) : ℤ)) i →
      c * mass β m ≤ (cost x K (2*m) : ℝ) := by
  obtain ⟨M,c,hc,count⟩ := interior_count hb hb1
  obtain ⟨L,large⟩ := absorb hb hc
  refine ⟨max 26 (max L M),c/2/(51*53),by positivity,?_⟩
  intro m K i x s big p _ low high mark
  -- Position the final marked cut at column 4m. This leaves space on both sides in
  -- the auxiliary strip.
  let B := s (2*m)+i-4*m
  obtain ⟨y,last,steps,approx⟩ := p.approximate (B := B) (by unfold B; omega)
  have endMark : Mark (y (2*m)) (4*m) := by
    rw [last,shift_mark _ _ (by omega : 0 < 4*m),
      show B+4*m = s (2*m)+i by unfold B; omega,← shift_mark _ _ mark.1]
    have eq : scaled x s (2*m) = 2^(s (2*m))*(805*(x (2*m) : ℤ)) := by
      unfold scaled aligned
      push_cast
      ring
    rw [eq,upper,mul_comm,Int.mul_ediv_cancel _ (by positivity)]
    exact mark
  -- Count in the auxiliary rows first. Deduct the boundary loss before translating
  -- the surviving cuts into observed hits.
  have bound := count m y (by omega) steps endMark
  have lost := large m (by omega)
  have total := (margins y m (by omega)).trans (Nat.add_le_add_left
    (multiplicity (K := K) p (by omega) (by unfold B; omega) (by unfold B; omega) approx) _)
  have cast : (census y 1 (6*m) (m+1) : ℝ) ≤
      160*m+(cost x K (2*m) : ℝ)*(51*53) := by exact_mod_cast total
  rw [div_mul_eq_mul_div,div_le_iff₀ (by norm_num : (0 : ℝ) < 51*53)]
  linarith

end Collatz.Triples
