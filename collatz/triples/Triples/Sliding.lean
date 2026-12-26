module

public import Triples.BandMarks

/-!
# Counting expensive intervals (Sections 4 and 7)

A nondecreasing cumulative count f gives interval expenses by
subtraction. Summing over starts cancels everything except the two
ends. We use this both for divisions and for measured triples.
-/

@[expose] public section
namespace Collatz.Triples
open Finset
open scoped Classical

/-- The right endpoint of each interval is itself an input. -/
theorem sliding {f : ℕ → ℕ} {N : ℕ}
    (mono : ∀ i j, i ≤ j → j ≤ N → f i ≤ f j) (r : ℕ) :
    ∑ i ∈ range (N-r), (f (i+r)-f i) ≤ r*f N := by
  by_cases le : r ≤ N
  · have eq := sum_range_add f r (N-r)
    rw [Nat.add_comm r (N-r),sum_range_add f (N-r) r] at eq
    have right : ∑ i ∈ range r, f (N-r+i) ≤ r*f N := by
      refine (sum_le_card_nsmul _ _ (f N) ?_).trans (by simp)
      intro i hi
      have := mem_range.mp hi
      exact mono _ _ (by omega) le_rfl
    have same : ∑ i ∈ range (N-r), f (i+r) = ∑ i ∈ range (N-r), f (r+i) :=
      sum_congr rfl fun i _ => by rw [Nat.add_comm]
    rw [sum_tsub_distrib _ (by
      intro i hi
      have := mem_range.mp hi
      exact mono _ _ (by omega) (by omega)),same]
    omega
  · simp [Nat.sub_eq_zero_of_le (by omega : N ≤ r)]

/-- Count a selected subset using a common lower bound on expense. -/
theorem expensive {f : ℕ → ℕ} {N r D : ℕ} {I : Finset ℕ}
    (mono : ∀ i j, i ≤ j → j ≤ N → f i ≤ f j) (sub : I ⊆ range (N-r))
    (large : ∀ i ∈ I, D ≤ f (i+r)-f i) : I.card*D ≤ r*f N := by
  rw [← smul_eq_mul,← sum_const]
  exact (sum_le_sum large).trans ((sum_le_sum_of_subset_of_nonneg sub
    (fun _ _ _ => Nat.zero_le _)).trans (sliding mono r))

/-- The same set of costly intervals excludes rows at either end.
The two margins in time contain at most 50 rows together. -/
theorem outside_bound {x s : ℕ → ℕ} {N : ℕ} (p : Diagram x s N) (D : ℕ) :
    ((range N).filter (fun i => ¬Inside s N D i)).card*D ≤ 50*D+50*s N := by
  let I := (range (N-25)).filter fun i => s i+D < s (i+25)
  have spent : I.card*D ≤ 25*s N := by
    refine expensive p.mono (filter_subset _ _) ?_
    intro i hi
    have := (mem_filter.mp hi).2
    omega
  let edge := range 25 ∪ Ico (N-25) N
  have edges : edge.card ≤ 50 := by
    apply (card_union_le _ _).trans
    rw [card_range,Nat.card_Ico]
    omega
  have sub : (range N).filter (fun i => ¬Inside s N D i) ⊆
      edge ∪ (I ∪ I.image (fun i => i+25)) := by
    intro i hi
    obtain ⟨mem,h⟩ := mem_filter.mp hi
    have lt := mem_range.mp mem
    by_cases start : i < 25
    · exact mem_union_left _ (mem_union_left _ (mem_range.mpr start))
    by_cases last : N ≤ i+25
    · exact mem_union_left _ (mem_union_right _ (mem_Ico.mpr ⟨by omega,lt⟩))
    apply mem_union_right
    by_cases future : s i+D < s (i+25)
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_range.mpr (by omega),future⟩)
    apply mem_union_right
    refine mem_image.mpr ⟨i-25,mem_filter.mpr ⟨mem_range.mpr (by omega),?_⟩,by omega⟩
    rw [Nat.sub_add_cancel (by omega : 25 ≤ i)]
    unfold Inside at h
    omega
  have h := (card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add edges ((card_union_le _ _).trans (Nat.add_le_add_left card_image_le _))))
  apply (Nat.mul_le_mul_right D h).trans
  rw [Nat.add_mul,Nat.add_mul]
  omega

end Collatz.Triples
