module

public import Triples.Sliding
import Mathlib.Tactic.Linarith

/-!
# Selecting one band for a whole path (Section 4)

The band endpoints can grow as quickly as necessary. The cost of
selecting one depends on their number alone. This order of choice
allows a band to have enough precision for a block far longer than
the number of possible small representatives at its lower end.
-/

@[expose] public section
noncomputable section
namespace Collatz.Triples
open Finset
open scoped Classical

/-- A row has a small representative at precision H. -/
def Good (x A H : ℕ) := ∃ z : ℤ, |z| ≤ 2^A ∧ Matches x z H

/-- Rows which have no such representative. -/
def exceptions (x : ℕ → ℕ) (N A H : ℕ) :=
  (range N).filter fun i => ¬ Good (x i) A H

/-- Separate bands by strict cut inequalities. Even at a shared
endpoint their charged sets are disjoint. -/
def band (P : Finset Position) (B : ℕ → ℕ) (j : ℕ) :=
  P.filter fun a => B j < a.2 ∧ a.2 < B (j+1)

/-- The chosen index is common to all rows. -/
theorem select_band {J : ℕ} (pos : 0 < J) (P : Finset Position)
    {B : ℕ → ℕ} (inc : StrictMono B) :
    ∃ j < J, J*(band P B j).card ≤ P.card := by
  have dis : (↑(range J) : Set ℕ).PairwiseDisjoint (band P B) := by
    intro i _ j _ ne
    apply disjoint_left.mpr
    intro a hi hj
    obtain ⟨il,iu⟩ := (mem_filter.mp hi).2
    obtain ⟨jl,ju⟩ := (mem_filter.mp hj).2
    rcases lt_or_gt_of_ne ne with h | h
    · have := inc.monotone (show i+1 ≤ j from h)
      omega
    · have := inc.monotone (show j+1 ≤ i from h)
      omega
  have sub : (range J).biUnion (band P B) ⊆ P := by
    intro a ha
    obtain ⟨j,_,mem⟩ := mem_biUnion.mp ha
    exact (mem_filter.mp mem).1
  obtain ⟨j,hj,hmin⟩ := (range J).exists_min_image (fun i => (band P B i).card)
    ⟨0,mem_range.mpr pos⟩
  have h := card_le_card sub
  rw [card_biUnion dis] at h
  refine ⟨j,mem_range.mp hj,?_⟩
  simpa using (sum_le_sum hmin).trans h

/-- On an interior row without a mark in the selected band, compress
the equal bits. Projection to row indices can only decrease the count. -/
theorem count_exceptions {x s B : ℕ → ℕ} {N K D j : ℕ}
    (inc : StrictMono B) (lo : D+40 ≤ B j) (hi : B (j+1)+D+30 ≤ K) :
    (exceptions x N (B j) (B (j+1))).card ≤
      ((range N).filter (fun i => ¬Inside s N D i)).card +
      (band (usable x s K N D) B j).card := by
  let P := band (usable x s K N D) B j
  let O := (range N).filter fun i => ¬Inside s N D i
  have sub : exceptions x N (B j) (B (j+1)) ⊆ O ∪ P.image Sigma.fst := by
    intro i h
    obtain ⟨it,bad⟩ := mem_filter.mp h
    by_cases ok : Inside s N D i
    · apply mem_union_right
      by_contra absent
      apply bad
      apply compress (inc (Nat.lt_succ_self j))
      intro k a b m
      change k < B (j+1) at b
      exact absent (mem_image.mpr ⟨⟨i,k⟩,mem_filter.mpr
        ⟨mem_sigma.mpr ⟨mem_filter.mpr ⟨it,ok⟩,mem_changes.mpr
          ⟨by dsimp; omega,by dsimp; omega,m⟩⟩,a,b⟩,rfl⟩)
    · exact mem_union_left _ (mem_filter.mpr ⟨it,ok⟩)
  exact (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add_left card_image_le _))

/-- Use E as the reciprocal error parameter. With at most two
triples and two divisions per row on average the two losses together
are at most 50 + 2N/E. The bound on K depends only on the bands. -/
theorem Diagram.choose_band {x s B : ℕ → ℕ} {N K E : ℕ} (p : Diagram x s N)
    (divisions : s N ≤ 2*N) (cheap : cost x K N ≤ 2*N)
    (pos : 0 < E) (inc : StrictMono B) (first : 100*E+40 ≤ B 0)
    (room : B (5406*E)+100*E+30 ≤ K) :
    ∃ j < 5406*E, E*(exceptions x N (B j) (B (j+1))).card ≤ 50*E+2*N := by
  let D := 100*E
  let P := usable x s K N D
  obtain ⟨j,hj,h⟩ := select_band (by omega : 0 < 5406*E) P inc
  have lower : D+40 ≤ B j := first.trans (inc.monotone (Nat.zero_le _))
  have upper : B (j+1)+D+30 ≤ K :=
    (Nat.add_le_add_right (Nat.add_le_add_right (inc.monotone (show j+1 ≤ 5406*E from hj)) _) _).trans room
  have marks := h.trans (p.usable_bound K D)
  have lost := outside_bound p D
  refine ⟨j,hj,?_⟩
  apply (Nat.mul_le_mul_left E (count_exceptions (x := x) (s := s) (N := N)
    inc lower upper)).trans
  unfold D P at *
  linarith

end Collatz.Triples
