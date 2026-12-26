module

public import Triples.Bands

/-!
# Repeated small representatives and the mixed inequality (Section 4)

The deficit after i operations is 25i minus the accumulated weight,
where a triple has weight 3 and an extra division has weight 36.
It increases by at most 25 per row. A return to a signed state in
the same time block cannot increase the deficit if the intervening
turn satisfies the cycle inequality. We need pay for each label only
once. This argument also handles partial turns at either boundary.
-/

@[expose] public section
noncomputable section
namespace Collatz.Triples
open Finset
open scoped Classical

/-- No label permits a higher deficit at a later occurrence.
Count the labels of inputs only. The endpoint needs no label. -/
theorem label_bound {α : Type} [DecidableEq α] (f : ℕ → α) (d : ℕ → ℤ)
    (N : ℕ) (start : d 0 = 0) (rise : ∀ i < N, d (i+1) ≤ d i+25)
    (repeat_le : ∀ i j, i < j → j < N → f i = f j → d j ≤ d i) :
    d N ≤ 25*((range N).image f).card := by
  suffices h : ∀ n ≤ N, d n ≤ 25*((range n).image f).card from h N le_rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro le
    cases n with
    | zero => simp [start]
    | succ k =>
      have step := rise k le
      rw [range_add_one,image_insert]
      by_cases seen : f k ∈ (range k).image f
      · obtain ⟨i,hi,e⟩ := mem_image.mp seen
        have lt := mem_range.mp hi
        -- Use the first occurrence, since its label was new there.
        have ex : ∃ j, f j = f k := ⟨i,e⟩
        let j := Nat.find ex
        have ji : j ≤ i := Nat.find_min' ex e
        have eq : f j = f k := Nat.find_spec ex
        have first := repeat_le j k (by omega) le eq
        have low := ih j (by omega) (by omega)
        have fresh : f k ∉ (range j).image f := by
          intro h
          obtain ⟨l,hl,el⟩ := mem_image.mp h
          exact Nat.find_min ex (mem_range.mp hl) el
        have sub := card_le_card (insert_subset_insert (f k)
          (image_subset_image (f := f) (range_mono (show j ≤ k by omega))))
        rw [card_insert_of_notMem fresh] at sub
        omega
      · rw [card_insert_of_notMem seen]
        have := ih k (by omega) (by omega)
        omega

/-- A representative is chosen once for each good input value.
The dummy value on other inputs is never used for a comparison. -/
def representative (x A H : ℕ) : ℤ :=
  if h : Good x A H then Classical.choose h else 0

/-- Recover both bounds on the chosen witness. Its size controls the number of labels
and its congruence identifies the row at precision H. -/
theorem Good.spec {x A H : ℕ} (h : Good x A H) :
    |representative x A H| ≤ 2^A ∧ Matches x (representative x A H) H := by
  rw [representative,dite_eq_left h]
  exact Classical.choose_spec h

/-- Label a good row by block number and representative. A bad row
has a private label, so no return condition is imposed there. -/
def label (x : ℕ → ℕ) (A H L i : ℕ) : (ℕ × ℤ) ⊕ ℕ :=
  if Good (x i) A H then .inl (i/L, representative (x i) A H) else .inr i

/-- An upper bound for the number of short signed integers. -/
def capacity (A : ℕ) := (Icc (-(2:ℤ)^A) (2^A)).card

/-- Count labels separately in each block, allowing one final incomplete block and a
separate allowance for exceptional rows. -/
theorem labels_card (x : ℕ → ℕ) (A H L N : ℕ) :
    ((range N).image (label x A H L)).card ≤
    (N/L+1)*capacity A + (exceptions x N A H).card := by
  let S := (range (N/L+1)) ×ˢ Icc (-(2:ℤ)^A) (2^A)
  have sub : (range N).image (label x A H L) ⊆
      S.image Sum.inl ∪ (exceptions x N A H).image Sum.inr := by
    intro l hl
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hl
    by_cases h : Good (x i) A H
    · rw [label,ite_eq_left h]
      exact mem_union_left _ (mem_image_of_mem _ (mem_product.mpr
        ⟨mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (mem_range.mp hi).le)),
          mem_Icc.mpr (abs_le.mp h.spec.1)⟩))
    · rw [label,ite_eq_right h]
      exact mem_union_right _ (mem_image_of_mem _ (mem_filter.mpr ⟨hi,h⟩))
  apply (card_le_card sub).trans
  apply (card_union_le _ _).trans
  have eq : S.card = (N/L+1)*capacity A := by rw [card_product,card_range]; rfl
  rw [← eq]
  exact Nat.add_le_add card_image_le card_image_le

end Collatz.Triples
