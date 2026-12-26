module

public import Triples.Period
import Mathlib.Tactic.Linarith

/-!
# A uniform bound on the terminal period (Section 7)

Two visits to the same signed value are at least one period apart.
Thus a block of length p contains at most one visit to each small
value. We only need a fixed positive proportion of small states for
this estimate, regardless of the required accuracy for entry time.
-/

@[expose] public section
namespace Collatz.Triples
open Finset

/-- Count small visits by the pair consisting of the block number and
the state itself. The incomplete last block is included. -/
theorem Turn.packing {z : ℕ → ℤ} {u N i p A : ℕ} {I : Finset ℕ}
    (turn : Turn z u N i p)
    (small : ∀ t, u ≤ t → t < N → t ∉ I → |z t| ≤ 2^A) :
    N ≤ u+I.card+(N/p+1)*capacity A := by
  let J := Ico u N \ I
  let S := (range (N/p+1)) ×ˢ Icc (-(2:ℤ)^A) (2^A)
  let f := fun t => (t/p,z t)
  have diff : ∀ a b, u ≤ a → a < b → b < N → f a ≠ f b := by
    intro a b lo lt hi e
    have space := turn.spacing a b lo lt hi (congrArg Prod.snd e)
    have same : a/p = b/p := congrArg Prod.fst e
    have left := Nat.div_mul_le_self a p
    have right := Nat.lt_div_mul_add (a := b) turn.positive
    rw [← same] at right
    omega
  have cmp : J.card ≤ S.card := by
    apply card_le_card_of_injOn f
    · intro t h
      obtain ⟨mem,out⟩ := mem_sdiff.mp h
      obtain ⟨lo,hi⟩ := mem_Ico.mp mem
      exact mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right hi.le)),
        mem_Icc.mpr (abs_le.mp (small t lo hi out))⟩
    · intro a ha b hb eq
      obtain ⟨al,ah⟩ := mem_Ico.mp (mem_sdiff.mp ha).1
      obtain ⟨bl,bh⟩ := mem_Ico.mp (mem_sdiff.mp hb).1
      rcases lt_trichotomy a b with l | e | g
      · exact (diff a b al l bh eq).elim
      · exact e
      · exact (diff b a bl g ah eq.symm).elim
  have sub : Ico u N ⊆ J ∪ I := by
    intro t ht
    by_cases h : t ∈ I
    · exact mem_union_right _ h
    · exact mem_union_left _ (mem_sdiff.mpr ⟨ht,h⟩)
  have h := (card_le_card sub).trans (card_union_le _ _)
  rw [Nat.card_Ico] at h
  have eq : S.card = (N/p+1)*capacity A := by rw [card_product,card_range]; rfl
  omega

/-- If the suffix and the small visits are long enough, both the
period and one value on it lie in fixed finite sets. -/
theorem Turn.bounded {z : ℕ → ℤ} {u N i p A : ℕ} {I : Finset ℕ}
    (turn : Turn z u N i p) (early : 4*(i+p) ≤ N)
    (few : 4*I.card ≤ N) (size : 8*capacity A ≤ N)
    (small : ∀ t, u ≤ t → t < N → t ∉ I → |z t| ≤ 2^A) :
    p ≤ 4*capacity A ∧ ∃ t, i ≤ t ∧ t < N ∧ |z t| ≤ 2^A := by
  have st := turn.start
  have pos := turn.positive
  constructor
  · have cmp := turn.packing small
    by_contra! h
    have a := Nat.mul_le_mul_left (N/p) h.le
    linarith only [a,cmp,st,early,few,size,Nat.div_mul_le_self N p,pos]
  · by_contra! h
    have sub : Ico i N ⊆ I := by
      intro t ht
      obtain ⟨l,r⟩ := mem_Ico.mp ht
      exact by_contra fun e => (not_le.mpr (h t l r)) (small t (by omega) r e)
    have := card_le_card sub
    rw [Nat.card_Ico] at this
    omega

end Collatz.Triples
