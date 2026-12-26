module

public import Triples.Witness

/-!
# Counting witnesses with multiplicity (Section 6)

Encode a triple by the row and its highest bit. To recover the
original mark one also needs the row and column offsets. There are
at most 51 times 53 choices for these. This counts overlapping
triples separately and never charges the endpoint.
-/

@[expose] public section
noncomputable section
namespace Collatz.Triples
open Finset
open scoped Classical

/-- Two natural coordinates, with the second allowed to range over a
different set in each row. -/
abbrev Position := Σ _ : ℕ, ℕ

/-- The upper bit convention matches the recursion in copies. -/
def hits (z K : ℕ) := (range K).filter (fun k => 2 ≤ k ∧ hit z (k-2) = true)

/-- Counting starting positions retains overlapping occurrences because each start is
a separate element. -/
theorem hits_card (z K : ℕ) : (hits z K).card = copies z K := by
  induction K with
  | zero => simp [hits,copies]
  | succ k ih =>
    rw [hits,card_filter,sum_range_succ,copies,← ih,hits,card_filter]

/-- Every measured triple on exactly the charged rows. -/
def triples (x : ℕ → ℕ) (K T : ℕ) : Finset Position :=
  (range T).sigma (fun i => hits (x i) K)

/-- Count pairs of a row and a starting position by their row fibers to recover the
total cost. -/
theorem triples_card (x : ℕ → ℕ) (K T : ℕ) :
    (triples x K T).card = cost x K T := by
  simp only [triples,card_sigma,hits_card]
  induction T with
  | zero => simp [cost]
  | succ t ih => rw [sum_range_succ,cost,ih]

/-- Retain only rows with room on both sides and columns where the
approximation error is small relative to the tested bit. -/
def centres (y : ℕ → ℤ) (m : ℕ) : Finset Position :=
  (Icc 25 m).sigma (fun i => changes (y i) 11 (6*m))

/-- The position h is a measured triple and u and v are its offsets
from the marked position a, shifted to be nonnegative. -/
def Covers (s B : ℕ → ℕ) (a h : Position) (u v : ℕ) : Prop :=
  a.1+25 = h.1+u ∧ B a.1+a.2+25 = s h.1+h.2+v

/-- The column of the highest bit of a witness is c+9 in aligned
coordinates. Its offset ranges from −27 through 25. -/
private theorem locate {x s : ℕ → ℕ} {m B K : ℕ} {y : ℕ → ℤ}
    (p : Diagram x s (2*m)) (big : 26 ≤ m) (bottom : s (2*m)+26 ≤ B)
    (top : B+6*m+26 ≤ K)
    (approx : ∀ i ≤ 2*m, Approx (scaled x s i) (y i) B)
    (a : Position) (ha : a ∈ centres y m) :
    ∃ h ∈ triples x K (2*m), ∃ u < 51, ∃ v < 53, Covers s (fun _ => B) a h u v := by
  obtain ⟨it,jm⟩ := mem_sigma.mp ha
  obtain ⟨early,stop⟩ := mem_Icc.mp it
  obtain ⟨high,up,mark⟩ := mem_changes.mp jm
  obtain ⟨t,c,lo,hi,l,r,bad⟩ := p.witness early (by omega) bottom high
    (approx a.1 (by omega)) mark
  have st := p.mono t (2*m) (by omega) le_rfl
  have room : s t ≤ c := by omega
  have localHit : hit (x t) (c-s t+7) = true := by
    apply (cell_hit _ _).mp
    unfold cell at *
    rwa [unalign x s t c room] at bad
  refine ⟨⟨t,c-s t+9⟩,mem_sigma.mpr ⟨mem_range.mpr (by dsimp; omega),?_⟩,
    a.1+25-t,by omega,B+a.2+25-(c+9),by omega,?_⟩
  · exact mem_filter.mpr ⟨mem_range.mpr (by dsimp; omega),by dsimp; omega,localHit⟩
  · unfold Covers
    dsimp
    omega

/-- Encode a choice of one witness together with the two offsets.
This is injective even when many marks choose the same triple. -/
theorem cover_bound {x s B : ℕ → ℕ} {K T : ℕ} {positions : Finset Position}
    (loc : ∀ a ∈ positions, ∃ h ∈ triples x K T, ∃ u < 51, ∃ v < 53, Covers s B a h u v) :
    positions.card ≤ cost x K T * (51*53) := by
  have existsCode : ∀ a ∈ positions,
      ∃ z ∈ triples x K T ×ˢ (range 51 ×ˢ range 53), Covers s B a z.1 z.2.1 z.2.2 := by
    intro a ha
    obtain ⟨h,hh,u,hu,v,hv,e⟩ := loc a ha
    refine ⟨(h,u,v),?_,e⟩
    simp only [mem_product,mem_range]
    exact ⟨hh,hu,hv⟩
  choose! f hf eq using existsCode
  rw [← triples_card,← card_range 51,← card_range 53,← card_product,← card_product]
  apply card_le_card_of_injOn f (fun a ha => hf a ha)
  intro a ha b hb e
  have u := eq a ha
  rw [e] at u
  have v := eq b hb
  unfold Covers at u v
  have time : a.1 = b.1 := by omega
  rw [time] at u
  exact Sigma.ext time (heq_of_eq (by omega))

/-- The pure trajectory uses a constant alignment at every row. -/
theorem multiplicity {x s : ℕ → ℕ} {m B K : ℕ} {y : ℕ → ℤ}
    (p : Diagram x s (2*m)) (big : 26 ≤ m) (bottom : s (2*m)+26 ≤ B)
    (top : B+6*m+26 ≤ K)
    (approx : ∀ i ≤ 2*m, Approx (scaled x s i) (y i) B) :
    (centres y m).card ≤ cost x K (2*m) * (51*53) := by
  exact cover_bound (locate p big bottom top approx)

end Collatz.Triples
