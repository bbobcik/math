module

public import Triples.Fill
public import Triples.StripCount

/-!
# One sweep of a binary row (Section 5)

The observed strip has fixed bounds lo and hi. Its actual extreme
marks can move from one row to another. At both ends discard only
unmarked margins. The caller supplies a lower bound on the width
between the extreme marks. This formulation also covers one mark.
-/

@[expose] public section
noncomputable section
namespace Collatz.Triples
open Finset
open scoped Classical

/-- All changes in a closed interval of cuts. -/
def changes (y : ℤ) (lo hi : ℕ) := (Icc lo hi).filter (Mark y)

/-- A marked cut at either endpoint belongs to the sweep. Unmarked margins contribute nothing. -/
theorem mem_changes {y : ℤ} {lo hi i : ℕ} :
    i ∈ changes y lo hi ↔ lo ≤ i ∧ i ≤ hi ∧ Mark y i := by
  simp [changes, and_assoc]

/-- At least w columns are bracketed by marks. A complete leading word
can waive the age cutoff n if the upper quotient vanishes. -/
structure Span (y : ℤ) (lo hi G n w : ℕ) : Prop where
  ends : ∃ b d, b ∈ changes y lo hi ∧ d ∈ changes y lo hi ∧
    b+w ≤ d ∧ (∀ i ∈ changes y lo hi, b ≤ i ∧ i ≤ d) ∧ (G ≤ n ∨ upper y d = 0)
  lengths : ∀ l u, lo ≤ l → u ≤ hi → Neighbors y l u → u-l ≤ G

variable {x : ℕ → ℤ} {t lo hi G n w : ℕ} {ps : List History}

/-- Upper cuts are distinct, including when several run lengths agree. -/
theorem Front.count (f : Front x t lo hi G ps) :
    ps.length ≤ (changes (x t) lo hi).card := by
  have sub : (ps.map History.cut).toFinset ⊆ changes (x t) lo hi := by
    intro i hi'
    obtain ⟨a,h,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hi')
    have act := f.live a h
    have := act.start
    exact mem_changes.mpr ⟨by omega, act.stop, act.adjacent.right⟩
  simpa [List.toFinset_card_of_nodup f.unique] using card_le_card sub

/-- Restrict to the extreme marks, fill, then return to the fixed
strip for the next tripling. -/
theorem Span.sweep (s : Span (x t) lo hi G n w) (f : Front x t lo hi G ps) :
    ∃ out, Front x t lo hi G out ∧ Rows x n [out.map History.now] ∧
      w ≤ width (out.map History.now) ∧ width (out.map History.now) ≤ hi-lo ∧
      (prior out).Perm (prior ps) := by
  obtain ⟨b,d,hb,hd,span,ends,top⟩ := s.ends
  obtain ⟨lb,_,mb⟩ := mem_changes.mp hb
  obtain ⟨_,dh,md⟩ := mem_changes.mp hd
  have core : Front x t b d G ps := by
    refine ⟨fun a ha => ?_,f.small,f.unique⟩
    have act := f.live a ha
    have start := act.start
    have stop := act.stop
    have lower := (ends _ (mem_changes.mpr
      ⟨by omega,by omega,act.adjacent.left⟩)).1
    have higher := (ends _ (mem_changes.mpr
      ⟨by omega,stop,act.adjacent.right⟩)).2
    exact { act with start := by omega, stop := higher }
  obtain ⟨out,next,row,len,perm⟩ := core.fill mb md (by omega)
    (fun l u hl hu => s.lengths l u (lb.trans hl) (hu.trans dh))
  refine ⟨out, ⟨?_,next.small,next.unique⟩, ?_, by omega, by omega,perm⟩
  · intro a ha
    have act := next.live a ha
    have := act.start
    exact { act with start := by omega, stop := act.stop.trans dh }
  · intro rs hrs
    rw [List.mem_singleton.mp hrs]
    refine ⟨t,b,row,?_⟩
    rcases top with small | zero
    · left
      intro r hr
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hr
      have := next.small a ha
      simp only [History.now]
      omega
    · right
      rwa [len, Nat.add_sub_of_le (by omega : b ≤ d)]

end Collatz.Triples
