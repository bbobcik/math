module

public import Interchange.Allowance

/-! Legal exits consist of pieces 0 and 01. A cut may interrupt the
last piece after its zero. Sorting moves a piece 01 just before a
neighboring piece 0, exchanging only two consecutive input bits. -/
@[expose] public section
namespace Collatz.Interchange

theorem tail_nil : tailWord [] := ⟨[],by simp,rfl⟩

theorem tail_zero {w : Word} (h : tailWord w) : tailWord (false::w) := by
  obtain ⟨ps,hp,rfl⟩ := h
  exact ⟨[false]::ps,by simpa using hp,rfl⟩

theorem tail_pair {w : Word} (h : tailWord w) : tailWord (false::true::w) := by
  obtain ⟨ps,hp,rfl⟩ := h
  exact ⟨[false,true]::ps,by simpa using hp,rfl⟩

theorem tail_induction {P : Word → Prop} (empty : P [])
    (zero : ∀ w, tailWord w → P w → P (false::w))
    (pair : ∀ w, tailWord w → P w → P (false::true::w))
    {w : Word} (a : tailWord w) : P w := by
  obtain ⟨ps,hp,rfl⟩ := a
  induction ps with
  | nil => exact empty
  | cons p ps ih =>
    have h := fun a ha => hp a (List.mem_cons_of_mem p ha)
    have hw : tailWord ps.flatten := ⟨ps,h,rfl⟩
    rcases hp p (List.mem_cons_self ..) with rfl|rfl
    · exact zero _ hw (ih h)
    · exact pair _ hw (ih h)

theorem tail_take {w : Word} (h : tailWord w) (i : ℕ) : tailWord (w.take i) := by
  revert i
  refine tail_induction (P := fun w => ∀ i, tailWord (w.take i)) ?_ ?_ ?_ h
  · intro i; simpa using tail_nil
  · intro w _ ih i
    cases i with
    | zero => exact tail_nil
    | succ i => exact tail_zero (ih i)
  · intro w _ ih i
    match i with
    | 0 => exact tail_nil
    | 1 => exact tail_zero tail_nil
    | i+2 => exact tail_pair (ih i)

theorem tail_balance {w : Word} (h : tailWord w) : w.count true ≤ w.count false := by
  refine tail_induction (P := fun w => w.count true ≤ w.count false) ?_ ?_ ?_ h
  · exact le_rfl
  · intro w _ ih; simp; omega
  · intro w _ ih; simpa using ih

/-- Position sum of the ones, indexing the first input by zero. -/
def rank : Word → ℕ
  | [] => 0
  | _::w => rank w + w.count true

def edit (w w' : Word) : Prop :=
  ∃ u v : Word, w = u ++ [false,false,true] ++ v ∧ w' = u ++ [false,true,false] ++ v

theorem edit.cons {w w' : Word} (b : Bool) (h : edit w w') : edit (b::w) (b::w') := by
  obtain ⟨u,v,rfl,rfl⟩ := h
  exact ⟨b::u,v,rfl,rfl⟩

theorem edit.effect {w w' : Word} (h : edit w w') :
    w'.length = w.length ∧ w'.count true = w.count true ∧
    w'.count false = w.count false ∧ rank w' < rank w ∧ w ≠ w' := by
  obtain ⟨u,v,rfl,rfl⟩ := h
  induction u with
  | nil => simp [rank]
  | cons b u ih =>
    simp only [List.cons_append,List.length_cons,List.count_cons,rank]
    rw [ih.1,ih.2.1,ih.2.2.1]
    exact ⟨rfl,rfl,rfl,Nat.add_lt_add_right ih.2.2.2.1 _,
      fun eq => ih.2.2.2.2 (List.cons.inj eq).2⟩

/-- Every exit either has all its 01 pieces first or admits one move
toward that order. This dichotomy contains no assumption on contact. -/
theorem move_or_sorted {w : Word} (h : tailWord w) :
    (∃ w', tailWord w' ∧ edit w w') ∨ (∃ r z, w = repeated r [false,true] ++ zeros z) := by
  refine tail_induction (P := fun w => (∃ w', tailWord w' ∧ edit w w') ∨
    (∃ r z, w = repeated r [false,true] ++ zeros z)) ?_ ?_ ?_ h
  · exact Or.inr ⟨0,0,rfl⟩
  · intro w _ ih
    rcases ih with ⟨v,hv,e⟩ | ⟨r,z,rfl⟩
    · exact Or.inl ⟨_,tail_zero hv,e.cons _⟩
    cases r with
    | zero => exact Or.inr ⟨0,z+1,rfl⟩
    | succ r =>
      have t : tailWord (repeated r [false,true] ++ zeros z) := by
        clear * - r z
        induction r with
        | zero =>
          change tailWord (zeros z)
          induction z with
          | zero => exact tail_nil
          | succ z ih => exact tail_zero ih
        | succ r ih => exact tail_pair ih
      exact Or.inl ⟨_,tail_pair (tail_zero t),[],_,rfl,rfl⟩
  · intro w _ ih
    rcases ih with ⟨v,hv,e⟩ | ⟨r,z,rfl⟩
    · exact Or.inl ⟨_,tail_pair hv,(e.cons _).cons _⟩
    · exact Or.inr ⟨r+1,z,rfl⟩

end Collatz.Interchange
