module

public import Interchange.Transfer
public import Interchange.Adjacent

/-! A bounded interval since the last smaller value is enough for
uniformity. The incoming duration itself may be arbitrarily large. -/
@[expose] public section
namespace Collatz.Interchange

theorem restart {n t S : ℕ} (a : recent n t S) (c : contact n t) :
    ∃ x s, visit n t x s ∧ s ≤ S := by
  obtain ⟨_,x,s,h⟩ := c
  obtain ⟨u,hu,low,_,short⟩ := a x s h
  obtain ⟨hp,_,e,b⟩ := h
  have eq := height_add x u (s-u)
  have pay := odds_add x u (s-u)
  rw [Nat.add_sub_of_le hu] at eq pay
  rw [pay] at b
  exact ⟨height x u,s-u,⟨height_pos hp _,low,e.trans eq,by omega⟩,short⟩

/-- State the estimates on a whole word before imposing lookahead.
The first inequality ensures that the visitor word is short. The next
two compare the additive terms to the starting and ending heights. -/
def ready (w : Word) (S D : ℕ) :=
  ∀ n, realizes n w → observed n w.length ∧ recent n w.length S ∧
    D*2^S < n ∧ 3^S ≤ height n w.length ∧ D*num w < 3^w.count true*n

theorem uniform {stem w : Word} {S D : ℕ}
    (h : ready (stem ++ w) S D) (len : S ≤ (stem ++ w).length)
    (sep : ∀ s ≤ S, ¬ near D ((stem ++ w).length-s))
    (ok : success stem w) (m : ℕ) (b : realizes m (stem ++ w)) :
    contact m (stem ++ w).length := by
  obtain ⟨n,a,c⟩ := ok
  obtain ⟨_,short,big,_⟩ := h n a
  obtain ⟨vis,_,_,last,offset⟩ := h m b
  obtain ⟨x,s,v,hs⟩ := restart short c
  obtain ⟨y,hv⟩ := transfer a b v hs len (sep s hs) big last offset
  exact ⟨vis,y,s,hv⟩

/-- For a stem family growing by one tick per additional wait, find
simultaneously separated lengths and then a shortest adjacent change.
The successful tail may depend on the chosen length at this stage. -/
theorem simultaneous {R F S M c : ℕ} (stem : ℕ → Word)
    (len : ∀ L, (stem L).length = L+c)
    (est : ∀ L ≥ M, ∀ w, limited R F w →
      ready (stem L ++ w) S (2^(2*(c+R+F+S)+3)))
    (yes : ∀ L ≥ M, ∃ w, limited R F w ∧ success (stem L) w)
    (no : ∀ L ≥ M, ∀ r z, limited R F (repeated r [false,true] ++ zeros z) →
      ¬ success (stem L) (repeated r [false,true] ++ zeros z)) :
    ∃ L ≥ M, ∃ w v, limited R F w ∧ limited R F v ∧ edit w v ∧
      (∀ n, realizes n (stem L ++ w) → firstAt n (stem L ++ w).length) ∧
      (∀ m, realizes m (stem L ++ v) → noneThrough m (stem L ++ v).length) := by
  obtain ⟨L,large,ls,clear⟩ := clear_window (c+R+F) S M
  refine ⟨L,large,adjacent_decisions (yes L large) (no L large) ?_ ?_⟩
  · intro w hw
    refine uniform (est L large w hw) ?_ ?_
    · rw [List.length_append,len]
      omega
    · rw [List.length_append,len,add_assoc L c]
      have := bit_counts w
      exact clear (c+w.length) (by have := hw.2.1; have := hw.2.2; omega)
  · exact fun w hw n hn => (est L large w hw n hn).1

end Collatz.Interchange
