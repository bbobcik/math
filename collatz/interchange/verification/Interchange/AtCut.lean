module

public import Interchange.Matching

/-! Recover the earlier match on the two original clocks. Applying
the preceding lemma with J equal to the number of earlier zeros gives a
direct test when the long run dwarfs all those zeros. -/
@[expose] public section
namespace Collatz.Interchange

theorem suffix_odds (x i r : ℕ) :
    odds x (i+r) - odds x i = odds (height x i) r := by
  rw [odds_add,Nat.add_sub_cancel_left]

theorem cut {n x s i j : ℕ} {w : Word} (h : realizes (height n i) w)
    (len : s = j+w.length) (m : 3^w.count true*(height n i+1) =
      3^odds (height x j) w.length*(height x j+1)) :
    aligned n (i+w.length) x s i j := by
  subst s
  refine ⟨by omega,by omega,by omega,?_⟩
  rw [suffix_odds,suffix_odds,weight h,m]

theorem at_run {n x q i s : ℕ} {w : Word} (a : realizes (height n i) (ones q ++ w))
    (aboveStart : n ≤ height n i) (long : 2*(i-odds n i)+3*w.count false ≤ q)
    (h : visit n (i+q+w.length) x s) :
    ∃ j, aligned n (i+q+w.length) x s (i+q) j ∧
      (↑(odds x s - odds x j) : ℤ) - w.count true ∈ shifts w := by
  obtain ⟨hx,small,meet,cost⟩ := h
  have cap : 3^odds n i*(x+1) ≤ 2^odds n i*(2^(i-odds n i)*(height n i+1)) := by
    rw [← mul_assoc,← pow_add,Nat.add_sub_of_le (odds_le n i)]
    let p := InverseTree.forwardBits i n
    have plen : p.length = i := InverseTree.forwardBits_length _ _
    have path : realizes n p := ⟨by omega,by rw [plen]⟩
    have e := affine path
    rw [plen] at e
    rw [mul_add (2^i),mul_one,e]
    exact (Nat.mul_le_mul_left _ (show x+1 ≤ n by omega)).trans
      ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))
  have p := weight a
  rw [List.length_append,ones_len,List.count_append,ones_weight] at p
  rw [add_assoc,odds_add,p,← add_assoc] at cost
  rw [add_assoc,height_add] at meet
  obtain ⟨j,v,hs,hv,len,m,eq⟩ :=
    matching a hx (small.trans_le aboveStart) cap long meet.symm cost
  have hv' := weight hv
  rw [len] at hv'
  have hw := (split_word.mp a).2
  rw [ones_len,← height_add] at hw
  rw [← height_add] at m
  refine ⟨j,cut hw hs (by rw [hv',m]),?_⟩
  rw [hs,suffix_odds,hv']
  exact (shifts_iff _ _).mpr ⟨v,len,eq,rfl⟩

end Collatz.Interchange
