module

public import Interchange.AtCut
public import Interchange.Payment
public import Interchange.Exits

/-! Recover the match on the actual visitor after restarting only for
the estimate. The original start remains the threshold throughout.
The bound D below counts extra ticks before the new run. -/
@[expose] public section
namespace Collatz.Interchange

/-- No visit to a scaled target at a nonpositive shift. At exponent
zero this includes the ordinary eligible visit. -/
def protectedCut (n i : ℕ) :=
  ∀ x s d : ℕ, 0 < x → x < n → odds x s ≤ odds n i+d →
    height x s+1 ≠ 3^d*(height n i+1)

/-- The original odd budget excludes all nonpositive matches at
a protected cut. A match with a positive gap gives a decoded shift. -/
theorem protectedCut.positive {n i x s j : ℕ} {w : Word}
    (a : realizes (height n i) w) (safe : protectedCut n i)
    (h : visit n (i+w.length) x s) (m : aligned n (i+w.length) x s i j) :
    odds n (i+w.length)-odds n i < odds x s-odds x j ∧
    (↑(odds x s-odds x j) : ℤ) - w.count true ∈ shifts w := by
  obtain ⟨px,lx,eq,cost⟩ := h
  obtain ⟨_,_,len,he⟩ := m
  have e : s = j+w.length := by omega
  rw [e,suffix_odds,suffix_odds,weight a] at he
  rw [e,odds_add,odds_add,weight a] at cost
  let v := InverseTree.forwardBits w.length (height x j)
  have l : v.length = w.length := InverseTree.forwardBits_length ..
  have hv : realizes (height x j) v := ⟨height_pos px j,by rw [l]⟩
  have ww := weight hv
  rw [l] at ww
  rw [ww] at he cost
  rw [e,height_add,height_add] at eq
  rw [e,suffix_odds,suffix_odds,weight a,ww]
  refine ⟨?_,(shifts_iff _ _).mpr ⟨v,l,match_num a hv l (by rw [l,eq]) he,rfl⟩⟩
  by_contra! hle
  obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le hle
  rw [hd,pow_add,mul_assoc] at he
  exact safe x j d px lx (by omega) (Nat.eq_of_mul_eq_mul_left (by positivity) he.symm)

/-- The last visit can precede the new run by at most D ticks.
The restart then costs at most D plus the entire suffix length in
addition to the q odd ticks. This coarser allowance is independent
of q. It is used only to force equality at the intermediate cut. -/
theorem restart_match {n i q D x s : ℕ} {w : Word}
    (a : realizes (height n i) (ones q ++ w)) (big : n ≤ height n i)
    (long : 2*(D+w.length)+3*w.count false ≤ q)
    (late : recent n (i+q+w.length) (D+q+w.length))
    (h : visit n (i+q+w.length) x s) :
    ∃ j, aligned n (i+q+w.length) x s (i+q) j := by
  obtain ⟨u,hu,low,_,short⟩ := late x s h
  have pos := height_pos h.1 u
  let H := D+w.length
  have cap : 3^H*(height x u+1) ≤ 2^H*(2^H*(height n i+1)) := by
    rw [← mul_assoc,← mul_pow]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left (by decide) _) (by omega)
  have cost : odds (height x u) (s-u) ≤ H+q+w.count true := by
    apply (odds_le ..).trans
    unfold H
    omega
  have meet : height (height x u) (s-u) = height (height n i) (q+w.length) := by
    rw [← height_add,Nat.add_sub_of_le hu,← height_add,← add_assoc,h.2.2.1]
  obtain ⟨l,v,hs,hv,len,m,_⟩ := matching a pos (low.trans_le big) cap long meet cost
  have hv' := weight hv
  rw [len,← height_add] at hv'
  rw [← height_add,← height_add,← hv'] at m
  have hw := (split_word.mp a).2
  rw [ones_len,← height_add] at hw
  exact ⟨u+l,cut hw (by omega) m⟩

/-- Payment uses an actual origin below n. Only the duration of the
new run is shortened by d. No assumption on earlier contacts enters. -/
theorem pay_visit {n i q d : ℕ} {w : Word}
    (a : realizes (height n i) (ones q ++ w))
    (long : d < q) (price : height n i+1 ≤ 2^d*n)
    (hs : (d : ℤ) ∈ shifts w) : ∃ x s, visit n (i+q+w.length) x s := by
  obtain ⟨r,hr⟩ := Nat.exists_eq_add_of_le long.le
  rw [add_comm] at hr
  have cost := weight a
  rw [List.length_append,ones_len,List.count_append,ones_weight] at cost
  obtain ⟨u,hu⟩ := run_dvd (split_word.mp a).1
  have pu : 0 < u := Nat.pos_of_mul_pos_left (show 0 < 2^q*u by rw [← hu]; omega)
  have val : 2^d*(2^r*u) = height n i+1 := by rw [← mul_assoc,← pow_add,add_comm d,← hr,← hu]
  have lt : 1 < 2^r*u :=
    lt_of_lt_of_le (Nat.one_lt_two_pow (by omega)) (Nat.le_mul_of_pos_right _ pu)
  have le := Nat.le_of_mul_le_mul_left (val.le.trans price) (show 0 < 2^d by positivity)
  rw [hr] at a
  obtain ⟨meet,paid,_⟩ := pay (x := 2^r*u-1) a (by omega)
    (by rw [Nat.sub_add_cancel lt.le,val]) hs
  rw [← hr] at meet paid
  refine ⟨2^r*u-1,r+w.length,by omega,by omega,?_,?_⟩
  · rw [add_assoc,height_add,meet]
  · rw [add_assoc,odds_add n,cost,paid]
    omega

end Collatz.Interchange
