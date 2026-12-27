module

public import Interchange.NoLow
public import Interchange.Witness

/-! Payment, exclusion and the two original clocks. The positive
shift is necessary for every visitor, including those that arrive after
more elapsed time than the original path. -/
@[expose] public section
namespace Collatz.Interchange.Example

theorem positive {n x s : ℕ} {w : Word} (a : realizes n (tested w)) (e : w.count false ≤ 67)
    (h : visit n (1915+w.length) x s) :
    ∃ j, aligned n (1915+w.length) x s 1915 j ∧
      odds n (1915+w.length) - odds n 1915 < odds x s - odds x j ∧
      (↑(odds x s - odds x j) : ℤ) - w.count true ∈ shifts w := by
  obtain ⟨f,r⟩ := split_word.mp a
  rw [lengths.1] at r
  obtain ⟨hr,hw⟩ := split_word.mp r
  rw [ones_len,← height_add] at hw
  change realizes (height n 1915) w at hw
  have pf := weight f
  rw [lengths.1,lengths.2.1] at pf
  have cost : odds n 1915 = 1555 := by
    have pr := weight hr
    rw [ones_len,ones_weight] at pr
    change odds n (994+921) = _
    rw [odds_add,pf,pr]
  have long : 2*(994-odds n 994)+3*w.count false ≤ 921 := by rw [pf]; omega
  obtain ⟨j,al,ok⟩ := at_run r (front_high f).le long h
  change aligned n (1915+w.length) x s 1915 j at al
  refine ⟨j,al,?_,ok⟩
  rw [suffix_odds,weight hw]
  by_contra! le
  let d := w.count true - (odds x s - odds x j)
  have ex : odds x s - odds x j + d = w.count true := Nat.add_sub_of_le le
  have scale := al.2.2.2
  rw [suffix_odds,weight hw,← ex,pow_add,mul_assoc] at scale
  have eq := Nat.eq_of_mul_eq_mul_left (by positivity) scale
  have pay := h.2.2.2
  rw [odds_add,cost,weight hw] at pay
  have charged : odds x j ≤ 1555+d := by
    have count := odds_add x j (s-j)
    rw [Nat.add_sub_of_le al.2.1] at count
    clear * - pay ex count
    omega
  exact no_low f hr h.1 h.2.1 eq.symm charged

private theorem exclude {n : ℕ} {w : Word} (a : realizes n (tested w)) (e : w.count false ≤ 67)
    (row : shifts w = [-1,0]) : ¬ contact n (1915+w.length) := by
  rintro ⟨_,x,s,h⟩
  obtain ⟨j,_,gt,mem⟩ := positive a e h
  have hw := (split_word.mp (split_word.mp a).2).2
  rw [lengths.1] at hw
  rw [ones_len,← height_add] at hw
  change realizes (height n 1915) w at hw
  rw [suffix_odds,weight hw] at gt
  rw [row] at mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  clear * - gt mem
  omega

/-- Only the prefix through tick 2,015 is used for this exclusion.
The extra bit and lookahead may be arbitrary. -/
private theorem before_excluded {n : ℕ} (a : realizes n (record plus)) :
    ¬ contact n 2015 := by
  have path : realizes n (tested before) := by
    have h := (split_word.mp a).1
    rw [show tested plus = tested before ++ [true] by
      simp [tested,plus,before]] at h
    exact (split_word.mp h).1
  have z := exclude path (by decide +kernel) rows.1
  rw [lengths.2.2.2.2.2.2.2.1] at z
  exact z

theorem minus_none {n : ℕ} (a : realizes n (record minus)) : noneThrough n 2016 := by
  obtain ⟨_,_,_,_,l,_,p,_⟩ := lengths
  have high := (heights a l p prefix_tests.2).1
  have z := exclude (split_word.mp a).1 (by decide +kernel) rows.2.2
  rw [l] at z
  exact no_earlier high.observes z

theorem plus_first {n : ℕ} (a : realizes n (record plus)) : firstAt n 2016 := by
  obtain ⟨_,_,_,l,_,p,_⟩ := lengths
  have high := (heights a l p prefix_tests.1).1
  exact first_of_previous ⟨high.observes,_,_,(witnesses a).1⟩ (before_excluded a)

end Collatz.Interchange.Example
