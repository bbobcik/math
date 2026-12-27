module

public import Interchange.Coverage

/-! No trial survives for three whole block lengths. Pass to the
next old boundary, finish the larger block containing that boundary,
then use the entire following block. The test stops strictly before
the possible final contact, even at the shortest allowed length. -/
@[expose] public section
noncomputable section
namespace Collatz.Interchange

open Trial

def tracks (w : Word) (i : ℕ) (t : ℕ → Trial) :=
  ∀ x u v : Word, w = x++u++v → i ≤ x.length →
    (t x.length).advance u = t (x.length+u.length)

theorem slice {w : Word} {i j : ℕ} (h : i+j ≤ w.length) :
    ∃ x u v : Word, w = x++u++v ∧ x.length = i ∧ u.length = j := by
  refine ⟨w.take i,(w.drop i).take j,(w.drop i).drop j,?_,?_,?_⟩
  · rw [List.append_assoc,List.take_append_drop,List.take_append_drop]
  · simp [Nat.min_eq_left (show i ≤ w.length by omega)]
  · rw [List.length_take,List.length_drop,Nat.min_eq_left (by omega)]

theorem tracks.drift {w : Word} {i j : ℕ} {t : ℕ → Trial}
    (h : tracks w i t) (lo : i ≤ j) (hi : j ≤ w.length) :
    (t i).k - ↑(j-i : ℕ) ≤ (t j).k ∧ (t j).k ≤ (t i).k + ↑(j-i : ℕ) := by
  obtain ⟨x,u,v,e,l,r⟩ := slice (w := w) (i := i) (j := j-i) (by omega)
  have he := h x u v e l.ge
  rw [l,r,Nat.add_sub_of_le lo] at he
  have cmp := Trial.drift (t i) u
  rw [he,r] at cmp
  exact cmp

private theorem round_block (i R : ℕ) (size : 4800 ≤ R) :
    ∃ a r, span R ∣ a ∧ r < blocks R ∧ i ≤ a+R*r ∧ a+R*r ≤ i+R ∧
      a+R*r < a+span R ∧ a+span R+span R < i+3*span R := by
  have p : 0 < R := by omega
  have big := span_lb size
  have b : 0 < blocks R := by
    by_contra! h
    rw [span,show blocks R = 0 by omega,mul_zero] at big
    omega
  let j := i/R+1
  let a := span R * (j/blocks R)
  let r := j%blocks R
  have e : a+R*r = R*j := by
    dsimp only [a,r,span]
    rw [mul_assoc,← mul_add,add_comm (blocks R * _),Nat.mod_add_div]
  have z : i ≤ R*j ∧ R*j ≤ i+R := by
    have := Nat.mod_add_div i R
    have := Nat.mod_lt i p
    rw [show j = i/R+1 by rfl,Nat.mul_succ]
    omega
  have hr : r < blocks R := Nat.mod_lt _ b
  have lt : R*r < span R := Nat.mul_lt_mul_of_pos_left hr p
  exact ⟨a,r,dvd_mul_right ..,hr,by omega,by omega,by omega,by omega⟩

/-- At every proper cut the trial has the discrepancy and upper
gap bounds, is not already at equality, and has the right residue.
There is no lower gap condition after the first cut. -/
theorem crossing {j i : ℕ} {t : ℕ → Trial} {w : Word}
    (test : respects j [] w) (walk : tracks w i t)
    (len : i+3*span (level j) ≤ w.length)
    (low : (screen j).a ≤ (t i).k)
    (ok : ∀ x z : Word, w=x++z → i ≤ x.length → x.length < i+3*span (level j) →
      let u := t x.length
      u.k ≤ (screen j).b ∧ (u.k ≠ 0 ∨ u.z ≠ 0) ∧
      fits (level j) (screen j).b u ∧ stamp (decide (j=0)) x u) : False := by
  let R := level j
  let S := span R
  let f := decide (j=0)
  let T := screen j
  have size := level_large j
  have s_eq : span (level j) = S := rfl
  obtain ⟨a,r,aligned,hr,lo,hi,lt,stop⟩ := round_block i R size
  change i+3*S ≤ w.length at len
  change a+S+S < i+3*S at stop
  change a+R*r < a+S at lt
  obtain ⟨x,u,v,e,hx,hu⟩ := slice (w := w) (i := a) (j := S) (by omega)
  have pass : T.pass x u := test _ _ _ e (hx ▸ aligned) hu
  let y := u.take (R*r)
  let z := u.drop (R*r)
  have ey : y++z=u := List.take_append_drop ..
  have ly : y.length = R*r := by
    unfold y
    rw [List.length_take,hu,Nat.min_eq_left (by omega)]
  have lz : y.length+z.length = S := by rw [← List.length_append,ey,hu]
  have eq : w=x++y++z++v := by rw [List.append_assoc x y,ey,e]
  have xy : (x++y).length = a+R*r := by rw [List.length_append,hx,ly]
  have hxy := ok (x++y) (z++v) (by rw [← List.append_assoc]; exact eq)
    (by omega) (by omega)
  have step := walk.drift (j := (x++y).length) (by omega) (by omega)
  have start : t (x++y).length ∈ T.narrow (x++y) := by
    apply covered (f := f) (R := R) (r := R) (m := 13*R) size (by omega) (by omega)
      _ hxy.1 hxy.2.2.1 hxy.2.2.2
    change lowerGap f R ≤ (t i).k at low
    omega
  have mid : T.a-128*R ≤ (t (a+S)).k := by
    by_contra! h
    apply pass
    refine Or.inr (Or.inl ⟨r,List.mem_range.mpr hr,t (x++y).length,start,?_⟩)
    have tr := walk (x++y) z v eq (by omega)
    rw [show (x++y).length+z.length = a+S by omega] at tr
    change ((t (x++y).length).advance z).k < _
    rw [tr]; exact h
  have vl : S ≤ v.length := by
    have wl := congrArg List.length e
    simp only [List.length_append] at wl
    omega
  let m := v.take S
  let n := v.drop S
  have lm : m.length = S := by simp [m,Nat.min_eq_left vl]
  have full : w = (x++u)++m++n := by rw [List.append_assoc (x++u),List.take_append_drop,e]
  have baseLen : (x++u).length = a+S := by rw [List.length_append,hx,hu]
  have pass' : T.pass (x++u) m := test _ _ _ full
    (by change S ∣ (x++u).length; rw [baseLen]; exact Nat.dvd_add aligned (dvd_refl _)) lm
  have cut := ok (x++u) v e (by omega) (by omega)
  have member : t (x++u).length ∈ T.wide (x++u) := by
    apply covered (f := f) (R := R) (r := 128*R) (m := 267*R) size (by omega) (by omega)
      _ cut.1 cut.2.2.1 cut.2.2.2
    rw [baseLen,Nat.cast_mul,Nat.cast_ofNat]
    exact mid
  apply pass'
  refine Or.inr (Or.inr ⟨t (x++u).length,member,?_⟩)
  intro p q split
  have eq' : w=(x++u)++p++(q++n) := by rw [full,split]; simp only [List.append_assoc]
  have lp : p.length+q.length = S := by rw [← List.length_append,← split,lm]
  have place : (x++u++p).length = a+S+p.length := by rw [List.length_append,baseLen]
  have track := walk _ _ _ eq' (by omega)
  rw [← List.length_append] at track
  rw [track]
  have here := ok _ _ eq' (by omega) (by omega)
  refine ⟨here.1,?_⟩
  have reach := walk.drift (j := (x++u++p).length) (by omega) (by omega)
  change lowerGap f R ≤ (t i).k at low
  apply awake (R := R) (f := f) size _ here.1 here.2.1 here.2.2.1
  · intro first
    rw [first,lowerGap,ite_eq_left rfl] at low
    change ↑(3*S:ℕ) ≤ (t i).k at low
    omega
  · change lowerGap f R - ↑(3*S:ℕ) ≤ _
    omega

end Collatz.Interchange
