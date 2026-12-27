module

public import Interchange.Directions

/-! Assemble the entrance comparisons and the two decisions. The
word announcing the next group is removed before using any clock,
direction or run bound. -/
@[expose] public section
noncomputable section
namespace Collatz.Interchange

/-- The same D controls return lengths and the numerator threshold.
Precision is imposed on all cuts, but only used at entrances. -/
def reliable (H C ε : ℝ) (m D : ℕ) (w : Word) :=
  confined C w ∧ ∀ n, realizes n w → above n w.length ∧
    inBand n m w.length H (3*C) ∧ Precise n w D ε

theorem rising (a : ℕ) (h : 4 ≤ a) : 2^(crest a).length < 3^(crest a).count true := by
  simp only [crest_length,crest_weight]
  induction a,h using Nat.le_induction with
  | base => decide
  | succ a _ ih =>
    rw [pow_succ 2 (a+1),pow_succ 3]
    omega

theorem runs.more {D F : ℕ} {w : Word} (r : runs w D) (l : D ≤ F) : runs w F :=
  fun u v b k eq => (r u v b k eq).trans l

theorem recent.more {D F n t : ℕ} (a : recent n t D) (l : D ≤ F) : recent n t F := by
  intro x s h
  obtain ⟨j,u,b,r,k⟩ := a x s h
  exact ⟨j,u,b,r,k.trans l⟩

theorem assemble {H C ε : ℝ} {m L K : ℕ} {f : Family} {B : List Word}
    (ends : endings f) (bc : ∀ r ∈ B, full r) (slopeCap : C < baseRate^K)
    (bound : 5*K ≤ f.D) (up : f.U = 3*C) :
    let p := f.headWord m L
    let c := p ++ crest f.a ++ B.flatten
    let u := crest f.g ++ f.left
    let v := crest f.g ++ f.right
    let w := c ++ u
    let w' := c ++ v
    (∃ pre : List Word, p = ones m ++ pre.flatten ∧ ∀ r ∈ pre, full r) →
    3^u.count true < 2^u.length →
    reliable H C ε m f.D w → reliable H C ε m f.D w' →
    (∀ n, realizes n w → firstAt n w.length ∧
      matchAndMiss n w.length m p.length ∧ recent n w.length f.D) →
    (∀ n, realizes n w' → noneThrough n w'.length) →
    goodAt H B m f L ε := by
  intro p c u v w w' pre fall h h' yes no
  obtain ⟨rs,head,pre⟩ := pre
  obtain ⟨_,_,_,a,g,t,t',e⟩ := ends
  have ed : edit f.left f.right := e
  obtain ⟨len,wt,_,_,diff⟩ := ed.effect
  have same : u.length = v.length := by simp [u,v,len]
  have cost : u.count true = v.count true := by simp [u,v,wt]
  have eq : w'.length = w.length := by simp only [w,w',List.length_append,same]
  let shared := rs ++ [crest f.a] ++ B
  have ce : c = ones m ++ shared.flatten := by simp [c,shared,head]
  have good : ∀ r ∈ shared, full r := by
    have r := whole_crest (show 3 ≤ f.a by omega) tail_nil
    simp only [List.append_nil] at r
    simp [shared]
    rintro x (l|rfl|l)
    · exact pre x l
    · exact r
    · exact bc x l
  have last : full u := whole_crest (by omega) t
  have alt : full v := whole_crest (by omega) t'
  have all (r : Word) (hr : full r) (b : confined C (c++r)) :
      ∀ x ∈ shared++[r], full x ∧ x.length ≤ f.D := by
    have l := b.members slopeCap (rs := shared++[r]) (m := m)
      (by simp [ce]) (by
        simp
        rintro x (l|rfl)
        · exact good x l
        · exact hr)
    exact fun x hx => ⟨(l x hx).1,(l x hx).2.trans bound⟩
  have big := all u last h.1
  have big' := all v alt h'.1
  have ret : ∀ r ∈ shared, full r ∧ r.length ≤ f.D :=
    fun r hr => big _ (List.mem_append_left _ hr)
  have ul := (big u (by simp)).2
  have vl := (big' v (by simp)).2
  have al := (ret (crest f.a) (by simp [shared])).2
  have k : K ≤ f.D := by omega
  refine ⟨eq,cost,many_all _,many_all _,(h.1.runs slopeCap).more k,(h'.1.runs slopeCap).more k,
    rs,head,?_,?_⟩
  · intro r hr
    change r ∈ shared++[u,v] at hr
    simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with a'|rfl|rfl
    · exact ret _ a'
    · exact ⟨last,ul⟩
    · exact ⟨alt,vl⟩
  intro n n' lift lift'
  have b : realizes n w := (split_word.mp lift).1
  have b' : realizes n' w' := (split_word.mp lift').1
  have ne := different b b' eq.symm (fun id => diff (List.append_cancel_left
    (List.append_cancel_left id)))
  obtain ⟨high,band,z⟩ := h.2 n b
  obtain ⟨high',band',z'⟩ := h'.2 n' b'
  obtain ⟨win,match0,age⟩ := yes n b
  have lose := no n' b'
  rw [eq] at high' band' lose
  rw [← up] at band band'
  have rise0 {x : ℕ} {r : Word} (a' : Precise x (c++r) f.D ε) :
      higher x p.length (p.length+(crest f.a).length) := by
    rw [← List.length_append]
    exact (a'.direction (z := B.flatten ++ r) (by exact List.append_assoc _ _ _) al).1
      (rising f.a a)
  have low := (z.direction (u := c) (v := u) (z := []) (by simp [w]) ul).2 fall
  have low' := (z'.direction (u := c) (v := v) (z := []) (by simp [w']) vl).2
    (by rwa [← same,← cost])
  change lower n' c.length w'.length at low'
  rw [eq] at low'
  exact ⟨ne,high,high',band,band',win,lose,match0,age,rise0 z,rise0 z',low,low',
    compare_marks z z' ce ret same cost low low'⟩

end Collatz.Interchange
