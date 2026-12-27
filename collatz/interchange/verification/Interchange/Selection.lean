module

public import Interchange.Restart
public import Interchange.FixedPair
public import Interchange.Lifts

/-! The part of the interchange argument after a common history.
Choose one payable exit and bound both counts by its counts. The
protection and last-visit estimates apply to all shorter candidates
before any lookahead is imposed. -/
@[expose] public section
namespace Collatz.Interchange

def rise (B : Word) := 2*(B.count false+5)
def base (B : Word) (g : ℕ) := crest (rise B) ++ B ++ crest g

/-- All the parameters of the suffix are fixed independently of
the wait and before choosing the length of the matching run. -/
structure Exit (B : Word) (E : ℕ) where
  d : ℕ
  g : ℕ
  w : Word
  large : E ≤ d
  pos : 0 < d
  long : 4 ≤ g
  legal : tailWord w
  bound : 3*4^w.count true*2^(B.length+1+g) ≤ 4*3^w.count true*3^g
  shift : (d : ℤ) ∈ shifts (base B g ++ w)

theorem exists_exit (B : Word) (E : ℕ) : Nonempty (Exit B E) := by
  obtain ⟨d,g,w,hd,hp,hg,hw,cap,hs⟩ :=
    positive_exit B (rise B) E (by unfold rise; omega)
  exact ⟨⟨d,g,w,hd,hp,hg,hw,cap,hs⟩⟩

namespace Exit

variable {B : Word} {E : ℕ} (e : Exit B E)

def cap := (base B e.g).length + e.w.length

def stem (p : Word) (q : ℕ) := p ++ ones q ++ base B e.g

def allowed (w : Word) := limited (e.w.count true) (e.w.count false) w

theorem short {w : Word} (h : e.allowed w) : (base B e.g ++ w).length ≤ e.cap := by
  rw [List.length_append,cap,← bit_counts w,← bit_counts e.w]
  exact Nat.add_le_add_left (Nat.add_le_add h.2.1 h.2.2) _

/-- Inputs from the history argument. The allowance for the age of
the last visit is uniform over the allowed suffixes. -/
structure Estimates (p : Word) (q J D : ℕ) : Prop where
  affordable : ∀ n, realizes n (p ++ ones q) →
    n ≤ height n p.length ∧ height n p.length+1 ≤ 2^E*n
  protectedEnd : ∀ n, realizes n (p ++ ones q) → protectedCut n (p.length+q)
  visible : ∀ w, e.allowed w → ready (e.stem p q ++ w) (J+q+e.cap) D

private theorem split_stem {p w : Word} {q n : ℕ}
    (h : realizes n (e.stem p q ++ w)) :
    realizes n (p ++ ones q) ∧ realizes (height n p.length) (ones q ++ (base B e.g ++ w)) := by
  unfold stem at h
  exact ⟨(split_word.mp (split_word.mp h).1).1,
    (split_word.mp (by simpa only [List.append_assoc] using h :
      realizes n (p ++ (ones q ++ (base B e.g ++ w))))).2⟩

theorem length {p w : Word} {q : ℕ} :
    (e.stem p q ++ w).length = p.length+q+(base B e.g ++ w).length := by
  simp only [stem,List.length_append,ones_len,add_assoc]

theorem paid {p : Word} {q J D : ℕ} (a : e.Estimates p q J D) (long : e.d < q) :
    success (e.stem p q) e.w := by
  obtain ⟨n,_,h⟩ := many_all (e.stem p q ++ e.w) 0
  have hw : e.allowed e.w := ⟨e.legal,le_rfl,le_rfl⟩
  refine ⟨n,h,(a.visible _ hw n h).1,?_⟩
  obtain ⟨orig,cut⟩ := e.split_stem h
  rw [e.length]
  exact pay_visit cut long ((a.affordable n orig).2.trans
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) e.large))) e.shift

/-- Every eligible visitor to an allowed candidate gives a positive
shift. This is stronger than the existence of a short witness. -/
theorem necessary {p w : Word} {q J D n x s : ℕ} (a : e.Estimates p q J D)
    (long : 2*(J+e.cap+e.cap)+3*e.cap ≤ q)
    (hw : e.allowed w) (h : realizes n (e.stem p q ++ w))
    (v : visit n (e.stem p q ++ w).length x s) :
    (∃ j, aligned n (e.stem p q ++ w).length x s (p.length+q) j ∧
      odds n (e.stem p q ++ w).length - odds n (p.length+q) < odds x s - odds x j) ∧
    ∃ d : ℤ, 0 < d ∧ d ∈ shifts (base B e.g ++ w) := by
  obtain ⟨orig,cut⟩ := e.split_stem h
  have upper := e.short hw
  have zeros := List.count_le_length (a := false) (l := base B e.g ++ w)
  have late := (a.visible _ hw n h).2.1
  rw [e.length] at v late ⊢
  obtain ⟨j,hj⟩ := restart_match (D := J+e.cap) cut (a.affordable n orig).1
    (by omega) (by
      intro y r hy
      obtain ⟨i,hi,lt,later,bd⟩ := late y r hy
      exact ⟨i,hi,lt,later,by omega⟩) v
  have suffix := (split_word.mp cut).2
  rw [ones_len,← height_add] at suffix
  obtain ⟨gt,hs⟩ := (a.protectedEnd n orig).positive suffix v hj
  refine ⟨⟨j,hj,gt⟩,_,?_,hs⟩
  rw [suffix_odds,weight suffix] at gt
  omega

theorem sorted {p : Word} {q J D : ℕ} (a : e.Estimates p q J D)
    (long : 2*(J+e.cap+e.cap)+3*e.cap ≤ q) (r z : ℕ)
    (hw : e.allowed (repeated r [false,true] ++ zeros z)) :
    ¬ success (e.stem p q) (repeated r [false,true] ++ zeros z) := by
  rintro ⟨n,h,_,x,s,v⟩
  obtain ⟨d,hd,hs⟩ := (e.necessary a long hw h v).2
  have hr := hw.2.1
  rw [(sorted_num r z).2] at hr
  exact hd.not_ge (sorted_failure e.bound hr hs)

def selected (p : Word) (q : ℕ) (u v : Word) :=
  (∀ n, realizes n (e.stem p q ++ u) → firstAt n (e.stem p q ++ u).length) ∧
  (∀ n, realizes n (e.stem p q ++ v) → noneThrough n (e.stem p q ++ v).length)

def precision (c q J : ℕ) :=
  2^(2*(c+q+(base B e.g).length+e.w.count true+e.w.count false+(J+q+e.cap))+3)

/-- Use the same ending on arbitrarily long histories. The new run
was fixed after the duration bound and before this choice of waits. -/
theorem select {p : ℕ → Word} {c q J M : ℕ}
    (len : ∀ L, (p L).length = L+c) (hd : e.d < q)
    (long : 2*(J+e.cap+e.cap)+3*e.cap ≤ q)
    (est : ∀ L ≥ M, e.Estimates (p L) q J (e.precision c q J)) :
    ∃ u v, e.allowed u ∧ e.allowed v ∧ edit u v ∧
      3^(crest e.g ++ u).count true < 2^(crest e.g ++ u).length ∧
      ∀ N, ∃ L ≥ N, M ≤ L ∧ e.selected (p L) q u v := by
  let s := fun L => e.stem (p L) q
  have ls : ∀ L, (s L).length = L+(c+q+(base B e.g).length) := by
    intro L
    simp only [s,stem,List.length_append,ones_len,len,add_assoc]
  have choose : ∀ N, ∃ L ≥ N, ∃ u v, e.allowed u ∧ e.allowed v ∧ edit u v ∧
      (M ≤ L ∧ e.selected (p L) q u v) := by
    intro N
    have a (L : ℕ) (l : max M N ≤ L) := est L (le_trans (le_max_left ..) l)
    obtain ⟨L,hL,u,v,hu,hv,he,yes,no⟩ :=
      simultaneous (M := max M N) (S := J+q+e.cap)
        (R := e.w.count true) (F := e.w.count false) s ls
        (fun L l => (a L l).visible)
        (fun L l => ⟨e.w,⟨e.legal,le_rfl,le_rfl⟩,e.paid (a L l) hd⟩)
        (fun L l => e.sorted (a L l) long)
    exact ⟨L,(le_max_right ..).trans hL,u,v,hu,hv,he,(le_max_left ..).trans hL,yes,no⟩
  obtain ⟨u,v,hu,hv,ed,events⟩ :=
    fixed_pair (P := fun u v L => M ≤ L ∧ e.selected (p L) q u v) choose
  obtain ⟨L,_,hL,yes,_⟩ := events 0
  obtain ⟨n,_,h⟩ := many_all (e.stem (p L) q ++ u) 0
  obtain ⟨_,x,t,hit⟩ := (yes n h).1
  obtain ⟨d,pos,hs⟩ := (e.necessary (est L hL) long hu h hit).2
  exact ⟨u,v,hu,hv,ed,must_fall hu.1 pos hs,events⟩

end Exit
end Collatz.Interchange
