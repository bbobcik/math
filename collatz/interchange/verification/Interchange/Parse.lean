module

public import Interchange.Band

/-! Read from the right, holding a possible incomplete exit. An empty
exit merges the new 011 into the next group. The final string of
ones guarantees that this operation never needs a missing return. -/
@[expose] public section
noncomputable section
namespace Collatz.Interchange

theorem full.prepend {r : Word} (h : full r) : full (lead ++ r) := by
  obtain ⟨k,a,t,p,b,c,rfl⟩ := h
  refine ⟨k+1,a,t,by omega,b,c,?_⟩
  simp only [repeated,List.replicate_succ,List.flatten_cons,List.append_assoc]

theorem whole_crest {g : ℕ} (a : 3 ≤ g) {v : Word} (h : tailWord v) : full (crest g ++ v) := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le a
  refine ⟨1,1+j,v,by decide,h,?_,?_⟩
  · simp [ones,List.replicate_eq_nil_iff]
  · rw [show 3+j = 2+(1+j) by omega,crest,ones_add]
    rfl

def parsed (w : Word) := ∃ rs : List Word, rs.flatten = w ∧ ∀ r ∈ rs, full r

private def pending (w : Word) :=
  ∃ a t rs, tailWord t ∧ (∀ r ∈ rs, full r) ∧ (rs = [] → t = [] → 3 ≤ a) ∧
    w = ones a ++ t ++ List.flatten rs

private theorem close_pending {a : ℕ} {t : Word} {rs : List Word} (b : tailWord t)
    (f : ∀ r ∈ rs, full r) (term : rs = [] → t = [] → 1 ≤ a) :
    parsed (lead ++ (ones a ++ t ++ rs.flatten)) := by
  by_cases exit0 : ones a ++ t = []
  · rw [exit0,List.nil_append]
    cases rs with
    | nil =>
      have e := term rfl (List.append_eq_nil_iff.mp exit0).2
      have q := (List.append_eq_nil_iff.mp exit0).1
      have l := congrArg List.length q
      rw [ones_len,List.length_nil] at l
      omega
    | cons r rs =>
      refine ⟨(lead++r)::rs,by simp,?_⟩
      simp only [List.forall_mem_cons] at f ⊢
      exact ⟨f.1.prepend,f.2⟩
  · refine ⟨(lead++ones a++t)::rs,by simp,?_⟩
    rw [List.forall_mem_cons]
    exact ⟨⟨1,a,t,by decide,b,exit0,by simp [repeated]⟩,f⟩

private theorem parse_rest (w : Word) {q : ℕ} (hq : 3 ≤ q) : pending (w ++ ones q) := by
  induction w with
  | nil => exact ⟨q,[],[],tail_nil,by simp,fun _ _ => hq,by simp⟩
  | cons b w ih =>
    obtain ⟨a,t,rs,h,f,term,eq⟩ := ih
    rw [List.cons_append,eq]
    cases b with
    | true =>
      exact ⟨a+1,t,rs,h,f,fun l r => Nat.le_succ_of_le (term l r),
        by simp only [ones,List.replicate_succ,List.cons_append]⟩
    | false =>
      match a with
      | 0 => exact ⟨0,false::t,rs,tail_zero h,f,by simp,rfl⟩
      | 1 => exact ⟨0,false::true::t,rs,tail_pair h,f,by simp,rfl⟩
      | j+2 =>
        have step : rs = [] → t = [] → 1 ≤ j := by
          intro l r
          have := term l r
          omega
        obtain ⟨us,e,u⟩ := close_pending h f step
        refine ⟨0,[],us,tail_nil,u,?_,?_⟩
        · intro l; rw [l] at e; simp [lead] at e
        · rw [e]; simp [ones,List.replicate_succ,lead]

theorem parse {q : ℕ} (hq : 3 ≤ q) (w : Word) : parsed (lead ++ w ++ ones q) := by
  rw [List.append_assoc]
  obtain ⟨a,t,rs,b,f,term,eq⟩ := parse_rest w hq
  rw [eq]
  exact close_pending b f (fun l r => by have := term l r; omega)

end Collatz.Interchange
