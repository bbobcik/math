module

public import Hits.Words

/-! # Phase labels and the last part of a word -/

@[expose] public section
namespace Collatz.Hits
open Triples
variable {s p : ℕ → ℕ} {i j n a : ℕ} {w : List ℕ}

theorem cycleAt (j a : ℕ) (h : a ≤ 3) : ∃ p, Cycle p ∧ p j = a := by
  induction j generalizing a with
  | zero =>
    let p : ℕ → ℕ := Nat.rec a (fun _ x => after x)
    refine ⟨p,⟨?_,fun _ => rfl⟩,rfl⟩
    intro k
    induction k with
    | zero => exact h
    | succ k ih =>
      change after (p k) ≤ 3
      have step (b : ℕ) (h : b ≤ 3) : after b ≤ 3 := by unfold after; split_ifs <;> omega
      exact step _ ih
  | succ j ih =>
    obtain ⟨p,c,e⟩ := ih (prior a) (by unfold prior; split_ifs <;> omega)
    refine ⟨p,c,?_⟩
    rw [c.advance,e]
    rcases (show a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 by omega) with v|v|v|v <;> rw [v] <;> decide

theorem Word.align (v : Word s i j w) (c : Cycle p) (len : i+n ≤ j)
    (f : Follows s p (j-n) j) : aligns (p j) w n = true := by
  induction n generalizing j w with
  | zero => rfl
  | succ n ih =>
    cases v with
    | start => omega
    | @step j w g old eq =>
      have e := f j (by omega) (by omega)
      have a : g = gapOf (p j) := by omega
      rw [aligns,c.back]
      exact Bool.and_eq_true_iff.mpr ⟨beq_iff_eq.mpr a,
        ih old (by omega) (fun k l r => f k (by omega) (by omega))⟩

theorem Word.follows (v : Word s i j w) (c : Cycle p)
    (h : aligns (p j) w n = true) : i+n ≤ j ∧ Follows s p (j-n) j := by
  induction n generalizing j w with
  | zero => exact ⟨by have := v.len; omega,fun _ _ _ => by omega⟩
  | succ n ih =>
    cases v with
    | start => simp [aligns] at h
    | @step j w g old eq =>
      simp only [aligns,c.back,Bool.and_eq_true,beq_iff_eq] at h
      obtain ⟨l,r⟩ := ih old h.2
      refine ⟨by omega,fun k a b => ?_⟩
      rcases lt_or_ge k j with lt|ge
      · exact r k (by omega) lt
      rw [show k = j by omega,eq,h.1]

theorem Word.matchAt (v : Word s i j w) (h : matchesEnd w 42 = true) :
    ∃ t, i ≤ t ∧ t+42 = j ∧ MatchAt s t := by
  have ex : ∃ a ≤ 3, aligns a w 42 = true := by
    simp only [matchesEnd,Bool.or_eq_true] at h
    rcases h with ((h|h)|h)|h
    · exact ⟨0,by decide,h⟩
    · exact ⟨1,by decide,h⟩
    · exact ⟨2,by decide,h⟩
    exact ⟨3,by decide,h⟩
  obtain ⟨a,l,h⟩ := ex
  obtain ⟨p,c,rfl⟩ := cycleAt j a l
  obtain ⟨len,run⟩ := v.follows c h
  exact ⟨j-42,by omega,by omega,p,c,by rwa [Nat.sub_add_cancel (by omega : 42 ≤ j)]⟩

theorem in_end (h : aligns a w n = true) (b : a ≤ 3) : matchesEnd w n = true := by
  simp only [matchesEnd,Bool.or_eq_true]
  rcases (show a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 by omega) with e|e|e|e <;> rw [e] at h <;> tauto

end Collatz.Hits
