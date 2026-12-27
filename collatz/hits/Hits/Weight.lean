module

public import Hits.Join

/-! # The common search for free intervals and the coefficient bound -/

@[expose] public section
namespace Collatz.Hits
open Triples
variable {x s : ℕ → ℕ} {N i j : ℕ}

def Free (s : ℕ → ℕ) (i j : ℕ) :=
  ∀ t, i ≤ t → t+42 ≤ j → ¬MatchAt s t

theorem Free.sub (h : Free s i j) {a b : ℕ} (l : i ≤ a) (r : b ≤ j) :
    Free s a b := fun t u v => h t (by omega) (by omega)

def Tested (x s : ℕ → ℕ) (i j : ℕ) := ∃ w, ∃ r : ℕ, Word s i j w ∧ r ≤ 111 ∧
  weight x s j-weight x s i+1 ≤ (r:ℤ) ∧ joinsOK w r = true ∧
  ∃ n, allGaps (fun g => joint (g::w) n) ((r+14)/7) = true

theorem tested (cert : joint [] 89 = true) (d : Diagram x s N) (top : j ≤ N)
    (ord : i ≤ j) (pos : Positive (weight x s) i j) (free : Free s i j) :
    Tested x s i j := by
  induction j,ord using Nat.le_induction with
  | base =>
    rw [joint] at cert
    change (false || (true && joinsOK [] 1 && allGaps (fun g => joint [g] 88) 2)) = true at cert
    simp only [Bool.false_or,Bool.true_and,Bool.and_eq_true] at cert
    exact ⟨[],1,.start,by decide,by omega,cert.1,88,cert.2⟩
  | succ j l ih =>
    obtain ⟨w,r,v,_,bound,_,n,more⟩ := ih (by omega) (pos.shorter (by omega))
      (free.sub le_rfl (by omega))
    let g := s (j+1)-s j
    have rise := d.rise j top
    have eq : s (j+1) = s j+g := by unfold g; omega
    have last := pos (j+1) (by omega) le_rfl
    have step := r_gain x s j
    have ok := allGaps_ok more (show 0 < g by unfold g; omega) (by unfold g; omega)
    have next : Word s i (j+1) (g::w) := .step v eq
    have b := next.bound d top (r_gain x s) pos 1
    rw [show x (j+1)%2^1 = 1 from d.odd (j+1) top] at b
    cases n with
    | zero => simp [joint] at ok
    | succ n =>
      simp only [joint,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at ok
      rcases ok with (z|m)|⟨⟨le,t⟩,q⟩
      · omega
      · obtain ⟨a,u,v,h⟩ := next.matchAt m
        exact (free a u v.le h).elim
      exact ⟨_,_,next,le,b,t,n,q⟩

theorem free_bound (cert : joint [] 89 = true) (d : Diagram x s N)
    (ord : i ≤ j) (top : j ≤ N) (free : Free s i j) :
    weight x s j-weight x s i ≤ 110 := by
  obtain ⟨k,l,r,a,b⟩ := last_min (weight x s) i j ord
  obtain ⟨_,_,_,le,h,_⟩ := tested cert d top r b (free.sub l le_rfl)
  omega

private theorem twos (d : Diagram x s N) (len : 12 ≤ N)
    (run : Follows s flatPhase (N-12) N) : score x s N-score x s 0 ≤ 1 := by
  obtain ⟨k,_,kj,le,pos⟩ := last_min (score x s) 0 N (by omega)
  by_cases a : k+12 ≤ N
  · have := (positiveQ d le_rfl kj pos).2 flatPhase flatCycle a run
    omega
  suffices ∀ j, k ≤ j → j ≤ N → score x s j ≤ score x s k by
    have := this N kj le_rfl
    omega
  intro j l
  induction j,l using Nat.le_induction with
  | base => exact fun _ => le_rfl
  | succ j lo ih =>
    intro top
    specialize ih (by omega)
    have g : s (j+1) = s j+2 := run j (by omega) top
    unfold score at *
    rw [count,g]
    omega

theorem join_bound (cert : joint [] 89 = true) (d : Diagram x s N) (zero : s 0 = 0)
    (lo : 19 ≤ N) (hi : N ≤ 123) (budget : s N ≤ clock N) (free : Free s 0 N) :
    target N ≤ count x 49 N := by
  by_contra! bad
  obtain ⟨i,l,r,low,pos⟩ := last_min (weight x s) 0 N (by omega)
  have init : weight x s 0 = 0 := by simp [weight,score,zero,count]
  have v : Violation x s N i := ⟨d,zero,lo,hi,budget,bad,by omega,pos⟩
  obtain ⟨w,u,word,_,bound,ok,_⟩ := tested cert d le_rfl r pos (free.sub l le_rfl)
  simp only [joinsOK,Bool.or_eq_true,decide_eq_true_eq] at ok
  rcases ok with (le|last)|refineMore
  · have := v.size bound
    have := word.len
    omega
  · have q := twos d (by omega) (word.follows flatCycle (n := 12) last).2
    have := split_clock (by omega : 0 < N)
    unfold score at q
    rw [zero,count] at q
    omega
  apply v.refine word 1 25 (by decide)
  rwa [show x N%2^1 = 1 from d.odd N le_rfl]

end Collatz.Hits
