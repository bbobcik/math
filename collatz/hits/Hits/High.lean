module

public import Hits.Intervals
import Mathlib.Tactic.Linarith

/-! # The correction before the first small visit

Until five points have been lost, the first match cannot have a
complete departure. Hence there is at most one expanding part
and one contracting part, apart from ten final steps. -/

@[expose] public section
namespace Collatz.Hits
open Real Triples
variable {x s : ℕ → ℕ} {a b N : ℕ}

theorem before_loss (cert : joint [] 89 = true) (d : Diagram x s (N+10))
    (l : a ≤ b) (h : b ≤ N) (high : High x a b)
    (floorQ : ∀ j, a ≤ j → j ≤ b → score x s a-score x s j ≤ 4) :
    (err x s b-err x s a)*54000 ≤ 778 := by
  classical
  by_cases found : ∃ t, a ≤ t ∧ t+42 ≤ b ∧ MatchAt s t
  · let t := Nat.find found
    obtain ⟨left,right,p,c,first⟩ := Nat.find_spec found
    have low : a ≤ t := left
    have len : t+42 ≤ b := right
    have free : Free s a t := by
      intro j u v m
      have : t ≤ j := Nat.find_min' found ⟨u,by omega,m⟩
      omega
    have run : Run s p t (b-10) := by
      refine ⟨fun i _ _ => c.bounded i,fun i _ _ => c.advance i,?_⟩
      intro u lt hi
      induction u using Nat.strong_induction_on with
      | ind u ih =>
        by_cases small : u < t+42
        · exact first u lt small
        have prev : Follows s p t u := fun j l r => ih j r l (by omega)
        by_contra diff
        have prior := cut d c low (by omega : t+12 ≤ u-30) (by omega)
          (fun j l r => prev j l (by omega))
        obtain ⟨_,v,uv,vt,loss,_⟩ := departure d c (by omega) (by omega) prev diff
        have := floorQ v (by omega) (by omega)
        omega
    have start := expanding cert d low (by omega) (fun j u v => high j u (by omega))
      free (fun j u v => floorQ j u (by omega))
    have middle := contracting d (by omega : t ≤ b-10) (by omega)
      (fun j u v => high j (by omega) (by omega)) run
    have last := err_high d (by omega : b-10 ≤ b) (by omega)
      (fun j u v => high j (by omega) v)
    have gap : ((b-10:ℕ):ℝ)+10 = b := by exact_mod_cast (show b-10+10 = b by omega)
    linarith
  have free : Free s a b := fun t u v w => found ⟨t,u,v,w⟩
  have := expanding cert d l (by omega) high free floorQ
  linarith

theorem high_err (cert : joint [] 89 = true) (d : Diagram x s (N+10))
    (l : a ≤ b) (h : b ≤ N) (high : High x a b) :
    24*(err x s b-err x s a) ≤ (5+(score x s a:ℝ)-score x s b)*log 2 := by
  classical
  have two := logTwo
  suffices ∀ n a : ℕ, b-a = n → a ≤ b → High x a b →
      24*(err x s b-err x s a) ≤ (5+(score x s a:ℝ)-score x s b)*log 2 from
    this _ a rfl l high
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro i size left range
    by_cases found : ∃ j, i ≤ j ∧ j ≤ b ∧ 4 < score x s i-score x s j
    · let j := Nat.find found
      have spec : i ≤ j ∧ j ≤ b ∧ 4 < score x s i-score x s j := Nat.find_spec found
      obtain ⟨u,v,loss⟩ := spec
      have lt : i < j := by
        by_contra! e
        rw [show i = j by omega] at loss
        omega
      have part := before_loss cert d (by omega : i ≤ j-1) (by omega)
        (fun k a r => range k a (by omega)) (by
          intro k a r
          exact le_of_not_gt fun bad => (show j ≤ k from Nat.find_min' found
            ⟨a,by omega,bad⟩).not_gt (by omega))
      have step := err_high d (by omega : j-1 ≤ j) (by omega)
        (fun k a r => range k (by omega) (by omega))
      have e : ((j-1:ℕ):ℝ)+1 = j := by exact_mod_cast (show j-1+1 = j by omega)
      have recH := ih (b-j) (by omega) j rfl v (fun k a r => range k (by omega) r)
      have diff : (5:ℝ) ≤ (score x s i:ℝ)-score x s j := by
        exact_mod_cast (show 5 ≤ score x s i-score x s j by omega)
      have w := mul_le_mul_of_nonneg_right diff (by linarith : 0 ≤ log 2)
      linarith
    have part := before_loss cert d left h range
      (fun k u v => le_of_not_gt fun bad => found ⟨k,u,v,bad⟩)
    have diff : (score x s b:ℝ)-score x s i ≤ 4 :=
      by exact_mod_cast four d left (by omega : b ≤ N+10)
    have w := mul_le_mul_of_nonneg_right diff (by linarith : 0 ≤ log 2)
    linarith

end Collatz.Hits
