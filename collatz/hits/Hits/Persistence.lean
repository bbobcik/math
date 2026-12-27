module

public import Hits.Phases

/-! # Persistence and the common deadline from the local estimates

The hypotheses in Local are the estimates needed from Appendix A.
They are kept distinct from nonnegativity, which uses the endpoint.
-/

@[expose] public section
namespace Collatz.Hits
open Triples

structure Cycle (p : ℕ → ℕ) : Prop where
  bounded : ∀ i, p i ≤ 3
  advance : ∀ i, p (i+1) = after (p i)

def Follows (s p : ℕ → ℕ) (t u : ℕ) :=
  ∀ i, t ≤ i → i < u → s (i+1) = s i+gapOf (p i)

def MatchAt (s : ℕ → ℕ) (t : ℕ) := ∃ p, Cycle p ∧ Follows s p t (t+42)

/-- At a departure the first full loss may lie beyond the measurement.
Only the values up to the loss are bounded by minus two. -/
structure Local (x s : ℕ → ℕ) (N : ℕ) : Prop where
  four : ∀ i j, i ≤ j → j ≤ N → score x s j-score x s i ≤ 4
  cut : ∀ p t u, Cycle p → t+12 ≤ u → u ≤ N →
    Follows s p t (u+2) → score x s u ≤ 1
  loss : ∀ p t u, Cycle p → t+42 ≤ u → u ≤ N+1 →
    Follows s p t u → s (u+1) ≠ s u+gapOf (p u) →
    score x s u-score x s (u-30) ≤ -3 ∧
    ∃ v, u ≤ v ∧ v ≤ u+8 ∧ score x s v-score x s (u-30) ≤ -6 ∧
      ∀ j, u ≤ j → j ≤ v → score x s j-score x s (u-30) ≤ -2
  free : ∀ i ≤ N, (∀ t, t+42 ≤ i → ¬MatchAt s t) → weight x s i ≤ 110

variable {x s p : ℕ → ℕ} {N t K : ℕ}

theorem persist (localEst : Local x s N) (nonneg : 0 ≤ score x s N)
    (len : t+42 ≤ N) (ph : Cycle p) (h : Follows s p t (t+42)) :
    Run s p t N := by
  refine ⟨fun i _ _ => ph.bounded i,fun i _ _ => ph.advance i,?_⟩
  intro u l b
  induction u using Nat.strong_induction_on with
  | ind u ih =>
    by_cases small : u < t+42
    · exact h u l small
    have prev : Follows s p t u := fun i a hi => ih i hi a (by omega)
    by_contra bad
    have left := localEst.cut p t (u-30) ph (by omega) (by omega)
      (fun i a hi => prev i a (by omega))
    obtain ⟨loss,v,uv,_,six,two⟩ := localEst.loss p t u ph (by omega) (by omega) prev bad
    by_cases e : u = N+1
    · subst u
      have step := prev N (by omega) (by omega)
      have cost : indicator (x N) 49 ≤ 1 := by unfold indicator; split <;> decide
      have g : gapOf (p N) ≤ 2 := by unfold gapOf; split <;> decide
      unfold score at loss nonneg left
      rw [count] at loss
      omega
    rcases le_total N v with lt|lt
    · have := two N (by omega) lt
      omega
    have := localEst.four v N lt le_rfl
    omega

/-- All estimates needed from the finite lists and the endpoint
correction are explicit. The conclusion compares at the specified
cut itself. The algebraic path may initially have been extended at one. -/
theorem long_of_local (path : Path x N) (long : 500 ≤ N) (wide : 49 ≤ K)
    (few : count x K N ≤ target N)
    (d : Diagram x s (N+10)) (zero : s 0 = 0)
    (localEst : Local x s N) (nonneg : 0 ≤ score x s N) :
    count x K N = target N ∧ s N = clock N ∧
    (∀ i ≤ N+deadline N, 1 < x i) ∧ x (N+deadline N) < x 0 := by
  classical
  have found : ∃ t, t+42 ≤ N ∧ MatchAt s t := by
    by_contra! h
    have free := localEst.free N le_rfl h
    have upper := localEst.four 0 N (by omega) le_rfl
    have e : score x s 0 = 0 := by simp [score,zero,count]
    have := short_without_match (by omega) wide few nonneg (by omega) free
    omega
  let t := Nat.find found
  obtain ⟨len,p,ph,h⟩ := Nat.find_spec found
  have l : t+42 ≤ N := len
  have run : Run s p t N := persist localEst nonneg len ph h
  have weights (i : ℕ) (hi : i ≤ t) : weight x s i ≤ 110 := by
    apply localEst.free i (by omega)
    intro j hj w
    have : t ≤ j := Nat.find_min' found ⟨by omega,w⟩
    omega
  have cut (i : ℕ) (a : t+12 ≤ i) (b : i ≤ N) : score x s i ≤ 1 :=
    localEst.cut p t i ph a b (fun j u v => run.gap j u (by omega))
  have tail : score x s N-score x s t ≤ 1 := by
    have m := run.mono d le_rfl (by omega : t ≤ N) le_rfl
    unfold adjusted potential at m
    split_ifs at m <;> omega
  have part : Diagram x s N :=
    ⟨fun i a => d.odd i (by omega),fun i j a b => d.mono i j a (by omega),
      fun i a => d.rise i (by omega),fun i a => d.step i (by omega)⟩
  obtain ⟨hits,_,total,full,big,high⟩ := matched part zero path long wide few
    (by omega : t ≤ N) (run.pattern (by omega)) nonneg (cut N (by omega) le_rfl)
    weights (fun i a => localEst.four i N (by omega) le_rfl) tail
  have gaps := run.future d l full (cut _ (by omega) (by omega)) (cut _ (by omega) (by omega))
  exact ⟨hits,total,deadline_from_table path long d zero total gaps big high⟩

end Collatz.Hits
