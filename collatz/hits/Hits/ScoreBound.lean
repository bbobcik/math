module

public import Hits.Freeze
public import Hits.QCheck

/-! # The bound of four and scores at matching cuts -/

@[expose] public section
namespace Collatz.Hits
open Triples
variable {x s p : ℕ → ℕ} {N t i j : ℕ}

theorem flat_bound (d : Diagram x s N) (top : j ≤ N) (len : i+1 ≤ j)
    (run : Follows s flatPhase (i+1) j) : score x s j-score x s i ≤ 1 := by
  induction j,len using Nat.le_induction with
  | base =>
    have := d.rise i top
    unfold score
    rw [count]
    omega
  | succ j l ih =>
    have step : s (j+1) = s j+2 := run j l (by omega)
    specialize ih (by omega) (fun k a b => run k a (by omega))
    unfold score at *
    rw [count,step]
    omega

private theorem walkQ (d : Diagram x s N) (top : j ≤ N) (ord : i ≤ j)
    (pos : Positive (score x s) i j) :
    (i+14 ≤ j ∧ Follows s flatPhase (i+1) j) ∨
    ∃ w n, Word s i j w ∧ qTree w n = true := by
  induction j,ord using Nat.le_induction with
  | base => exact .inr ⟨[],92,.start,qCheck⟩
  | succ j l ih =>
    have old := pos.shorter (by omega : j ≤ j+1)
    rcases ih (by omega) old with ⟨long,r⟩|⟨w,n,v,ok⟩
    · exact .inl ⟨by omega,frozen d top long old r⟩
    cases n with
    | zero => simp [qTree] at ok
    | succ n =>
      have bound := v.bound d (by omega) (q_gain x s) old 1
      rw [show x j%2^1 = 1 from d.odd j (by omega)] at bound
      have prev : score x s i ≤ score x s j := by
        rcases l.eq_or_lt with rfl|a
        · exact le_rfl
        exact (old j a le_rfl).le
      simp only [qTree,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at ok
      rcases ok with bad|⟨_,(⟨length,align⟩|next)⟩
      · omega
      · have r := (v.follows flatCycle (n := 13) align).2
        have := v.len
        rw [show j-13 = i+1 by omega] at r
        exact .inl ⟨by omega,frozen d top (by omega) old r⟩
      let g := s (j+1)-s j
      have rise := d.rise j top
      have eq : s (j+1) = s j+g := by unfold g; omega
      refine .inr ⟨g::w,n,.step v eq,allGaps_ok (z := fun a => qTree (a::w) n) (g := g) next (by unfold g; omega) ?_⟩
      have cost := q_gain x s j
      have last := pos (j+1) (by omega) le_rfl
      unfold g
      omega

theorem positiveQ (d : Diagram x s N) (top : j ≤ N) (ord : i ≤ j)
    (pos : Positive (score x s) i j) :
    score x s j-score x s i ≤ 4 ∧
    (∀ p, Cycle p → i+12 ≤ j → Follows s p (j-12) j → score x s j-score x s i ≤ 1) := by
  rcases walkQ d top ord pos with ⟨len,run⟩|⟨w,n,v,ok⟩
  · have := flat_bound d top (by omega) run
    exact ⟨by omega,fun _ _ _ _ => this⟩
  cases n with
  | zero => simp [qTree] at ok
  | succ n =>
    have bound := v.bound d top (q_gain x s) pos 1
    have e : x j%2^1 = 1 := d.odd j top
    rw [e] at bound
    simp only [qTree,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,
      Bool.not_eq_true'] at ok
    rcases ok with bad|⟨⟨a,b⟩,_⟩
    · exact ⟨by omega,fun _ _ _ _ => by omega⟩
    constructor
    · rcases b with small|refineMore
      · omega
      apply check_bound v d top pos (h := 1) (n := 23)
      rwa [e]
    intro p c len run
    have := in_end (v.align c len run) (c.bounded j)
    rcases a with small|bad
    · omega
    simp [this] at bad

theorem four (d : Diagram x s N) (ord : i ≤ j) (top : j ≤ N) :
    score x s j-score x s i ≤ 4 := by
  obtain ⟨k,_,kj,le,pos⟩ := last_min (score x s) i j ord
  have := (positiveQ d top kj pos).1
  omega

theorem cut (d : Diagram x s N) (c : Cycle p) {b : ℕ} (start : b ≤ t) (len : t+12 ≤ j)
    (top : j+10 ≤ N) (run : Follows s p t (j+2)) :
    score x s j-score x s b ≤ 1 := by
  obtain ⟨k,_,kj,le,pos⟩ := last_min (score x s) b j (by omega)
  by_cases a : k+12 ≤ j
  · have := (positiveQ d (by omega) kj pos).2 p c a (fun l u v => run l (by omega) (by omega))
    omega
  have r : Run s p k j := ⟨fun i _ _ => c.bounded i,fun i _ _ => c.advance i,
    fun i l h => run i (by omega) h⟩
  have part : Diagram x s (j+10) := by
    exact ⟨fun i l => d.odd i (by omega),fun i l a b => d.mono i l a (by omega),
      fun i l => d.rise i (by omega), fun i l => d.step i (by omega)⟩
  have := r.mono part le_rfl kj le_rfl
  unfold adjusted potential at this
  split_ifs at this <;> omega

end Collatz.Hits
