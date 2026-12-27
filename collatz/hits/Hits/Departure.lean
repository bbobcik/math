module

public import Hits.ExitTest
public import Hits.ExitCheck
public import Hits.Persistence

/-! # Certified cost of leaving a matching run -/

@[expose] public section
namespace Collatz.Hits
open Triples
variable {x s p : ℕ → ℕ} {N t u : ℕ}

theorem visible_le (x h : ℕ) (le : h ≤ 49) :
    indicator (x%2^h) h ≤ indicator x 49 := by
  by_cases a : indicator x 49 = 0
  · rw [a]; simp [indicator, visible le a]
  unfold indicator at *
  split_ifs at * <;> omega

theorem Cycle.back (ph : Cycle p) (i : ℕ) : prior (p (i+1)) = p i := by
  rw [ph.advance]
  have := ph.bounded i
  rcases (show p i = 0 ∨ p i = 1 ∨ p i = 2 ∨ p i = 3 by omega) with e|e|e|e <;> rw [e] <;> decide

theorem past_le (d : Diagram x s N) (ph : Cycle p) (n h : ℕ)
    (len : t+n ≤ u) (top : u ≤ N) (run : Follows s p t u) :
    (past (p u) (x u%2^h) h n : ℤ) ≤ 2*(n:ℤ)+score x s (u-n)-score x s u := by
  induction n generalizing u h with
  | zero => simp [past]
  | succ n ih =>
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show u ≠ 0 by omega)
    have g := run j (by omega) (by omega)
    have e := d.gap j top
    rw [g,Nat.add_sub_cancel_left] at e
    rw [past,ph.back]
    dsimp only
    rw [inverse e h,Nat.succ_sub_succ_eq_sub]
    have a := ih (min 49 (h+gapOf (p j))) (by omega : t+n ≤ j) (by omega)
      (fun i l r => run i l (by omega))
    have := visible_le (x j) (min 49 (h+gapOf (p j))) (min_le_left _ _)
    unfold score at *
    rw [count, Nat.succ_eq_add_one j,g]
    omega

def Lost (x s : ℕ → ℕ) (b i n : ℕ) := ∃ v, i ≤ v ∧ v ≤ i+n ∧
  score x s v-score x s b ≤ -6 ∧ ∀ j, i ≤ j → j ≤ v → score x s j-score x s b ≤ -2

private theorem forwards (d : Diagram x s N) (b n h c : ℕ)
    (le : h ≤ 49) (top : u+n ≤ N)
    (bound : score x s u-score x s b ≤ 60-(c:ℤ)) (start : 62 ≤ c)
    (ok : forward (x u%2^h) h c n = true) : Lost x s b u n := by
  induction n generalizing u h c with
  | zero =>
    simp [forward] at ok
    exact ⟨u,by omega,by omega,by omega,fun j l r => by rw [show j = u by omega]; omega⟩
  | succ n ih =>
    rw [forward] at ok
    split at ok
    · exact ⟨u,by omega,by omega,by omega,fun j l r => by rw [show j = u by omega]; omega⟩
    have e := d.gap u (by omega)
    have odd := d.odd (u+1) (by omega)
    have inc : score x s (u+1)-score x s b ≤
        62-(c:ℤ)-indicator (x u%2^h) h-((s (u+1)-s u:ℕ):ℤ) := by
      have := visible_le (x u) h le
      have := d.rise u (by omega)
      unfold score at *
      rw [count]
      omega
    suffices Lost x s b (u+1) n by
      obtain ⟨v,a,r,k,l⟩ := this
      refine ⟨v,by omega,by omega,k,fun j hj h' => ?_⟩
      rcases hj.eq_or_lt with rfl|lt
      · omega
      exact l j lt h'
    dsimp only at ok
    split at ok
    next van =>
      have m : x u ≡ x u%2^h [MOD 2^h] := (Nat.mod_mod _ _).symm
      have dv := (((m.mul_left 3).add_right 1).dvd_iff (dvd_refl _)).mpr (Nat.dvd_of_mod_eq_zero van)
      rw [e] at dv
      have big : h ≤ s (u+1)-s u := by
        by_contra! a
        have r := dvd_trans (pow_dvd_pow 2 a) dv
        rw [pow_succ] at r
        have := Nat.dvd_of_mul_dvd_mul_left (by positivity) r
        omega
      simp only [decide_eq_true_eq] at ok
      exact ⟨u+1,by omega,by omega,by omega,fun j l r => by rw [show j = u+1 by omega]; omega⟩
    simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at ok
    obtain ⟨⟨⟨⟨lt,eq⟩,o⟩,a⟩,f⟩ := ok
    obtain ⟨gap,same⟩ := next_gap e odd
      (show x u ≡ x u%2^h [MOD 2^h] from (Nat.mod_mod _ _).symm) lt eq o
    unfold Nat.ModEq at same
    rw [← same] at f
    exact ih _ _ (by omega) (by omega : u+1+n ≤ N) (by omega) (by omega) f

theorem refine_exit {a b h n : ℕ} (ok : splitExit a (b%2^h) h n = true) :
    ∃ k, h ≤ k ∧ k ≤ h+n ∧ exitsAt a (b%2^k) k = true := by
  induction n generalizing h with
  | zero => exact ⟨h,by omega,by omega,ok⟩
  | succ n ih =>
    rw [splitExit,Bool.or_eq_true,Bool.and_eq_true] at ok
    rcases ok with r|⟨l,r⟩
    · exact ⟨h,by omega,by omega,r⟩
    have test : splitExit a (b%2^(h+1)) (h+1) n = true := by
      rw [pow_succ,Nat.mod_mul]
      rcases Nat.mod_two_eq_zero_or_one (b/2^h) with e|e
      · simpa only [e,mul_zero,add_zero] using l
      · simpa only [e,mul_one] using r
    obtain ⟨k,s,t,v⟩ := ih test
    exact ⟨k,by omega,by omega,v⟩

theorem departure (d : Diagram x s N) (ph : Cycle p) (len : t+30 ≤ u)
    (top : u+8 ≤ N) (run : Follows s p t u)
    (diff : s (u+1) ≠ s u+gapOf (p u)) :
    score x s u-score x s (u-30) ≤ -3 ∧ Lost x s (u-30) u 8 := by
  have check : exitTest (p u) = true := by
    have := ph.bounded u
    rcases (show p u = 0 ∨ p u = 1 ∨ p u = 2 ∨ p u = 3 by omega) with e|e|e|e <;> rw [e]
    · exact exit0
    · exact exit1
    · exact exit2
    exact exit3
  have odd := d.odd u (by omega)
  have a := List.all_eq_true.mp check (x u%8/2) (List.mem_range.mpr (by omega))
  rw [show 2*(x u%8/2)+1 = x u%2^3 by omega,Bool.or_eq_true] at a
  rcases a with same|test
  · simp only [conforms,decide_eq_true_eq] at same
    have lt : gapOf (p u) < 3 := by unfold gapOf; split <;> decide
    have g := (next_gap (d.gap u (by omega)) (d.odd (u+1) (by omega))
      (show x u ≡ x u%2^3 [MOD 2^3] from (Nat.mod_mod _ _).symm) lt same.1 same.2).1
    have := d.rise u (by omega)
    omega
  obtain ⟨k,_,le,ok⟩ := refine_exit test
  simp only [exitsAt,Bool.and_eq_true,decide_eq_true_eq] at ok
  have v := past_le d ph 30 k len (by omega) run
  exact ⟨by omega,forwards d (u-30) 8 k _ (by omega) top (by omega) (by omega) ok.2⟩

end Collatz.Hits
