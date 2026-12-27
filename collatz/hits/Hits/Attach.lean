module

public import Hits.JoinTest
public import Hits.ScoreBound

/-! # Reattaching an earlier part

Only upper bounds on the two available budgets are used. A
nonempty earlier part costs at least its length in divisions. -/

@[expose] public section
namespace Collatz.Hits
open Triples
variable {x s : ℕ → ℕ} {N i j : ℕ} {w : List ℕ}

theorem steps_le (d : Diagram x s N) (i : ℕ) (h : i ≤ N) : i ≤ s i := by
  induction i with
  | zero => omega
  | succ i ih =>
    have := d.rise i h
    specialize ih (by omega)
    omega

theorem attach_reject (d : Diagram x s N) (zero : s 0 = 0)
    (top : i ≤ N) (h e f : ℕ) (width : h ≤ 49)
    (budget : s i ≤ e+i) (hits : count x 49 i ≤ f)
    (ok : attach (x i%2^h) h e f i = true) : False := by
  have bound (j : ℕ) (a : j ≤ N) : 2*j ≤ s j+count x 49 j+4 := by
    have := four d (by omega : 0 ≤ j) a
    unfold score at this
    rw [zero,count] at this
    omega
  induction i generalizing h e f with
  | zero => simp [attach] at ok
  | succ i ih =>
    rw [attach,Bool.or_eq_true,decide_eq_true_eq] at ok
    have a := bound (i+1) top
    have b := bound i (by omega)
    have m := steps_le d i (by omega)
    have rise := d.rise i top
    have step := d.gap i top
    rw [count] at hits a
    let g := s (i+1)-s i
    rcases ok with bad|ok
    · omega
    have v := allGaps_ok ok (show 0 < g by unfold g; omega) (by unfold g; omega)
    dsimp only [g] at v
    rw [inverse step h,Bool.or_eq_true,decide_eq_true_eq] at v
    have := visible_le (x i) (min 49 (h+(s (i+1)-s i))) (min_le_left _ _)
    rcases v with bad|ok
    · omega
    exact ih (by omega) _ _ _ (min_le_left _ _) (by omega) (by omega) ok

theorem Word.sum (v : Word s i j w) : s i+w.sum = s j := by
  induction v with
  | start => simp
  | step _ _ ih => rw [List.sum_cons]; omega

theorem Word.origin (v : Word s i j w) (d : Diagram x s N) (top : j ≤ N)
    (h : ℕ) (width : h ≤ 49) :
    ∃ k ≤ 49, Collatz.Hits.origin (x j%2^h) h w = (x i%2^k,k) := by
  induction v generalizing h with
  | start => exact ⟨h,width,rfl⟩
  | @step j w g old eq ih =>
    have step := d.gap j top
    rw [eq,Nat.add_sub_cancel_left] at step
    rw [Collatz.Hits.origin]
    dsimp only
    rw [inverse step h]
    exact ih (by omega) _ (min_le_left _ _)

end Collatz.Hits
