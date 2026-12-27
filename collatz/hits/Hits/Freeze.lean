module

public import Hits.Alignment

/-! # The constant continuation and the score test after refinement -/

@[expose] public section
namespace Collatz.Hits
open Triples
variable {x s : ℕ → ℕ} {N i j : ℕ} {w : List ℕ}

def flatPhase : ℕ → ℕ := fun _ => 0
theorem flatCycle : Cycle flatPhase := ⟨fun _ => (by decide : 0 ≤ 3),fun _ => rfl⟩

private theorem fixed :
    (List.range 128).all (fun i => conforms 0 (2*i+1) || 27 ≤ past 0 (2*i+1) 8 13) = true := by
  decide +kernel

theorem frozen (d : Diagram x s N) (top : j < N) (len : i+14 ≤ j)
    (pos : Positive (score x s) i j) (run : Follows s flatPhase (i+1) j) :
    Follows s flatPhase (i+1) (j+1) := by
  intro k a b
  rcases Nat.eq_or_lt_of_le (show k ≤ j by omega) with rfl|lt
  · have odd := d.odd k (by omega)
    have h := List.all_eq_true.mp fixed (x k%256/2) (List.mem_range.mpr (by omega))
    rw [show 2*(x k%256/2)+1 = x k%2^8 by omega,Bool.or_eq_true] at h
    rcases h with same|many
    · simp only [conforms,decide_eq_true_eq] at same
      have g := (next_gap (d.gap k top) (d.odd (k+1) top)
        (show x k ≡ x k%2^8 [MOD 2^8] from (Nat.mod_mod _ _).symm)
        (by decide : gapOf 0 < 8) same.1 same.2).1
      have := d.rise k top
      change s (k+1) = s k+gapOf 0
      omega
    have pastCost := past_le d flatCycle 13 8 len (by omega) run
    change (past 0 (x k%2^8) 8 13 : ℤ) ≤ _ at pastCost
    have high := pos k (by omega) le_rfl
    have bound : ∀ l, i+1 ≤ l → l ≤ k → score x s l ≤ score x s i+1 := by
      intro l low hi
      induction l,low using Nat.le_induction with
      | base =>
        have u := d.rise i (by omega)
        unfold score
        rw [count]
        omega
      | succ l low ih =>
        have g : s (l+1) = s l+2 := run l low hi
        specialize ih (by omega)
        unfold score at *
        rw [count]
        omega
    have := bound (k-13) (by omega) (by omega)
    simp only [decide_eq_true_eq] at many
    omega
  exact run k a lt

theorem lift_bits (x h : ℕ) :
    x%2^(h+1) = x%2^h ∨ x%2^(h+1) = x%2^h+2^h := by
  rw [pow_succ,Nat.mod_mul]
  rcases Nat.mod_two_eq_zero_or_one (x/2^h) with a|a <;> simp [a]

theorem check_bound (v : Word s i j w) (d : Diagram x s N) (top : j ≤ N)
    (pos : Positive (score x s) i j) {h n : ℕ}
    (ok : checkFive (x j%2^h) h w n = true) : score x s j-score x s i ≤ 4 := by
  induction n generalizing h with
  | zero =>
    simp only [checkFive,decide_eq_true_eq] at ok
    have := v.bound d top (q_gain x s) pos h
    omega
  | succ n ih =>
    rw [checkFive,Bool.or_eq_true,decide_eq_true_eq,Bool.and_eq_true] at ok
    rcases ok with a|⟨l,r⟩
    · have := v.bound d top (q_gain x s) pos h
      omega
    apply ih (h := h+1)
    rcases lift_bits (x j) h with e|e <;> rw [e] <;> assumption

end Collatz.Hits
