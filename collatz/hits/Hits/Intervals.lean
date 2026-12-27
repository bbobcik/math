module

public import Hits.Geometric
import Mathlib.Tactic.Linarith

/-! # The two kinds of interval before a loss of five -/

@[expose] public section
namespace Collatz.Hits
open Real Triples
variable {x s p : ℕ → ℕ} {a b N : ℕ}

private theorem doubles {a b : ℕ} (p : 0 < a) (q : 0 < b)
    (le : log 2+log a ≤ log b) : 2*a ≤ b := by
  rw [← log_mul (by norm_num) (by positivity)] at le
  exact_mod_cast (log_le_log_iff (by positivity) (by positivity)).mp le

theorem expanding (cert : joint [] 89 = true) (d : Diagram x s N)
    (l : a ≤ b) (h : b ≤ N) (high : High x a b) (free : Free s a b)
    (floorQ : ∀ j, a ≤ j → j ≤ b → score x s a-score x s j ≤ 4) :
    (err x s b-err x s a)*54000 ≤ 640 := by
  have two := logTwo
  have three := (lt_div_iff₀ (by linarith : 0 < log 2)).mp slope_range.1
  suffices (err x s b-err x s a)*54000 ≤ 2*((320:ℕ):ℝ) by norm_num at this; exact this
  apply block_sum d l h high
  left
  intro i left right
  have r := free_bound cert d (by omega : i ≤ i+320) (by omega)
    (free.sub left right.le)
  have f := four d left (by omega)
  have z := floorQ (i+320) (by omega) right.le
  unfold weight at r
  have cost : s (i+320) ≤ s i+490 := by omega
  have cmp := mul_le_mul_of_nonneg_right
    (show (s (i+320):ℝ) ≤ s i+490 by exact_mod_cast cost) (by linarith : 0 ≤ log 2)
  have u := err_mono d (by omega : i ≤ i+320) (by omega)
  unfold err at u
  push_cast at u
  apply doubles (by have := high i left (by omega); omega)
    (by have := high (i+320) (by omega) right; omega)
  linarith

theorem contracting (d : Diagram x s N)
    (l : a ≤ b) (h : b ≤ N) (high : High x a b) (run : Run s p a b) :
    (err x s b-err x s a)*54000 ≤ 128 := by
  have two := logTwo
  have three := (div_lt_iff₀ (by linarith : 0 < log 2)).mp slope_range.2
  suffices (err x s b-err x s a)*54000 ≤ 2*((64:ℕ):ℝ) by norm_num at this; exact this
  apply block_sum d l h high
  right
  intro i left right
  have r : Run s p i (i+64) :=
    ⟨fun j u v => run.phase j (by omega) (by omega),
      fun j u v => run.advance j (by omega) (by omega),
      fun j u v => run.gap j (by omega) (by omega)⟩
  have bottom := (r.pattern (by omega)).bottom i le_rfl (by omega)
  have cost : s i+106 ≤ s (i+64) := by omega
  have cmp := mul_le_mul_of_nonneg_right
    (show (s i:ℝ)+106 ≤ s (i+64) by exact_mod_cast cost) (by linarith : 0 ≤ log 2)
  have u := err_high d (by omega : i ≤ i+64) (by omega)
    (fun j m n => high j (by omega) (by omega))
  unfold err at u
  push_cast at u
  apply doubles (by have := high (i+64) (by omega) right; omega)
    (by have := high i left (by omega); omega)
  linarith

end Collatz.Hits
