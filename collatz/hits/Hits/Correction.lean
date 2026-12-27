module

public import Hits.Weight
public import Hits.ShortBudget
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The accumulated correction in natural logarithms

A step costs at most 1/(3x). Two blocks of equal length can be
compared term by term when the corresponding inputs double.
-/

@[expose] public section
namespace Collatz.Hits
open Real Triples
noncomputable section

def err (x s : ℕ → ℕ) (j : ℕ) := log (x j) + s j * log 2 - j * log 3

variable {x s : ℕ → ℕ} {N i j : ℕ}

theorem logTwo : (1:ℝ)/2 ≤ log 2 := by
  have h := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2⁻¹)
  rw [log_inv] at h
  linarith

theorem err_step (d : Diagram x s N) (h : i < N) :
    0 ≤ err x s (i+1)-err x s i ∧ err x s (i+1)-err x s i ≤ 1/(3*(x i:ℝ)) := by
  have xpos : 0 < (x i:ℝ) := by exact_mod_cast (show 0 < x i by have := d.odd i h.le; omega)
  have ypos : 0 < (x (i+1):ℝ) := by exact_mod_cast (show 0 < x (i+1) by have := d.odd (i+1) h; omega)
  have eq : 3*(x i:ℝ)+1 = 2^(s (i+1)-s i)*(x (i+1):ℝ) := by exact_mod_cast d.gap i h
  have e : err x s (i+1)-err x s i = log ((3*(x i:ℝ)+1)/(3*x i)) := by
    rw [log_div (by positivity) (by positivity),eq,log_mul (by positivity) (by positivity),
      log_pow,log_mul (by positivity) (by positivity),Nat.cast_sub (d.rise i h).le]
    unfold err
    push_cast
    ring
  rw [e,add_div,div_self (by positivity : 3*(x i:ℝ) ≠ 0)]
  constructor
  · exact log_nonneg (le_add_of_nonneg_right (by positivity))
  linarith [log_le_sub_one_of_pos (by positivity : 0 < 1+1/(3*(x i:ℝ)))]

theorem err_mono (d : Diagram x s N) (l : i ≤ j) (h : j ≤ N) : err x s i ≤ err x s j := by
  induction j,l using Nat.le_induction with
  | base => exact le_rfl
  | succ k _ ih => exact (ih (by omega)).trans (sub_nonneg.mp (err_step d h).1)

def High (x : ℕ → ℕ) (a b : ℕ) := ∀ j, a ≤ j → j < b → 18000 ≤ x j

theorem err_high (d : Diagram x s N) (l : i ≤ j) (h : j ≤ N) (high : High x i j) :
    (err x s j-err x s i)*54000 ≤ (j:ℝ)-i := by
  induction j,l using Nat.le_induction with
  | base => simp
  | succ k a ih =>
    have prev := ih (by omega) (fun u l r => high u l (by omega))
    have low : (18000:ℝ) ≤ x k := by exact_mod_cast high k a (by omega)
    have step := (err_step d h).2.trans (one_div_le_one_div_of_le
      (by norm_num : (0:ℝ) < 54000) (by linarith))
    push_cast
    linarith

theorem small_err (cov : Covered 0 9000) (p : Path x N) (d : Diagram x s N)
    (l : i ≤ N) (low : x i < 18000) :
    2*(err x s N-err x s i) ≤ log 2 := by
  have a := (small_tail cov p d i l low).1
  let A := (x N:ℝ)*2^(s N-s i)
  let B := (x i:ℝ)*3^(N-i)
  have np : 0 < (x N:ℝ) := by exact_mod_cast (show 0 < x N by have := p.live N le_rfl; omega)
  have ip : 0 < (x i:ℝ) := by exact_mod_cast (show 0 < x i by have := p.live i l; omega)
  have pa : 0 < A := by unfold A; positivity
  have pb : 0 < B := by unfold B; positivity
  have e : A*5 ≤ B*7 := by unfold A B; exact_mod_cast a
  have cmp : A^2 ≤ 2*B^2 := by nlinarith [mul_le_mul_of_nonneg_right e (by positivity : 0 ≤ B*7+A*5)]
  have u := log_le_log (by positivity) cmp
  rw [log_mul (by norm_num : (2:ℝ) ≠ 0) (by positivity : B^2 ≠ 0),log_pow,log_pow] at u
  unfold A B at u
  rw [log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
    log_pow,log_pow,Nat.cast_sub (d.mono i N l le_rfl),Nat.cast_sub l] at u
  unfold err
  norm_num at u
  linarith

end
end Collatz.Hits
