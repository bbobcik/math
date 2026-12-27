module

public import Hits.Witness
public import Hits.Attainment
import Mathlib.Tactic.Linarith

/-! # Exact rounding and failure at both adjacent cutoffs -/

@[expose] public section
namespace Collatz.Hits
open Triples Real

/-- Two strict integer power comparisons locate the floor without
evaluating either logarithm numerically. -/
theorem target_of_powers (n j a : ℕ) (size : j+a+1 = 2*n)
    (lo : 2^j < 3^n) (hi : 3^n < 2^(j+1)) : target n = a := by
  have lp : 0 < log 2 := log_pos (by norm_num)
  have l := log_lt_log (by positivity) (show (2 : ℝ)^j < 3^n by exact_mod_cast lo)
  have u := log_lt_log (by positivity) (show (3 : ℝ)^n < 2^(j+1) by exact_mod_cast hi)
  rw [log_pow,log_pow] at l u
  push_cast at u
  have eq : (j : ℝ)+a+1 = 2*n := by exact_mod_cast size
  have r : (j : ℝ) < Triples.slope*n := by
    unfold Triples.slope
    rw [div_mul_eq_mul_div,lt_div_iff₀ lp]
    linarith
  have s : Triples.slope*n < (j : ℝ)+1 := by
    unfold Triples.slope
    rw [div_mul_eq_mul_div,div_lt_iff₀ lp]
    linarith
  exact Nat.floor_eq_iff (by linarith : 0 ≤ (2-Triples.slope)*n) |>.mpr ⟨by linarith, by linarith⟩

theorem length_cutoff : ∃ x, Path x 18 ∧ count x 49 18 < target 18 := by
  obtain ⟨x,p,_,h⟩ := short
  exact ⟨x,p,by rw [h,target_of_powers 18 28 7 (by decide) (by decide) (by decide)]; decide⟩

/-- The same 925-step path works for every narrower window. -/
theorem width_cutoff :
    ∃ x, Path x 925 ∧ ∀ K ≤ 48, count x K 925 < target 925 := by
  obtain ⟨x,p,_,h⟩ := narrow
  refine ⟨x,p,fun K le => (mono x 925 le).trans_lt ?_⟩
  rw [h,target_of_powers 925 1466 383 (by decide) (by decide +kernel) (by decide +kernel)]
  decide

end Collatz.Hits
