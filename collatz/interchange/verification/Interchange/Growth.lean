module

public import Interchange.Escape

/-! The block law supplies large lifts at complete block boundaries.
For arbitrary intermediate lengths a polynomial comparison suffices.
Only the ratio of a fixed linear bound to the initial value is needed. -/
@[expose] public section
noncomputable section
namespace Collatz.Interchange

theorem long_scale (C : ℝ) :
    ∃ M : ℕ, ∀ L ≥ M, ∃ j ≥ 2, 3*level (j+1) ≤ L ∧ L < 3*level (j+2) ∧
      C*((L:ℝ)+1) < (2:ℝ)^level j := by
  obtain ⟨N,ge⟩ := exists_nat_gt C
  refine ⟨max horizon (3*level (N+2)),?_⟩
  intro L h
  obtain ⟨j,hj,low,hi⟩ := level_range _ ((le_max_left ..).trans h)
  refine ⟨j,hj,low,hi,?_⟩
  have large := (le_max_right ..).trans h
  have lt : N < j := lt_of_not_ge (fun e => by
    have := level_le (Nat.add_le_add_right e 2)
    omega)
  have size := level_size j
  have term : N*(L+1) ≤ 2^level j := by
    apply (Nat.mul_le_mul (by omega : N ≤ level j)
      (le_trans hi (Nat.mul_le_mul_left 3 (level_polynomial j)))).trans
    rw [mul_left_comm,← pow_succ']
    exact (Nat.mul_le_mul_right _ (by decide : 3 ≤ 2^64)).trans
      (scale_poly (level_large j) (by decide))
  exact (mul_lt_mul_of_pos_right ge (by positivity : 0 < (L:ℝ)+1)).trans_le
    (by exact_mod_cast term)

theorem History.dominate {V : ℕ → Bool} (h : History V) (C : ℝ) :
    ∃ M : ℕ, ∀ L ≥ M, ∀ n, realizes n (recordOf V L) → C*((L:ℝ)+1) < n := by
  obtain ⟨M,large⟩ := long_scale C
  refine ⟨M,fun L hL n a => ?_⟩
  obtain ⟨j,_,le,_,lt⟩ := large L hL
  exact lt.trans (by exact_mod_cast h.large (j := j) (by omega) a)

theorem val_bound {x s r : ℕ} (a : odds x s ≤ r) :
    val x s ≤ ((3:ℝ)/2)^r*(x+1) := by
  rw [div_pow,div_mul_eq_mul_div,le_div_iff₀ (by positivity),mul_comm]
  unfold val
  exact_mod_cast allowance a

theorem val_crude (x s : ℕ) : val x s ≤ 2^s*((x:ℝ)+1) :=
  (val_bound (odds_le x s)).trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by norm_num) (by norm_num) _) (by positivity))

theorem History.after_fixed {V : ℕ → Bool} (h : History V) (i : ℕ) (C : ℝ) :
    ∃ M : ℕ, ∀ L ≥ M, ∀ n, 0 < n → realizes (height n i) (recordOf V L) →
      C*((L:ℝ)+1) < n := by
  obtain ⟨M,large⟩ := h.dominate (2^i*2*C)
  refine ⟨M,fun L hL n pos a => ?_⟩
  have low := large L hL _ a
  have hi := val_crude n i
  have ge : (1:ℝ) ≤ n := by exact_mod_cast pos
  have e := mul_le_mul_of_nonneg_left ge (by positivity : 0 ≤ (2:ℝ)^i)
  unfold val at hi
  apply lt_of_mul_lt_mul_left _ (by positivity : (0:ℝ) ≤ 2^i*2)
  linarith only [low,hi,e]

/-- Every preset upper multiple of the length is eventually smaller
than the power of three permitted by a test. -/
theorem late_scale (C : ℝ) :
    ∃ M : ℕ, ∀ L ≥ M, ∃ j ≥ 2, 3*level (j+1) ≤ L ∧
      C*((L:ℝ)+1) < (3:ℝ)^level j := by
  obtain ⟨M,large⟩ := long_scale C
  refine ⟨M,fun L hL => ?_⟩
  obtain ⟨j,hj,le,_,lt⟩ := large _ hL
  exact ⟨j,hj,le,lt.trans_le (pow_le_pow_left₀ (by norm_num) (by norm_num) _)⟩

end Collatz.Interchange
