import Profile.Expansion

/-!
# The corrected binomial law

Normalize by the true level mass. Replacing the finite shift by h(x)
costs less than any polynomial order, so the two smoothing orders apply
unchanged. The all-tests estimate controls the sum norm by choosing a
sign in each bin. A singleton has an extra order of smoothing, giving
the stronger local estimate.
-/
set_option autoImplicit false
noncomputable section
namespace Collatz.Profile
open Real

/-- Error under the probability law of a uniform pruned leaf, tested
against Z. The positive sign in front of the difference corresponds to
a right shift of the binomial mass by one. -/
def residual (k : ℕ) (x : ℤ) (Z : ℕ → ℝ) : ℝ :=
  uniform k x Z - (smooth k Z 0 + correction x * diff (smooth k Z) 0)

/-- Rapid decay absorbs every fixed polynomial in the width.
This step is used for both the mean shift and each higher coefficient. -/
theorem width_rate {B c : ℝ} (hB : 0 < B) (hc : 0 < c) (m : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, width k^m * (B * rate c k) ≤ C := by
  have hp := rate_pos (c/2) 0
  refine ⟨B * exp ((m:ℝ)^2 / (2*c)) * rate (c/2) 0, by positivity, ?_⟩
  intro k
  have hw : width k ≤ 2 + (k:ℝ) := by
    unfold width
    rw [sqrt_le_left (by positivity)]
    nlinarith [Nat.cast_nonneg (α:=ℝ) k]
  have hq := rate_pos c k
  refine (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (width_pos k).le hw m) (by positivity : 0 ≤ B * rate c k)).trans ?_
  rw [mul_left_comm, mul_assoc]
  exact mul_le_mul_of_nonneg_left ((rate_weight hc m k).trans
    (mul_le_mul_of_nonneg_left (rate_mono (by positivity) (Nat.zero_le k)) (by positivity)))
    hB.le

/-- At every fixed polynomial scale the shift converges uniformly.
At depth zero the width is one, so no division by zero occurs. -/
theorem shift_moment (m : ℕ) :
    ∃ B : ℝ, 0 < B ∧ ∀ k : ℕ, ∀ x : ℤ, ¬3 ∣ x →
      width k^m * |shift k x - correction x| ≤ B := by
  obtain ⟨B,c,hB,hc,h⟩ := uniform_shift
  obtain ⟨C,hC,hc'⟩ := width_rate hB hc m
  exact ⟨C,hC,fun k x hx =>
    (mul_le_mul_of_nonneg_left (h k x hx) (pow_nonneg (width_pos k).le m)).trans (hc' k)⟩

/-- An exact separation of the two normalization errors. -/
theorem residual_eq (k : ℕ) (x : ℤ) (hx : ¬3 ∣ x) (Z : ℕ → ℝ) :
    residual k x Z = remainder k x Z / total k x +
      (shift k x - correction x) * diff (smooth k Z) 0 := by
  have hp := total_pos k x hx
  unfold residual remainder uniform shift
  field_simp
  ring

/-- A common error constant works for any family of bounded tests
whose smoothed second differences have the indicated bound. -/
theorem corrected (m : ℕ) (A : ℝ) (ha : 0 < A) :
    ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, ∀ x : ℤ, ¬3 ∣ x → ∀ Z : ℕ → ℝ, Test Z →
      Regular m A (diff (diff Z)) → width k^m * |residual k x Z| ≤ C := by
  obtain ⟨a,_,ha',_,ht⟩ := profile_bounds
  obtain ⟨B,hB,hb⟩ := expansion m A ha
  obtain ⟨D,hD,hd⟩ := shift_moment m
  refine ⟨B/a + D*2, by positivity, ?_⟩
  intro k x hx Z hz hr
  have hp := total_pos k x hx
  have hw := width_pos k
  -- Here the crude bound two suffices. The error in the coefficient already
  -- decays faster than any power of the width.
  have he : |diff (smooth k Z) 0| ≤ 2 := by
    have hu (i : ℕ) : |smooth k Z i| ≤ 1 :=
      smooth_bound k i fun j _ _ => hz j
    exact (abs_sub _ _).trans ((add_le_add (hu 1) (hu 0)).trans_eq (by norm_num))
  rw [residual_eq k x hx]
  refine (mul_le_mul_of_nonneg_left (abs_add_le _ _) (pow_nonneg hw.le m)).trans ?_
  rw [mul_add,abs_div,abs_of_pos hp,← mul_div_assoc,abs_mul,← mul_assoc]
  exact add_le_add (div_le_div₀ hB.le (hb k x Z hr) ha' ((ht _ hx).2.2 k).1)
    (mul_le_mul (hd k x hx) he (abs_nonneg _) hD.le)

/-- The dual sum-norm estimate. Test functions may depend on the
particular depth and root because they follow the universal constant. -/
theorem all_tests :
    ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, ∀ x : ℤ, ¬3 ∣ x → ∀ Z : ℕ → ℝ, Test Z →
      ((k:ℝ)+1) * |residual k x Z| ≤ C := by
  -- Two applications of the smoothing estimate control the second difference for
  -- a bounded test. Squared width is exactly k+1.
  obtain ⟨C,hC,h⟩ := corrected 2 (2^(1+1) * (3*(2^(0+1)*(3*1)))) (by norm_num)
  refine ⟨C,hC,?_⟩
  intro k x hx Z hz
  rw [← width_sq k]
  exact h k x hx Z hz ((hz.regular.diff zero_lt_one).diff (by norm_num))

/-- The probability of a single odd count at a uniform leaf. -/
def bin (k : ℕ) (x : ℤ) (m : ℕ) := uniform k x (exactly m)

/-- The independent mass shifted one place to the right. At zero its
value must be zero, not the value obtained by truncated subtraction. -/
def previous (k : ℕ) : ℕ → ℝ
  | 0 => 0
  | m+1 => chance k m

/-- Independent smoothing of a singleton at position zero is precisely
its probability in the product model. -/
theorem smooth_single (k m : ℕ) : smooth k (exactly m) 0 = chance k m := by
  simp only [smooth_avg,zero_add,chance]

/-- At position one the singleton sees the shifted binomial mass. -/
theorem smooth_previous (k m : ℕ) : smooth k (exactly m) 1 = previous k m := by
  rw [smooth_avg]
  cases m with
  | zero =>
    simp [exactly,previous,MathFind.Bridge.avg_const]
  | succ m =>
    simp [previous,chance,exactly,add_comm 1]

/-- Local error of order (k+1)^(−3/2), including m=0 and the extra
bin m=k+1 created by the signed comparison. -/
theorem local_law :
    ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, ∀ x : ℤ, ¬3 ∣ x → ∀ m : ℕ,
      ((k:ℝ)+1) * √((k:ℝ)+1) *
        |bin k x m - (chance k m + correction x * (previous k m - chance k m))| ≤ C := by
  -- A singleton starts with one power saved, so the same two applications now
  -- give three powers instead of two.
  obtain ⟨C,hC,h⟩ := corrected 3 (2^(2+1) * (3*(2^(1+1)*(3*6)))) (by norm_num)
  refine ⟨C,hC,?_⟩
  intro k x hx m
  have hz : Test (exactly m) := by intro i; unfold exactly; split <;> norm_num
  have he := h k x hx _ hz (((singleton_regular m).diff (by norm_num)).diff (by norm_num))
  rw [pow_succ, width_sq, residual, diff, smooth_single, smooth_previous] at he
  exact he

end Collatz.Profile
