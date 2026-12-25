import Profile.Coefficients

/-!
# Error on tests after passing to the limiting coefficients

For a fixed number of terms, the convergence of each coefficient is
faster than any inverse power of the smoothing width. A crude bound
by 2^j on differences of a bounded test is enough for this replacement.

We keep the desired number of inverse square roots m separate from
the number of removed terms r. For bounded tests m=r works. For a
singleton m=r+1 works, because a singleton is itself a first difference
of a bounded function. The next file converts these tests to explicit
coefficient estimates with their finite summation ranges.
-/
set_option autoImplicit false
noncomputable section
namespace Collatz.Profile
open Finset

/-- At each of r steps split the trials to gain a fresh difference.
The witness C is fixed before the input test Z, as required for
choosing the signs of the errors after seeing the root. -/
theorem regular_orders (r m : ℕ) {A : ℝ} (ha : 0 < A) :
    ∃ C : ℝ, 0 < C ∧ ∀ Z : ℕ → ℝ, Regular m A Z → Regular (m+r) C (delta r Z) := by
  induction r with
  | zero => exact ⟨A,ha,fun _ h => h⟩
  | succ r ih =>
    obtain ⟨C,hC,h⟩ := ih
    refine ⟨2^(m+r+1)*(3*C),by positivity,?_⟩
    intro Z hz
    rw [← add_assoc,delta]
    exact (h Z hz).diff hC

/-- Without using any smoothing at all, one difference costs at most
a factor of two. This includes differences beyond the old last bin. -/
theorem delta_bound (j : ℕ) {Z : ℕ → ℝ} (hz : Test Z) : ∀ i, |delta j Z i| ≤ 2^j := by
  induction j with
  | zero => simpa only [Test,delta,pow_zero] using hz
  | succ j ih =>
    intro i
    rw [delta,diff,pow_succ]
    exact (abs_sub _ _).trans ((add_le_add (ih (i+1)) (ih i)).trans_eq (by ring))

/-- Error after substituting every limiting coefficient. The index r
is the number of terms. For the polynomial of degree s in the paper
we take r = s+1. -/
def orderError (r k : ℕ) (x : ℤ) (Z : ℕ → ℝ) : ℝ :=
  hist k x Z - ∑ j ∈ range r, smooth k (delta j Z) 0 * coefficient j x

/-- Compare the exact finite approximation with the limit version.
Only r terms are being changed. Thus no convergence in the order j
is implicit in this bound. -/
theorem replace_coefficients (r m : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ k x, ∀ Z : ℕ → ℝ, Test Z →
      width k^m * |orderError r k x Z - errorAt r k x Z| ≤ C := by
  choose B hB hb using coefficient_moment m
  -- Adding one also covers the empty coefficient sum.
  refine ⟨1 + ∑ j ∈ range r, 2^j * B j,?_,?_⟩
  · exact add_pos_of_pos_of_nonneg zero_lt_one
      (sum_nonneg fun j _ => mul_nonneg (by positivity) (hB _).le)
  intro k x Z hz
  have hw := width_pos k
  rw [orderError,finite_terms,sub_sub_sub_cancel_left,← sum_sub_distrib]
  refine (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (pow_nonneg hw.le m)).trans ?_
  rw [mul_sum]
  refine le_add_of_nonneg_of_le zero_le_one (sum_le_sum fun j _ => ?_)
  rw [← mul_sub,abs_mul,mul_left_comm]
  exact mul_le_mul (smooth_bound k 0 fun i _ _ => delta_bound j hz i)
    (hb j k x) (by positivity) (by positivity)

/-- Combine the finite Taylor estimate and the coefficient tail.
The smoothing hypothesis is on the independent trials alone. The
root may vary with the horizon and with the chosen test. -/
theorem limiting_expansion {r : ℕ} (hr : 0 < r) (m : ℕ) {A : ℝ} (ha : 0 < A) :
    ∃ C : ℝ, 0 < C ∧ ∀ k x, ∀ Z : ℕ → ℝ, Test Z →
      Regular m A (delta r Z) → width k^m * |orderError r k x Z| ≤ C := by
  obtain ⟨D,hD,hd⟩ := replace_coefficients r m
  obtain ⟨B,hB,hb⟩ := finite_expansion hr m A ha
  refine ⟨D+B,by positivity,?_⟩
  intro k x Z hz h
  have he := abs_add_le (orderError r k x Z - errorAt r k x Z) (errorAt r k x Z)
  rw [sub_add_cancel] at he
  refine (mul_le_mul_of_nonneg_left he (pow_nonneg (width_pos k).le m)).trans ?_
  rw [mul_add]
  exact add_le_add (hd k x Z hz) (hb k x Z h)

/-- The dual estimate for the sum norm. It is important here that
the constant is unchanged if Z depends on the entire error vector. -/
theorem order_tests (s : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ k x, ∀ Z : ℕ → ℝ, Test Z →
      width k^(s+1) * |orderError (s+1) k x Z| ≤ C := by
  obtain ⟨A,ha,ht⟩ := regular_orders (s+1) 0 zero_lt_one
  rw [zero_add] at ht
  obtain ⟨C,hC,h⟩ := limiting_expansion (Nat.succ_pos s) (s+1) ha
  exact ⟨C,hC,fun k x Z hz => h k x Z hz (ht Z hz.regular)⟩

/-- The extra half-power in the local estimate comes from the
singleton. It is uniform in the requested bin, including either edge. -/
theorem order_singletons (s : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ k x i,
      width k^(s+2) * |orderError (s+1) k x (exactly i)| ≤ C := by
  obtain ⟨A,ha,ht⟩ := regular_orders (s+1) 1 (by norm_num : (0:ℝ) < 6)
  rw [show 1+(s+1) = s+2 by omega] at ht
  obtain ⟨C,hC,h⟩ := limiting_expansion (Nat.succ_pos s) (s+2) ha
  refine ⟨C,hC,fun k x i => h k x (exactly i) ?_ (ht _ (singleton_regular i))⟩
  intro j
  unfold exactly
  split <;> norm_num

end Collatz.Profile
