import Profile.Bins

/-!
# Sharp total variation, with the exact binomial peak

For a fixed depth k, the correction is a multiple of the first
difference of the binomial probabilities. We identify its sum norm
by duality. In the covariance identity, the optimal sign changes at
the mean of k+1 trials. Its first difference therefore selects a
mode of the k-trial distribution. This also handles the two-mode case.

The total variation convention here is one half of the sum norm.
-/
set_option autoImplicit false
noncomputable section
namespace Collatz.Profile
open Finset

/-- Total variation on the finite union of the two supports. In
particular, the unshifted comparison needs only bins zero through k. -/
def tv (k : ℕ) (x : ℤ) : ℝ :=
  (∑ i ∈ range (k+1), |bin k x i - chance k i|) / 2

/-- No bounded test can see more than twice the total variation. -/
theorem tv_bound (k : ℕ) (x : ℤ) (Z : ℕ → ℝ) (hz : Test Z) :
    |uniform k x Z - smooth k Z 0| ≤ 2 * tv k x := by
  rw [difference_sum, tv, mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
  intro i _
  rw [abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) (hz i)

/-- The sign of the discrepancy realizes the preceding bound. -/
theorem tv_attained (k : ℕ) (x : ℤ) :
    ∃ Z : ℕ → ℝ, Test Z ∧ uniform k x Z - smooth k Z 0 = 2 * tv k x := by
  let F := fun i => bin k x i - chance k i
  refine ⟨signs F, signs_test F, ?_⟩
  rw [difference_sum,tv,mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  exact sum_congr rfl fun i _ => signs_mul F i

/-- Step from −1 to +1 immediately after bin m. -/
def threshold (m i : ℕ) : ℝ := if m < i then 1 else -1

/-- This is an admissible test for both signed comparisons. -/
theorem threshold_test (m : ℕ) : Test (threshold m) := by
  intro i
  unfold threshold
  split <;> norm_num

/-- Its difference is supported on exactly one bin. Smoothing that
difference gives twice the probability of the bin. -/
theorem threshold_value (k m : ℕ) :
    diff (smooth k (threshold m)) 0 = 2 * chance k m := by
  have he : diff (threshold m) = fun i => 2 * exactly m i := by
    funext i
    unfold diff threshold exactly
    split_ifs <;> first | omega | norm_num
  rw [← smooth_diff,he,smooth_mul]
  simp only [smooth_single]

/-- At this integer threshold, multiplication by the centered count
is the same as taking its absolute value. Equality at the mean gives
zero, so either possible sign there is valid. -/
private theorem optimal_sign (k i : ℕ) :
    center (k+1) i * threshold ((k+1)/4) i = |center (k+1) i| := by
  unfold center threshold
  split
  next h =>
    have hu : (k:ℝ)+1 ≤ 4*(i:ℝ) := by exact_mod_cast (show k+1 ≤ 4*i by omega)
    rw [abs_of_nonneg (by rw [Nat.cast_succ]; linarith),mul_one]
  next h =>
    have hu : 4*(i:ℝ) ≤ k+1 := by exact_mod_cast (show 4*i ≤ k+1 by omega)
    rw [abs_of_nonpos (by rw [Nat.cast_succ]; linarith),mul_neg_one]

/-- Exact optimum for the first difference over all tests bounded by
one. The variance factor is positive already at k=0. -/
theorem diff_peak (k : ℕ) (Z : ℕ → ℝ) (hz : Test Z) :
    |diff (smooth k Z) 0| ≤ 2 * chance k ((k+1)/4) := by
  -- The sign of the centered count changes at (k+1)/4. At equality the
  -- covariance term vanishes, so either sign at a tie is admissible.
  let T := threshold ((k+1)/4)
  have he (j : ℕ) : |center (k+1) j * Z j| ≤ center (k+1) j * T j := by
    rw [abs_mul, show center (k+1) j * T j = _ from optimal_sign k j]
    exact mul_le_of_le_one_right (abs_nonneg _) (hz j)
  have hu := smooth_mono (k+1) 0 (F:=fun j => center (k+1) j * Z j)
    (G:=fun j => center (k+1) j * T j) fun j _ _ => (le_abs_self _).trans (he j)
  have hl := smooth_mono (k+1) 0 (F:=fun j => (-1) * (center (k+1) j * Z j))
    (G:=fun j => center (k+1) j * T j) fun j _ _ => by
      rw [neg_one_mul]
      exact (neg_le_abs _).trans (he j)
  rw [smooth_mul] at hl
  simp only [covariance,T,threshold_value,neg_one_mul] at hu hl
  -- The covariance and the derivative differ by a positive variance factor.
  -- Cancelling it transfers optimality of the threshold to the derivative.
  have hp : 0 < ((k:ℝ)+1) * variance := by unfold variance; positivity
  apply le_of_mul_le_mul_left _ hp
  rw [← abs_of_pos hp, ← abs_mul,abs_le,abs_of_pos hp]
  exact ⟨neg_le.mp hl,hu⟩

/-- The selected bin really is maximal, without assuming a unique mode.
When k+1 is a multiple of four there is a second maximizer. -/
theorem peak (k m : ℕ) : chance k m ≤ chance k ((k+1)/4) := by
  have h := diff_peak k _ (threshold_test m)
  rw [threshold_value] at h
  linarith [(le_abs_self _).trans h]

/-- The correction term on the step test is attained with its sign.
The error estimate holds on either side of the main term. -/
theorem variation :
    ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, ∀ x : ℤ, ¬3 ∣ x →
      |tv k x - |correction x| * chance k ((k+1)/4)| ≤ C / ((k:ℝ)+1) := by
  obtain ⟨C,hC,h⟩ := all_tests
  refine ⟨C/2, by positivity, ?_⟩
  intro k x hx
  have he (Z) (hz : Test Z) :
      |(uniform k x Z - smooth k Z 0) - correction x * diff (smooth k Z) 0| ≤
        C / ((k:ℝ)+1) := by
    rw [sub_sub,le_div_iff₀ (by positivity),mul_comm]
    exact h k x hx Z hz
  -- Use the optimizing test for the actual discrepancy to bound it above. The
  -- complementary estimate below uses the optimizer for the trial derivative.
  obtain ⟨Z,hz,hu⟩ := tv_attained k x
  have hu' := (abs_le.mp (he Z hz)).2
  rw [hu] at hu'
  have hm := mul_le_mul_of_nonneg_left (diff_peak k Z hz) (abs_nonneg (correction x))
  rw [← abs_mul] at hm
  have hp := (le_abs_self _).trans hm
  -- For the reverse inequality choose a step at the mode, even when
  -- the actual finite distribution has its maximum elsewhere.
  let T := threshold ((k+1)/4)
  have hl := (abs_sub_abs_le_abs_sub (correction x * diff (smooth k T) 0)
    (uniform k x T - smooth k T 0))
  rw [abs_sub_comm (correction x * _)] at hl
  have hl' := hl.trans (he T (threshold_test _))
  have ht := tv_bound k x T (threshold_test _)
  rw [abs_mul, show diff (smooth k T) 0 = _ from threshold_value k ((k+1)/4)] at hl'
  have hn := mul_le_mul_of_nonneg_left (le_abs_self (2 * chance k ((k+1)/4)))
    (abs_nonneg (correction x))
  rw [show C/2 / ((k:ℝ)+1) = C / ((k:ℝ)+1) / 2 by ring, abs_le]
  constructor <;> linarith only [hu',hp,hl',ht,hn]

end Collatz.Profile
