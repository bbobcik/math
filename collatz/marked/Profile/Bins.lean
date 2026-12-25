import Profile.Law

/-!
# Reading tests as finite sums of probabilities

We spell out the binomial mass and the two finite summation ranges.
Both probability laws are supported on [0,k]. The signed correction
can place mass at k+1, so that comparison needs one additional bin.
Neither calculation takes an absolute value until all contributions
to the same count have been added.
-/
set_option autoImplicit false
noncomputable section
namespace Collatz.Profile
open MathFind.Bridge Finset

/-- Identify the independent word law with the familiar binomial formula.
For m > k the binomial coefficient is zero. Truncation of k−m in the
exponent is harmless only because that coefficient already vanishes. -/
theorem binomial (k m : ℕ) :
    chance k m = (k.choose m : ℝ) * (1/4:ℝ)^m * (3/4:ℝ)^(k-m) := by
  induction k generalizing m with
  | zero =>
    cases m <;> simp [chance,avg,ones,exactly]
  | succ k ih =>
    cases m with
    | zero =>
      simp [chance_zero,q]
    | succ m =>
      rw [chance_step, ih, ih, Nat.choose_succ_succ, Nat.cast_add, Nat.succ_sub_succ_eq_sub]
      by_cases h : m < k
      · have he : (3/4:ℝ)^(k-m) = (3/4:ℝ)^(k-(m+1)) * (3/4:ℝ) := by
          conv => lhs; rw [show k-m=k-(m+1)+1 by omega, pow_succ]
        rw [he,pow_succ (1/4:ℝ)]
        unfold q
        ring
      · rw [Nat.choose_eq_zero_of_lt (by omega : k < m+1), Nat.cast_zero, pow_succ (1/4:ℝ)]
        ring

/-- A point mass in a finite set reads out exactly one term. -/
private theorem read_bin (N j : ℕ) (hj : j < N) (Z : ℕ → ℝ) :
    (∑ i ∈ range N, Z i * exactly i j) = Z j := by
  simp [exactly, mul_ite, hj]

/-- Sum over tests before summing over leaves. This is a finite
identity, so it requires no integrability assumption. -/
private theorem hist_sum (k : ℕ) (x : ℤ) (N : ℕ) (F : ℕ → ℕ → ℝ) :
    hist k x (fun j => ∑ i ∈ range N, F i j) = ∑ i ∈ range N, hist k x (F i) := by
  induction N with
  | zero => simp [hist,pruned]
  | succ N ih => simp only [sum_range_succ,hist_add,ih]

/-- At every depth the pruned law as a sum over bins. No use is made
of the value of the test after bin k. -/
theorem uniform_sum (k : ℕ) (x : ℤ) (Z : ℕ → ℝ) (N : ℕ) (hn : k < N) :
    uniform k x Z = ∑ i ∈ range N, Z i * bin k x i := by
  -- Expand the test in singleton indicators only on the attainable counts. This
  -- avoids any infinite-dimensional interchange of sums.
  have he : hist k x Z =
      hist k x (fun j => ∑ i ∈ range N, Z i * exactly i j) :=
    hist_congr k x fun j hj => (read_bin N j (by omega) Z).symm
  unfold bin uniform
  rw [he, hist_sum _ _ N (fun i j => Z i * exactly i j), sum_div]
  exact sum_congr rfl fun i _ => by rw [hist_mul, mul_div_assoc]

/-- The same expansion under independent sampling, with optional
translation so that the extra bin in the correction is explicit. -/
theorem smooth_sum (k a : ℕ) (Z : ℕ → ℝ) (N : ℕ) (hn : a+k < N) :
    smooth k Z a = ∑ i ∈ range N, Z i * smooth k (exactly i) a := by
  simp_rw [smooth_avg, ← avg_mul]
  rw [← avg_sum _ _ (fun i w => Z i * exactly i (a+ones w))]
  apply avg_eqOn
  intro w hw
  have h := High.ones_le_length w
  exact (read_bin _ _ (by omega) _).symm

/-- The probability difference as an ordinary finite sum. Both laws
use the same support, so the last index here is k. -/
theorem difference_sum (k : ℕ) (x : ℤ) (Z : ℕ → ℝ) :
    uniform k x Z - smooth k Z 0 =
      ∑ i ∈ range (k+1), Z i * (bin k x i - chance k i) := by
  rw [uniform_sum k x Z (k+1) (by omega), smooth_sum k 0 Z (k+1) (by omega)]
  simp only [smooth_single,mul_sub,sum_sub_distrib]

/-- Signed residual at an individual count, with both boundary conventions. -/
def binError (k : ℕ) (x : ℤ) (i : ℕ) : ℝ :=
  bin k x i - (chance k i + correction x * (previous k i - chance k i))

/-- The correction can put mass at k+1. Include it even when the
test is defined by the sign of the error at the two original laws. -/
theorem residual_sum (k : ℕ) (x : ℤ) (Z : ℕ → ℝ) :
    residual k x Z = ∑ i ∈ range (k+2), Z i * binError k x i := by
  -- Use k+2 terms for all three laws. The shifted binomial can reach k+1 even
  -- though both original laws vanish there.
  rw [residual, diff, uniform_sum k x Z (k+2) (by omega),
    smooth_sum k 0 Z (k+2) (by omega), smooth_sum k 1 Z (k+2) (by omega)]
  simp only [smooth_single,smooth_previous,← sum_sub_distrib,mul_sum,← sum_add_distrib]
  exact sum_congr rfl fun i _ => by unfold binError; ring

/-- Choosing one sign for each bin realizes the full sum norm. -/
def signs (F : ℕ → ℝ) (i : ℕ) : ℝ := if F i < 0 then -1 else 1

/-- The sign at zero is arbitrary. Choosing +1 keeps every value a unit. -/
theorem signs_test (F : ℕ → ℝ) : Test (signs F) := by
  intro i
  unfold signs
  split <;> norm_num

/-- This is where the passage from a single test to the sum norm occurs. -/
theorem signs_mul (F : ℕ → ℝ) (i : ℕ) : signs F i * F i = |F i| := by
  unfold signs
  split
  next h => rw [abs_of_neg h,neg_one_mul]
  next h => rw [abs_of_nonneg (not_lt.mp h),one_mul]

/-- The corrected approximation in sum norm, with all constants fixed
before either the depth or the root. -/
theorem sum_law :
    ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, ∀ x : ℤ, ¬3 ∣ x →
      ((k:ℝ)+1) * (∑ i ∈ range (k+2), |binError k x i|) ≤ C := by
  obtain ⟨C,hC,h⟩ := all_tests
  refine ⟨C,hC,?_⟩
  intro k x hx
  -- A single sign test realizes the absolute sum. Applying the pointwise
  -- estimate to each bin separately would give a weaker order.
  have he := h k x hx _ (signs_test (binError k x))
  rw [residual_sum] at he
  simp_rw [signs_mul] at he
  rwa [abs_of_nonneg (sum_nonneg fun _ _ => abs_nonneg _)] at he

end Collatz.Profile
