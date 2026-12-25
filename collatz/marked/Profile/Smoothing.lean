import Profile.Trials

/-!
# Each difference gains one inverse square root

We work with tests on nonnegative integers. A bound for all initial
counts is necessary because two independent stretches of trials will
be combined. For an arbitrary bounded test we start at order zero. A
singleton test is already the difference of a bounded step function,
so a bound on a single bin gains one more order at no extra cost.
-/
set_option autoImplicit false
noncomputable section
namespace Collatz.Profile
open Real

/-- Adding one keeps the scale nonzero even for an empty suffix. -/
def width (n : ℕ) := √((n:ℝ)+1)

/-- The scale is always positive, so we can divide by its powers. -/
theorem width_pos (n : ℕ) : 0 < width n := by unfold width; positivity

/-- Two powers of the width pay for one full factor of the depth. -/
theorem width_sq (n : ℕ) : width n ^ 2 = (n:ℝ)+1 := sq_sqrt (by positivity)

/-- Bounds of order (n+1)^(−m/2) for independent averages from every
starting count. The scale is kept on the left to minimize divisions. -/
def Regular (m : ℕ) (A : ℝ) (Z : ℕ → ℝ) : Prop :=
  ∀ n i : ℕ, width n ^ m * |smooth n Z i| ≤ A

/-- Averaging any bounded test starts the induction. -/
theorem Test.regular {Z : ℕ → ℝ} (hz : Test Z) : Regular 0 1 Z := by
  intro n i
  rw [pow_zero, one_mul]
  exact smooth_bound n i fun _ _ _ => hz _

/-- Remove the normalization and translate the initial count in the
one-difference bound. B is any positive uniform bound for the test. -/
theorem first_difference (n i : ℕ) (Z : ℕ → ℝ) {B : ℝ} (hB : 0 < B)
    (hz : ∀ j, |Z j| ≤ B) :
    width n * |diff (smooth n Z) i| ≤ 3 * B := by
  have ht : Test (fun j => B⁻¹ * Z (i+j)) := by
    intro j
    rw [abs_mul, abs_inv, abs_of_pos hB, inv_mul_le_iff₀ hB, mul_one]
    exact hz _
  have h := covariance_le n _ ht
  simp only [smooth_mul, diff, translate, add_zero, ← mul_sub, abs_mul, abs_inv,
    abs_of_pos hB] at h
  change B⁻¹ * |diff (smooth n Z) i| ≤ 3 / width n at h
  rw [inv_mul_le_iff₀ hB, ← mul_div_assoc, le_div_iff₀ (width_pos _)] at h
  rwa [mul_comm, mul_comm 3]

/-- Each part of a nearly equal split has width at least half the total.
This deliberately loose inequality includes zero and one trial. -/
private theorem half_width (n l : ℕ) (h : n ≤ l+l+1) :
    width n ≤ 2 * width l := by
  have hp := width_pos l
  rw [← sq_le_sq₀ (width_pos n).le (by positivity), mul_pow,width_sq,width_sq]
  have hl := Nat.cast_le (α:=ℝ) |>.mpr h
  push_cast at hl
  linarith [Nat.cast_nonneg (α:=ℝ) l]

/-- Pay for the old bound on one half and the new difference on the
other. The independence here concerns trials only, not Collatz paths. -/
theorem Regular.diff {m : ℕ} {A : ℝ} {Z : ℕ → ℝ} (h : Regular m A Z) (ha : 0 < A) :
    Regular (m+1) (2^(m+1) * (3*A)) (Profile.diff Z) := by
  intro n i
  -- Reserve a trials to gain a fresh difference and b trials to keep the m
  -- powers already saved. The width includes one even for an empty half.
  let a := n/2
  let b := n-a
  have he : a+b = n := by unfold b a; omega
  have ha' := half_width n a (by unfold a; omega)
  have hb' := half_width n b (by unfold b a; omega)
  have hp := width_pos b
  have hq := width_pos a
  have hr := width_pos n
  have ht := first_difference a i (smooth b Z) (by positivity : 0 < A / width b^m)
    (fun j => (le_div_iff₀ (by positivity)).mpr ((mul_comm _ _).trans_le (h b j)))
  rw [← smooth_add, he, ← smooth_diff, ← mul_div_assoc, le_div_iff₀ (by positivity)] at ht
  -- Use the lower bounds for the two half widths separately. This explains the
  -- factor 2^(m+1) and avoids rounding assumptions on n.
  have hw : width n^(m+1) ≤ (2 * width a) * (2 * width b)^m := by
    rw [pow_succ']
    exact mul_le_mul ha' (pow_le_pow_left₀ hr.le hb' _) (by positivity) (by positivity)
  refine (mul_le_mul_of_nonneg_right hw (abs_nonneg _)).trans ?_
  rw [mul_pow, pow_succ' (2:ℝ)]
  calc
    _ = 2 * 2^m * (width a * |smooth n (Profile.diff Z) i| * width b^m) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left ht (by positivity)

/-- Indicator of a single count m is the difference of the indicator
of the upper tail above m. This includes m = 0 without a negative index. -/
theorem singleton_regular (m : ℕ) : Regular 1 6 (exactly m) := by
  -- Write a singleton as the discrete derivative of a bounded step. It gains a
  -- further power of the width without any local limit theorem.
  let Z := fun i : ℕ => if m < i then (1:ℝ) else 0
  have ht : Test Z := by intro i; unfold Z; split <;> norm_num
  have he : diff Z = exactly m := by
    funext i
    unfold diff Z exactly
    split_ifs <;> first | omega | norm_num
  simpa only [he,show (2:ℝ)^(0+1)*(3*1) = 6 by norm_num] using ht.regular.diff zero_lt_one

/-- Compare the width at the total length with the smoothing still
available after t trials. A polynomial in t is summable against the
trit error, so there is no need to split the expansion at half time. -/
theorem width_add (n t : ℕ) : width (n+t) ≤ ((t:ℝ)+1) * width n := by
  have h := width_pos n
  rw [← sq_le_sq₀ (width_pos _).le (by positivity),mul_pow,width_sq,width_sq,Nat.cast_add]
  nlinarith [Nat.cast_nonneg (α:=ℝ) n, Nat.cast_nonneg (α:=ℝ) t,
    mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) (Nat.cast_nonneg (α:=ℝ) t),
    mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) (sq_nonneg (t:ℝ))]

end Collatz.Profile
