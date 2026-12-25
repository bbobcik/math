import Profile.Mean

/-!
# Smoothing by independent trials

For a test Z, smooth n Z i is its expectation after adding n independent
Bernoulli(1/4) bits to the integer i. It is an elementary finite average.
The difference of this average at neighboring counts is a covariance
with the centered binomial count divided by its variance.

We prove the covariance identity by conditioning on the first bit and
use it twice, once to compute the variance and once to control the
difference. No asymptotic estimate of a factorial is needed.
-/
set_option autoImplicit false
noncomputable section
namespace Collatz.Profile
open Real MathFind.Bridge

/-- Average a test from an arbitrary initial count i. -/
def smooth : ℕ → (ℕ → ℝ) → ℕ → ℝ
  | 0, Z => Z
  | n+1, Z => next (smooth n Z)

/-- Unit forward difference on tests, dual to shifting a mass one place
to the right and then subtracting the original mass. -/
def diff (Z : ℕ → ℝ) (i : ℕ) := Z (i+1) - Z i

/-- Prepending one trial or appending it gives the same average. -/
theorem smooth_next (n : ℕ) (Z : ℕ → ℝ) : smooth n (next Z) = smooth (n+1) Z := by
  induction n with
  | zero => rfl
  | succ n ih => rw [smooth, ih]; rfl

/-- Independent parts of the string can be averaged successively. -/
theorem smooth_add (n m : ℕ) (Z : ℕ → ℝ) :
    smooth (n+m) Z = smooth n (smooth m Z) := by
  induction n with
  | zero => simp [smooth]
  | succ n ih => rw [Nat.succ_add, smooth, ih]; rfl

/-- A fixed initial count can instead be included in the test. -/
theorem translate (n a : ℕ) (Z : ℕ → ℝ) (i : ℕ) :
    smooth n (fun j => Z (a+j)) i = smooth n Z (a+i) := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih => simp only [smooth,next,ih,add_assoc]

/-- Difference and averaging commute. Splitting the trials will let us
pay for two differences on two independent pieces. -/
theorem smooth_diff (n : ℕ) (Z : ℕ → ℝ) :
    smooth n (diff Z) = diff (smooth n Z) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [smooth,ih]
    change next (diff (smooth n Z)) = diff (next (smooth n Z))
    funext i
    unfold next diff
    ring

/-- Constant functions are fixed by the averaging operator. -/
theorem smooth_const (n : ℕ) (a : ℝ) : smooth n (fun _ => a) = fun _ => a := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [smooth,ih]
    funext i
    unfold next q
    ring

/-- Addition under the independent average. -/
theorem smooth_plus (n : ℕ) (F G : ℕ → ℝ) :
    smooth n (fun i => F i + G i) = fun i => smooth n F i + smooth n G i := by
  induction n with
  | zero => rfl
  | succ n ih =>
    funext i
    simp only [smooth, ih, next]
    ring

/-- Scalar multiplication under the independent average. -/
theorem smooth_mul (n : ℕ) (a : ℝ) (F : ℕ → ℝ) :
    smooth n (fun i => a * F i) = fun i => a * smooth n F i := by
  induction n with
  | zero => rfl
  | succ n ih =>
    funext i
    simp only [smooth,ih,next]
    ring

/-- A pointwise inequality need only hold on the interval of counts
reachable in n trials from i. -/
theorem smooth_mono (n i : ℕ) {F G : ℕ → ℝ}
    (h : ∀ j, i ≤ j → j ≤ i+n → F j ≤ G j) : smooth n F i ≤ smooth n G i := by
  induction n generalizing i with
  | zero => exact h i le_rfl le_rfl
  | succ n ih =>
    rw [smooth,smooth,next,next,q]
    exact add_le_add (mul_le_mul_of_nonneg_left (ih i fun j a b => h j a (by omega))
      (by norm_num)) (mul_le_mul_of_nonneg_left
        (ih (i+1) fun j a b => h j (by omega) (by omega)) (by norm_num))

/-- A uniform interval bound passes to the absolute value of the average. -/
theorem smooth_bound (n i : ℕ) {Z : ℕ → ℝ} {a : ℝ}
    (h : ∀ j, i ≤ j → j ≤ i+n → |Z j| ≤ a) : |smooth n Z i| ≤ a := by
  have hl := smooth_mono n i (F:=fun _ => -a) (G:=Z) fun j u v => (abs_le.mp (h j u v)).1
  have hu := smooth_mono n i (F:=Z) (G:=fun _ => a) fun j u v => (abs_le.mp (h j u v)).2
  rw [smooth_const] at hl hu
  exact abs_le.mpr ⟨hl,hu⟩

/-- Check the probability model directly against the word average used
in the arithmetic estimate. This also fixes the direction of translation. -/
theorem smooth_avg (n : ℕ) (Z : ℕ → ℝ) (i : ℕ) :
    smooth n Z i = avg n (fun w => Z (i+ones w)) := by
  induction n generalizing i with
  | zero => simp [smooth,avg,ones]
  | succ n ih =>
    rw [smooth,next,ih,ih,avg]
    simp only [q, ones, add_assoc, add_comm 1]

/-- Shift the first argument of the test by one and restart from zero. -/
private theorem bump (n : ℕ) (Z : ℕ → ℝ) (i : ℕ) :
    smooth n (fun j => Z (j+1)) i = smooth n Z (i+1) := by
  simpa only [add_comm 1] using translate n 1 Z i

/-- The variance of one Bernoulli(1/4) bit. -/
def variance : ℝ := 3/16

/-- Binomial summation by parts. The right side has one *fewer* trial.
The dependence on n is exact, including the case of one trial. -/
theorem covariance (n : ℕ) (Z : ℕ → ℝ) :
    smooth (n+1) (fun j => center (n+1) j * Z j) 0 =
      ((n:ℝ)+1) * variance * diff (smooth n Z) 0 := by
  -- Use n+1 trials in the covariance and n in the difference. For one trial the
  -- two possible centered values already determine the coefficient.
  induction n generalizing Z with
  | zero =>
    simp only [smooth,next,center,variance,diff,q,Nat.cast_zero]
    norm_num
    ring
  | succ n ih =>
    let F := fun j => center (n+1+1) j * Z j
    -- At the first zero the new centered increment is −1/4,
    -- at the first one it is +3/4. The remaining n+1 trials are fresh.
    have h₀ : F = fun j => center (n+1) j * Z j + (-1/4) * Z j := by
      funext j
      simp only [F,center,Nat.cast_add,Nat.cast_one]
      ring
    have h₁ : (fun j => F (j+1)) =
        fun j => center (n+1) j * Z (j+1) + (3/4) * Z (j+1) := by
      funext j
      simp only [F,center,Nat.cast_add,Nat.cast_one]
      ring
    have e₀ : smooth (n+1) F 0 =
        ((n:ℝ)+1)*variance*diff (smooth n Z) 0 + (-1/4)*smooth (n+1) Z 0 := by
      simp only [h₀,smooth_plus,smooth_mul,ih]
    have e₁ : smooth (n+1) F 1 =
        ((n:ℝ)+1)*variance*diff (smooth n Z) 1 + (3/4)*smooth (n+1) Z 1 := by
      rw [← bump (n+1) F 0, h₁]
      simp only [smooth_plus,smooth_mul,ih (fun j => Z (j+1))]
      simp only [diff,bump,zero_add]
    change smooth (n+1+1) F 0 = _
    rw [smooth,next,e₀,e₁]
    simp only [smooth,next,diff,q,variance,Nat.cast_succ,zero_add]
    ring

/-- The second moment of the centered count. The difference of the
identity function is one at every integer, including zero. -/
theorem second_moment (n : ℕ) :
    smooth (n+1) (fun j => (center (n+1) j)^2) 0 = ((n:ℝ)+1) * variance := by
  have he : diff (center (n+1)) = fun _ => 1 := by
    funext j
    simp only [diff,center,Nat.cast_succ]
    ring
  simp only [sq, covariance n (center (n+1)), ← smooth_diff, he, smooth_const, mul_one]

/-- Use a convenient upper bound of the right order for the covariance.
Average the two inequalities ±2a·u·Z ≤ u²+a² with a equal to half the
square root of the number of trials. This avoids taking the square root
of the variance and suffices for the constant three in the bound. -/
theorem covariance_le (n : ℕ) (Z : ℕ → ℝ) (hz : Test Z) :
    |diff (smooth n Z) 0| ≤ 3 / √((n:ℝ)+1) := by
  let a := √((n:ℝ)+1) / 2
  have ha : 0 < a := by unfold a; positivity
  have he : a^2 = ((n:ℝ)+1)/4 := by unfold a; rw [div_pow, sq_sqrt (by positivity)]; norm_num
  -- Keep the sign s arbitrary until after averaging. That gives the two sides of
  -- the absolute-value bound from one pointwise square.
  have side (s : ℝ) (hs : |s| = 1) :
      2*a*s*(((n:ℝ)+1)*variance*diff (smooth n Z) 0) ≤ ((n:ℝ)+1)*variance + a^2 := by
    have hb (j : ℕ) : 2*a*s*(center (n+1) j * Z j) ≤ (center (n+1) j)^2 + a^2 := by
      have hh : |s * Z j| ≤ 1 := by rw [abs_mul,hs,one_mul]; exact hz j
      have ht : (s * Z j)^2 ≤ 1 := by nlinarith [(abs_le.mp hh).1,(abs_le.mp hh).2]
      nlinarith only [sq_nonneg (center (n+1) j - a*(s*Z j)),
        mul_le_mul_of_nonneg_left ht (sq_nonneg a)]
    have hm := smooth_mono (n+1) 0 (F:=fun j => 2*a*s*(center (n+1) j * Z j))
      (G:=fun j => (center (n+1) j)^2 + a^2) (fun j _ _ => hb j)
    simp only [smooth_mul,smooth_plus,smooth_const,covariance,second_moment] at hm
    exact hm
  have hp := side 1 (by norm_num)
  have hm := side (-1) (by norm_num)
  unfold variance at hp hm
  change _ ≤ 3 / √((n:ℝ)+1)
  rw [show √((n:ℝ)+1) = 2*a by unfold a; ring]
  rw [le_div_iff₀ (by positivity), ← abs_of_pos (show 0 < 2*a by positivity), ← abs_mul, abs_le]
  -- The remaining linear comparison has the positive factor n+1 on both sides.
  constructor <;> apply le_of_mul_le_mul_left _ (show 0 < (n:ℝ)+1 by positivity) <;>
    linarith

end Collatz.Profile
