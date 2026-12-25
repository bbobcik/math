import Profile.Orders

/-!
# The polynomial expansion in the sum and maximum norms

Multiplication by z−1 replaces the mass in bin i by the old mass
at i−1 minus the old mass at i. The old mass at −1 is zero. This
file implements that rule directly, including the boundary. After
s differences the support can extend through k+s.

For the sum norm, first expand a *single* test over all those bins
and only then choose it to be the sign of the final error. Bounding
the bins separately and summing would lose the required rate.
-/
set_option autoImplicit false
noncomputable section
namespace Collatz.Profile
open Finset

/-- Coefficients of P(z)^k (z−1)^j. The first line is the complete
binomial mass at fixed depth k. At the left edge, subtraction from
zero is essential for every positive j. -/
def differenceMass (k : ℕ) : ℕ → ℕ → ℝ
  | 0, i => chance k i
  | j+1, 0 => -differenceMass k j 0
  | j+1, i+1 => differenceMass k j i - differenceMass k j (i+1)

/-- The last shifted bin is included in the eventual sum. Everything
strictly beyond it is zero, even for k=0, when the trial count
has its entire mass at zero. -/
theorem difference_support (k j i : ℕ) (hi : k+j < i) : differenceMass k j i = 0 := by
  induction j generalizing i with
  | zero =>
    rw [differenceMass,binomial,Nat.choose_eq_zero_of_lt (by omega)]
    simp
  | succ j ih =>
    cases i with
    | zero => omega
    | succ i => rw [differenceMass,ih i (by omega),ih (i+1) (by omega),sub_zero]

/-- Every iterated difference is linear on the tests being averaged. -/
private theorem delta_sub (j : ℕ) (F G : ℕ → ℝ) :
    delta j (fun i => F i - G i) = fun i => delta j F i - delta j G i := by
  induction j with
  | zero => rfl
  | succ j ih =>
    funext i
    simp only [delta.eq_2,ih,diff]
    ring

/-- Pair a coefficient of the signed polynomial with a singleton.
Moving a difference from the test onto the measure gives precisely
the boundary rule in differenceMass. -/
theorem delta_bin (k j i : ℕ) :
    smooth k (delta j (exactly i)) 0 = differenceMass k j i := by
  induction j generalizing i with
  | zero => exact smooth_single _ _
  | succ j ih =>
    rw [delta_first]
    cases i with
    | zero =>
      have he : diff (exactly 0) = fun i => 0 - exactly 0 i := by
        funext i; simp [diff,exactly]
      have hz : delta j (fun _ => 0) = fun _ => 0 := by
        clear ih
        induction j with
        | zero => rfl
        | succ j ih => funext i; simp [delta,ih,diff]
      rw [he,delta_sub,hz,smooth_sub,smooth_const]
      simp only [ih,differenceMass,zero_sub]
    | succ i =>
      have he : diff (exactly (i+1)) = fun l => exactly i l - exactly (i+1) l := by
        funext l; simp [diff,exactly]
      simp only [he,delta_sub,smooth_sub,ih,differenceMass]

/-- Summing over bins commutes with the differences. The largest
count needed when starting at a is a+k+j. The upper endpoint N
of the half-open summation range must be strictly larger. -/
private theorem delta_sum (j k a : ℕ) (Z : ℕ → ℝ) (N : ℕ) (h : a+k+j < N) :
    delta j (smooth k Z) a =
      ∑ i ∈ range N, Z i * delta j (smooth k (exactly i)) a := by
  induction j generalizing a with
  | zero => exact smooth_sum k a Z N h
  | succ j ih =>
    rw [delta,diff,ih (a+1) (by omega),ih a (by omega),← sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    rw [← mul_sub,delta,diff]

/-- The order s comparison on a single bin, in the unnormalized
measure D_k. In particular its leading coefficient is f, not one. -/
def higherError (s k : ℕ) (x : ℤ) (i : ℕ) : ℝ :=
  total k x * bin k x i -
    ∑ j ∈ range (s+1), coefficient j x * differenceMass k j i

/-- Returning from a test to an individual bin costs no extra factor.
The actual law is normalized by its own positive mass. -/
theorem higher_bin (s k : ℕ) (x : ℤ) (hx : ¬3 ∣ x) (i : ℕ) :
    orderError (s+1) k x (exactly i) = higherError s k x i := by
  rw [orderError,higherError,bin,uniform,mul_div_cancel₀ _ (total_pos _ _ hx).ne']
  congr 1
  apply sum_congr rfl
  intro j _
  rw [delta_bin,mul_comm]

/-- Test the difference of the two measures on its entire possible
support 0,...,k+s. The two finite sums over orders and bins can be
interchanged before any absolute values are taken. -/
theorem higher_sum (s k : ℕ) (x : ℤ) (hx : ¬3 ∣ x) (Z : ℕ → ℝ) :
    orderError (s+1) k x Z = ∑ i ∈ range (k+s+1), Z i * higherError s k x i := by
  have hh : hist k x Z =
      ∑ i ∈ range (k+s+1), Z i * (total k x * bin k x i) := by
    have hu := uniform_sum k x Z (k+s+1) (by omega)
    rw [uniform,div_eq_iff (total_pos k x hx).ne',sum_mul] at hu
    exact hu.trans (sum_congr rfl fun _ _ => by ring)
  have he (j : ℕ) (hj : j ∈ range (s+1)) :
      smooth k (delta j Z) 0 * coefficient j x =
        ∑ i ∈ range (k+s+1), Z i * (coefficient j x * differenceMass k j i) := by
    have hj' := mem_range.mp hj
    rw [← delta_smooth,delta_sum j k 0 Z (k+s+1) (by omega),sum_mul]
    apply sum_congr rfl
    intro i _
    rw [delta_smooth,delta_bin]
    ring
  -- Take the actual histogram out of the comparison. The
  -- remaining finite rectangle has order and bin as its axes.
  rw [orderError,hh,sum_congr rfl he,sum_comm (s:=range (s+1)),← sum_sub_distrib]
  exact sum_congr rfl fun i _ => by rw [higherError,mul_sub,mul_sum]

/-- All fixed orders, with both constants chosen before the depth,
root and bin. In the first sum k+s+1 is the exclusive endpoint. In
the second bound even a bin beyond the support is allowed. -/
theorem higher_law (s : ℕ) :
    ∃ C D : ℝ, 0 < C ∧ 0 < D ∧ ∀ k : ℕ, ∀ x : ℤ, ¬3 ∣ x →
      width k^(s+1) * (∑ i ∈ range (k+s+1), |higherError s k x i|) ≤ C ∧
      ∀ i, width k^(s+2) * |higherError s k x i| ≤ D := by
  obtain ⟨C,hC,h⟩ := order_tests s
  obtain ⟨D,hD,hd⟩ := order_singletons s
  refine ⟨C,D,hC,hD,?_⟩
  intro k x hx
  constructor
  · -- The sign of the error attains the dual norm. This is a
    -- single choice, after all orders contributing to i are added.
    have he := h k x _ (signs_test (higherError s k x))
    rw [higher_sum s k x hx] at he
    simp_rw [signs_mul] at he
    rwa [abs_of_nonneg (sum_nonneg fun _ _ => abs_nonneg _)] at he
  · intro i
    rw [← higher_bin s k x hx]
    exact hd k x i

end Collatz.Profile
