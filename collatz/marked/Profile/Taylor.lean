import Profile.Basis

/-!
# Discrete Taylor subtraction adapted to independent trials

The first two terms are a constant and a multiple of i−t/4.
In general remove r terms, numbered 0 through r−1. The coefficient
multiplying the j-th basis function is the independent expectation
of the j-th forward difference of the test.

The remaining function has zero reference mean if r is positive.
Each difference both lowers r and differentiates the input test.
A repeated elementary bound for centered functions now gives an
error of at most (2t)^r times the r-th difference bound. There is
no power series convergence assumption in this argument.
-/
set_option autoImplicit false
noncomputable section
namespace Collatz.Profile
open Finset MathFind.Bridge

/-- Iterate forward differencing on a test. With this order of
recursion the last operation is a single difference. -/
def delta : ℕ → (ℕ → ℝ) → ℕ → ℝ
  | 0, Z => Z
  | j+1, Z => diff (delta j Z)

/-- A difference can also be taken first. -/
theorem delta_first (j : ℕ) (Z : ℕ → ℝ) : delta (j+1) Z = delta j (diff Z) := by
  induction j with
  | zero => rfl
  | succ j ih => rw [delta, ih]; rfl

/-- Higher differences commute with independent trials, including
the empty suffix. -/
theorem delta_smooth (n j : ℕ) (Z : ℕ → ℝ) :
    delta j (smooth n Z) = smooth n (delta j Z) := by
  induction j with
  | zero => rfl
  | succ j ih => rw [delta,ih,← smooth_diff]; rfl

/-- A finite sum of tests may be averaged one term at a time.
The outer index is an order of approximation, not a count. -/
theorem smooth_terms (n : ℕ) (G : ℕ → ℕ → ℝ) (r : ℕ) :
    smooth n (fun i => ∑ j ∈ range r, G j i) = fun i => ∑ j ∈ range r, smooth n (G j) i := by
  induction r with
  | zero => simp only [range_zero,sum_empty,smooth_const]
  | succ r ih => simp only [sum_range_succ,smooth_plus,ih]

/-- Test remaining after removing the first r terms at cut t.
A basis value depends on the count i, the scalar before it does not. -/
def trim (t r : ℕ) (Z : ℕ → ℝ) (i : ℕ) : ℝ :=
  Z i - ∑ j ∈ range r, smooth t (delta j Z) 0 * basis t j i

/-- The order zero term of the approximation has the correct mean.
Every further term integrates to zero under the reference trials. -/
theorem mean_trim (t r : ℕ) (Z : ℕ → ℝ) : smooth t (trim t (r+1) Z) 0 = 0 := by
  unfold trim
  rw [smooth_sub,smooth_terms _ (fun j i => smooth t (delta j Z) 0 * basis t j i)]
  -- Separate the constant term. The remaining indices all have
  -- positive order, so the exact centering lemma applies.
  simp only [sum_range_succ',smooth_mul,mean_basis,mul_zero,sum_const_zero,delta.eq_1,
    basis.eq_1,smooth_const,mul_one,zero_add,sub_self]

/-- Differencing kills the constant and shifts every other order
down by one. This statement includes the unenlarged endpoints. -/
theorem diff_trim (t r : ℕ) (Z : ℕ → ℝ) :
    diff (trim t (r+1) Z) = trim t r (diff Z) := by
  funext i
  rw [diff,trim,trim,trim,diff,sum_range_succ',sum_range_succ']
  have he : (∑ j ∈ range r, smooth t (delta j (diff Z)) 0 * basis t j i) =
      (∑ j ∈ range r, smooth t (delta (j+1) Z) 0 * basis t (j+1) (i+1)) -
        ∑ j ∈ range r, smooth t (delta (j+1) Z) 0 * basis t (j+1) i := by
    rw [← sum_sub_distrib]
    apply sum_congr rfl
    intro j _
    rw [← mul_sub,delta_first,← congrFun (diff_basis t j) i,diff]
  rw [he,basis.eq_1]
  ring

/-- Transport through a fresh draw holds for the entire remainder.
The later test has one fewer independent trial left to be averaged.
The basis function has the opposite change of horizon. -/
theorem next_trim (t r : ℕ) (Z : ℕ → ℝ) :
    next (trim (t+1) r Z) = trim t r (next Z) := by
  have he (j : ℕ) : smooth t (delta j (next Z)) 0 = smooth (t+1) (delta j Z) 0 := by
    rw [show next Z = smooth 1 Z by rfl,delta_smooth,← smooth_add]
  have hp (F : ℕ → ℝ) : next F = smooth 1 F := rfl
  unfold trim
  rw [hp,smooth_sub,smooth_terms _ (fun j i => smooth (t+1) (delta j Z) 0 * basis (t+1) j i)]
  simp only [smooth_mul]
  simp only [← hp,next_basis,he]

/-- Discrete Taylor bound on exactly the possible counts. For r=2
this gives the quadratic remainder after an affine subtraction.
The derivative bound is uniform because later trials are independent. -/
theorem taylor (t r : ℕ) (Z : ℕ → ℝ) {M : ℝ} (hm : 0 ≤ M)
    (h : ∀ i, |delta r Z i| ≤ M) :
    ∀ i ≤ t, |trim t r Z i| ≤ (2 * (t:ℝ))^r * M := by
  induction r generalizing Z with
  | zero => intro i _; simpa [trim,delta] using h i
  | succ r ih =>
    rw [pow_succ',mul_assoc]
    -- Integrate the previous difference estimate once. Its new
    -- integration constant is fixed by the independent mean.
    apply centered_bound (by positivity) (mean_trim t r Z)
    rw [diff_trim]
    rw [delta_first] at h
    exact fun i hi => ih _ h i hi.le

/-- The concrete two-term form, with intercept and slope computed
from the same full set of trials. This identifies the signs in the
first-order formula before passing to the higher expansion. -/
theorem trim_two (t : ℕ) (Z : ℕ → ℝ) :
    trim t 2 Z = fun i => Z i - (smooth t Z 0 + diff (smooth t Z) 0 * center t i) := by
  funext i
  simp [trim,sum_range_succ,delta,basis_one,basis.eq_1,smooth_diff]

end Collatz.Profile
