import Profile.Taylor

/-!
# Finite expansions by telescoping the tests

Fix a total horizon k. At a cut t use the actual tree for t ticks
and independent trials for the remaining k−t. Remove the first r
terms of the discrete Taylor approximation. The left endpoint of
this interpolation has zero error. Each successive change is one
defect applied to the remaining test.

Even a cut near the end causes no difficulty. The width comparison
turns the loss of smoothing into a polynomial in the cut time, which
is absorbed by the logarithmic square in the defect bound. This proof
keeps all coefficients exact until the limit comparison. In particular
the affine case retains both the actual mass and the centered moment.
-/
set_option autoImplicit false
noncomputable section
namespace Collatz.Profile
open Finset Real MathFind.Bridge

/-- The order parameter r counts the removed terms. This error
is evaluated on the actual finite measure, before normalization. -/
def errorAt (r k : ℕ) (x : ℤ) (Z : ℕ → ℝ) : ℝ := hist k x (trim k r Z)

/-- After at least one term is removed, the initial error vanishes.
The empty level sees exactly the count zero, also the only value seen
by the independent experiment with no trials. -/
theorem start {r : ℕ} (hr : 0 < r) (x : ℤ) (Z : ℕ → ℝ) : errorAt r 0 x Z = 0 := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
  have he : trim 0 (j+1) Z 0 = 0 := mean_trim 0 j Z
  simp [errorAt,hist,pruned,paths,ones,he]

/-- Moving a cut one step to the right replaces exactly one trial by a
tree step. Its contribution is a defect after subtraction of the fit.
The transport of that fit means the very same defect works at any order. -/
theorem increment (r k : ℕ) (x : ℤ) (F : ℕ → ℝ) :
    errorAt r (k+1) x F - errorAt r k x (next F) = defect k x (trim (k+1) r F) := by
  rw [defect,next_trim]
  rfl

/-- Each cut costs a polynomial in the cut position times rapid decay.
There are r powers for Taylor subtraction and m for changing widths. -/
def payment (r m : ℕ) (A B c : ℝ) (k : ℕ) : ℝ :=
  2^r * A * B * ((2+(k:ℝ))^(m+r) * rate c k)

/-- All cuts, including arbitrarily late ones, have a finite total cost. -/
theorem payment_sum (r m : ℕ) {A B c : ℝ} (ha : 0 < A) (hb : 0 < B) (hc : 0 < c) :
    Summable (payment r m A B c) := by
  refine Summable.of_nonneg_of_le ?_ ?_ (((rate_sum (show 0 < c/2 by positivity)).mul_left
    (exp (((m+r:ℕ):ℝ)^2 / (2*c)))).mul_left (2^r*A*B))
  · intro k
    unfold payment rate
    positivity
  · intro k
    exact mul_le_mul_of_nonneg_left (rate_weight hc _ k) (by positivity)

/-- Algebra for a single cut. The apparent denominator at the end of
the remaining n trials cancels against the n-part of the total width. -/
private theorem budget (n k r m : ℕ) {A B c : ℝ} (ha : 0 < A) (hb : 0 < B) :
    width (n+(k+1))^m *
      ((2 * ((k+1:ℕ):ℝ))^r * (A / width n^m) * (B * rate c k)) ≤
      payment r m A B c k := by
  have hp := width_pos n
  have hq := width_pos (n+(k+1))
  have hr := rate_pos c k
  -- The bound at this cut uses the smoothing width of n remaining trials.
  -- Passing to the full width costs a polynomial only in the cut index.
  have hw := width_add n (k+1)
  rw [Nat.cast_succ, show (k:ℝ)+1+1 = 2+k by ring] at hw
  have hk : ((k+1:ℕ):ℝ)^r ≤ (2+(k:ℝ))^r := by
    rw [Nat.cast_succ]
    apply pow_le_pow_left₀ (by positivity)
    linarith
  rw [mul_pow (2:ℝ)]
  calc
    _ ≤ ((2+(k:ℝ)) * width n)^m *
        (2^r * (2+(k:ℝ))^r * (A / width n^m) * (B * rate c k)) := by
          gcongr
    _ = _ := by
      unfold payment
      rw [mul_pow,pow_add]
      field_simp

/-- Estimate for one successive pair of cuts. The Taylor bound is used
only on the support of the defect, never on a test at arbitrary indices. -/
theorem cut_error {r m : ℕ} {A B c : ℝ} {Z : ℕ → ℝ}
    (ha : 0 < A) (hB : 0 < B) (hb : OneStep B c)
    (hz : Regular m A (delta r Z)) (n k : ℕ) (x : ℤ) :
    width (n+(k+1))^m *
      |errorAt r (k+1) x (smooth n Z) - errorAt r k x (smooth (n+1) Z)| ≤
      payment r m A B c k := by
  have hp := width_pos n
  have he (i : ℕ) : |delta r (smooth n Z) i| ≤ A / width n^m := by
    rw [delta_smooth, le_div_iff₀ (by positivity), mul_comm]
    exact hz n i
  have hq := width_pos (n+(k+1))
  -- After the r terms are removed, only the one-step error applied to a
  -- discrete Taylor remainder remains. The support at this cut ends at k+1.
  rw [smooth.eq_2, increment]
  refine le_trans ?_ (budget n k r m ha hB)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact defect_le hb k x _ (by positivity) (taylor (k+1) r (smooth n Z) (by positivity) he)

/-- Induction moves the count of independent suffix trials up by one as
the true prefix shrinks. The sum of the two lengths stays constant. -/
theorem accumulated {r m : ℕ} (hr : 0 < r) {A B c : ℝ} {Z : ℕ → ℝ}
    (ha : 0 < A) (hB : 0 < B) (hb : OneStep B c)
    (hz : Regular m A (delta r Z)) (n k : ℕ) (x : ℤ) :
    width (n+k)^m * |errorAt r k x (smooth n Z)| ≤
      ∑ i ∈ range k, payment r m A B c i := by
  -- Move one tick at a time from the actual prefix to the independent suffix.
  -- Their combined length n+k stays constant throughout the induction.
  induction k generalizing n with
  | zero => simp [start hr]
  | succ k ih =>
    rw [sum_range_succ, add_comm _ (payment _ _ _ _ _ k)]
    have he := ih (n+1)
    rw [show n+1+k=n+(k+1) by omega] at he
    have hp := width_pos (n+(k+1))
    have ht := abs_add_le (errorAt r (k+1) x (smooth n Z) - errorAt r k x (smooth (n+1) Z))
      (errorAt r k x (smooth (n+1) Z))
    rw [sub_add_cancel] at ht
    refine (mul_le_mul_of_nonneg_left ht (pow_nonneg hp.le m)).trans ?_
    rw [mul_add]
    exact add_le_add (cut_error ha hB hb hz n k x) he

/-- Uniform estimate before division by the mass. Its hypothesis concerns
only independently smoothed *tests*. The constant is common to all tests
in a class, so the conclusion can be used in a norm estimate. -/
theorem finite_expansion {r : ℕ} (hr : 0 < r) (m : ℕ) (A : ℝ) (ha : 0 < A) :
    ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, ∀ x : ℤ, ∀ Z : ℕ → ℝ,
      Regular m A (delta r Z) → width k^m * |errorAt r k x Z| ≤ C := by
  obtain ⟨B,c,hB,hc,hb⟩ := one_step
  have hs := payment_sum r m ha hB hc
  have hp (i : ℕ) : 0 < payment r m A B c i := by unfold payment rate; positivity
  refine ⟨_,hs.tsum_pos (fun i => (hp i).le) 0 (hp 0),?_⟩
  intro k x Z hz
  -- At the final cut there are no independent trials left. The finite sum is
  -- bounded by the same infinite sum for every horizon and root.
  have h := accumulated hr ha hB hb hz 0 k x
  rw [zero_add,smooth] at h
  exact h.trans (hs.sum_le_tsum _ (fun i _ => (hp i).le))

/-- In the first-order approximation the only finite inputs are
the mass and the centered first moment. The independent expectation
and its first difference are evaluated at the full horizon. -/
def remainder (k : ℕ) (x : ℤ) (Z : ℕ → ℝ) : ℝ :=
  hist k x Z - (smooth k Z 0 * total k x + diff (smooth k Z) 0 * centered k x)

/-- Specialize to two terms before dividing by the true level mass.
This is the form needed in the main probability theorem. -/
theorem expansion (m : ℕ) (A : ℝ) (ha : 0 < A) :
    ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, ∀ x : ℤ, ∀ Z : ℕ → ℝ,
      Regular m A (diff (diff Z)) → width k^m * |remainder k x Z| ≤ C := by
  obtain ⟨C,hC,h⟩ := finite_expansion (by decide : 0 < 2) m A ha
  refine ⟨C,hC,?_⟩
  intro k x Z hz
  have he := h k x Z hz
  rw [errorAt,trim_two,hist_sub,hist_affine] at he
  exact he

end Collatz.Profile
