import Profile.Smoothing

/-!
# Discrete polynomials centered at the binomial law

For an initial count i define basis t j i to be the coefficient at
order j in (1+w)^i / (1+w/4)^t. The construction below needs only
real sums. Start with one, take successive discrete antiderivatives
and choose each new integration constant to have zero mean under
t trials. The difference and mean determine the result uniquely.

Two exact recurrences certify the interpretation as coefficients.
At t = 0 we get the ordinary binomial coefficients. Multiplying the
series at t+1 by 1+w/4 returns the series at t. These rules also
explain why the polynomials transport unchanged through a fresh draw.
-/
set_option autoImplicit false
noncomputable section
namespace Collatz.Profile
open Finset MathFind.Bridge

/-- Subtracting a constant or another test commutes with averaging. -/
theorem smooth_sub (n : ℕ) (F G : ℕ → ℝ) :
    smooth n (fun i => F i - G i) = fun i => smooth n F i - smooth n G i := by
  simp_rw [sub_eq_add_neg, ← neg_one_mul (G _)]
  rw [smooth_plus,smooth_mul]
  simp only [neg_one_mul]

/-- Integrate F from zero to i, and subtract the expectation of the
same partial sum at a binomial count of length t. -/
def primitive (t : ℕ) (F : ℕ → ℝ) (i : ℕ) : ℝ :=
  (∑ l ∈ range i, F l) - smooth t (fun j => ∑ l ∈ range j, F l) 0

/-- The subtracted constant disappears on differencing. The term
added when going from i to i+1 is the one at i. -/
theorem diff_primitive (t : ℕ) (F : ℕ → ℝ) : diff (primitive t F) = F := by
  funext i
  rw [diff,primitive,primitive,sum_range_succ]
  ring

/-- The centering is exact, even when there are no trials. -/
theorem centered_primitive (t : ℕ) (F : ℕ → ℝ) : smooth t (primitive t F) 0 = 0 := by
  unfold primitive
  simp only [smooth_sub,smooth_const,sub_self]

/-- Two tests with identical differences differ by a constant.
Agreement of their averages at any one horizon fixes that constant. -/
theorem determined {t : ℕ} {F G : ℕ → ℝ} (hd : diff F = diff G)
    (he : smooth t F 0 = smooth t G 0) : F = G := by
  have hh : (fun i => F i - G i) = fun _ => F 0 - G 0 := by
    funext i
    induction i with
    | zero => rfl
    | succ i ih =>
      have hi := congrFun hd i
      unfold diff at hi
      linarith
  have hz : F 0 - G 0 = 0 := by
    have hu := congrArg (fun Z => smooth t Z 0) hh
    simpa only [smooth_sub,smooth_const,he,sub_self,eq_comm] using hu
  funext i
  exact sub_eq_zero.mp ((congrFun hh i).trans hz)

/-- A zero-mean function whose differences are bounded on [0,t)
is bounded by twice t times the difference bound on [0,t]. Only
values in the support of the t-trial law are needed. -/
theorem centered_bound {t : ℕ} {F : ℕ → ℝ} {M : ℝ} (hm : 0 ≤ M)
    (he : smooth t F 0 = 0) (hd : ∀ i < t, |diff F i| ≤ M) :
    ∀ i ≤ t, |F i| ≤ 2 * t * M := by
  -- Subtract F(0) first. Averaging the resulting estimate also
  -- bounds F(0), since the mean of F vanishes.
  have hi (i : ℕ) (h : i ≤ t) : |F i - F 0| ≤ (i:ℝ)*M := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [Nat.cast_succ,add_mul,one_mul,add_comm _ M]
      exact (abs_sub_le _ (F i) _).trans (add_le_add (hd i (by omega)) (ih (by omega)))
  have ht (i : ℕ) (h : i ≤ t) : |F i - F 0| ≤ (t:ℝ)*M :=
    (hi i h).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) hm)
  have hz := smooth_bound t 0 (Z:=fun i => F i - F 0) (a:=(t:ℝ)*M)
    (fun j _ hj => ht j (by omega))
  simp only [smooth_sub,smooth_const,he,zero_sub,abs_neg] at hz
  intro i h
  have ha := abs_add_le (F i - F 0) (F 0)
  rw [sub_add_cancel] at ha
  exact ha.trans ((add_le_add (ht i h) hz).trans_eq (by ring))

/-- The j-th coefficient function at depth t. In particular orders
zero and one give the constant and the centered count, respectively. -/
def basis (t : ℕ) : ℕ → ℕ → ℝ
  | 0 => fun _ => 1
  | j+1 => primitive t (basis t j)

/-- Each difference removes one order. -/
theorem diff_basis (t j : ℕ) : diff (basis t (j+1)) = basis t j :=
  diff_primitive t _

/-- Every positive order integrates to zero against the reference law. -/
theorem mean_basis (t j : ℕ) : smooth t (basis t (j+1)) 0 = 0 :=
  centered_primitive t _

/-- At the zeroth horizon the ordinary Pascal recurrence determines
all coefficients, even for an initial count larger than the horizon. -/
theorem basis_start (j i : ℕ) : basis 0 j i = (i.choose j : ℝ) := by
  induction j generalizing i with
  | zero => simp [basis]
  | succ j ih =>
    induction i with
    | zero => simpa [smooth] using mean_basis 0 j
    | succ i hi =>
      have h := congrFun (diff_basis 0 j) i
      rw [diff,hi,ih] at h
      rw [Nat.choose_succ_succ,Nat.cast_add]
      linarith

/-- An independent extra trial leaves each coefficient unchanged
when its horizon is adjusted. The proof uses commutation of averaging
and differencing, then fixes the constant by the zero mean. -/
theorem next_basis (t j : ℕ) : next (basis (t+1) j) = basis t j := by
  induction j with
  | zero => funext i; norm_num [next,basis,q]
  | succ j ih =>
    apply determined (t:=t)
    · have h (Z : ℕ → ℝ) : diff (next Z) = next (diff Z) := (smooth_diff 1 Z).symm
      rw [h,diff_basis,diff_basis,ih]
    · rw [smooth_next,mean_basis,mean_basis]

/-- Multiplication by 1+w/4 on the coefficient side is the same
as passing from depth t+1 to t. The degree zero equation is 1 = 1. -/
theorem basis_step (t j i : ℕ) :
    basis (t+1) (j+1) i + (1/4:ℝ) * basis (t+1) j i = basis t (j+1) i := by
  have h := congrFun (next_basis t (j+1)) i
  have hd := congrFun (diff_basis (t+1) j) i
  unfold diff at hd
  unfold next q at h
  linarith

/-- The first coefficient is exactly the affine function used in
the first-order comparison, with the centering at t/4. -/
theorem basis_one (t : ℕ) : basis t 1 = center t := by
  funext i
  induction t with
  | zero => simp [basis_start,center]
  | succ t ih =>
    have h := basis_step t 0 i
    rw [basis.eq_1,ih] at h
    simp only [center,Nat.cast_succ] at h ⊢
    linarith

/-- Polynomial growth on the finite support suffices. No estimate
of the coefficient outside that interval will be used. -/
theorem basis_bound (t j : ℕ) : ∀ i ≤ t, |basis t j i| ≤ (2 * (t:ℝ))^j := by
  induction j with
  | zero => intro i _; simp [basis]
  | succ j ih =>
    rw [pow_succ']
    apply centered_bound (by positivity) (mean_basis t j)
    rw [diff_basis]
    exact fun i hi => ih i hi.le

end Collatz.Profile
