import Profile.Limit

/-!
# Signed differences of count histograms

The weights here are not probabilities until divided by the total mass.
Writing the histogram as an operator on a function Z of the odd count
lets us use the same proof for total mass, the centered first moment
and a sign test for total variation.

A defect compares two successive levels after one independent trial.
It is supported in [0,k+1], so the one-step estimate applies to a
function bounded just on that finite interval. This matters for the
unbounded affine functions used in the Taylor expansion.
-/
set_option autoImplicit false
noncomputable section
namespace Collatz.Profile
open MathFind.Bridge

/-- Only bins from zero through k can occur at depth k. -/
theorem hist_congr (k : ℕ) (x : ℤ) {Z W : ℕ → ℝ}
    (h : ∀ i ≤ k, Z i = W i) : hist k x Z = hist k x W := by
  apply paths_congr
  intro w hw _
  simp only [h _ ((High.ones_le_length w).trans hw.le)]

/-- Addition under the level sum, also for signed observations. -/
theorem hist_add (k : ℕ) (x : ℤ) (Z W : ℕ → ℝ) :
    hist k x (fun i => Z i + W i) = hist k x Z + hist k x W := by
  simp only [hist,pruned,add_mul,paths_add]

/-- Difference under the level sum. -/
theorem hist_sub (k : ℕ) (x : ℤ) (Z W : ℕ → ℝ) :
    hist k x (fun i => Z i - W i) = hist k x Z - hist k x W := by
  simp only [hist,pruned,sub_mul,paths_sub]

/-- Scaling under the level sum. -/
theorem hist_mul (k : ℕ) (x : ℤ) (a : ℝ) (Z : ℕ → ℝ) :
    hist k x (fun i => a * Z i) = a * hist k x Z := by
  simp only [hist,pruned,mul_assoc,paths_mul]

/-- Actual mass minus the Bernoulli prediction on a test Z.
The index k labels the earlier level. -/
def defect (k : ℕ) (x : ℤ) (Z : ℕ → ℝ) : ℝ :=
  hist (k+1) x Z - hist k x (next Z)

/-- A finite-support version of the norm bound. Cut Z off beyond the
last relevant bin before rescaling by its bound. The extra endpoint
k+1 is needed even on the earlier level because of `next`. -/
theorem defect_le {B c : ℝ} (hb : OneStep B c) (k : ℕ) (x : ℤ)
    (Z : ℕ → ℝ) {a : ℝ} (ha : 0 < a) (hz : ∀ i ≤ k+1, |Z i| ≤ a) :
    |defect k x Z| ≤ a * (B * rate c k) := by
  -- Only the interval through k+1 matters, since a fresh trial can raise an old
  -- count of k by one. Extend the normalized test by zero off this interval.
  let W := fun i => if i ≤ k+1 then Z i / a else 0
  have hw : Test W := by
    intro i
    unfold W
    split
    next hi => rw [abs_div, abs_of_pos ha, div_le_iff₀ ha, one_mul]; exact hz i hi
    next => norm_num
  have he (i : ℕ) (hi : i ≤ k+1) : Z i = a * W i := by
    simp [W,hi,mul_div_cancel₀ _ ha.ne']
  have hn (i : ℕ) (hi : i ≤ k) : next Z i = a * next W i := by
    rw [next,next,he i (by omega),he (i+1) (by omega)]
    ring
  rw [defect, hist_congr (k+1) x he, hist_congr k x hn, hist_mul, hist_mul, ← mul_sub,
    abs_mul, abs_of_pos ha]
  exact mul_le_mul_of_nonneg_left (hb k x W hw) ha.le

/-- Center with a real subtraction. Natural subtraction would turn
all counts below the mean into zero. -/
def center (k i : ℕ) : ℝ := (i:ℝ) - (k:ℝ)/4

/-- The expected new bit is exactly 1/4. The resulting identity makes
the centering at the two different depths compatible. -/
theorem next_center (k : ℕ) : next (center (k+1)) = center k := by
  funext i
  simp only [next,center,q,Nat.cast_add,Nat.cast_one]
  ring

/-- The centered first moment times the actual normalized level mass. -/
def centered (k : ℕ) (x : ℤ) : ℝ := hist k x (center k)

/-- The affine part of a test requires only the mass and the first
moment. This equality is exact at finite depth. -/
theorem hist_affine (k : ℕ) (x : ℤ) (u v : ℝ) :
    hist k x (fun i => u + v * center k i) = u * total k x + v * centered k x := by
  have h : hist k x (fun _ => u) = u * total k x := by
    simpa only [mul_one,total] using hist_mul k x u (fun _ => 1)
  rw [hist_add, h, hist_mul, centered]

/-- A coarse bound, deliberately valid at the two ends of the support. -/
theorem center_bound (k i : ℕ) (hi : i ≤ k) : |center k i| ≤ (k:ℝ) := by
  unfold center
  rw [abs_le]
  constructor <;> linarith [Nat.cast_le (α:=ℝ) |>.mpr hi, Nat.cast_nonneg (α:=ℝ) i]

/-- Centering has removed the linear drift. The cost of the unbounded
test is just one polynomial factor, absorbed into half of the rate. -/
theorem centered_step {B c : ℝ} (hc : 0 < c) (hb : OneStep B c) (hB : 0 < B)
    (k : ℕ) (x : ℤ) :
    |centered (k+1) x - centered k x| ≤
      B * Real.exp ((1:ℝ)^2/(2*c)) * rate (c/2) k := by
  -- The centered test grows with the depth. Bound it on the support before
  -- absorbing this one extra power into a weaker exponential rate.
  have h := defect_le hb k x (center (k+1)) (by positivity : 0 < 2+(k:ℝ))
    (fun i hi => (center_bound _ _ hi).trans (by push_cast; linarith))
  rw [defect, next_center] at h
  have hw := rate_weight hc 1 k
  rw [pow_one,Nat.cast_one] at hw
  refine h.trans ?_
  rw [mul_left_comm, mul_assoc]
  exact mul_le_mul_of_nonneg_left hw hB.le

end Collatz.Profile
