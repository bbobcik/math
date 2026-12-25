import Profile.Charge
import Profile.Proposal

/-!
# Reweighting every possible prefix

For each t we average the completion weight over a uniform legal prefix
at *its own depth t*. The average at k is the ratio of the two masses
of m. At earlier cuts the averages will be the normalizing denominators
in the coupling with prescribed total. We control them all together by
the same telescoping argument as in the absolute bin estimate.

We choose the exponent for the window from both input comparisons.
Doing so now avoids having to intersect different windows later.
-/
set_option autoImplicit false
noncomputable section
namespace Collatz.Profile.Given
open Real Finset MathFind.Bridge

/-- Two estimates at the same rate. We reserve half the exponent
for shifting the time from the old to the new end of a block. -/
structure Inputs (d : ℕ) (A B c : ℝ) : Prop where
  length : 0 < d
  left : 0 < A
  right : 0 < B
  positive : 0 < c
  tick : OneStep A (2*c)
  block : GridBound d B (2*c)

/-- Instantiate all arithmetic hypotheses, before specifying a root,
a horizon or a total. Both estimates use the same fixed block length. -/
theorem inputs : ∃ A B c : ℝ, Inputs (2^60) A B c := by
  obtain ⟨A,u,hA,hu,ha⟩ := one_step
  obtain ⟨B,v,hB,hv,hb⟩ := grid_bound
  refine ⟨A,B,min u v / 2,by positivity,hA,hB,by positivity,?_,?_⟩
  · intro k x Z hz
    exact (ha k x Z hz).trans (mul_le_mul_of_nonneg_left
      (weaken (by linarith [min_le_left u v]) _) hA.le)
  · intro k x hx G hg
    exact (hb k x hx G hg).trans (mul_le_mul_of_nonneg_left
      (weaken (by linarith [min_le_right u v]) _) hB.le)

/-- The factor needed to move a cut by the fixed amount d. -/
def price (c : ℝ) (d : ℕ) := cost c * exp (2*c * log (2+(d:ℝ))^2)

/-- A positive cost even for a horizon below the first complete block. -/
theorem price_pos (c : ℝ) (d : ℕ) : 0 < price c d := mul_pos (cost_pos _) (exp_pos _)

/-- The arithmetic error is evaluated at t, the weight at t+d.
The extra factor z is one for history tests and a² for the affine
error. The bound is summable in the *earlier* cut t. -/
theorem charge {c z : ℝ} (hc : 0 < c) (hz : 0 ≤ z) (t d : ℕ) :
    cost c * rate (c/4) (t+d) * z / rate c (t+d) * rate (2*c) t ≤
      price c d * rate (c/4) t * z := by
  have hh := rate_shift (show 0 < 2*c by positivity) d t d le_rfl
  rw [show 2*c/2=c by ring,add_comm d t] at hh
  have hr := rate_pos c (t+d)
  have he := rate_pos (c/4) (t+d)
  have hp := cost_pos c
  refine (mul_le_mul_of_nonneg_left hh (by positivity)).trans ?_
  calc
    _ = price c d * rate (c/4) (t+d) * z := by unfold price; field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (rate_mono (by positivity) (Nat.le_add_right _ _)) (price_pos _ _).le) hz

variable {d k m t : ℕ} {A B c : ℝ}

/-- The residual after averaging the same affine function at each
prefix. Its value is zero at time zero. We use unnormalized measures
until after summing the defects. -/
def gap (k m t : ℕ) (x : ℤ) := hist t x (error k m t)

/-- The affine part flows back exactly by centering. The completion
weight does too, by the backward equation for independent trials. -/
theorem error_back {t k : ℕ} (ht : t < k) (m : ℕ) :
    next (error k m (t+1)) = error k m t := by
  funext i
  have h := congrFun (backward ht m) i
  have he := congrFun (next_center t) i
  change next (fun j => weight k m (t+1) j - (1 + slope k m * center (t+1) j)) i =
    weight k m t i - (1 + slope k m * center t i)
  rw [← h,← he]
  unfold next q
  ring

/-- There is just one defect at each change of the prefix length. -/
theorem Inputs.change (p : Inputs d A B c) (w : Window c k m) (ht : t < k) (x : ℤ) :
    |gap k m (t+1) x - gap k m t x| ≤
      A * price c 1 * rate (c/4) t * scale k m ^ 2 := by
  have hr := rate_pos c (t+1)
  have he := rate_pos (c/4) (t+1)
  have hk := w.horizon
  have ha : 0 < scale k m := by unfold scale; positivity
  have hp := cost_pos c
  have hu := defect_le p.tick t x (error k m (t+1))
    (show 0 < cost c * rate (c/4) (t+1) * scale k m ^ 2 / rate c (t+1) by positivity)
    (fun i hi => (le_div_iff₀ hr).mpr (w.paid ht i hi).2)
  rw [defect,error_back ht] at hu
  refine hu.trans ?_
  rw [mul_left_comm _ A,mul_assoc A,mul_assoc A]
  exact mul_le_mul_of_nonneg_left (charge p.positive (sq_nonneg _) _ _) p.left.le

/-- Complete the same telescope at every possible stopping index t,
including the horizon k. No root-dependent lower bound is used here. -/
theorem Inputs.sum (p : Inputs d A B c) (w : Window c k m) (ht : t ≤ k) (x : ℤ) :
    |gap k m t x| ≤ A * price c 1 * (∑ i ∈ range t, rate (c/4) i) * scale k m ^ 2 := by
  induction t with
  | zero =>
    have he := start (feasible w.horizon w.small)
    simp [gap,hist,pruned,paths,ones,error,he,center]
  | succ t ih =>
    have hu := abs_add_le (gap k m (t+1) x - gap k m t x) (gap k m t x)
    rw [sub_add_cancel] at hu
    refine hu.trans ((add_le_add (p.change w ht x) (ih (by omega))).trans ?_)
    rw [sum_range_succ]
    exact le_of_eq (by ring)

/-- Completion factor averaged at the actual depth t. In the notation
of the paper this is Z_t divided by L_t times the binomial mass at m. -/
def ratio (k m t : ℕ) (x : ℤ) := uniform t x (weight k m t)

/-- A relative estimate valid at *all* intermediate cuts. The coefficient
is the exact finite mean shift at the cut, even at very small t. -/
theorem Inputs.interpolate (p : Inputs d A B c) :
    ∃ C : ℝ, 0 < C ∧ ∀ k m, Window c k m → ∀ t ≤ k, ∀ x : ℤ, ¬3 ∣ x →
      |ratio k m t x - (1 + slope k m * shift t x)| ≤ C * scale k m ^ 2 := by
  obtain ⟨a,_,ha,_,hb⟩ := profile_bounds
  have hr := rate_sum (show 0 < c/4 by linarith [p.positive])
  have hs := hr.tsum_pos (fun i => (rate_pos _ i).le) 0 (rate_pos _ _)
  have hA := p.left
  have hp := price_pos c 1
  refine ⟨A * price c 1 * (∑' i, rate (c/4) i) / a,by positivity,?_⟩
  intro k m w t ht x hx
  have h := total_pos t x hx
  have he : ratio k m t x - (1 + slope k m * shift t x) = gap k m t x / total t x := by
    change _ = hist t x (fun i => weight k m t i - (1 + slope k m * center t i)) / total t x
    rw [hist_sub,hist_affine,ratio,uniform,shift]
    field_simp
  rw [he,abs_div,abs_of_pos h,div_mul_eq_mul_div]
  refine div_le_div₀ (by positivity) ((p.sum w ht x).trans ?_) ha ((hb x hx).2.2 t).1
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (hr.sum_le_tsum _ (fun i _ => (rate_pos _ _).le)) (by positivity)) (sq_nonneg _)

end Collatz.Profile.Given
