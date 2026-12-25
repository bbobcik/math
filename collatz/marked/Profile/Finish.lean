import Profile.Variation

/-!
# Independent trials conditioned on their final count

Fix a horizon k and total m. At a cut t the current count is i.
The weight g_t(i) is the independent probability of completing to m,
divided by the original probability of m. We use this ratio, not the
possibly very small probability, to control all intermediate masses.

Conditioned on the total, the next trial is a draw without replacement.
The two one-tick identities below prove this even at the boundary of
the support, using summation by parts instead of factorials. Both
sides of each identity vanish at an infeasible prefix.
-/
set_option autoImplicit false
noncomputable section
namespace Collatz.Profile.Given
open MathFind.Bridge

/-- A feasible trial total has positive probability. -/
theorem chance_pos {k m : ℕ} (hm : m ≤ k) : 0 < chance k m := by
  rw [binomial]
  have := Nat.choose_pos hm
  positivity

/-- The probability of seeing m at the horizon, expressed as a
likelihood ratio on prefixes. Only t ≤ k is used. At t=k it is
a singleton indicator divided by the binomial mass. -/
def weight (k m t i : ℕ) : ℝ := smooth (k-t) (exactly m) i / chance k m

/-- The empty prefix always has likelihood ratio one. -/
theorem start {k m : ℕ} (hm : m ≤ k) : weight k m 0 0 = 1 := by
  simp [weight,smooth_single,(chance_pos hm).ne']

/-- The full count is tested without any remaining random bits. -/
theorem finish (k m i : ℕ) : weight k m k i = exactly m i / chance k m := by
  simp [weight,smooth]

/-- Every completion probability is between zero and one. The bound
obtained here will be used only for cuts sufficiently far from zero. -/
theorem weight_bounds (k m t i : ℕ) :
    0 ≤ weight k m t i ∧ weight k m t i ≤ 1 / chance k m := by
  have hp : 0 ≤ chance k m := by rw [binomial]; positivity
  have hl := smooth_mono (k-t) i (F:=fun _ => 0) (G:=exactly m)
    (fun j _ _ => by unfold exactly; split <;> norm_num)
  have hu := smooth_mono (k-t) i (F:=exactly m) (G:=fun _ => 1)
    (fun j _ _ => by unfold exactly; split <;> norm_num)
  rw [smooth_const] at hl hu
  exact ⟨div_nonneg hl hp,div_le_div_of_nonneg_right hu hp⟩

/-- Taking one ordinary trial transports the later weight back to
the earlier one. This identity will telescope across the defects. -/
theorem backward {k t : ℕ} (ht : t < k) (m : ℕ) :
    next (weight k m (t+1)) = weight k m t := by
  funext i
  simp only [next,weight,show k-t=k-(t+1)+1 by omega,smooth.eq_2]
  ring

/-- Selecting a single bin in the covariance identity determines the
relative weights of a success and failure on the next tick.
The initial i counts are external to these n+1 fresh trials. -/
private theorem select (n m i : ℕ) :
    ((m:ℝ)-i) * smooth (n+1) (exactly m) i =
      ((n:ℝ)+1) * (1/4) * smooth n (exactly m) (i+1) := by
  have he : (fun j => center (n+1) j * exactly m (i+j)) =
      (fun j => ((m:ℝ)-i-((n:ℝ)+1)/4) * exactly m (i+j)) := by
    funext j
    by_cases h : i+j=m
    · subst m
      simp only [center,Nat.cast_succ,Nat.cast_add]
      ring
    · simp [exactly,h]
  have h := covariance n (fun j => exactly m (i+j))
  simp only [he,smooth_mul,diff,translate,add_zero] at h
  simp only [smooth.eq_2,next,q,variance] at h ⊢
  linarith only [h]

/-- Joint probability of a successful next draw and the required
final count, with both sides divided by the original binomial mass.
No division by the mass of the current prefix is involved. -/
theorem success {k t : ℕ} (ht : t < k) (m i : ℕ) :
    (1/4:ℝ) * weight k m (t+1) (i+1) =
      (((m:ℝ)-i) / ((k:ℝ)-t)) * weight k m t i := by
  have hn : (↑(k-(t+1):ℕ):ℝ) + 1 = k-(t:ℝ) := by
    rw [Nat.cast_sub (by omega),Nat.cast_succ]
    ring
  have hk : 0 < (k:ℝ)-t := sub_pos.mpr (by exact_mod_cast ht)
  have h := select (k-(t+1)) m i
  rw [hn,show k-(t+1)+1=k-t by omega] at h
  unfold weight
  rw [← mul_div_assoc,← mul_div_assoc]
  congr 1
  field_simp
  linarith only [h]

/-- Centering turns each update into a perturbation of one. Use the
signed constant r = 4 after a one and r = −4/3 after a zero. The same
formula in the second line records the increment in the linear fit. -/
theorem transition {k t j : ℕ} (ht : t < k) (m : ℕ) (hj : j ≤ t+1) :
    ∃ i ≤ t, ∃ r : ℝ, |r| ≤ 4 ∧
      weight k m (t+1) j - weight k m t i =
        r * (weight k m t i * ((center k m - center t i) / ((k:ℝ)-t))) ∧
      center (t+1) j - center t i = r * variance := by
  have hk : (k:ℝ)-t ≠ 0 := (sub_pos.mpr (show (t:ℝ) < k by exact_mod_cast ht)).ne'
  -- All positive child counts can be reached by adding one to the
  -- previous count. Use the zero edge just for the left boundary.
  cases j with
  | succ i =>
    refine ⟨i,by omega,4,by norm_num,?_,?_⟩
    · have h := success ht m i
      unfold center
      field_simp at h ⊢
      linarith only [h]
    · simp only [center,variance,Nat.cast_succ]; ring
  | zero =>
    refine ⟨0,Nat.zero_le _, -4/3,by norm_num,?_,?_⟩
    · have h := congrFun (backward ht m) 0
      rw [next,success ht,q] at h
      unfold center
      field_simp at h ⊢
      linarith only [h]
    · simp only [center,variance,Nat.cast_succ]; ring

/-- An adjacent-bin comparison with no division, including the last
bin. Both sides count the same number of marked successes, with the
factor three from the ratio of the two bit probabilities. -/
theorem adjacent (k i : ℕ) :
    3 * ((i:ℝ)+1) * chance k (i+1) = ((k:ℝ)-i) * chance k i := by
  cases k with
  | zero =>
    cases i <;> simp [binomial]
  | succ k =>
    have h := select k (i+1) 0
    have e := select k i 0
    simp only [smooth_single,smooth_previous,Nat.cast_succ,zero_add,Nat.cast_zero,
      sub_zero,previous.eq_2] at h e
    have step := smooth_single (k+1) i
    rw [smooth,next,q,smooth_single,smooth_previous] at step
    push_cast
    linarith only [h,e,congrArg (fun z : ℝ => ((k:ℝ)+1)*z) step]

end Collatz.Profile.Given
