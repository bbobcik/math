import Profile.Histogram

/-!
# The root-dependent shift of the mean

The quantity that converges before normalization is the centered
first moment of the *measure*. Only after controlling it and the
mass separately do we divide to get the mean of a uniform leaf.

At 1 the first inverse step must double to 2. There is one fewer
trial than in the comparison binomial, so the two shifts differ
by exactly 1/4. This checks both the sign and the scale of the
coefficient used in the distributional approximation.
-/
set_option autoImplicit false
noncomputable section
namespace Collatz.Profile
open Filter MathFind.Bridge
open scoped Topology

/-- Average under the uniform pruned law. Its probabilistic meaning
is used only for a unit root, where the denominator is strictly positive. -/
def uniform (k : ℕ) (x : ℤ) (Z : ℕ → ℝ) : ℝ := hist k x Z / total k x

/-- Actual excess of the mean over k/4. -/
def shift (k : ℕ) (x : ℤ) : ℝ := centered k x / total k x

/-- The limiting signed first moment before division by the mass. -/
def first (x : ℤ) : ℝ := limUnder atTop (fun k => centered k x)

/-- The coefficient h in the expansion of the normalized law. -/
def correction (x : ℤ) : ℝ := first x / profile x

/-- The lower bound is used every time we cancel the total mass. -/
theorem total_pos (k : ℕ) (x : ℤ) (hx : ¬3 ∣ x) : 0 < total k x := by
  obtain ⟨_,_,ha,_,h⟩ := profile_bounds
  exact ha.trans_le ((h x hx).2.2 k).1

/-- Positivity of the limiting denominator is uniform in the root. -/
theorem profile_pos (x : ℤ) (hx : ¬3 ∣ x) : 0 < profile x := by
  obtain ⟨_,_,ha,_,h⟩ := profile_bounds
  exact ha.trans_le (h x hx).1

/-- The finite shift is indeed the ordinary mean less k/4. -/
theorem mean_eq (k : ℕ) (x : ℤ) (hx : ¬3 ∣ x) :
    uniform k x (fun i => (i:ℝ)) = (k:ℝ)/4 + shift k x := by
  have he : (fun i : ℕ => (i:ℝ)) = fun i => (k:ℝ)/4 + 1 * center k i := by
    funext i
    unfold center
    ring
  rw [uniform, he, hist_affine, shift, add_div, mul_div_cancel_right₀ _ (total_pos _ _ hx).ne',
    one_mul]

/-- Summing the centered differences gives the limiting signed moment. -/
theorem uniform_first :
    ∃ B c : ℝ, 0 < B ∧ 0 < c ∧
      ∀ k x, |centered k x - first x| ≤ B * rate c k := by
  obtain ⟨B,c,hB,hc,h⟩ := one_step
  obtain ⟨f,K,hK,hf,he⟩ := limit_of_steps centered (by positivity) (by positivity)
    (centered_step hc h hB)
  have heq : first = f := funext fun x => (hf x).limUnder_eq
  rw [heq]
  exact ⟨K,c/2/2,hK,by positivity,he⟩

/-- Evaluating the bound at depth zero controls the entire limiting
function. This avoids any compactness assumption about integer roots. -/
theorem correction_bound :
    ∃ H : ℝ, 0 < H ∧ ∀ x : ℤ, ¬3 ∣ x → |correction x| ≤ H := by
  obtain ⟨a,_,ha,_,h⟩ := profile_bounds
  obtain ⟨B,c,hB,_,hb⟩ := uniform_first
  have hp := rate_pos c 0
  refine ⟨B * rate c 0 / a,by positivity,?_⟩
  intro x hx
  -- At depth zero the only odd count is zero. Evaluating the convergence bound
  -- there controls the limiting numerator at every root.
  have hf : |first x| ≤ B * rate c 0 := by
    simpa [centered,hist,pruned,paths,ones,center] using hb 0 x
  rw [correction, abs_div, abs_of_pos (profile_pos _ hx)]
  exact div_le_div₀ (by positivity) hf ha (h x hx).1

/-- Reduce the exponent when combining two bounds. -/
theorem weaken {c r : ℝ} (h : r ≤ c) (k : ℕ) : rate c k ≤ rate r k :=
  Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg h) (sq_nonneg _))

/-- The small mass error is multiplied only by the bounded *limiting*
correction. The same constants work when the root varies with k. -/
theorem uniform_shift :
    ∃ B c : ℝ, 0 < B ∧ 0 < c ∧
      ∀ k : ℕ, ∀ x : ℤ, ¬3 ∣ x → |shift k x - correction x| ≤ B * rate c k := by
  obtain ⟨a,_,ha,_,h⟩ := profile_bounds
  obtain ⟨A,r,hA,hr,_,h₀⟩ := uniform_total
  obtain ⟨B,c,hB,hc,h₁⟩ := uniform_first
  obtain ⟨H,hH,hh⟩ := correction_bound
  refine ⟨(B+H*A)/a, min c r, by positivity, by positivity, ?_⟩
  intro k x hx
  have ht := total_pos k x hx
  have hp := profile_pos x hx
  -- Keep the finite mass as the sole denominator. The numerator is the error in
  -- the first moment minus h times the error in the mass.
  have e : shift k x - correction x =
      ((centered k x - first x) - correction x * (total k x - profile x)) / total k x := by
    unfold shift correction
    field_simp
    ring
  rw [e, abs_div, abs_of_pos ht, div_mul_eq_mul_div]
  have h₀' := (h₀ k x).trans (mul_le_mul_of_nonneg_left (weaken (min_le_right c r) k) hA.le)
  have h₁' := (h₁ k x).trans (mul_le_mul_of_nonneg_left (weaken (min_le_left c r) k) hB.le)
  have hj := rate_pos (min c r) k
  refine div_le_div₀ (by positivity) ?_ ha ((h _ hx).2.2 k).1
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, add_mul, mul_assoc]
  exact add_le_add h₁' (mul_le_mul (hh x hx) h₀' (abs_nonneg _) hH.le)

/-- Pointwise version for taking limits in the short-cycle identity. -/
theorem shift_limit (x : ℤ) (hx : ¬3 ∣ x) :
    Tendsto (fun k => shift k x) atTop (𝓝 (correction x)) := by
  obtain ⟨B,c,_,hc,h⟩ := uniform_shift
  rw [tendsto_iff_dist_tendsto_zero]
  exact squeeze_zero (fun _ => dist_nonneg)
    (fun k => (Real.dist_eq _ _).trans_le (h k x hx)) (by simpa using (rate_zero hc).const_mul B)

/-- At root 1 the first bit is zero and the remaining uniform law
is exactly the depth-k uniform law at 2. -/
theorem forced (k : ℕ) (Z : ℕ → ℝ) :
    hist (k+1) 1 Z = q * hist k 2 Z := by
  unfold hist
  rw [pruned_succ, ite_eq_right (by decide : ¬ ((1:ℤ)%9 = 2 ∨ (1:ℤ)%9 = 8)),add_zero]
  rfl

/-- Centering is performed at two different depths, even though the
uncentered count is the same random variable. -/
theorem forced_shift (k : ℕ) : shift k 2 - shift (k+1) 1 = 1/4 := by
  -- Conditioning is unnecessary here. Every word starts with the same zero at 1,
  -- and its remaining bits have exactly the uniform law at 2.
  have h : uniform (k+1) 1 (fun i => (i:ℝ)) = uniform k 2 (fun i => (i:ℝ)) := by
    unfold uniform total
    rw [forced, forced, mul_div_mul_left _ _ (by norm_num [q] : q ≠ 0)]
  rw [mean_eq _ _ (by decide),mean_eq _ _ (by decide),Nat.cast_succ] at h
  linarith

/-- A nonzero difference, independent of any numerical evaluation of h. -/
theorem correction_gap : correction 2 - correction 1 = 1/4 := by
  have ht := (shift_limit 2 (by decide)).sub
    ((shift_limit 1 (by decide)).comp (tendsto_add_atTop_nat 1))
  apply tendsto_nhds_unique ht
  simp only [Function.comp_def,forced_shift]
  exact tendsto_const_nhds

/-- One of these two fixed roots witnesses a nontrivial correction.
This does not decide which one, nor claim a nonzero shift at 1 alone. -/
theorem witness : 1/8 ≤ |correction 1| ∨ 1/8 ≤ |correction 2| := by
  by_contra! h
  linarith only [correction_gap, (abs_lt.mp h.1).1, (abs_lt.mp h.2).2]

end Collatz.Profile
