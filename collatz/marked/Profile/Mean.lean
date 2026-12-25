import Profile.Histogram

/-!
# The root-dependent shift of the mean

The quantity that converges before normalization is the centered
first moment of the *measure*. Only after controlling it and the
mass separately do we divide to get the mean of a uniform leaf.

At every root congruent to 1 modulo 3 the first bit is zero. There is one fewer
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

/-- A root in the first unit class admits only doubling. This holds
for negative roots too. The factor q pays for the extra tick in the
unnormalized histogram, while the initial zero adds no odd input. -/
theorem forced_hist {x : ℤ} (hx : x % 3 = 1) (k : ℕ) (Z : ℕ → ℝ) :
    hist (k+1) x Z = q * hist k (2*x) Z := by
  unfold hist
  rw [pruned_succ, ite_eq_right (by omega : ¬ (x%9 = 2 ∨ x%9 = 8)), add_zero]
  rfl

/-- At 1 this is the first step of the two-tick cycle decomposition. -/
theorem forced (k : ℕ) (Z : ℕ → ℝ) :
    hist (k+1) 1 Z = q * hist k 2 Z :=
  forced_hist (x := 1) (by decide) k Z

/-- The factor q cancels between numerator and denominator. Centering
at two different depths then changes the shift by exactly one trial mean. -/
theorem forced_shift_at {x : ℤ} (hx : x % 3 = 1) (k : ℕ) :
    shift k (2*x) - shift (k+1) x = 1/4 := by
  have h : uniform (k+1) x (fun i => (i:ℝ)) = uniform k (2*x) (fun i => (i:ℝ)) := by
    unfold uniform total
    rw [forced_hist hx, forced_hist hx, mul_div_mul_left _ _ (by norm_num [q] : q ≠ 0)]
  rw [mean_eq _ _ (by omega),mean_eq _ _ (by omega),Nat.cast_succ] at h
  linarith

/-- The original comparison between the roots 1 and 2 at finite depth. -/
theorem forced_shift (k : ℕ) : shift k 2 - shift (k+1) 1 = 1/4 :=
  forced_shift_at (x := 1) (by decide) k

/-- The two profiles transform differently under a forced doubling.
The level size gains a factor of 4/3 and the shift gains an additive
quarter. No assumption about a return to the original root is needed. -/
theorem doubling_pair (x : ℤ) (hx : x % 3 = 1) :
    profile (2*x) = 4/3 * profile x ∧ correction (2*x) - correction x = 1/4 := by
  constructor
  · have h := profile_equation x
    rw [ite_eq_right (by omega : ¬ (x%9 = 2 ∨ x%9 = 8)), q] at h
    linarith
  · -- Align the two depths before taking the limit. The left root
    -- has already used its first tick and so has one less trial.
    have ht := (shift_limit (2*x) (by omega)).sub
      ((shift_limit x (by omega)).comp (tendsto_add_atTop_nat 1))
    apply tendsto_nhds_unique ht
    simp only [Function.comp_def,forced_shift_at hx]
    exact tendsto_const_nhds

/-- The pair on the short cycle, used to identify the first-visit shift. -/
theorem correction_gap : correction 2 - correction 1 = 1/4 :=
  (doubling_pair 1 (by decide)).2

/-- Two numbers a quarter apart cannot both lie strictly inside the
interval from −1/8 to 1/8. This allows equality at either endpoint. -/
theorem pair_witness (x : ℤ) (hx : x % 3 = 1) :
    1/8 ≤ |correction x| ∨ 1/8 ≤ |correction (2*x)| := by
  by_contra! h
  linarith only [(doubling_pair x hx).2, (abs_lt.mp h.1).1, (abs_lt.mp h.2).2]

/-- At least one of the two positive roots witnesses a nonzero shift.
This leaves the sign of the correction at 1 undecided. -/
theorem witness : 1/8 ≤ |correction 1| ∨ 1/8 ≤ |correction 2| :=
  pair_witness 1 (by decide)

/-- Passing through a zero subtracts the mean of one trial. Passing
through a one adds its complement. Work with the unnormalized first
moment so both child terms still carry the same factor q. -/
theorem centered_children (k : ℕ) (x : ℤ) :
    centered (k+1) x = q * (centered k (2*x) - 1/4 * total k (2*x)) +
      if x%9 = 2 ∨ x%9 = 8 then
        q * (centered k ((2*x-1)/3) + q * total k ((2*x-1)/3)) else 0 := by
  -- Use the count i of the remaining word in both child histograms.
  have split : centered (k+1) x = q * hist k (2*x) (center (k+1)) +
      if x%9 = 2 ∨ x%9 = 8 then
        q * hist k ((2*x-1)/3) (fun i => center (k+1) (i+1)) else 0 := by
    unfold centered hist
    rw [pruned_succ]
    rfl
  have zero : center (k+1) = fun i => -(1/4) + 1 * center k i := by
    funext i
    simp only [center,Nat.cast_succ]
    ring
  have one : (fun i => center (k+1) (i+1)) = fun i => q + 1 * center k i := by
    funext i
    simp only [center,Nat.cast_succ,q]
    ring
  -- Rewrite the shifted test first, before replacing the bare one.
  rw [split,one,zero,hist_affine,hist_affine]
  split <;> ring

/-- First-edge equation for the limit J = f h on integer units.
The equation also holds at nonunits, whose levels carry no mass.
It is the pointwise input to the calculation of signed class integrals. -/
theorem first_equation (x : ℤ) :
    first x = q * (first (2*x) - 1/4 * profile (2*x)) +
      if x%9 = 2 ∨ x%9 = 8 then
        q * (first ((2*x-1)/3) + q * profile ((2*x-1)/3)) else 0 := by
  have lim (y : ℤ) : Tendsto (fun k => centered k y) atTop (𝓝 (first y)) := by
    obtain ⟨B,c,_,hc,h⟩ := uniform_first
    rw [tendsto_iff_dist_tendsto_zero]
    exact squeeze_zero (fun _ => dist_nonneg)
      (fun k => (Real.dist_eq _ _).trans_le (h k y)) (by simpa using (rate_zero hc).const_mul B)
  -- The residue test is fixed as k varies. Consequently a blocked
  -- odd branch contributes zero before and after passage to the limit.
  apply tendsto_nhds_unique ((lim x).comp (tendsto_add_atTop_nat 1))
  simp only [Function.comp_def,centered_children]
  have even := ((lim (2*x)).sub ((total_limit (2*x)).const_mul (1/4:ℝ))).const_mul q
  split
  · exact even.add (((lim _).add ((total_limit _).const_mul q)).const_mul q)
  · simpa only [add_zero] using even

end Collatz.Profile
