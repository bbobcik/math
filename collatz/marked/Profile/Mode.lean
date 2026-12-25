import Profile.Variation
import Mathlib.Analysis.SpecialFunctions.Stirling

/-!
# Size of the binomial peak at a multiple of four

Only the central bin at 4n trials needs factorial estimates. At that
point the powers of n and e cancel exactly in Stirling's formula. We
keep a quantitative bound on the error by summing the stepwise logarithm
inequality from mathlib. In the next file monotonicity of the peak will
cover the other three residue classes without a uniform Stirling expansion.
-/
set_option autoImplicit false
noncomputable section
namespace Collatz.Profile
open Real Stirling Filter
open scoped Topology

/-- The selected mode of the independent distribution. -/
def topMass (k : ℕ) := chance k ((k+1)/4)

/-- The coefficient of 1/√k in the leading term of the peak. -/
def gaussian : ℝ := 1 / √(2 * π * variance)

/-- In particular, a nonzero shift gives a strictly positive leading coefficient. -/
theorem gaussian_pos : 0 < gaussian := by unfold gaussian variance; positivity

/-- Stirling's sequence is decreasing from index one onward. -/
private theorem decreasing {n m : ℕ} (hn : 0 < n) (h : n ≤ m) :
    stirlingSeq m ≤ stirlingSeq n := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (hn.trans_le h).ne'
  exact stirlingSeq'_antitone (show j ≤ l by omega)

/-- Telescope the Robbins bound starting at an arbitrary positive n.
The remaining term at the upper end has the helpful sign. -/
private theorem log_error (n : ℕ) (hn : 0 < n) :
    log (stirlingSeq n) - log (√π) ≤ 1 / (12 * (n:ℝ)) := by
  -- First telescope a finite sequence of logarithms. Keeping its upper endpoint
  -- free lets us use the known Stirling limit afterward.
  have finite (m : ℕ) (hm : n ≤ m) :
      log (stirlingSeq n) - log (stirlingSeq m) ≤
        1 / (12 * (n:ℝ)) - 1 / (12 * (m:ℝ)) := by
    induction m, hm using Nat.le_induction with
    | base => simp
    | succ m hm ih =>
      have hp : 0 < (m:ℝ) := by exact_mod_cast hn.trans_le hm
      -- The adjacent reciprocal terms cancel over the range from
      -- n through m−1. No asymptotic remainder enters the finite sum.
      have he : 1 / (12*(m:ℝ)*(m+1)) =
          1 / (12*(m:ℝ)) - 1 / (12*((m+1:ℕ):ℝ)) := by
        rw [Nat.cast_succ]
        field_simp
        ring
      have h := log_stirlingSeq_sdiff_le m
      rw [he] at h
      linarith
  apply le_of_tendsto (tendsto_const_nhds.sub
    (tendsto_stirlingSeq_sqrt_pi.log (by positivity)))
  filter_upwards [eventually_ge_atTop n] with m hm
  exact (finite m hm).trans (sub_le_self _ (by positivity))

/-- The lower estimate is used only at the two smaller factorials.
The inequality exp(v) ≥ 1+v suffices here. -/
private theorem ratio_lower (n : ℕ) (hn : 0 < n) :
    1 - 1/(12*(n:ℝ)) ≤ √π / stirlingSeq n := by
  have hp := lt_of_lt_of_le (by positivity : 0 < √π) (sqrt_pi_le_stirlingSeq hn.ne')
  have e := add_one_le_exp (log (√π) - log (stirlingSeq n))
  rw [exp_sub,exp_log (by positivity),exp_log hp] at e
  exact le_trans (by linarith only [log_error n hn]) e

/-- Dimensionless correction at the exact center of 4n trials. -/
def stirlingRatio (n : ℕ) : ℝ :=
  √π * stirlingSeq (4*n) / (stirlingSeq n * stirlingSeq (3*n))

/-- In the upper bound cancel the largest argument against the smallest.
For the lower bound replace both denominator factors by the larger one. -/
theorem ratio_bounds (n : ℕ) (hn : 0 < n) :
    1 - 1 / (6*(n:ℝ)) ≤ stirlingRatio n ∧ stirlingRatio n ≤ 1 := by
  have ha := sqrt_pi_le_stirlingSeq hn.ne'
  have hb := sqrt_pi_le_stirlingSeq (show 3*n ≠ 0 by omega)
  have hc := sqrt_pi_le_stirlingSeq (show 4*n ≠ 0 by omega)
  have hp : 0 < √π := by positivity
  have h₁ := hp.trans_le ha
  have h₃ := hp.trans_le hb
  have h₄ := hp.trans_le hc
  unfold stirlingRatio
  -- All three factors are positive. Compare the increasing index in the
  -- numerator to the larger denominator factor before estimating the loss.
  constructor
  · have he := ratio_lower n hn
    have hl : 1 - 1/(6*(n:ℝ)) ≤ (√π / stirlingSeq n)^2 := by
      have he' : 1 / (6*(n:ℝ)) = 2 * (1 / (12*(n:ℝ))) := by ring
      rw [he']
      nlinarith only [sq_nonneg (√π / stirlingSeq n - 1), he]
    refine hl.trans ?_
    rw [div_pow,sq,sq]
    exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hc hp.le)
      (by positivity) (mul_le_mul_of_nonneg_left (decreasing hn (by omega)) h₁.le)
  · rw [div_le_one (by positivity)]
    rw [mul_comm _ (stirlingSeq (3*n))]
    exact mul_le_mul hb (decreasing hn (by omega)) h₄.le h₃.le

/-- The central combinatorial cancellation, separated from all square
roots. This avoids evaluating any large powers or factorials. -/
private theorem powers (n : ℕ) :
    (((4:ℝ)*n) / exp 1)^(4*n) * ((1/4:ℝ)^n * (3/4:ℝ)^(3*n)) =
      ((n:ℝ)/exp 1)^n * ((3*(n:ℝ))/exp 1)^(3*n) := by
  -- Group all powers into n identical copies. The factors 4
  -- and 3 from the factorials cancel the two trial probabilities.
  rw [pow_mul, pow_mul, pow_mul, ← mul_pow, ← mul_pow, ← mul_pow]
  congr 1
  ring

/-- The square-root factors in the same cancellation. -/
private theorem roots (x : ℝ) (hx : 0 < x) :
    √(4*x) * √(2*(4*x)) / (√(2*x)*√(2*(3*x))) = gaussian * √π := by
  unfold gaussian variance
  rw [← sqrt_mul (by positivity),← sqrt_mul (by positivity),← sqrt_div (by positivity),
    one_div,inv_mul_eq_div,← sqrt_div (by positivity)]
  congr 1
  field_simp
  ring

/-- Exact central identity. The root factors and exponential powers are
accounted for separately above, so no numerical approximation is used. -/
theorem central (n : ℕ) (hn : 0 < n) :
    √((4*n:ℕ):ℝ) * topMass (4*n) = gaussian * stirlingRatio n := by
  -- Use the same normalization of Stirling's sequence in all three factorials.
  -- Powers and square roots are simplified by separate identities.
  have fac (j : ℕ) (hj : 0 < j) : (j.factorial:ℝ) =
      stirlingSeq j * (√(2*(j:ℝ)) * ((j:ℝ)/exp 1)^j) := by
    rw [stirlingSeq,div_mul_cancel₀ _ (by positivity)]
  unfold topMass stirlingRatio
  rw [show (4*n+1)/4=n by omega, binomial,Nat.cast_choose ℝ (by omega : n ≤ 4*n),
    show 4*n-n=3*n by omega,fac _ (by omega : 0 < 4*n),fac n hn,fac _ (by omega : 0 < 3*n)]
  push_cast
  have hp := powers n
  have hr := roots n (by positivity)
  have h₁ := lt_of_lt_of_le (by positivity : 0 < √π) (sqrt_pi_le_stirlingSeq hn.ne')
  have h₃ := lt_of_lt_of_le (by positivity : 0 < √π)
    (sqrt_pi_le_stirlingSeq (show 3*n ≠ 0 by omega))
  calc
    _ = (√(4*(n:ℝ)) * √(2*(4*(n:ℝ))) / (√(2*(n:ℝ))*√(2*(3*(n:ℝ))))) *
        (stirlingSeq (4*n) / (stirlingSeq n * stirlingSeq (3*n))) *
        ((((4:ℝ)*n)/exp 1)^(4*n) * ((1/4:ℝ)^n * (3/4:ℝ)^(3*n)) /
          (((n:ℝ)/exp 1)^n * ((3*(n:ℝ))/exp 1)^(3*n))) := by ring
    _ = _ := by
      rw [hp,hr,div_self (by positivity)]
      ring

end Collatz.Profile
