module

public import Collatz.QuotientCounts
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! On n fixed trits the normalized tree projection tends to the
geometric law. A pointwise estimate suffices. The factor 6^n is paid
only once, while each additional tick contracts the bound by 7/8.
There is no uniform approximation at unrestricted precision. -/

@[expose] public section
noncomputable section
namespace Collatz.InverseTree
open StationaryWords Filter Topology Real

/-- Uniform error on one fixed quotient. The first-precision odd term
uses the exact common value on the trivial quotient. -/
theorem quotient_error (k n z : ℕ) :
    |quotient k n z - residueDensity n z| ≤ (6:ℝ)^n * (7/8:ℝ)^k := by
  induction k generalizing n z with
  | zero =>
    have h : 0 ≤ cylinderMass n z ∧ cylinderMass n z ≤ 1 :=
      residue_bounds (stationary Quarter.member) _ _
    have nonneg : 0 ≤ residueDensity n z := mul_nonneg (by positivity) h.1
    have cap : residueDensity n z ≤ (6:ℝ)^n := by
      unfold residueDensity
      apply (mul_le_of_le_one_right (by positivity) h.2).trans
      apply (mul_le_of_le_one_left (by positivity) (by norm_num : (2:ℝ)/3 ≤ 1)).trans
      exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
    have unit : 0 ≤ quotient 0 n z ∧ quotient 0 n z ≤ 1 := by
      cases n with
      | zero => norm_num [quotient]
      | succ n => rw [quotient]; split <;> norm_num
    rw [pow_zero,mul_one,abs_le]
    constructor <;> linarith [one_le_pow₀ (by norm_num : (1:ℝ) ≤ 6) (n := n)]
  | succ k ih =>
    cases n with
    | zero =>
      rw [quotient,density_zero,sub_self,abs_zero]
      positivity
    | succ n =>
      have odd : |oddPull (quotient k n) z - oddPull (residueDensity n) z| ≤
          (6:ℝ)^n * (7/8:ℝ)^k := by
        unfold oddPull
        split
        · exact ih _ _
        rw [sub_self,abs_zero]
        positivity
      have even := ih (n+1) (2*z)
      rw [pow_succ 6] at even
      rw [quotient,density_step,pow_succ 6,pow_succ,abs_le]
      rw [abs_le] at even odd
      constructor <;> linarith

/-- Taking the number of ticks to infinity at any fixed precision
recovers its normalized cylinder mass. -/
theorem quotient_limit (n z : ℕ) :
    Tendsto (fun k => quotient k n z) atTop (𝓝 (residueDensity n z)) := by
  have decay := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 7/8)
    (by norm_num)).const_mul ((6:ℝ)^n)
  rw [mul_zero] at decay
  rw [Metric.tendsto_nhds]
  intro ε he
  filter_upwards [decay.eventually_lt_const he] with k hk
  rw [Real.dist_eq]
  exact (quotient_error k n z).trans_lt hk

/-- The arithmetic mean of the three finer densities is the coarser one. -/
theorem density_down (n z : ℕ) :
    down n (residueDensity (n+1)) z = residueDensity n z := by
  have lim := (((quotient_limit (n+1) z).add (quotient_limit (n+1) (z+3^n))).add
    (quotient_limit (n+1) (z+2*3^n))).div_const 3
  apply tendsto_nhds_unique lim
  exact (quotient_limit n z).congr (fun k => (quotient_down k n z).symm)

/-- Uniform bounds on the tree pass to every precision without any
change of constants. -/
theorem density_of_counts {a b : ℝ} (h : ∀ k, BetweenUnits a b (normalized k))
    (n : ℕ) (hn : 1 ≤ n) : BetweenUnits a b (residueDensity n) := by
  intro z hz
  have cap (k) := quotient_between (h k) n hn z hz
  exact ⟨ge_of_tendsto' (quotient_limit n z) (fun k => (cap k).1),
    le_of_tendsto' (quotient_limit n z) (fun k => (cap k).2)⟩

end Collatz.InverseTree
