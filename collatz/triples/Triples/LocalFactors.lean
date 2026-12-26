module

public import DiophantineApproximation.RationalPlaces
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Local factors in the estimate for separated binary runs (Section 5)

A nonzero integer term a · 2^v may have either sign. Its ordinary size
times its 2-adic size is at most |a|. At 3 all integer factors are at
most one, so even the minimum of the local factors dominates their
product. This allows Evertse's corollary with cancelling subsums.
-/

@[expose] public section
noncomputable section
namespace Collatz.Triples

/-- Rational p-adic absolute values viewed in the ordered real field. -/
def atTwo := Rat.AbsoluteValue.padic 2
/-- The distinguished place measures divisibility of the sum by three. -/
def atThree := Rat.AbsoluteValue.padic 3

/-- Separate the two finite places by their values on 2. -/
theorem two_ne_three : atTwo ≠ atThree := by
  intro e
  have h := congrArg (fun f : AbsoluteValue ℚ ℝ => f 2) e
  have a : padicNorm 2 (2 : ℚ) = (2 : ℚ)⁻¹ := by
    exact_mod_cast padicNorm.padicNorm_p (p := 2) (by decide)
  have b : padicNorm 3 (2 : ℚ) = 1 := by
    exact_mod_cast (padicNorm.nat_eq_one_iff (p := 3) 2).mpr (by decide)
  change (padicNorm 2 (2 : ℚ) : ℝ) = (padicNorm 3 (2 : ℚ) : ℝ) at h
  rw [a, b] at h
  norm_num at h

/-- Both finite factors are bounded by one on the integers. -/
theorem integral_factor (p : ℕ) [Fact p.Prime] (z : ℤ) :
    Rat.AbsoluteValue.padic p (z : ℚ) ≤ 1 := by
  rw [Rat.AbsoluteValue.padic_eq_padicNorm]
  exact_mod_cast padicNorm.of_int (p := p) z

/-- Moving a binary block to the left costs nothing in the product of
the ordinary and dyadic absolute values. -/
theorem shifted_block (a : ℤ) (v : ℕ) :
    |((a * 2 ^ v : ℤ) : ℝ)| * atTwo ((a * 2 ^ v : ℤ) : ℚ) ≤ |(a : ℝ)| := by
  have h2 : atTwo 2 = (2 : ℝ)⁻¹ := by
    unfold atTwo
    rw [Rat.AbsoluteValue.padic_eq_padicNorm]
    have e : padicNorm 2 (2 : ℚ) = (2 : ℚ)⁻¹ := by
      exact_mod_cast padicNorm.padicNorm_p (p := 2) (by decide)
    rw [e]
    norm_num
  push_cast
  rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 ^ v), map_mul, map_pow,
    h2, mul_mul_mul_comm, ← mul_pow, mul_inv_cancel₀ (by norm_num : (2 : ℝ) ≠ 0),
    one_pow, mul_one]
  exact mul_le_of_le_one_right (abs_nonneg _) (integral_factor 2 a)

/-- Extract the full requested power of three. No coprimality is
required of the quotient. -/
theorem sum_factor {z : ℤ} {h : ℕ} (d : (3 : ℤ)^h ∣ z) :
    atThree (z : ℚ) ≤ ((3 : ℝ)^h)⁻¹ := by
  have h3 : atThree 3 = (3 : ℝ)⁻¹ := by
    unfold atThree
    rw [Rat.AbsoluteValue.padic_eq_padicNorm]
    have e : padicNorm 3 (3 : ℚ) = (3 : ℚ)⁻¹ := by
      exact_mod_cast padicNorm.padicNorm_p (p := 3) (by decide)
    rw [e]
    norm_num
  obtain ⟨q, rfl⟩ := d
  push_cast
  rw [map_mul, map_pow, h3, inv_pow]
  exact mul_le_of_le_one_right (by positivity) (integral_factor 3 q)

/-- This inequality is in the direction needed to cancel the product
of the 3-adic factors from both sides of Evertse's bound. -/
theorem product_le_min {ι : Type} [Fintype ι] [Nonempty ι] (z : ι → ℤ) :
    (∏ i, atThree (z i : ℚ)) ≤ ⨅ i, atThree (z i : ℚ) := by
  classical
  refine le_ciInf fun i => ?_
  simpa using Finset.prod_le_prod_of_subset_of_le_one₀
    (f := fun j => atThree (z j : ℚ)) (Finset.singleton_subset_iff.mpr (Finset.mem_univ i))
    (fun _ _ => apply_nonneg _ _) (fun j _ _ => integral_factor 3 (z j))

end Collatz.Triples
