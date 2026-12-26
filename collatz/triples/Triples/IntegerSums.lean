module

public import Triples.LocalFactors
public import Evertse1984.Corollaries
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# An integer form of the Subspace Theorem estimate (Section 5)

We use Ralf Stephan's proof of Corollary 2 of Evertse (1984). It allows
cancelling proper subsums as long as every term and the full sum are
nonzero. The price is a minimum instead of a maximum at the selected
place. The product estimate in LocalFactors shows why that is sufficient.

The two primes here have different roles. Dividing by powers of two
undoes the movement of blocks within the binary word. The power of
three is supplied by the common age of the bounding runs.
-/

@[expose] public section
noncomputable section
namespace Collatz.Triples
open NumberField

/-- The prime defining the finite place at which powers of two are measured. -/
private def p2 : Nat.Primes := ⟨2, by decide⟩
/-- The second finite place measures the power of three in the chosen summand. -/
private def p3 : Nat.Primes := ⟨3, by decide⟩
/-- Include both finite places in the product estimate for the integer sum. -/
private def primes : Finset Nat.Primes := {p2, p3}

/-- Distinguish the two places so that the product contains each factor exactly once.
-/
private theorem separate : p2 ≠ p3 := by decide

/-- Only the 3-adic place survives restriction to the distinguished set.
In particular its multiplicity is one. -/
private theorem selected (f : AbsoluteValue ℚ ℝ → ℝ) :
    placeProd (Rat.heightOneSpectrumOfPrimes primes) {atThree} f = f atThree := by
  classical
  have neq : (Rat.finitePlace p2).maximalIdeal ≠ (Rat.finitePlace p3).maximalIdeal := by
    intro e
    apply separate
    apply Rat.finitePlace_injective
    rw [← FinitePlace.mk_maximalIdeal (Rat.finitePlace p2), e, FinitePlace.mk_maximalIdeal]
  have hinf : (default : InfinitePlace ℚ).1 ≠ atThree := Rat.infinitePlace_val_ne_padic p3
  have h2 : (Rat.finitePlace p2).1 ≠ atThree := by
    rw [Rat.finitePlace_val]
    exact two_ne_three
  have h3 : (Rat.finitePlace p3).1 = atThree := Rat.finitePlace_val p3
  simp only [placeProd, Fintype.prod_unique, Rat.heightOneSpectrumOfPrimes,
    primes, Finset.image_insert, Finset.image_singleton, Finset.prod_insert
      (Finset.notMem_singleton.mpr neq), Finset.prod_singleton,
    FinitePlace.mk_maximalIdeal, h3]
  rw [Rat.finitePlace_val] at h2
  simp [Set.mulIndicator, hinf, h2]

/-- At all three places together the ordinary and dyadic factors occur
once each. Keep the 3-adic factor separate for later cancellation. -/
private theorem full (z : ℤ) :
    placeProd (Rat.heightOneSpectrumOfPrimes primes) Set.univ (fun v => v (z : ℚ)) =
      (|(z : ℝ)| * atTwo (z : ℚ)) * atThree (z : ℚ) := by
  rw [Rat.placeProd_primes_apply, primes, Finset.prod_insert
    (Finset.notMem_singleton.mpr separate), Finset.prod_singleton, ← mul_assoc, Rat.cast_intCast]
  rfl

/-- Uniform in the integer coefficients and all binary offsets for a fixed
finite index type. The product of coefficient sizes controls the 3-adic
divisibility of the sum up to an arbitrarily small power of its scale. -/
theorem integer_sums (ι : Type) [Fintype ι] [Nonempty ι] {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (a : ι → ℤ) (v : ι → ℕ) (h : ℕ),
      let z := fun i => a i * 2 ^ v i
      (∀ i, z i ≠ 0) → (∑ i, z i) ≠ 0 → (3 : ℤ)^h ∣ ∑ i, z i →
      C * (3 : ℝ)^h ≤ (∏ i, |(a i : ℝ)|) * (⨆ i, |(z i : ℝ)|) ^ ε := by
  classical
  obtain ⟨C, hC, bound⟩ := exists_pos_forall_placeProd_iInf_le
    (Rat.heightOneSpectrumOfPrimes primes) ι hε
  refine ⟨C, hC, ?_⟩
  intro a v h z hn hs hd
  -- Select only the place above three. The other places still occur in the product
  -- controlling the individual summands.
  have key := bound {atThree} (fun i => (z i : ℚ))
    (fun i => isIntegral_algebraMap (x := z i))
    (fun i => by exact_mod_cast hn i) (by exact_mod_cast hs)
  rw [selected, selected, ← Int.cast_sum] at key
  simp only [full, house_intCast, Int.cast_abs, Finset.prod_mul_distrib] at key
  -- Cancel the positive product before bounding any of its factors.
  -- The same product of local absolute values occurs on both sides. Prove it positive
  -- before cancelling, using nonvanishing of every summand.
  let P := ∏ i, atThree (z i : ℚ)
  have hp : 0 < P := Finset.prod_pos fun i _ =>
    atThree.pos (by exact_mod_cast hn i)
  let H := ⨆ i, |(z i : ℝ)|
  have hH : 0 < H := by
    obtain ⟨j⟩ := ‹Nonempty ι›
    exact lt_of_lt_of_le (abs_pos.mpr (by exact_mod_cast hn j : (z j : ℝ) ≠ 0))
      (le_ciSup (f := fun i => |(z i : ℝ)|) (Finite.bddAbove_range _) j)
  have main : C * H ^ (-ε) ≤ (∏ i, |(a i : ℝ)|) * ((3 : ℝ)^h)⁻¹ := by
    apply le_of_mul_le_mul_right _ hp
    calc
      _ = C * P * H ^ (-ε) := by ring
      _ ≤ C * (⨅ i, atThree (z i : ℚ)) * H ^ (-ε) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (product_le_min z) hC.le)
          (Real.rpow_nonneg hH.le _)
      _ ≤ _ := key
      _ ≤ (∏ i, |(a i : ℝ)|) * P * ((3 : ℝ)^h)⁻¹ := by
        apply mul_le_mul _ (sum_factor hd) (apply_nonneg _ _) (by positivity)
        rw [← Finset.prod_mul_distrib]
        exact mul_le_mul_of_nonneg_right (Finset.prod_le_prod₀
          (fun i _ => mul_nonneg (abs_nonneg _) (apply_nonneg _ _))
          (fun i _ => shifted_block (a i) (v i))) hp.le
      _ = _ := by ring
  -- Clear the two positive denominators, retaining the same constant.
  rw [Real.rpow_neg hH.le, ← div_eq_mul_inv, ← div_eq_mul_inv] at main
  exact (div_le_div_iff₀ (Real.rpow_pos_of_pos hH _) (by positivity)).mp main

end Collatz.Triples
