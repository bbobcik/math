module

public import Triples.IntegerSums
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# A uniform age bound for a bounded number of blocks (Section 5)

Two runs that have survived h links supply a nonzero signed difference
divisible by 3^h. After splitting the intervening bits, the product of
the coefficient sizes is bounded by 2^X, where X counts short bits.
The largest shifted term is at most 2^L, where L is the entire gap.

This module proves the arithmetic implication from those bounds. The
threshold depends only on the chosen loss and the bound on the number
of terms. In particular it is independent of the row and its width.
-/

@[expose] public section
namespace Collatz.Triples

/-- Absorb the unknown positive constant in the exponential gap between
two and three. The statement deliberately supplies no numerical onset. -/
private theorem absorb {C : ℝ} (pos : 0 < C) :
    ∃ H : ℕ, ∀ h ≥ H, (2 : ℝ)^h ≤ C * 3^h := by
  obtain ⟨H, e⟩ := exists_pow_lt_of_lt_one pos (show (2 : ℝ)/3 < 1 by norm_num)
  refine ⟨H, fun h le => ?_⟩
  have cmp := pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 2/3)
    (by norm_num : (2 : ℝ)/3 ≤ 1) le
  have lim := cmp.trans e.le
  rw [div_pow] at lim
  exact (div_le_iff₀ (by positivity)).mp lim

/-- The arithmetic condition for one fixed term count. A nonzero sum
requires at least one term, so index the counts starting at one. -/
def AgeEstimate (ε : ℝ) (n H : ℕ) : Prop :=
  ∀ (h L X : ℕ), H ≤ h → ∀ (a : Fin (n+1) → ℤ) (v : Fin (n+1) → ℕ),
    let z := fun i => a i * 2 ^ v i
    (∀ i, z i ≠ 0) → (∑ i, z i) ≠ 0 → (3 : ℤ)^h ∣ ∑ i, z i →
    (∏ i, |(a i : ℝ)|) ≤ (2 : ℝ)^X →
    (∀ i, |(z i : ℝ)| ≤ (2 : ℝ)^L) →
    (h : ℝ) ≤ X + ε * L

/-- Compare the two exponential bounds before taking logarithms.
Monotonicity of the real power avoids any choices of logarithm base. -/
theorem fixed_age_estimate {ε : ℝ} (hε : 0 < ε) (n : ℕ) :
    ∃ H, AgeEstimate ε n H := by
  obtain ⟨C, hC, bound⟩ := integer_sums (Fin (n+1)) hε
  obtain ⟨H, lim⟩ := absorb hC
  refine ⟨H, ?_⟩
  intro h L X hH a v z hn hs hd small wide
  have base : (0 : ℝ) ≤ ⨆ i, |(z i : ℝ)| := Real.iSup_nonneg fun _ => abs_nonneg _
  have major := Real.rpow_le_rpow base (ciSup_le wide) hε.le
  apply (Real.rpow_le_rpow_left_iff (by norm_num : (1 : ℝ) < 2)).mp
  rw [Real.rpow_natCast, Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_natCast,
    mul_comm ε, Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 2)]
  exact (lim h hH).trans ((bound a v h hn hs hd).trans
    (mul_le_mul small major (Real.rpow_nonneg base _) (by positivity)))

/-- Once a bound D on the term count minus one is fixed, take a single
threshold for all permitted dimensions. This order of quantifiers is
needed before summing over ages and over all rows. -/
theorem uniform_age_estimate {ε : ℝ} (hε : 0 < ε) (D : ℕ) :
    ∃ H, ∀ n ≤ D, AgeEstimate ε n H := by
  choose threshold ok using fixed_age_estimate hε
  refine ⟨(Finset.range (D+1)).sup threshold, ?_⟩
  intro n hn h L X hH
  have mem : n ∈ Finset.range (D+1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hn)
  exact ok n h L X ((Finset.le_sup (f := threshold) mem).trans hH)

end Collatz.Triples
