module

public import Collatz.Growth
public import Collatz.IntegerRate
public import Collatz.Preimages
public import Collatz.InverseTree
public import Collatz.GapEntropy
public import Collatz.GapBlocks
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# From variational estimates to Conjecture C

Applegate and Lagarias, On the Distribution of 3x+1 Trees, §2, pp. 6–8.
The two inputs below are propositions, passed explicitly to the final theorem.
Neither is assumed as an axiom.
-/

@[expose] public section
namespace Collatz.InverseTree
open Real Filter GapEntropy

/-- Positive integer roots prime to three. Zero fails the residue test. -/
abbrev Root := {z : ℕ // z % 3 ≠ 0}

/-- Restrict to admissible roots before taking a uniform limit. -/
def count (k m : ℕ) (z : Root) := gaps k m z.val

/-- Budget monotonicity and short extensions supply the general rounding rule. -/
theorem extendible : Growth.Extendible count 4 := by
  intro k m l r h z
  exact (extend k m r z.val z.property).trans (budgetMono h _ _ z.property)

/-- Upper bound for gap lists, restricted to fixed rational
means b/j and multiples m = j*n. The budget b*n then needs no flooring.
The error δ is measured per gap. -/
def MaximumBound : Prop :=
  ∀ b j : ℕ, 0 < j → j ≤ b → ∀ δ : ℝ, 0 < δ →
    ∀ᶠ n : ℕ in atTop, ∀ z : Root,
      (count (b * n) (j * n) z : ℝ) ≤ exp ((envelope (b / j : ℝ) + δ) * j * n)

/-- Lower bound for gap lists at mean four only, in natural
logarithms. Counting up to the budget suffices for the depth identity. -/
def MinimumBound : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop, ∀ z : Root,
    exp ((geometric 4 - log 3 - δ) * n) ≤ (count (4 * n) n z : ℝ)

/-- Use the tangent bound with a per-gap allowance of 1/j. The resulting
error n is independent of the chosen numerator and denominator. -/
theorem upper (h : MaximumBound) : Growth.RayUpper count (log (4 / 3)) := by
  intro b j hj hjb
  have jp : (0 : ℝ) < j := by exact_mod_cast hj
  have a : (1 : ℝ) ≤ b / j := (one_le_div jp).mpr (by exact_mod_cast hjb)
  filter_upwards [h b j hj hjb (1 / j) (one_div_pos.mpr jp)] with n hn z
  apply (hn z).trans
  apply exp_le_exp.mpr
  apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
  apply (mul_le_mul_of_nonneg_right (add_le_add_left (price a) (1 / j)) jp.le).trans
  apply le_of_eq
  field_simp

/-- Four ticks per gap turn an allowance ε per tick into 4ε per gap. -/
theorem lower (h : MinimumBound) : Growth.RayLower count (log (4 / 3)) 4 := by
  intro ε he
  filter_upwards [h (4 * ε) (by linarith)] with n hn z
  rw [atFour] at hn
  push_cast
  convert hn z using 2
  ring

/-- Uniform in the root, including roots chosen as a function of depth.
The threshold can depend on ε. No fixed multiplicative error is asserted. -/
def ConjectureC : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ k : ℕ in atTop, ∀ z : Root,
    |log (leaves k z.val) / k - log (4 / 3)| ≤ ε

/-- The conditional reduction. The finite depth identity and the transfer
from fixed means to all depths have no remaining hypotheses. -/
theorem conjectureC_of_bounds (hi : MaximumBound) (lo : MinimumBound) : ConjectureC := by
  have h := Growth.rate_of_rays extendible (log_nonneg (by norm_num : (1 : ℝ) ≤ 4 / 3))
    (by decide : 0 < 4) (upper hi) (lower lo)
  have eq : Growth.total count = fun k (z : Root) => leaves k z.val := by
    funext k z
    exact (depth k z.val).symm
  rw [eq] at h
  exact (Growth.rate_iff (fun k (z : Root) => positive k z.val) _).mp h

/-- Exact integer version using cardinalities of forward preimage sets.
This also verifies the choice of leaf count in the logarithmic statement. -/
theorem integer_iff :
    Growth.IntegerRate (fun k (z : Root) => (inputs k z.val).card) 4 3 ↔ ConjectureC := by
  have eq : (fun k (z : Root) => (inputs k z.val).card) =
      fun k (z : Root) => leaves k z.val := by
    funext k z
    exact card_inputs k z.val z.property
  have pos := fun k (z : Root) => positive k z.val
  rw [eq, Growth.integerRate_iff pos (by decide) (by decide), Growth.rate_iff pos]
  unfold ConjectureC
  push_cast
  rfl

/-- For each tolerance, find just one positive block length and an
integer count B witnessed at every residue. No threshold is requested. -/
def LowerBlocks : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ r B : ℕ, 0 < r ∧
    exp ((4 * log (4 / 3) - δ) * r) ≤ (B : ℝ) ∧
    ∀ y < 3 ^ (r + 1), y % 3 ≠ 0 → B ≤ gaps (4 * r) r y

/-- Repetition handles full blocks. Each remaining gap takes at most
four ticks by shortGap, exactly the allowance in this budget. -/
theorem minimum_of_blocks (h : LowerBlocks) : MinimumBound := by
  intro δ hd
  rw [atFour]
  obtain ⟨r, B, hr, hB, cert⟩ := h (δ / 2) (by linarith)
  apply Growth.repeatedLower hr (by linarith [log_nonneg (by norm_num : (1 : ℝ) ≤ 4 / 3)]) hd hB
  intro n z
  have rep := repeatLower cert (n / r) z.val z.property
  have fit := Nat.mul_div_le n r
  have pad := extend (4 * r * (n / r)) (r * (n / r)) (n - r * (n / r)) z.val z.property
  rw [Nat.add_sub_of_le fit, Nat.mul_assoc, ← Nat.mul_add, Nat.add_sub_of_le fit] at pad
  rw [Nat.mul_assoc] at rep
  exact rep.trans pad

/-- Variational estimate for the exponential rate per gap.
At each positive price t an ergodic optimizer would supply the mean u.
That mean need not equal the original budget per gap. The numerical
bound alone is required here, with no assertion of an optimizer's existence. -/
def VariationalBound : Prop :=
  ∀ b j : ℕ, 0 < j → j ≤ b → ∀ t : ℝ, 0 < t → ∃ u : ℝ, 1 ≤ u ∧
    ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop, ∀ z : Root,
      (count (b * n) (j * n) z : ℝ) ≤
        exp ((t * (b / j : ℝ) + (max 0 (geometric u - log 3) - t * u) + δ) * j * n)

/-- Optimize the price only after allowing the maximizing mean to vary. -/
theorem maximum_of_variational (h : VariationalBound) : MaximumBound := by
  intro b j hj hjb δ hd
  let a := (b : ℝ) / j
  let v := max 3 a
  have hv : 3 ≤ v := le_max_left _ _
  have ht := log_pos ((one_lt_div (by linarith : 0 < v - 1)).mpr (by linarith))
  obtain ⟨u, hu, est⟩ := h b j hj hjb _ ht
  filter_upwards [est δ hd] with n hn z
  apply (hn z).trans
  apply exp_le_exp.mpr
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (add_le_add_left (optimize (a := a) hu) δ)
      (Nat.cast_nonneg j)) (Nat.cast_nonneg n)

/-- An alternative pair of sufficient inputs for the same conclusion. -/
theorem conjectureC_of_variational_blocks (hi : VariationalBound) (lo : LowerBlocks) :
    ConjectureC :=
  conjectureC_of_bounds (maximum_of_variational hi) (minimum_of_blocks lo)

end Collatz.InverseTree
