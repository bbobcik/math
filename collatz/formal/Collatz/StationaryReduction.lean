module

public import Collatz.ConjectureC
public import Collatz.StationaryPressure
import Mathlib.Tactic.Linarith

/-!
# From stationary laws to finite path counts

Connect the stationary-law argument to the concrete inverse-tree counts.
The predicates below isolate the transfer and entropy estimates.
They are explicit arguments, never axioms. Entropies are in natural units.
-/

@[expose] public section
noncomputable section
namespace Collatz.InverseTree
open StationaryWords Filter Real GapEntropy

/-- If arbitrarily large finite families beat the exponential threshold r,
a stationary limit must retain at least r nats per gap of residual entropy.
The roots may change with the scale. This is the transfer around (2). -/
def RetainsFamilies (c : Law → ℝ) : Prop :=
  ∀ b j : ℕ, 0 < j → j ≤ b → ∀ r : ℝ,
    (∃ᶠ n : ℕ in atTop, ∃ z : Root, exp (r * j * n) < (count (b * n) (j * n) z : ℝ)) →
      ∃ x ∈ domain, mean x ≤ (b : ℝ) / j ∧ r ≤ c x

/-- Only the upper half of the stationary entropy conclusion is needed.
The single-symbol entropy bounds the entropy rate. This estimate is
required solely for extreme laws, with no assertion on a mixture. -/
def ExtremeBound (c : Law → ℝ) : Prop :=
  ∀ x ∈ domain, Extreme domain x → c x ≤ max 0 (entropy x - log 3)

/-- Select one optimizer at each price before using the entropy formula.
A purported sequence of excessive finite counts then beats that optimizer
by at least δ. Loss of mean in the limit only strengthens the comparison. -/
theorem variational_of_stationary {c : Law → ℝ}
    (cap : ∀ x ∈ domain, c x ≤ entropy x) (upperC : Upper c)
    (aff : AffineOnLaws c) (transfer : RetainsFamilies c) (extreme : ExtremeBound c) :
    VariationalBound := by
  intro b j hj hjb t ht
  obtain ⟨x, hx, maximal, ex⟩ := optimizer cap upperC aff ht
  refine ⟨mean x, mean_ge hx, ?_⟩
  intro δ hd
  by_contra fail
  have large := not_eventually.mp fail
  simp only [not_forall, not_le] at large
  obtain ⟨y, hy, budget, residual⟩ := transfer b j hj hjb _ large
  have order : c y - t * mean y ≤ c x - t * mean x := maximal hy
  have bound := (extreme x hx ex).trans
    (max_le_max (le_refl 0) (sub_le_sub (entropy_le hx) (le_refl (log 3))))
  linarith [mul_le_mul_of_nonneg_left budget ht.le]

/-- End-to-end conditional route through an arbitrary residual function.
A concrete construction must supply all five stationary hypotheses and
the separate lower-block family. -/
theorem conjectureC_of_stationary {c : Law → ℝ}
    (cap : ∀ x ∈ domain, c x ≤ entropy x) (upperC : Upper c)
    (aff : AffineOnLaws c) (transfer : RetainsFamilies c) (extreme : ExtremeBound c)
    (blocks : LowerBlocks) : ConjectureC :=
  conjectureC_of_variational_blocks
    (variational_of_stationary cap upperC aff transfer extreme) blocks

end Collatz.InverseTree
