module

public import Collatz.GapFamilies
public import Collatz.CyclicSample
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# From large path families to conditional entropy

Pass from inverse counts to simultaneous conditional entropy
bounds. The only loss is a logarithmic boundary cost at fixed resolution.
-/

@[expose] public section
namespace Collatz.InverseTree
open StationaryWords Filter Real

/-- At fixed maximal window size, both ends cost sublinearly many nats.
The threshold works for all roots and all shorter windows. -/
theorem boundary_cost {b : ℕ} (hb : 0 < b) (N : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ k ≤ N, 2 * (k : ℝ) ^ 2 * log (↑(b * n : ℕ)) ≤ ε * n := by
  let d := ε / (4 * (N : ℝ) ^ 2 + 1)
  have hd : 0 < d := by unfold d; positivity
  filter_upwards [eventually_ge_atTop b, Growth.linearCost hd] with n hn h k hk
  have pn := hb.trans_le hn
  have small : log (n : ℝ) ≤ d * n :=
    (log_le_iff_le_exp (Nat.cast_pos.mpr pn)).mpr (by linarith)
  have le := log_le_log (Nat.cast_pos.mpr hb) (Nat.cast_le.mpr hn)
  have eq : d * (4 * (N : ℝ) ^ 2 + 1) = ε := div_mul_cancel₀ _ (by positivity)
  have sq : (k : ℝ) ^ 2 ≤ (N : ℝ) ^ 2 := by gcongr
  rw [Nat.cast_mul, log_mul (Nat.cast_ne_zero.mpr hb.ne') (Nat.cast_ne_zero.mpr pn.ne')]
  calc
    _ ≤ 2 * (N : ℝ) ^ 2 * (2 * (d * n)) := by
      have pos := mul_nonneg hd.le (Nat.cast_nonneg n)
      exact mul_le_mul (by linarith) (by linarith) (add_nonneg
        (log_natCast_nonneg _) (log_natCast_nonneg _)) (by positivity)
    _ ≤ ε * n := by
      nlinarith [congrArg (fun x : ℝ => x * n) eq, mul_nonneg hd.le (Nat.cast_nonneg n)]

/-- A single stationary sample meets the entire finite list of tests. -/
theorem finiteTransfer : FiniteTransfer residual := by
  intro b j hj hjb r N ε he
  have hb := hj.trans_le hjb
  filter_upwards [eventually_ge_atTop 1, eventually_ge_atTop N, boundary_cost hb N he]
    with n hn hn' edge z large
  have pm := Nat.mul_pos hj hn
  have pl := Nat.mul_pos hb hn
  have : NeZero (j * n) := ⟨pm.ne'⟩
  -- Use distinct words so the entropy of uniform sampling is the log of the count.
  obtain ⟨s, card, ok⟩ := family (b * n) (j * n) z.val
  let U : ↥s → Word (j * n) := Subtype.val
  have num : Fintype.card ↥s = count (b * n) (j * n) z := (Fintype.card_coe s).trans card
  rw [← num] at large
  have : Nonempty ↥s := Fintype.card_pos_iff.mp
    (Nat.cast_pos.mp ((exp_pos _).trans large))
  have limit (x : ↥s) := (ok _ x.property).1
  refine ⟨CyclicSample.law U, ?_, ?_⟩
  · have h := CyclicSample.bounded U limit
    rw [Nat.cast_mul, Nat.cast_mul, mul_div_mul_right _ _ (Nat.cast_ne_zero.mpr (show 0 < n from
        hn).ne')] at h
    exact h
  intro k hk
  have nm : n ≤ j * n := Nat.le_mul_of_pos_left n hj
  have est := CyclicSample.estimate U pl limit Subtype.val_injective
    (fun a b => (ok _ a.property).2.symm.trans (ok _ b.property).2) (hk.trans (hn'.trans nm))
  have lg := (lt_log_iff_exp_lt ((exp_pos _).trans large)).mpr large
  apply (mul_le_mul_iff_right₀ (show (0 : ℝ) < ↑(j * n : ℕ) from Nat.cast_pos.mpr pm)).mp
  have loss := (edge k hk).trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr nm) he.le)
  rw [Nat.cast_mul j] at loss est ⊢
  linarith [mul_le_mul_of_nonneg_left lg.le (Nat.cast_nonneg k)]

/-- Combine the extreme-law inequality with the uniform lower bound. -/
theorem conjectureC_of_extreme (extreme : ExtremeBound (rate residual))
    (lo : LowerBlocks) : ConjectureC :=
  conjectureC_of_residual finiteTransfer extreme lo

end Collatz.InverseTree
