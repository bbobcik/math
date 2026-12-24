module

public import Collatz.LowerBudget
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# A common time charge for the two growth bounds

A direct reduction of Conjecture C. Charge every tick at the same
rate on the upper side. On the lower side repeat a menu at its own
budget, without extending it to achieve an exact mean.
-/

@[expose] public section
noncomputable section
namespace Collatz.InverseTree
open StationaryWords Filter Real

/-- At the target price, no stationary law has positive net entropy.
Only the maximizing law needs the extreme-law entropy theorem. -/
theorem residual_cost {p : Law} (hp : p ∈ domain) :
    rate residual p ≤ log (4 / 3) * mean p := by
  have hq := log_pos (by norm_num : (1 : ℝ) < 4 / 3)
  obtain ⟨x, hx, best, ex⟩ := optimizer blocks.cap blocks.upper blocks.affine hq
  have order : rate residual p - log (4 / 3) * mean p ≤
      rate residual x - log (4 / 3) * mean x := best hp
  suffices rate residual x ≤ log (4 / 3) * mean x by linarith
  apply (extremeBound x hx ex).trans
  apply max_le (mul_nonneg hq.le (zero_le_one.trans (mean_ge hx)))
  have cap := entropy_le hx
  rcases (mean_ge hx).eq_or_lt with h | h
  · rw [← h] at cap ⊢
    simp [GapEntropy.geometric] at cap
    linarith [log_nonneg (by norm_num : (1 : ℝ) ≤ 3)]
  have t := GapEntropy.tangent h (by norm_num : (1 : ℝ) < 4)
  rw [show (4 : ℝ) - 1 = 3 by norm_num] at t
  linarith

/-- On a ray of j gaps in b ticks, a persistent excess of one nat
per copy would survive passage to a stationary law. -/
theorem directUpper : Growth.RayUpper count (log (4 / 3)) := by
  intro b j hj fit
  have pos : (0 : ℝ) < j := by exact_mod_cast hj
  by_contra fail
  have large := not_eventually.mp fail
  simp only [not_forall, not_le] at large
  let r := (log (4 / 3) * b + 1) / j
  have eq : r * j = log (4 / 3) * b + 1 := div_mul_cancel₀ _ pos.ne'
  rw [← eq] at large
  -- A single limiting law must retain the excess while respecting the same mean budget.
  obtain ⟨p, hp, budget, lower⟩ := retains_of_finite blocks finiteTransfer b j hj fit r large
  have bound := (lower.trans (residual_cost hp)).trans
    (mul_le_mul_of_nonneg_left budget (log_nonneg (by norm_num : (1 : ℝ) ≤ 4 / 3)))
  rw [← mul_div_assoc] at bound
  exact (not_le_of_gt (lt_add_one _)) ((div_le_div_iff_of_pos_right pos).mp bound)

/-- Repeat the block at its actual budget K. Every gap costs at least
one tick, so the loss from the extra budget and the loss in log count
together cost at most ε K / 2. Rounding consumes the other half. -/
theorem directLower (menus : FlexibleBlocks) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ z : Root,
      exp ((log (4 / 3) - ε) * n) ≤ (leaves n z.val : ℝ) := by
  obtain ⟨r, K, B, hr, fit, base, all⟩ := menus (ε / 4) (by linarith)
  -- A positive lower count rules out a budget shorter than the number of gaps.
  have length : r ≤ K := by
    by_contra! h
    have zero := all ⟨1, by decide⟩
    simp [count, overBudget h] at zero
    have := (exp_pos _).trans_le base
    simp [zero] at this
  have hq := log_nonneg (by norm_num : (1 : ℝ) ≤ 4 / 3)
  apply Growth.repeatedLower (f := fun n (z : Root) => leaves n z.val)
    (B := B) (hr.trans_le length) hq he
  · apply le_trans _ base
    apply exp_le_exp.mpr
    have cost := mul_le_mul_of_nonneg_left fit hq
    have small : log (4 / 3) ≤ 1 := by
      linarith [log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4 / 3)]
    have len : (r : ℝ) ≤ K := by exact_mod_cast length
    linarith [mul_le_mul_of_nonneg_right small (show 0 ≤ ε * (r : ℝ) by positivity),
      mul_le_mul_of_nonneg_left len he.le]
  intro n z
  -- Only complete blocks contribute choices. Save all unused time for the end.
  have copies := repeatLower (l := K) (r := r) (B := B)
    (fun y _ hy => all ⟨y, hy⟩) (n / K) z.val z.property
  have time := Nat.mul_div_le n K
  have size := (Nat.mul_le_mul_right (n / K) length).trans time
  rw [depth]
  apply (copies.trans (budgetMono time _ _ z.property)).trans
  exact Finset.single_le_sum (f := fun m => gaps n m z.val) (fun _ _ => Nat.zero_le _)
    (Finset.mem_range.mpr (Nat.lt_succ_of_le size))

/-- The two estimates share one depth threshold for every root. -/
theorem directRate (menus : FlexibleBlocks) : ConjectureC := by
  apply (Growth.rate_iff (fun k (z : Root) => positive k z.val) _).mp
  intro ε he
  have hi := Growth.totalUpper extendible (log_nonneg (by norm_num : (1 : ℝ) ≤ 4 / 3))
    directUpper he
  -- Intersect the depth thresholds before choosing a root.
  filter_upwards [directLower menus he, hi] with k lo up z
  refine ⟨lo z, ?_⟩
  rw [depth]
  exact up z

end Collatz.InverseTree
