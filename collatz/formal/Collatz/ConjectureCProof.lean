module

public import Collatz.FlexibleMenus
public import Collatz.LowerBudget
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Applegate and Lagarias Conjecture C. The typical block estimate
and the uniform visit theorem give flexible lower blocks. Appending
short pairs restores the exact clock. Both estimates hold uniformly
over the initial unit. -/

@[expose] public section
noncomputable section
namespace Collatz.InverseTree
open StationaryWords Quarter Real Filter

/-- After reserving L exceptional draws and losing a factor two,
the remaining exponential rate still covers the target. -/
theorem reserve {m N L : ℕ} (hm : 0 < m) {ρ δ : ℝ} (hr : 0 < ρ)
    (slack : 14*ρ ≤ δ) (large : 4 ≤ ρ*N) (few : (L:ℝ) ≤ 2*ρ*N) :
    2 * threshold ρ m ^ L * exp ((4*log (4/3)-δ)*↑(m*N:ℕ)) ≤ threshold ρ m ^ N :=
  reserveAt scale (by
    change 4*log (4/3) ≤ 4
    linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4/3)]) hm hr slack large few

/-- A common horizon and clock suffice at each accuracy. -/
theorem flexible : FlexibleBlocks := by
  intro δ hd
  exact flexibleAt scale le_rfl (by change 0 < 4*log (4/3); positivity)
    (by change 4*log (4/3) ≤ 4; linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4/3)])
    hd 1

/-- Every accuracy admits an exact four-ticks-per-gap lower certificate. -/
theorem lowerBlocks : LowerBlocks := lower_of_flexible flexible

/-- Conjecture C for the full pruned inverse tree on the single-tick clock. -/
theorem conjectureC : ConjectureC := conjectureC_of_lower lowerBlocks

end Collatz.InverseTree
