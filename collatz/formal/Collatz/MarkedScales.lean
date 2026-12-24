module

public import Collatz.JointBudget
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A group contains w successive dyadic levels. At its lower end
the precision is 2^(v*n) and the depth is 2^(w*n). Choosing v and w
separately allows the same argument to use different digit bounds. -/

@[expose] public section
noncomputable section
namespace Collatz.InverseTree
open Finset MeasureTheory Real

open Filter Topology

/-- The gap between the two scales must pay for the binomial shift. -/
structure MarkScale (r : ℝ) where
  v : ℕ
  w : ℕ
  positive : 0 < v
  gap : v < w
  balance : (v:ℝ) * r ≤ ((w:ℝ) - v) / 2

namespace MarkScale
variable {r : ℝ} (s : MarkScale r)

/-- First depth of a group. -/
def depthEdge (n : ℕ) := 2^(s.w*n)

/-- Common trit precision for this entire group. -/
def markPrecision (n : ℕ) := 2^(s.v*n)

theorem markPrecision_one (n : ℕ) : 1 ≤ s.markPrecision n :=
  Nat.one_le_pow _ _ (by decide)

/-- Each group leaves at least one extra binary scale per index. -/
theorem edge_split (n : ℕ) :
    s.depthEdge n = s.markPrecision n * 2^((s.w-s.v)*n) := by
  rw [depthEdge,markPrecision,← pow_add,← Nat.add_mul,Nat.add_sub_of_le s.gap.le]

theorem edge_size {n : ℕ} (h : 5 ≤ n) : 32 * s.markPrecision n ≤ s.depthEdge n := by
  rw [s.edge_split,mul_comm]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide : 0 < 2)
    (h.trans (Nat.le_mul_of_pos_left n (Nat.sub_pos_of_lt s.gap))))

theorem precision_grows : Tendsto s.markPrecision atTop atTop := by
  refine tendsto_atTop.2 ?_
  intro n
  filter_upwards [eventually_ge_atTop n] with j hj
  exact Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right (by decide : 0 < 2)
    (hj.trans (Nat.le_mul_of_pos_left j s.positive)))

/-- Multiplication of dyadic indices multiplies the error exponent. -/
theorem dyadic_group (a : ℝ) (c n : ℕ) :
    dyadicRate a (c*n) = dyadicRate (c*a) n := by
  unfold dyadicRate
  rw [Nat.mul_comm,pow_mul,← Real.rpow_natCast_mul (by positivity),mul_neg]

theorem markRate_eq (n : ℕ) :
    markRate r (s.markPrecision n) = dyadicRate (s.v*r) n := by
  rw [markRate,markPrecision,Nat.cast_pow,Nat.cast_ofNat]
  exact dyadic_group r s.v n

/-- At this precision the binomial shift costs at most the high-trit rate. -/
theorem mark_balance (n : ℕ) :
    √(s.markPrecision n:ℝ) / √(s.depthEdge n:ℝ) ≤ markRate r (s.markPrecision n) := by
  have p : 0 < (s.markPrecision n:ℝ) := Nat.cast_pos.mpr (s.markPrecision_one n)
  rw [s.edge_split,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,sqrt_mul p.le,
    ← div_div,div_self (sqrt_pos_of_pos p).ne',one_div,sqrt_eq_rpow,
    ← rpow_neg (by positivity),s.markRate_eq]
  change dyadicRate (1/2) ((s.w-s.v)*n) ≤ _
  rw [dyadic_group,dyadicRate,dyadicRate,Nat.cast_sub s.gap.le]
  exact rpow_le_rpow_of_exponent_le (one_le_pow₀ (by norm_num)) (by linarith [s.balance])

theorem edge_rate {a : ℝ} (ha : 0 < a) {n k : ℕ}
    (lo : s.depthEdge n ≤ k) (hi : k < s.depthEdge (n+1)) :
    dyadicRate (s.w*a) (n+1) ≤ (k:ℝ)^(-a) := by
  have pos : 0 < k := lt_of_lt_of_le (by unfold depthEdge; positivity) lo
  apply le_trans _ (rpow_le_rpow_of_nonpos (Nat.cast_pos.mpr pos)
    (Nat.cast_le.mpr hi.le) (neg_nonpos.mpr ha.le))
  rw [depthEdge,Nat.cast_pow,Nat.cast_ofNat,← dyadic_group]
  exact le_rfl

theorem edge_index {k : ℕ} (h : 0 < k) :
    s.depthEdge (k.log2/s.w) ≤ k ∧ k < s.depthEdge (k.log2/s.w+1) := by
  constructor
  · exact (Nat.le_log2 h.ne').mp (Nat.mul_div_le k.log2 s.w)
  apply lt_of_lt_of_le Nat.lt_log2_self
  apply Nat.pow_le_pow_right (by decide : 0 < 2)
  rw [Nat.mul_comm]
  exact (Nat.div_lt_iff_lt_mul (s.positive.trans s.gap)).mp (Nat.lt_succ_self _)

theorem edge_tendsto : Tendsto (fun k : ℕ => k.log2/s.w) atTop atTop := by
  refine tendsto_atTop.2 ?_
  intro n
  filter_upwards [eventually_ge_atTop (s.depthEdge n)] with k hk
  have pos : 0 < k := lt_of_lt_of_le (by unfold depthEdge; positivity) hk
  rw [Nat.le_div_iff_mul_le (s.positive.trans s.gap),Nat.mul_comm]
  exact (Nat.le_log2 pos.ne').mpr hk

/-- A single budget controls all depths of the group simultaneously. -/
def groupBudget (f : TernaryUnit → ℝ) (n : ℕ) :=
  jointBudget r (s.w*(n+1)) (s.markPrecision n) (s.depthEdge n) f

theorem group_bound (f : TernaryUnit → ℝ) (x : TernaryUnit) {k n : ℕ} (hn : 5 ≤ n)
    (lo : s.depthEdge n ≤ k) (hi : k < s.depthEdge (n+1)) :
    jointError k f x ≤ s.groupBudget f n x :=
  joint_le_budget r (s.markPrecision_one _) (s.edge_size hn) lo hi f x

end MarkScale
end Collatz.InverseTree
