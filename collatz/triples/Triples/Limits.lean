module

public import Triples.Switch
public import Triples.Wide
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# Limits of the two means (Sections 1 and 2)

The narrow limit uses the cycle test through the growing-window lower
bound. The wide limit is a separate elementary consequence of the
eventual table. We name this last property to keep the direction of
the implications explicit.
-/

@[expose] public section
noncomputable section
namespace Collatz.Triples
open Filter Real Topology

/-- Average over inputs, including rows of zero cost. -/
def mean (N K : ℕ) : ℝ := (minimum N K : ℝ)/N

/-- The order of the width and length quantifiers is uniform. -/
def EventualTable : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ M : ℕ, ∀ N K : ℕ, M ≤ N → (N : ℝ)^(1/2+ε) ≤ K →
    minimum N K = target N

/-- Uniform upper bound, including the switch loss and prefix rounding. -/
theorem switch_mean {N K : ℕ} (pos : 0 < N) (wide : 24 ≤ K) :
    mean N K ≤ lowerMean + ((K : ℝ)/√(N : ℝ))^2 + 9/N := by
  obtain ⟨x,exc,_,bound⟩ := switch_lift N K pos wide
  have cmp : (minimum N K : ℝ) ≤ cost x K N := Nat.cast_le.mpr (minimum_le exc K)
  rw [mean,div_pow,sq_sqrt (by positivity)]
  have np : 0 < (N : ℝ) := by positivity
  apply (div_le_div_of_nonneg_right (cmp.trans bound) np.le).trans
  exact le_of_eq (by field_simp)

/-- Both hypotheses on K are needed here. There is no monotonicity
assumption on the sequence of widths. -/
theorem narrow_of_tests (tests : ∀ A L, ∃ P, CycleTest A L P)
    (K : ℕ → ℕ) (grow : Tendsto K atTop atTop)
    (thin : Tendsto (fun n => (K n : ℝ)/√(n : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun n => mean n (K n)) atTop (𝓝 lowerMean) := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    obtain ⟨M,lower⟩ := growing_lower tests (by linarith : 0 < (lowerMean-a)/2)
    filter_upwards [eventually_ge_atTop M, grow.eventually (eventually_ge_atTop M),
      eventually_gt_atTop 0] with n hn hk pos
    obtain ⟨_,exc,e⟩ := attained n (K n)
    have h := lower n (K n) hn hk _ exc.toSegment
    rw [e] at h
    rw [mean,lt_div_iff₀ (by positivity : 0 < (n : ℝ))]
    exact lt_of_lt_of_le (mul_lt_mul_of_pos_right (by linarith) (by positivity)) h
  · intro a ha
    have small : Tendsto (fun n : ℕ => (9 : ℝ)/n) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have bound : Tendsto (fun n => lowerMean+((K n : ℝ)/√(n : ℝ))^2+9/n)
        atTop (𝓝 lowerMean) := by
      simpa using ((tendsto_const_nhds (x := lowerMean)).add (thin.pow 2)).add small
    filter_upwards [bound.eventually (gt_mem_nhds ha), grow.eventually (eventually_ge_atTop 24),
      eventually_gt_atTop 0] with n h hk pos
    exact (switch_mean pos hk).trans_lt h

/-- The normalized error of the table is bounded by an absolute
constant divided by the number of inputs. -/
theorem target_error (n : ℕ) :
    4*n ≤ 3*target n + 8 ∧ 3*target n ≤ 4*n+12 := by
  have base : ∀ i : Fin 12, 4*i.val ≤ 3*target i+8 ∧
      3*target i ≤ 4*i.val+12 := by decide +kernel
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases small : n < 12
    · exact base ⟨n,small⟩
    obtain ⟨k,e⟩ := Nat.exists_eq_add_of_le (show 12 ≤ n by omega)
    rw [show n = k+12 by omega,target_turn]
    have := ih k (by omega)
    omega

/-- A single onset for all widths above the power boundary. -/
theorem wide_of_table (table : EventualTable) {ε : ℝ} (pos : 0 < ε)
    (K : ℕ → ℕ) (wide : ∀ᶠ n : ℕ in atTop, (n : ℝ)^(1/2+ε) ≤ K n) :
    Tendsto (fun n => mean n (K n)) atTop (𝓝 upperMean) := by
  obtain ⟨M,h⟩ := table ε pos
  have small : Tendsto (fun n : ℕ => (4 : ℝ)/n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have close : ∀ᶠ n : ℕ in atTop, |mean n (K n)-upperMean| ≤ 4/(n : ℝ) := by
    filter_upwards [wide,eventually_ge_atTop M,eventually_gt_atTop 0] with n hw hn np
    rw [mean,h n _ hn hw,upperMean,abs_le]
    have lo : 4*(n : ℝ) ≤ 3*(target n : ℝ)+8 := by exact_mod_cast (target_error n).1
    have hi : 3*(target n : ℝ) ≤ 4*n+12 := by exact_mod_cast (target_error n).2
    constructor <;> field_simp <;> linarith
  apply Metric.tendsto_nhds.mpr
  intro δ hd
  filter_upwards [close,small.eventually (gt_mem_nhds hd)] with n a b
  rw [Real.dist_eq]
  exact a.trans_lt b

end Collatz.Triples
