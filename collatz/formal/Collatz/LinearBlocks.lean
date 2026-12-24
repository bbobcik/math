module

public import Collatz.PairedWords
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Limits for consecutive blocks

Block limits for consecutive pieces of lengths n and Cn. These
are the precisions used in the high-digit addition argument. All limits
are normalized by the first length n.
-/

@[expose] public section
noncomputable section
namespace StationaryWords
open Filter Topology Real

/-- Change from per-symbol units to per-initial-block units. -/
theorem linear_limit {f : ℕ → ℝ} {a : ℝ}
    (h : Tendsto (fun n : ℕ => f n / n) atTop (𝓝 a)) {C : ℕ} (hc : 0 < C) :
    Tendsto (fun n : ℕ => f (C * n) / n) atTop (𝓝 (C * a)) := by
  have t : Tendsto (fun n : ℕ => C * n) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_mul_of_pos_left n hc) tendsto_id
  apply ((h.comp t).const_mul (C : ℝ)).congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  simp only [Function.comp_apply, Nat.cast_mul]
  field_simp

/-- Any statistic with a linear rate is asymptotically additive
at a fixed positive length ratio. -/
theorem defect_limit {f : ℕ → ℝ} {a : ℝ}
    (h : Tendsto (fun n : ℕ => f n / n) atTop (𝓝 a)) {C : ℕ} (hc : 0 < C) :
    Tendsto (fun n : ℕ => (f n + f (C * n) - f (C * n + n)) / n) atTop (𝓝 0) := by
  have t := (h.add (linear_limit h hc)).sub (linear_limit h (Nat.succ_pos C))
  have eq : a + C * a - (↑(C + 1 : ℕ) : ℝ) * a = 0 := by push_cast; ring
  simpa only [eq, Nat.succ_mul, sub_div, add_div] using t

variable {p : Law}

/-- The gap entropy rate is the Fekete infimum of joint word entropies. -/
theorem joint_limit (hp : p ∈ domain) :
    Tendsto (fun n : ℕ => Word.joint p n / n) atTop (𝓝 (rate Word.joint p)) := by
  have below : BddBelow (Set.range fun n => Word.joint p n / n) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨n, rfl⟩
    exact div_nonneg ((residual_nonneg p hp n).trans (residual_le p hp n)) (Nat.cast_nonneg _)
  have t := (joint_sub hp).tendsto_lim below
  unfold Subadditive.lim at t
  exact t

/-- Ternary entropy per gap, in nats. -/
def tritRate (p : Law) := rate Word.joint p - rate residual p

/-- Identify the limiting entropy per ternary digit through the finite block estimates. -/
theorem trit_limit (hp : p ∈ domain) :
    Tendsto (fun n : ℕ => FiniteEntropy.H (digitLaw p n) / n) atTop (𝓝 (tritRate p)) := by
  simpa only [residual, sub_div, sub_sub_cancel, tritRate] using
    (joint_limit hp).sub (blocks.limit hp)

/-- Prefix and suffix have sublinear mutual information. -/
theorem prefix_limit (hp : p ∈ domain) {C : ℕ} (hc : 0 < C) :
    Tendsto (fun n : ℕ => (Word.joint p n + Word.joint p (C * n) -
      Word.joint p (C * n + n)) / n) atTop (𝓝 0) :=
  defect_limit (joint_limit hp) hc

/-- Revealing Cn extra trits after the first n gives only sublinear
additional information about the initial n gaps. -/
theorem extra_limit (hp : p ∈ domain) {C : ℕ} (hc : 0 < C) :
    Tendsto (fun n : ℕ => extra hp n (C * n) / n) atTop (𝓝 0) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (defect_limit (blocks.limit hp) hc)
  · exact fun n => div_nonneg (extra_bounds hp _ _).1 (Nat.cast_nonneg _)
  exact fun n => div_le_div_of_nonneg_right (extra_bounds hp _ _).2 (Nat.cast_nonneg _)

end StationaryWords
