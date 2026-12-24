module

public import Collatz.AbundantRule
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Uniform block counts with a variable time budget

Uniform finite certificates for smoothed geometric sources.
Lengths can be required to exceed any fixed lower bound. This lets
a later exact-clock correction spend a constant number of ticks
without changing the exponential rate.
-/

@[expose] public section
noncomputable section
namespace Collatz.InverseTree
open StationaryWords Real Filter

/-- After reserving L exceptional draws and losing a factor two,
the remaining exponential rate still covers the target. -/
theorem reserveAt (S : MenuScale) (hb : S.b ≤ 4) {m N L : ℕ} (hm : 0 < m) {ρ δ : ℝ} (hr : 0 < ρ)
    (slack : 14 * ρ ≤ δ) (large : 4 ≤ ρ * N) (few : (L : ℝ) ≤ 2 * ρ * N) :
    2 * S.threshold ρ m ^ L * exp ((S.b - δ) * ↑(m * N : ℕ)) ≤ S.threshold ρ m ^ N := by
  have one : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have p := Nat.cast_nonneg (α := ℝ) N
  have l := Nat.cast_nonneg (α := ℝ) L
  have price : S.b - 2 * ρ ≤ 4 := by
    linarith
  have discount : (S.b - 2 * ρ) * L ≤ 8 * ρ * N := by
    linarith [mul_le_mul_of_nonneg_right price l]
  have pay : (S.b - 2 * ρ) * L + (S.b - δ) * N + 1 ≤
      (S.b - 2 * ρ) * N := by
    linarith [mul_le_mul_of_nonneg_right slack p]
  unfold MenuScale.threshold
  rw [← exp_natCast_mul, ← exp_natCast_mul, ← exp_log (by norm_num : (0 : ℝ) < 2),
    ← exp_add, ← exp_add, exp_le_exp, Nat.cast_mul, exp_log (by norm_num : (0 : ℝ) < 2)]
  linarith [mul_le_mul_of_nonneg_right pay (Nat.cast_nonneg (α := ℝ) m),
    log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]

/-- A common horizon and clock suffice at each accuracy. -/
theorem flexibleAt (S : MenuScale) (ha : S.a ≤ 4) (hb : 0 < S.b) (cap : S.b ≤ 4)
    {δ : ℝ} (hd : 0 < δ) (r₀ : ℕ) :
    ∃ r k B : ℕ, r₀ ≤ r ∧ (k : ℝ) ≤ (S.a + δ) * r ∧
      exp ((S.b - δ) * r) ≤ (B : ℝ) ∧ ∀ z : Root, B ≤ count k r z := by
  -- Reserve fourteen times the menu tolerance for rounding and fallback time.
  let ρ := min (δ / 14) (S.b / 4)
  have hr : 0 < ρ := lt_min (by positivity) (by positivity)
  have slack : 14 * ρ ≤ δ := by linarith [show ρ ≤ δ / 14 from min_le_left _ _]
  obtain ⟨m, k, R, cost, offer, rare, two⟩ :=
    plentifulAt S ha hr (by linarith [show ρ ≤ S.b / 4 from min_le_right _ _])
      (by linarith [show ρ ≤ S.b / 4 from min_le_right _ _]) (show 0 < ρ / 12 by positivity)
  have lim : Tendsto (fun n : ℕ => ρ * n) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop hr
  let D := S.threshold ρ m
  let g := bad m k D
  have bits (x) : g x = 0 ∨ g x = 1 := by unfold g bad; split <;> simp
  have visits := R.visits (bad_local m k D) bits (by positivity : 0 < ρ / 12) rare
  obtain ⟨t, near, room, late⟩ := (visits.and ((lim.eventually (eventually_ge_atTop 4)).and
    (eventually_ge_atTop r₀))).exists
  let N := t + 1
  -- The expected number of exceptions is at most half this allowance.
  -- The same N and L work at every initial unit.
  let L := ⌈ρ * N⌉₊
  have large : 4 ≤ ρ * N := by unfold N; push_cast; linarith
  have low : ρ * N ≤ L := Nat.le_ceil _
  have pos : (0 : ℝ) < L := by linarith
  have few : (L : ℝ) ≤ 2 * ρ * N := by
    have e : (L : ℝ) < ρ * N + 1 := Nat.ceil_lt_add_one (by positivity)
    linarith
  let r := m * N
  let budget := k * N + 6 * m * L
  let target := exp ((S.b - δ) * r)
  refine ⟨r, budget, ⌈target⌉₊,
    (late.trans (Nat.le_succ t)).trans (Nat.le_mul_of_pos_left _ R.length), ?_, Nat.le_ceil _, ?_⟩
  · unfold budget r
    push_cast
    linarith [mul_le_mul_of_nonneg_right cost (Nat.cast_nonneg (α := ℝ) N),
      mul_le_mul_of_nonneg_left few (Nat.cast_nonneg (α := ℝ) m),
      mul_le_mul_of_nonneg_right slack (mul_nonneg (Nat.cast_nonneg (α := ℝ) m)
        (Nat.cast_nonneg (α := ℝ) N))]
  intro x
  apply Nat.ceil_le.mpr
  have half : (L : ℝ) / 2 ≤ L - R.earn g N x := by
    have b := near x
    unfold N at low large ⊢
    push_cast at low large
    unfold g D
    linarith
  -- Retain at least half the probability. Each exceptional block can
  -- forfeit one factor D in the number of distinct histories.
  have count_bound := R.allowance (show 1 ≤ D by unfold D; linarith) offer L N L le_rfl x
  have hD : 0 < D := exp_pos _
  have le : 2 * D ^ L * target ≤ D ^ N := reserveAt S cap R.length hr slack large few
  apply le_of_mul_le_mul_left _ (show 0 < (L : ℝ) * D ^ L by positivity)
  refine le_trans ?_ count_bound
  refine le_trans ?_ (mul_le_mul_of_nonneg_left half (pow_nonneg hD.le N))
  linarith [mul_le_mul_of_nonneg_right le pos.le]

end Collatz.InverseTree
