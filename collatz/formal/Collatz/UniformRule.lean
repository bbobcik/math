module

public import Collatz.EndpointTest
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Uniform control of visits to rare sets

A finite random rule visits rare sets infrequently, uniformly
in its initial unit. The test only uses the m+1 digits available to
the rule. Neither a stationary starting point nor mixing is assumed.
-/

@[expose] public section
noncomputable section
namespace Collatz.InverseTree
open Finset FiniteMean Real Filter

/-- A test depending on finitely many trits has only finitely many possible values. -/
theorem Local.simple {n : ℕ} {g : Root → ℝ} (h : Local n g) : Simple g := by
  let a := fun x : Root => (x.val : ZMod (3 ^ (n + 1)))
  have ex (i : ZMod (3 ^ (n + 1))) : ∃ c, ∀ x, a x = i → g x = c := by
    by_cases b : ∃ x, a x = i
    · obtain ⟨x, rfl⟩ := b
      exact ⟨g x, fun y e => h _ _ ((ZMod.natCast_eq_natCast_iff ..).mp e)⟩
    exact ⟨0, fun x e => (b ⟨x, e⟩).elim⟩
  choose c eq using ex
  exact (Set.finite_range c).subset (by rintro _ ⟨x, rfl⟩; exact ⟨_, (eq _ x rfl).symm⟩)

namespace Rule
variable {m K : ℕ} (R : Rule m K) {g : Root → ℝ}

/-- The fixed description cost of the current unfinished block
is negligible on long horizons. -/
theorem plan_reward (hg : Local m g) {a b : ℝ} (ab : a < b)
    (fair : ∀ x, lifts m x (fun y => exp (g y - a)) ≤ (3 : ℝ) ^ m) :
    ∀ᶠ t : ℕ in atTop, ∀ s : Plan m K, R.earn g t s.stop < b * t := by
  have pos : (0 : ℝ) < m := Nat.cast_pos.mpr R.length
  have margin : a < m * (b / m) := by rwa [mul_div_cancel₀ _ pos.ne']
  have tests (t : ℕ) := R.test_fair g a hg fair t
  have u := R.reader.uniform_reward _ R.rooted R.length
    (log_pos (by norm_num : (1 : ℝ) < 2)) R.chance_cap (simple_pay hg.simple)
    (C := 1 + 2 * (pending m K).card) (by
      intro t
      obtain ⟨w, p, c, e⟩ := endpoint_test m K (tests t).1 (R.test_pos g a t) (tests t).2
      refine ⟨w, p, c, fun s => ?_⟩
      change R.total g _ s ≤ _
      rw [R.blocks hg.simple]
      exact (R.test_log g a t s.stop).trans
        (add_le_add_right (log_le_log (R.test_pos g a t _) (e s)) _)) margin
  have lim : Tendsto (fun t : ℕ => m * t) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_mul_of_pos_left n R.length) tendsto_id
  filter_upwards [lim.eventually u, eventually_gt_atTop 0] with t near ht s
  have le : R.total g (m * t) s / (↑(m * t : ℕ) : ℝ) < b / m := near s
  rw [R.blocks hg.simple, Nat.cast_mul, div_lt_div_iff₀ (by positivity) pos] at le
  exact lt_of_mul_lt_mul_right (by linarith : R.earn g t s.stop * m < b * t * m) pos.le

/-- A reward of at most one at the first state adds at most one
to the bound from all subsequent block boundaries. -/
theorem reward (hg : Local m g) (cap : ∀ x, g x ≤ 1) {a b : ℝ} (ab : a < b)
    (fair : ∀ x, lifts m x (fun y => exp (g y - a)) ≤ (3 : ℝ) ^ m) :
    ∀ᶠ t : ℕ in atTop, ∀ x : Root, R.earn g (t + 1) x ≤ 1 + b * t := by
  filter_upwards [R.plan_reward hg ab fair] with t le x
  rw [earn]
  apply add_le_add (cap x)
  exact ((R.draw_prob x).mono ((R.simple_earn hg.simple t).comp Plan.stop)
    (constant (b * t)) (fun s => (le s).le)).trans_eq ((R.draw_prob x).const _)

/-- Indicator rewards can use twice the uniform exceptional fraction
as reference price. -/
theorem visits (hg : Local m g) (bits : ∀ x, g x = 0 ∨ g x = 1)
    {ε : ℝ} (he : 0 < ε) (rare : ∀ x, lifts m x g ≤ (3 : ℝ) ^ m * ε) :
    ∀ᶠ t : ℕ in atTop, ∀ x : Root, R.earn g (t + 1) x ≤ 1 + 3 * ε * t := by
  apply R.reward hg (fun x => by rcases bits x with h | h <;> linarith)
    (show 2 * ε < 3 * ε by linarith)
  intro x
  have exp_one : exp 1 ≤ 3 := by
    apply (exp_le_exp.mpr (show 1 ≤ log 3 by linarith [log_three_gt_d9])).trans_eq (exp_log (by
        norm_num))
  have low (y : Root) : exp (g y - 2 * ε) ≤ (1 + 2 * g y) / exp (2 * ε) := by
    rw [exp_sub]
    apply div_le_div_of_nonneg_right _ (exp_pos _).le
    rcases bits y with e | e <;> rw [e] <;> norm_num; exact exp_one
  refine le_trans (sum_le_sum (s := univ) (fun i _ => low (raiseUnit x (ZMod.val i)))) ?_
  simp only [div_eq_mul_inv, ← sum_mul, sum_add_distrib, ← mul_sum, sum_const, card_univ,
    ZMod.card, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, mul_one]
  rw [← div_eq_mul_inv, div_le_iff₀ (exp_pos _)]
  have t := rare x
  unfold lifts at t
  linarith [mul_le_mul_of_nonneg_left (add_one_le_exp (2 * ε)) (by positivity : 0 ≤ (3 : ℝ) ^ m)]

end Rule
end Collatz.InverseTree
