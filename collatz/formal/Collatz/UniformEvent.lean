module

public import Collatz.SignalPrediction
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# From low probability to few residue classes

Transfer a rare event to uniform counting. A one-sided bound
suffices, so compare the reference weight to half itself on the event.
This avoids any square roots or absolute values.
-/

@[expose] public section
noncomputable section
namespace FiniteEntropy
open Real Finset

/-- A bad cell costs at most twice its mass plus twice its divergence. -/
theorem rare_cell {p q : ℝ} (hp : 0 ≤ p) (hq : 0 < q) :
    q ≤ 2 * (loss p q + p) := by
  have h : 0 ≤ loss p (q / 2) := by
    by_cases e : p = q / 2
    · simp [e, loss, negMulLog_def]
    exact (strict_loss hp (half_pos hq) e).le
  unfold loss at *
  rw [log_div hq.ne' (by norm_num)] at h
  linarith [mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)) hp]

/-- Count a subset using its probability and the entropy deficit. -/
theorem rare {X : Type} [Fintype X] {p : X → ℝ} (hp : ∀ i, 0 ≤ p i)
    (mass : ∑ i, p i = 1) (bad : X → Prop) [DecidablePred bad] :
    (∑ i, if bad i then (1 : ℝ) else 0) / Fintype.card X ≤
      2 * (log (Fintype.card X) - H p + ∑ i, p i * (if bad i then 1 else 0)) := by
  let c : ℝ := Fintype.card X
  have hc : 0 < c := by
    by_contra! h
    unfold c at h
    have z := Nat.eq_zero_of_le_zero (show Fintype.card X ≤ 0 by exact_mod_cast h)
    have := Fintype.card_eq_zero_iff.mp z
    simp at mass
  have eq : ∑ i, loss (p i) c⁻¹ = log c - H p := by
    unfold loss H
    rw [sum_sub_distrib, sum_sub_distrib, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul,
      ← sum_mul, mass, log_inv]
    change c * c⁻¹ - _ - _ - _ = _
    rw [mul_inv_cancel₀ hc.ne']
    ring
  rw [← show ∑ i, loss (p i) c⁻¹ = log (Fintype.card X) - H p from eq,
    ← sum_add_distrib, mul_sum, div_eq_mul_inv, sum_mul]
  apply sum_le_sum
  intro i _
  -- Only the marked points need the correction for a deficit of probability mass.
  by_cases b : bad i
  · simpa [b, c] using rare_cell (hp i) (inv_pos.mpr hc)
  have nn : 0 ≤ loss (p i) c⁻¹ := by
    by_cases e : p i = c⁻¹
    · simp [e, loss, negMulLog_def]
    exact (strict_loss (hp i) (inv_pos.mpr hc) e).le
  simpa [b] using mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) nn

end FiniteEntropy

namespace Information.Sample
open Real Finset

/-- Some live history has few bad continuations under uniform counting.
The event may depend on the history as well as the next label. -/
theorem rare_history {X I A : Type} [DecidableEq I] [DecidableEq A] [Fintype A]
    (s : Sample X) (e : X → I) (a : X → A) (bad : I → A → Prop)
    [∀ i, DecidablePred (bad i)] {v ε : ℝ}
    (event : HasSum (fun x => s.p x * (if bad (e x) (a x) then 1 else 0)) v)
    (small : 2 * (log (Fintype.card A) - s.after e a + v) < ε) :
    ∃ i, 0 < s.weight e i ∧
      (∑ y, if bad i y then (1 : ℝ) else 0) / Fintype.card A < ε := by
  have t := s.push_sum (fun x => (e x, a x))
    (g := fun z => if bad z.1 z.2 then 1 else 0) (by intro z; split <;> norm_num) event
  have h : HasSum (fun i => s.weight e i *
      ∑ y, s.cond e a i y * (if bad i y then 1 else 0)) v := by
    apply t.prod_fiberwise
    intro i
    rw [mul_sum]
    apply (hasSum_fintype _).congr_fun
    intro y
    rw [← mul_assoc, s.factor]; rfl
  by_contra! contra
  have avg := ((((s.weights e).mul_right (log (Fintype.card A))).sub
    (s.chain e a)).add h).mul_left 2
  rw [one_mul] at avg
  apply small.not_ge
  have target := (s.weights e).mul_right ε
  rw [one_mul] at target
  apply hasSum_le _ target avg
  intro i
  rcases (s.weight_pos e i).eq_or_lt with z | p
  · simp [← z]
  rw [← mul_sub, ← mul_add, mul_left_comm]
  exact mul_le_mul_of_nonneg_left ((contra i p).trans
    (FiniteEntropy.rare (s.cond_pos e a i) (s.cond_sum e a p) (bad i))) p.le

end Information.Sample
