module

public import Interchange.Contraction
public import Interchange.Allowance

/-! The two base distributions. Comparing their likelihoods with
other Bernoulli distributions bounds the discarded mass without
enumerating any 4,800-bit words. -/
@[expose] public section
noncomputable section
namespace Collatz.Interchange

structure Coin where
  p : ℝ
  low : 3/5 ≤ p
  high : p ≤ 7/10

namespace Coin

variable (c : Coin)
def toss : Law := Law.mix c.p (by linarith [c.low]) (by linarith [c.high])
  (Law.point [true]) (Law.point [false])
def batch (n : ℕ) := Law.chain (fun _ => c.toss) [] n

theorem single : Contracts c.toss 1 (3/10) (1/125) := by
  constructor
  · intro w hw
    rcases hw with rfl|rfl <;> rfl
  · intro a
    cases a <;> norm_num [toss,Law.prob,Law.mix,Law.point,begins] <;> linarith [c.low,c.high]
  · intro t h
    have e := Trial.first_flip h
    change c.p*stake (t.step true).k+(1-c.p)*stake (t.step false).k ≤ _
    simp only [Trial.step,e,↓reduceIte,Bool.false_eq_true]
    have up : stake (t.k+1) = stake t.k*(7/10) := by
      unfold stake
      rw [zpow_add₀ (by norm_num),zpow_one]
    have down : stake (t.k-1) = stake t.k*(10/7) := by
      unfold stake
      rw [zpow_sub₀ (by norm_num),zpow_one]
      ring
    rw [up,down]
    nlinarith only [mul_le_mul_of_nonneg_right c.low (stake_pos t.k).le,stake_pos t.k]

theorem contracted : Contracts (c.batch 4800) 4800 (3/10) (3/1250) := by
  have h := Law.group (next := fun _ => c.toss) (fun _ => c.single)
    (by decide) (by norm_num) (by norm_num) [] 4800 (by decide)
  norm_num at h
  exact h

def likelihood (a b : ℝ) (w : Word) := a^w.count true*b^w.count false

theorem mean (a b : ℝ) (eq : c.p*a+(1-c.p)*b = 1) (n : ℕ) (u : Word) :
    (Law.chain (fun _ => c.toss) u n).avg (likelihood a b) = 1 := by
  induction n generalizing u with
  | zero => simp [Law.chain,Law.point,likelihood]
  | succ n ih =>
    have t (w : Word) : likelihood a b ([true]++w) = a*likelihood a b w := by
      simp [likelihood,pow_succ]; ring
    have f (w : Word) : likelihood a b ([false]++w) = b*likelihood a b w := by
      simp [likelihood,pow_succ]; ring
    rw [Law.chain]
    simp only [Law.join,toss,Law.mix,Law.point,t,f,Law.mul]
    simp only [toss,Law.mix,Law.point] at ih
    rw [ih,ih,mul_one,mul_one,eq]

theorem discard (P : Word → Prop) (a b : ℝ) (pa : 0 ≤ a) (pb : 0 ≤ b)
    (eq : c.p*a+(1-c.p)*b = 1) (large : ∀ w : Word, w.length = 4800 → ¬ P w →
      1000 ≤ likelihood a b w) :
    (c.batch 4800).prob (fun w => ¬ P w) ≤ 1/1000 := by
  have bd := (c.batch 4800).markov (fun w => ¬ P w) (likelihood a b)
    (fun w _ => by unfold likelihood; positivity)
    (fun w hw => large w (c.contracted.len w hw))
  have exp := c.mean a b eq 4800 []
  unfold batch at bd ⊢
  rw [exp] at bd
  linarith

end Coin

def cool : Coin := ⟨3/5,le_rfl,by norm_num⟩
def warm : Coin := ⟨7/10,by norm_num,le_rfl⟩

private theorem high_ratio :
    1000 ≤ (21/20:ℝ)^3024*(37/40:ℝ)^1776 := by
  rw [div_pow,div_pow,div_mul_div_comm,le_div_iff₀ (by positivity),← mul_assoc]
  exact_mod_cast (show 1000 * 20^3024 * 40^1776 ≤ (21:ℕ)^3024 * 37^1776 by decide +kernel)

private theorem low_ratio :
    1000 ≤ (20/21:ℝ)^3200*(10/9:ℝ)^1600 := by
  rw [div_pow,div_pow,div_mul_div_comm,le_div_iff₀ (by positivity),← mul_assoc]
  exact_mod_cast (show 1000 * 21^3200 * 9^1600 ≤ (20:ℕ)^3200 * 10^1600 by decide +kernel)

theorem cool_loss :
    (cool.batch 4800).prob (fun w => ¬ w.count true ≤ 3024) ≤ 1/1000 := by
  apply cool.discard _ (21/20) (37/40) (by norm_num) (by norm_num) (by norm_num [cool])
  intro w len reject
  have := bit_counts w
  unfold Coin.likelihood
  apply high_ratio.trans
  exact mul_le_mul (pow_le_pow_right₀ (by norm_num) (by omega))
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)) (by positivity) (by positivity)

theorem warm_loss :
    (warm.batch 4800).prob (fun w => ¬ 3200 ≤ w.count true) ≤ 1/1000 := by
  apply warm.discard _ (20/21) (10/9) (by norm_num) (by norm_num) (by norm_num [warm])
  intro w len reject
  have := bit_counts w
  unfold Coin.likelihood
  apply low_ratio.trans
  exact mul_le_mul (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega))
    (pow_le_pow_right₀ (by norm_num) (by omega)) (by positivity) (by positivity)

end Collatz.Interchange
