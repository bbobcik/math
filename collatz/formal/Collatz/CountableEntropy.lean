module

public import Collatz.FiniteEntropy
public import Collatz.GapEntropy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Entropy bounds on a countable gap alphabet

Entropy estimates for countably many positive gaps. Index i represents
the gap i+1. A subprobability may be the restriction of a law to a rare
event. Every result involving an infinite entropy sum proves summability
before using its value.
-/

@[expose] public section
noncomputable section
namespace GapEntropy
open Real FiniteEntropy

/-- Countable comparison with a strictly positive reference mass.
Allow subprobabilities and unequal totals. This keeps the linear correction
when bounding a small tail by a convenient reference distribution. -/
theorem compare {I : Type*} {p q : I → ℝ} {a b d : ℝ}
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 < q i) (ha : a ≤ 1)
    (pa : HasSum p a) (qb : HasSum q b) (cross : HasSum (fun i => p i * log (q i)) d) :
    Summable (fun i => negMulLog (p i)) ∧ ∑' i, negMulLog (p i) ≤ b - a - d := by
  have pos (i : I) := negMulLog_nonneg (hp i) ((le_hasSum pa i (fun j _ => hp j)).trans ha)
  have bound (i : I) : negMulLog (p i) ≤ q i - p i - p i * log (q i) := by
    by_cases h : p i = q i
    · rw [h, negMulLog_def]; linarith
    have e := strict_loss (hp i) (hq i) h
    unfold loss at e
    linarith
  have rhs := (qb.sub pa).sub cross
  have lhs := rhs.summable.of_nonneg_of_le pos bound
  exact ⟨lhs, (lhs.tsum_le_tsum bound rhs.summable).trans_eq rhs.tsum_eq⟩

/-- A geometric comparison at any ratio r between zero and one.
The scale s lets us match the total mass for a sharp estimate or choose
a fixed small reference mass for a uniform tail estimate. -/
theorem geometricComparison {p : ℕ → ℝ} {a m r s : ℝ}
    (hp : ∀ i, 0 ≤ p i) (ha : a ≤ 1) (pa : HasSum p a)
    (pm : HasSum (fun i => p i * (i : ℝ)) m)
    (hr : 0 < r) (hr' : r < 1) (hs : 0 < s) :
    Summable (fun i => negMulLog (p i)) ∧
    ∑' i, negMulLog (p i) ≤ s / (1 - r) - a - (a * log s + m * log r) := by
  have mass : HasSum (fun i : ℕ => s * r ^ i) (s / (1 - r)) := by
    rw [div_eq_mul_inv]
    exact (hasSum_geometric_of_lt_one hr.le hr').mul_left s
  apply compare hp (fun i => mul_pos hs (pow_pos hr i)) ha pa mass
  convert (pa.mul_right (log s)).add (pm.mul_right (log r)) using 1
  funext i
  rw [log_mul hs.ne' (pow_pos hr i).ne', log_pow]
  ring

/-- The gap entropy at mean a is at most log Φ(a), in natural units.
The input moment is for the gap itself, including its final odd tick. -/
theorem mean_bound {p : ℕ → ℝ} {a : ℝ} (hp : ∀ i, 0 ≤ p i)
    (mass : HasSum p 1) (mean : HasSum (fun i => p i * ((i : ℝ) + 1)) a) (ha : 1 < a) :
    Summable (fun i => negMulLog (p i)) ∧ ∑' i, negMulLog (p i) ≤ geometric a := by
  have ap : 0 < a := by linarith
  have am : 0 < a - 1 := by linarith
  have excess : HasSum (fun i => p i * (i : ℝ)) (a - 1) := by
    simpa only [mul_add, mul_one, add_sub_cancel_right] using mean.sub mass
  obtain ⟨ok, h⟩ := geometricComparison hp le_rfl mass excess
    (div_pos am ap) ((div_lt_one ap).mpr (by linarith)) (one_div_pos.mpr ap)
  refine ⟨ok, h.trans_eq ?_⟩
  rw [show 1 - (a - 1) / a = 1 / a by field_simp; ring, div_self (one_div_pos.mpr ap).ne',
    log_div am.ne' ap.ne', log_div one_ne_zero ap.ne', log_one]
  unfold geometric
  ring

/-- Uniform integrability of entropy at bounded first moment. Given ε,
choose a reference of total mass ε/3 and a slow enough exponential decay
that even the largest allowed moment costs at most ε/3. Only then choose
the mass cutoff η. No rate of convergence of the moments is needed. -/
theorem small_mass {A ε : ℝ} (hA : 0 ≤ A) (he : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∀ (p : ℕ → ℝ) (a m : ℝ), (∀ i, 0 ≤ p i) →
      HasSum p a → HasSum (fun i => p i * (i : ℝ)) m → m ≤ A → a ≤ η →
      Summable (fun i => negMulLog (p i)) ∧ ∑' i, negMulLog (p i) ≤ ε := by
  -- Choose the exponential decay slowly enough to absorb the moment term.
  let d := ε / 3 / (A + 1)
  have dp : 0 < d := div_pos (by linarith) (by linarith)
  have dc : d * (A + 1) = ε / 3 := div_mul_cancel₀ _ (by linarith)
  let r := exp (-d)
  have rp : 0 < r := exp_pos _
  have rl : r < 1 := exp_lt_one_iff.mpr (by linarith)
  let s := ε / 3 * (1 - r)
  have sp : 0 < s := mul_pos (by linarith) (by linarith)
  have sc : s / (1 - r) = ε / 3 := mul_div_cancel_right₀ _ (by linarith)
  have denom : 0 < |log s|+1 := by linarith [abs_nonneg (log s)]
  refine ⟨min 1 (ε / 3 / (|log s|+1)), lt_min one_pos (div_pos (by linarith) denom), ?_⟩
  intro p a m hp pa pm hm small
  obtain ⟨ha, hb⟩ := le_min_iff.mp small
  obtain ⟨ok, h⟩ := geometricComparison hp ha pa pm rp rl sp
  refine ⟨ok, h.trans ?_⟩
  rw [sc, show log r = -d from log_exp _]
  have low := pa.nonneg hp
  have cost := (le_div_iff₀ denom).mp hb
  nlinarith [mul_le_mul_of_nonneg_left (neg_le_abs (log s)) low,
    mul_le_mul_of_nonneg_left hm dp.le]

/-- At mean one no longer gap can have positive probability. -/
theorem mean_one {p : ℕ → ℝ} (hp : ∀ i, 0 ≤ p i)
    (mass : HasSum p 1) (mean : HasSum (fun i => p i * ((i : ℝ) + 1)) 1) :
    (∀ i, p i = if i = 0 then 1 else 0) ∧ ∑' i, negMulLog (p i) = 0 := by
  have excess : HasSum (fun i => p i * (i : ℝ)) 0 := by
    simpa only [mul_add, mul_one, add_sub_cancel_right, sub_self] using mean.sub mass
  have pos (i : ℕ) := mul_nonneg (hp i) (Nat.cast_nonneg (α := ℝ) i)
  have zero (i : ℕ) (hi : i ≠ 0) : p i = 0 :=
    (mul_eq_zero.mp (le_antisymm (le_hasSum excess i (fun j _ => pos j)) (pos i))).resolve_right
      (Nat.cast_ne_zero.mpr hi)
  have atZero : p 0 = 1 := by
    rw [← mass.tsum_eq, tsum_eq_single 0 zero]
  have eq (i : ℕ) : p i = if i = 0 then 1 else 0 := by
    split
    · next h => rwa [h]
    · next h => exact zero i h
  refine ⟨eq, ?_⟩
  have all (i : ℕ) : negMulLog (p i) = 0 := by rw [eq]; split <;> simp [negMulLog_def]
  simp [all]

end GapEntropy
