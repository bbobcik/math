module

public import Collatz.CostTail
public import Collatz.GeometricWords
import Mathlib.Tactic.Linarith

/-!
# Concentration of the total gap length

A weak law for clock time under any extreme stationary word law.
Both tails follow by selecting the exceptional words before averaging.
-/

@[expose] public section
noncomputable section
namespace StationaryWords
open Filter Topology Real

/-- A lower deviation on a positive fraction of the words would
contradict convergence of the selected mean to the stationary mean. -/
theorem low_cost {p : Law} (hp : p ∈ domain) (ext : Extreme domain p)
    {a : ℝ} (ha : a < mean p) {f : ℕ → Law} (h : ∀ n, Part p (f n))
    (under : ∀ n u, 0 < f n (Word.list n u) → Word.ticks n u ≤ a * n) :
    Tendsto (fun n => f n []) atTop (𝓝 0) := by
  have d := (selected_cost hp ext h).neg.div_const (mean p - a)
  rw [neg_zero, zero_div] at d
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds d
    (Eventually.of_forall fun n => ((h n).dom []).1)
  filter_upwards [eventually_gt_atTop 0] with n hn
  have total : HasSum (fun u => f n (Word.list n u)) (f n []) := (h n).extensions n []
  have cap : (∑' u, f n (Word.list n u) * Word.ticks n u) ≤ f n [] * (a * n) := by
    apply hasSum_le _ ((h n).cost_sum hp n).summable.hasSum (total.mul_right _)
    intro u
    rcases ((h n).dom (Word.list n u)).1.eq_or_lt with e | e
    · simp [← e]
    exact mul_le_mul_of_nonneg_left (under n u e) e.le
  rw [← mul_assoc] at cap
  have le := (div_le_iff₀ (Nat.cast_pos.mpr hn)).mpr cap
  exact (le_div_iff₀ (sub_pos.mpr ha)).mpr (by linarith)

/-- Probability of the complement of a closed clock interval. -/
theorem clock_concentration {p : Law} (hp : p ∈ domain) (ext : Extreme domain p)
    {a b : ℝ} (ha : a < mean p) (hb : mean p < b) :
    Tendsto (fun n : ℕ => ∑' u, if Word.ticks n u ∈ Set.Icc (a * n) (b * n)
      then (0 : ℝ) else p (Word.list n u)) atTop (𝓝 0) := by
  have st := stationary hp
  have self : Part p p := ⟨fun w => ⟨(st.2.1 w).1, le_rfl⟩, fun w => (st.2.2 w).2⟩
  choose f hf ef using fun n => restrict_words n p self (fun u => Word.ticks n u < a * n)
  choose g hg eg using fun n => restrict_words n p self (fun u => b * n < Word.ticks n u)
  have low := low_cost hp ext ha hf (by
    intro n u h
    rw [ef] at h
    split at h <;> linarith)
  have high := (high_cost hp ext hb hg (by
    intro n u h
    rw [eg] at h
    split at h <;> linarith)).1
  -- The complement consists of the two disjoint tails beyond the closed interval.
  have lim := low.add high
  rw [add_zero] at lim
  apply lim.congr
  intro n
  have first : HasSum (fun u => f n (Word.list n u)) (f n []) := (hf n).extensions n []
  have last : HasSum (fun u => g n (Word.list n u)) (g n []) := (hg n).extensions n []
  symm
  apply HasSum.tsum_eq
  apply (first.add last).congr_fun
  intro u
  have h := mul_le_mul_of_nonneg_right (ha.trans hb).le (Nat.cast_nonneg (α := ℝ) n)
  rw [ef, eg]
  simp only [Set.mem_Icc]
  split_ifs <;> grind

end StationaryWords
