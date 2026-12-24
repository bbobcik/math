module

public import Collatz.MarkedMaximal
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Close the estimate for the running weights. Choose each
count's own maximizing trit endpoint and then the maximizing clock.
The maximal inequality itself bounds this choice, so no uniform
bound on the limiting density is needed. -/

@[expose] public section
noncomputable section
namespace Collatz.InverseTree
open Finset MeasureTheory Real

/-- Either a maximizing observation or the initial floor pays for
the running weight. Both are bounded by their sum. -/
theorem running_choice (N k m : ℕ) (x : TernaryUnit) {n : ℕ} (hn : 1 ≤ n) :
    ∃ i, 1 ≤ i ∧ i ≤ n ∧ running N k m n x ≤ 1/((N:ℝ)+1) + markedLevel k i m x := by
  have p (i) : 0 ≤ markedLevel k i m x := mul_nonneg (marked_nonneg ..) (scale_pos _).le
  induction n with
  | zero => omega
  | succ n ih =>
    rw [running]
    by_cases h : running N k m n x ≤ markedLevel k (n+1) m x
    · exact ⟨n+1,hn,le_rfl,by rw [max_eq_right h]; exact le_add_of_nonneg_left (by positivity)⟩
    rw [max_eq_left (le_of_not_ge h)]
    by_cases a : n = 0
    · subst n
      exact ⟨1,le_rfl,le_rfl,le_add_of_nonneg_right (p 1)⟩
    obtain ⟨i,u,v,b⟩ := ih (by omega)
    exact ⟨i,u,by omega,b⟩

/-- At the bottom positive precision the total density is at most
two, since only two unit residues exist. -/
theorem bottom_marked {k N : ℕ} (h : k ≤ N) (x : TernaryUnit) :
    (∑ m ∈ range (N+1), markedLevel k 1 m x) ≤ 2 := by
  have b := single_le_sum (s := range (3^1)) (f := (treeMass k).mass 1)
    (fun z hz => (treeMass k).nonneg _ _ (mem_range.mp hz)) (mem_range.mpr (x.lt 1))
  rw [(treeMass k).mass_total] at b
  unfold markedLevel
  rw [← sum_mul,marked_sum h]
  norm_num [unitScale]
  linarith

/-- The sum of running weights is at most three plus an actual
selection of trit differences starting at level one. -/
theorem total_choice {k j : ℕ} (hk : k < 2^j) (x : TernaryUnit) :
    ∃ u : ℕ → ℕ, (∀ m, 1 ≤ u m ∧ u m ≤ 2^j) ∧
      runningTotal j k x ≤ 3 + selectedChange (2^j) 1 k x u := by
  let N := 2^j
  have pos : 1 ≤ N := show 0 < 2^j by positivity
  choose u hu using fun m => running_choice N k m x pos
  refine ⟨u,fun m => ⟨(hu m).1,(hu m).2.1⟩,?_⟩
  have cmp (m : ℕ) : running N k m N x ≤ 1/((N:ℝ)+1) +
      (markedLevel k 1 m x + |markedLevel k (u m) m x - markedLevel k 1 m x|) := by
    linarith [(hu m).2.2,le_abs_self (markedLevel k (u m) m x - markedLevel k 1 m x)]
  have b := sum_le_sum (s := range (N+1)) (fun m _ => cmp m)
  rw [sum_add_distrib,sum_const,card_range,nsmul_eq_mul,sum_add_distrib] at b
  push_cast at b
  rw [show ((N:ℝ)+1)*(1/((N:ℝ)+1)) = 1 by field_simp] at b
  apply b.trans
  rw [← add_assoc]
  exact add_le_add_left (by linarith [bottom_marked (k := k) (N := N) hk.le x]) _

/-- The worst clock supplies its own bound. Completing the square
allows all clocks to use the same explicit integrable function. -/
theorem total_bound (j : ℕ) (x : TernaryUnit) :
    ∀ k < 2^j, runningTotal j k x ≤ 6 + allCost j 1 x := by
  obtain ⟨t,ht,top⟩ := exists_max_image (range (2^j)) (fun k => runningTotal j k x)
    (nonempty_range_iff.mpr (by positivity))
  have small := mem_range.mp ht
  have p : 0 ≤ runningTotal j t x :=
    sum_nonneg fun m _ => ((running_weight _ _ m).pos _ _).le
  obtain ⟨u,hu,le⟩ := total_choice small x
  have b := change_square small 1 x p (fun k hk => top k (mem_range.mpr hk)) u hu
  intro k hk
  apply (top k (mem_range.mpr hk)).trans
  by_contra! h
  have p' : 0 < runningTotal j t x := by linarith [allCost_nonneg j 1 x]
  have c := mul_lt_mul_of_pos_left h p'
  nlinarith [sq_nonneg (runningTotal j t x - selectedChange (2^j) 1 t x u),
    mul_le_mul_of_nonneg_left le p]

/-- A tunable upper bound for the sum error caused by revealing all
trits above l. Choosing d on the scale of the square root of the
signal tail balances its two terms in expectation. -/
def highCost (j l : ℕ) (d : ℝ) (x : TernaryUnit) :=
  d * (6 + allCost j 1 x) + allCost j l x / d

/-- The high-trit cost is nonnegative for a positive scale. -/
theorem highCost_nonneg (j l : ℕ) {d : ℝ} (hd : 0 < d) (x : TernaryUnit) :
    0 ≤ highCost j l d x :=
  add_nonneg (mul_nonneg hd.le (add_nonneg (by norm_num) (allCost_nonneg ..)))
    (div_nonneg (allCost_nonneg ..) hd.le)

/-- The same cost bounds every exact depth in the interval.
Counts above k can be discarded after taking absolute values. -/
theorem marked_high {j l k : ℕ} (hk : k < 2^j) (hl : l ≤ k+1)
    {d : ℝ} (hd : 0 < d) (x : TernaryUnit) :
    (∑ m ∈ range (k+1), |markedLevel k (k+1) m x - markedLevel k l m x|) ≤
      highCost j l d x := by
  let R := 6 + allCost j 1 x
  have p : 0 ≤ R := add_nonneg (by norm_num) (allCost_nonneg ..)
  have h := change_square hk l x p (total_bound j x) (fun _ => k+1) (fun _ => ⟨hl,hk⟩)
  apply le_trans (b := selectedChange (2^j) l k x (fun _ => k+1))
  · exact sum_le_sum_of_subset_of_nonneg (range_mono (Nat.succ_le_succ hk.le))
      (fun _ _ _ => abs_nonneg _)
  apply le_of_sq_le_sq _ (highCost_nonneg j l hd x)
  apply h.trans
  have prod : d * R * (allCost j l x / d) = R * allCost j l x := by field_simp
  change _ ≤ (d * R + allCost j l x / d)^2
  nlinarith [sq_nonneg (d*R),sq_nonneg (allCost j l x/d),
    mul_nonneg p (allCost_nonneg j l x)]

end Collatz.InverseTree
