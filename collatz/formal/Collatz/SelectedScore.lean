module

public import Collatz.SelectedMeans
public import Collatz.PrefixCost
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Scores of selected blocks

Selected expectations of block scores. The score is evaluated
using the original law, even on a selected sample. A bounded cost per
split disappears on taking long fixed windows and then longer samples.
-/

@[expose] public section
noncomputable section
namespace StationaryWords
open Filter Topology Finset

/-- A score assigns a real value to a word at each possible length. -/
abbrev Score := (k : ℕ) → Word k → ℝ

/-- Unnormalized contribution to the expected score. -/
def charge (g : Score) (q : Law) (k : ℕ) := ∑' u, q (Word.list k u) * g k u

/-- One nat per split is sufficient for comparison with a competing
probability assignment. At length zero there is nothing to predict. -/
structure Regular (g : Score) (p : Law) (r : ℝ) : Prop where
  /-- Every word has nonnegative cost. -/
  pos : ∀ k u, 0 ≤ g k u
  /-- The empty word is free. -/
  empty : ∀ u, g 0 u = 0
  /-- The expected cost exists at every fixed length. -/
  finite : ∀ k, Summable fun u => p (Word.list k u) * g k u
  /-- Cutting a selected word costs at most one extra unit. -/
  split : ∀ q, Part p q → ∀ i j, charge g q (j + i) ≤
    charge g q i + charge g (advance^[i] q) j + 1
  /-- The reference law has limiting cost per letter r. -/
  rate : Tendsto (fun n : ℕ => charge g p n / n) atTop (𝓝 r)

namespace Regular
variable {p q : Law} {g : Score} {r : ℝ} (h : Regular g p r)
include h

/-- The selected contribution is summable by comparison with the full score. -/
theorem terms (a : Part p q) (k : ℕ) :
    HasSum (fun u => q (Word.list k u) * g k u) (charge g q k) :=
  (Summable.of_nonneg_of_le (fun _ => mul_nonneg (a.dom _).1 (h.pos _ _))
    (fun _ => mul_le_mul_of_nonneg_right (a.dom _).2 (h.pos _ _)) (h.finite k)).hasSum

/-- Selection can only decrease the unnormalized total of nonnegative scores. -/
theorem bounds (a : Part p q) (k : ℕ) : 0 ≤ charge g q k ∧ charge g q k ≤ charge g p k :=
  ⟨(h.terms a k).nonneg (fun _ => mul_nonneg (a.dom _).1 (h.pos _ _)),
    hasSum_le (fun _ => mul_le_mul_of_nonneg_right (a.dom _).2 (h.pos _ _))
      (h.terms a k) (h.finite k).hasSum⟩

/-- For fixed k the averaged contribution converges to the selected
fraction times the original expected score, even for changing selections. -/
theorem local_limit (hp : p ∈ domain) (ext : Extreme domain p)
    {f : ℕ → Law} (a : ∀ n, Part p (f n)) (k : ℕ) :
    Tendsto (fun n => (∑ i ∈ range n, charge g (advance^[i] (f n)) k) / n -
      f n [] * charge g p k) atTop (𝓝 0) := by
  have st := stationary hp
  have ok : Summable fun u => p (Word.list k u) * |g k u| := by
    simpa only [abs_of_nonneg (h.pos k _)] using h.finite k
  apply ((average_selection st a).integrable hp ext (Word.list k) (g k) ok).congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  have root : average (f n) n [] = f n [] := by
    simp only [average, (a n).mass st, sum_const, card_range, nsmul_eq_mul]
    exact mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr hn.ne')
  have t := (hasSum_sum (s := range n) fun i _ =>
    h.terms ((a n).iterate st i) k).div_const (n : ℝ)
  rw [root]
  apply HasSum.tsum_eq
  apply (t.sub ((h.finite k).hasSum.mul_left (f n []))).congr_fun
  intro u
  simp only [average, sub_mul, div_mul_eq_mul_div, sum_mul, mul_assoc]

/-- Sliding the split inequality pays one nat for each start and
two incomplete end regions. -/
theorem slide (hp : Stationary p) (a : Part p q) {k n : ℕ} (hk : k ≤ n) :
    k * charge g q n - 2 * (k : ℝ) ^ 2 * (charge g p 1 + 1) ≤
      (∑ i ∈ range n, charge g (advance^[i] q) k) + n := by
  let F (i : ℕ) := charge g (advance^[i] q) (n - i)
  have cut (i j : ℕ) (fit : i + j ≤ n) : F i - F (i + j) ≤ charge g (advance^[i] q) j + 1 := by
    have e := h.split _ (a.iterate hp i) j (n - (i + j))
    rw [show n - (i + j) + j = n - i by omega, ← Function.iterate_add_apply, Nat.add_comm j i] at e
    unfold F
    linarith
  have e := PrefixCost.sliding (F := F) (G := fun i => charge g (advance^[i] q) k + 1)
    hk (add_nonneg ((h.bounds a 1).1.trans (h.bounds a 1).2) zero_le_one)
    (by unfold F; rw [Nat.sub_self]; simp [charge, h.empty])
    (fun i hi => (cut i 1 hi).trans (add_le_add_left (h.bounds (a.iterate hp i) 1).2 _))
    (fun i hi => cut i k hi) (fun i => add_nonneg (h.bounds (a.iterate hp i) k).1 zero_le_one)
  simpa [F, sum_add_distrib] using e

/-- First choose a width at which the split overhead is negligible.
Only then take the limit over the length of the selected sample. -/
theorem upper (hp : p ∈ domain) (ext : Extreme domain p)
    {f : ℕ → Law} (a : ∀ n, Part p (f n)) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n in atTop, charge g (f n) n / n - f n [] * r < ε := by
  obtain ⟨k, pk, wide, close⟩ := ((eventually_gt_atTop 0).and
    (((tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually_lt_const
      (show 0 < ε / 4 by positivity)).and (h.rate.eventually_lt_const
        (show r < r + ε / 4 by linarith)))).exists
  have K : 0 < (k : ℝ) := Nat.cast_pos.mpr pk
  have w := (div_lt_iff₀ K).mp wide
  have c := (div_lt_iff₀ K).mp close
  let B := 2 * (k : ℝ) ^ 2 * (charge g p 1 + 1)
  have tail : Tendsto (fun n : ℕ => B / n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop k, tail.eventually_lt_const one_pos,
    (h.local_limit hp ext a k).eventually_lt_const one_pos] with n hn small loc
  have N : 0 < (n : ℝ) := Nat.cast_pos.mpr (pk.trans_le hn)
  have slide := div_le_div_of_nonneg_right (h.slide (stationary hp) (a n) hn) N.le
  rw [sub_div, add_div, div_self N.ne', mul_div_assoc] at slide
  have root := (a n).dom []
  rw [(stationary hp).1] at root
  have cap := mul_le_mul_of_nonneg_left c.le root.1
  have bound := mul_le_mul_of_nonneg_right root.2 (mul_nonneg he.le K.le)
  apply (mul_lt_mul_iff_right₀ K).mp
  unfold B at small
  linarith

/-- Apply the upper estimate to the omitted sample as well. Since
the two contributions add to the original score, both are sharp. -/
theorem limit (hp : p ∈ domain) (ext : Extreme domain p)
    {f : ℕ → Law} (a : ∀ n, Part p (f n)) :
    Tendsto (fun n => charge g (f n) n / n - f n [] * r) atTop (𝓝 0) := by
  let b (n : ℕ) : Law := fun w => p w - f n w
  have st := stationary hp
  have other (n : ℕ) : Part p (b n) :=
    ⟨fun w => ⟨sub_nonneg.mpr ((a n).dom w).2, sub_le_self _ ((a n).dom w).1⟩,
      fun w => (st.2.2 w).2.sub ((a n).right w)⟩
  apply Metric.tendsto_nhds.mpr
  intro ε he
  filter_upwards [h.upper hp ext a he, h.upper hp ext other (half_pos he),
    h.rate.eventually_const_lt (show r - ε / 2 < r by linarith)] with n up down close
  have eq : charge g (b n) n = charge g p n - charge g (f n) n := by
    exact (h.terms (other n) n).unique
      (((h.finite n).hasSum.sub (h.terms (a n) n)).congr_fun fun u => sub_mul _ _ _)
  rw [eq, sub_div, show b n [] = 1 - f n [] by simp [b, st.1]] at down
  rw [Real.dist_eq, sub_zero, abs_lt]
  constructor <;> linarith

end Regular
end StationaryWords
