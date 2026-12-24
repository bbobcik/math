module

public import Collatz.Fragments
public import Collatz.WordDistribution
import Mathlib.Tactic.Linarith

/-!
# Averaging a selection over shifts

Average a selected part of the future over consecutive starting
positions. Selection may depend on the length of the average.
-/

@[expose] public section
noncomputable section
namespace StationaryWords
open Filter Topology Finset

/-- Only right consistency is required after conditioning at a fixed origin. -/
structure Part (p q : Law) : Prop where
  /-- Selected mass on each cylinder before normalization. -/
  dom : ∀ w, 0 ≤ q w ∧ q w ≤ p w
  /-- Summing over the next letter recovers the prefix mass. -/
  right : ∀ w, HasSum (fun i => q (w ++ [i])) (q w)

/-- Forget the first symbol. -/
def advance (q : Law) : Law := fun w => ∑' i, q (i :: w)

/-- Arithmetic mean of the first n shifts, taken as zero at n = 0. -/
def average (q : Law) (n : ℕ) : Law := fun w => (∑ i ∈ range n, advance^[i] q w) / n

variable {p q : Law}

/-- Domination by a stationary law makes the sum over possible preceding letters converge.
-/
theorem Part.left (h : Part p q) (hp : Stationary p) (w : List ℕ) :
    HasSum (fun i => q (i :: w)) (advance q w) :=
  (Summable.of_nonneg_of_le (fun _ => (h.dom _).1) (fun _ => (h.dom _).2)
    (hp.2.2 w).1.summable).hasSum

/-- Summation over the forgotten head commutes with refining the tail. -/
theorem Part.shift (h : Part p q) (hp : Stationary p) : Part p (advance q) := by
  refine ⟨fun w => ⟨(h.left hp w).nonneg (fun _ => (h.dom _).1),
    hasSum_le (fun _ => (h.dom _).2) (h.left hp w) (hp.2.2 w).1⟩, ?_⟩
  intro w
  have joint := sum_cols (f := fun x : ℕ × ℕ => q (x.2 :: (w ++ [x.1])))
    (fun _ => (h.dom _).1) (fun i => h.right (i :: w)) (h.left hp w)
  exact joint.prod_fiberwise (fun i => h.left hp (w ++ [i]))

/-- Advancing a selected part repeatedly preserves domination by the original law. -/
theorem Part.iterate (h : Part p q) (hp : Stationary p) (i : ℕ) :
    Part p (advance^[i] q) := by
  induction i with
  | zero => exact h
  | succ i ih => rw [Function.iterate_succ_apply']; exact ih.shift hp

/-- Selections may be chosen separately for every length. Only the
first and last terms survive in the left consistency discrepancy. -/
theorem average_selection (hp : Stationary p) {f : ℕ → Law} (h : ∀ n, Part p (f n)) :
    Selection p (fun n => average (f n) n) := by
  have a (n i : ℕ) := (h n).iterate hp i
  constructor
  · intro n w
    refine ⟨div_nonneg (sum_nonneg fun i _ => ((a n i).dom w).1) (Nat.cast_nonneg _), ?_⟩
    by_cases hn : n = 0
    · simpa [hn, average] using (hp.2.1 w).1
    apply (div_le_iff₀ (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn))).mpr
    exact (sum_le_sum (s := range n) fun i _ => ((a n i).dom w).2).trans
      (by rw [sum_const, card_range, nsmul_eq_mul, mul_comm])
  · intro n w
    exact (hasSum_sum (s := range n) (fun i _ => (a n i).right w)).div_const _
  intro w
  apply squeeze_zero_norm _ tendsto_one_div_atTop_nhds_zero_nat
  intro n
  have total := (hasSum_sum (s := range n) (fun i _ => (a n i).left hp w)).div_const (n : ℝ)
  simp only [average, total.tsum_eq, ← sub_div, ← sum_sub_distrib]
  have next (i : ℕ) : advance (advance^[i] (f n)) w = advance^[i + 1] (f n) w := by
    rw [Function.iterate_succ_apply']
  simp_rw [next]
  -- A shift changes only the two ends of the averaging interval.
  rw [sum_range_sub (fun i => advance^[i] (f n) w), Function.iterate_zero_apply,
    Real.norm_eq_abs, abs_div, Nat.abs_cast]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  have last := (a n n).dom w
  have first := (h n).dom w
  exact abs_le.mpr (by constructor <;> linarith [(hp.2.1 w).2])

end StationaryWords
