module

public import Collatz.ShiftAverage
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Tactic.Linarith

/-!
# Averages of selected cylinder statistics

Selection bias disappears for every integrable cylinder statistic.
In particular the total tick cost of a selected group, divided by the
length, differs negligibly from its mass times the original mean.
-/

@[expose] public section
noncomputable section
namespace StationaryWords
open Filter Topology Finset

variable {p q : Law}

/-- A dominated selection preserves convergence for unbounded tests,
provided the original law gives the absolute values a finite sum. -/
theorem Selection.integrable {f : ℕ → Law} (s : Selection p f) (hp : p ∈ domain)
    (ext : Extreme domain p) {I : Type*} (w : I → List ℕ) (g : I → ℝ)
    (ok : Summable fun i => p (w i) * |g i|) :
    Tendsto (fun n => ∑' i, (f n (w i) - f n [] * p (w i)) * g i) atTop (𝓝 0) := by
  have h := stationary hp
  have b (n : ℕ) (i : I) : ‖(f n (w i) - f n [] * p (w i)) * g i‖ ≤ p (w i) * |g i| := by
    rw [Real.norm_eq_abs, abs_mul]
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
    have root := s.dom n []
    rw [h.1] at root
    have pos := (h.2.1 (w i)).1
    have a := s.dom n (w i)
    exact abs_le.mpr (by constructor <;> nlinarith)
  simpa only [zero_mul, tsum_zero] using tendsto_tsum_of_dominated_convergence ok
    (fun i => (s.concentrates hp ext (w i)).mul_const (g i)) (Eventually.of_forall b)

/-- Summing over any number of further symbols preserves selected mass. -/
theorem Part.extensions (h : Part p q) (n : ℕ) (v : List ℕ) :
    HasSum (fun u => q (v ++ Word.list n u)) (q v) := by
  induction n generalizing v with
  | zero =>
    change HasSum (fun _ : Unit => q (v ++ [])) (q v)
    simp
  | succ n ih =>
    apply sum_rows (f := fun u : ℕ × Word n => q (v ++ Word.list (n + 1) u))
      (fun _ => (h.dom _).1) _ (h.right v)
    intro i
    simpa only [Word.list, List.append_assoc, List.singleton_append] using ih (v ++ [i])

/-- Domination by the base law gives a convergent first moment for the selected part. -/
theorem Part.mean_sum (h : Part p q) (hp : p ∈ domain) :
    HasSum (moment q) (mean q) :=
  (Summable.of_nonneg_of_le (fun i => mul_nonneg (h.dom [i]).1 (by positivity))
    (fun i => mul_le_mul_of_nonneg_right (h.dom [i]).2 (by positivity))
    (moment_sum hp).summable).hasSum

/-- Split the cost into the first symbol and the cost after forgetting it. -/
theorem Part.cost_sum (h : Part p q) (hp : p ∈ domain) (n : ℕ) :
    HasSum (fun u => q (Word.list n u) * Word.ticks n u)
      (∑ i ∈ range n, mean (advance^[i] q)) := by
  induction n generalizing q with
  | zero => simp [Word.ticks]
  | succ n ih =>
    have front : HasSum (fun u : ℕ × Word n =>
        q (u.1 :: Word.list n u.2) * ((u.1 : ℝ) + 1)) (mean q) := by
      apply sum_rows _ _ (h.mean_sum hp)
      · intro u; exact mul_nonneg (h.dom _).1 (by positivity)
      intro i
      exact (h.extensions n [i]).mul_right _
    have rest : HasSum (fun u : ℕ × Word n =>
        q (u.1 :: Word.list n u.2) * Word.ticks n u.2)
        (∑ i ∈ range n, mean (advance^[i] (advance q))) := by
      apply sum_cols _ _ (ih (h.shift (stationary hp)))
      · intro u; exact mul_nonneg (h.dom _).1 (Word.ticks_nonneg _ _)
      intro v
      exact (h.left (stationary hp) _).mul_right _
    rw [sum_range_succ']
    simp only [Function.iterate_succ_apply, Function.iterate_zero_apply, Word.ticks, Word.list]
    exact rest.add front |>.congr_fun (fun u => by rw [mul_add, add_comm])

/-- Shifting a selected sample changes its marginals but preserves its mass. -/
theorem Part.mass (h : Part p q) (hp : Stationary p) (i : ℕ) :
    advance^[i] q [] = q [] := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    exact (((h.iterate hp i).left hp []).unique ((h.iterate hp i).right [])).trans ih

/-- Average gap cost for arbitrarily selected samples, with no division
by the probability of the selection. This includes rare tails. -/
theorem selected_cost (hp : p ∈ domain) (ext : Extreme domain p)
    {f : ℕ → Law} (h : ∀ n, Part p (f n)) :
    Tendsto (fun n => (∑' u, f n (Word.list n u) * Word.ticks n u) / n -
      f n [] * mean p) atTop (𝓝 0) := by
  have st := stationary hp
  have s := average_selection st h
  have ok : Summable fun i : ℕ => p [i] * |(i : ℝ) + 1| := by
    have pos (i : ℕ) : |(i : ℝ) + 1| = (i : ℝ) + 1 := abs_of_nonneg (by positivity)
    simp only [pos]
    exact (moment_sum hp).summable
  apply (s.integrable hp ext (fun i => [i]) (fun i => (i : ℝ) + 1) ok).congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  have root : average (f n) n [] = f n [] := by
    simp only [average, (h n).mass st, sum_const, card_range, nsmul_eq_mul]
    exact mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr hn.ne')
  have terms := (hasSum_sum (s := range n) fun i _ =>
    ((h n).iterate st i).mean_sum hp).div_const (n : ℝ)
  rw [((h n).cost_sum hp n).tsum_eq, root]
  apply HasSum.tsum_eq
  apply (terms.sub ((moment_sum hp).mul_left (f n []))).congr_fun
  intro i
  simp only [average, moment, sub_mul, div_mul_eq_mul_div, sum_mul, mul_assoc]

end StationaryWords
