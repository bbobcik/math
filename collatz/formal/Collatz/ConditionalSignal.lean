module

public import Collatz.Histories
public import Collatz.TritPrice
import Mathlib.Tactic.Linarith

/-!
# Conditional signal of a single ternary digit

Average the signal of a single trit over arbitrary countable histories.
Histories with zero probability contribute zero to both estimates.
-/

@[expose] public section
noncomputable section
namespace Information.Sample
open TritPrice Finset Real
variable {X I : Type*} [DecidableEq I] (s : Sample X) (e : X → I) (a : X → ZMod 3)

/-- Expected conditional squared Fourier magnitude. -/
def strength := ∑' i, s.weight e i * signal (s.cond e a i)

/-- A history contributes at most its probability, including when that probability vanishes.
-/
theorem signal_cell (i : I) :
    0 ≤ s.weight e i * signal (s.cond e a i) ∧
    s.weight e i * signal (s.cond e a i) ≤ s.weight e i := by
  rcases (s.weight_pos e i).eq_or_lt with z | p
  · simp [← z]
  have sum := s.cond_sum e a p
  have cap : ∑ j, s.cond e a i j ^ 2 ≤ 1 := by
    refine le_trans (sum_le_sum fun j hj => ?_) sum.le
    have le := (single_le_sum (f := s.cond e a i) (fun k _ => s.cond_pos e a i k) hj).trans sum.le
    nlinarith [s.cond_pos e a i j]
  unfold signal
  constructor
  · apply mul_nonneg p.le
    rw [sum_three] at sum ⊢
    nlinarith [sq_nonneg (s.cond e a i 0 - 1 / 3), sq_nonneg (s.cond e a i 1 - 1 / 3),
      sq_nonneg (s.cond e a i 2 - 1 / 3)]
  exact mul_le_of_le_one_right p.le (by linarith)

/-- The cellwise probability bound makes the average signal summable. -/
theorem strength_sum :
    HasSum (fun i => s.weight e i * signal (s.cond e a i)) (s.strength e a) :=
  (Summable.of_nonneg_of_le (fun i => (s.signal_cell e a i).1)
    (fun i => (s.signal_cell e a i).2) (s.weights e).summable).hasSum

/-- Averaging over histories preserves the unit interval for squared signal. -/
theorem strength_bounds : s.strength e a ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨tsum_nonneg fun i => (s.signal_cell e a i).1,
   hasSum_le (fun i => (s.signal_cell e a i).2) (s.strength_sum e a) (s.weights e)⟩

/-- The expected signal can be priced in either direction in nats. -/
theorem strength_price :
    8 / 9 * s.strength e a ≤ log 3 - s.after e a ∧
    log 3 - s.after e a ≤ 2 * s.strength e a := by
  have h := ((s.weights e).mul_right (log 3)).sub (s.chain e a)
  rw [one_mul] at h
  constructor
  · apply hasSum_le _ ((s.strength_sum e a).mul_left _) h
    intro i
    rcases (s.weight_pos e i).eq_or_lt with z | p
    · simp [← z]
    rw [← mul_sub, mul_left_comm]
    exact mul_le_mul_of_nonneg_left (deficit (s.cond_pos e a i) (s.cond_sum e a p)).1 p.le
  apply hasSum_le _ h ((s.strength_sum e a).mul_left _)
  intro i
  rcases (s.weight_pos e i).eq_or_lt with z | p
  · simp [← z]
  rw [← mul_sub, mul_left_comm]
  exact mul_le_mul_of_nonneg_left (deficit (s.cond_pos e a i) (s.cond_sum e a p)).2 p.le

end Information.Sample
