module

public import Collatz.SignalPrediction
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Signals under independent addition

Conditional signal for sums of independent trits. The two
histories may have infinitely many values.
-/

@[expose] public section
noncomputable section
namespace TritPrice
open Finset

/-- Addition in the group of order three multiplies the signal. -/
theorem convolution (p q : ZMod 3 → ℝ) (hp : ∑ i, p i = 1) (hq : ∑ i, q i = 1) :
    signal (fun z => ∑ y, p y * q (z - y)) = signal p * signal q := by
  rw [sum_three] at hp hq
  unfold signal
  simp only [sum_three, sub_zero, sub_self, show (0 : ZMod 3) - 1 = 2 by decide,
    show (0 : ZMod 3) - 2 = 1 by decide, show (1 : ZMod 3) - 2 = 2 by decide,
    show (2 : ZMod 3) - 1 = 1 by decide]
  rw [show p 2 = 1 - p 0 - p 1 by linarith, show q 2 = 1 - q 0 - q 1 by linarith]
  ring

end TritPrice

namespace Information.Sample
open ObservedEntropy Finset TritPrice
variable {X Y I J : Type} [DecidableEq I] [DecidableEq J]
    (s : Sample X) (t : Sample Y) (u : Sample (X × Y))
    (ind : ∀ x y, u.p (x, y) = s.p x * t.p y)
    (e : X → I) (f : Y → J) (a : X → ZMod 3) (b : Y → ZMod 3)

include ind

/-- Product history probabilities factor. -/
theorem product_weight (i : I) (j : J) :
    u.weight (fun z => (e z.1, f z.2)) (i, j) = s.weight e i * t.weight f j := by
  apply (fiber _ u.total.summable _).unique
  apply StationaryWords.sum_rows _ _ ((fiber e s.total.summable i).mul_right (t.weight f j))
  · intro z; split <;> simp [u.pos]
  intro x
  apply ((fiber f t.total.summable j).mul_left (if e x = i then s.p x else 0)).congr_fun
  intro y
  by_cases h : e x = i <;> simp [h, ind]

/-- At each history, the two conditional trits are independent. -/
theorem product_cond (i : I) (j : J) (x y : ZMod 3) :
    u.cond (fun z => (e z.1, f z.2)) (fun z => (a z.1, b z.2)) (i, j) (x, y) =
      s.cond e a i x * t.cond f b j y := by
  unfold cond
  rw [product_weight s t u ind e f, div_mul_div_comm]
  congr 1
  refine Eq.trans ?_ (product_weight s t u ind (fun z => (e z, a z)) (fun z => (f z, b z)) (i,
      x) (j, y))
  unfold weight ObservedEntropy.dist
  apply tsum_congr
  intro z
  simp only [Prod.mk.injEq, and_assoc, and_left_comm]

/-- Condition on both histories before taking the sum modulo three. -/
theorem sum_cond (i : I) (j : J) (v : ZMod 3) :
    u.cond (fun z => (e z.1, f z.2)) (fun z => a z.1 + b z.2) (i, j) v =
      ∑ y, s.cond e a i y * t.cond f b j (v - y) := by
  rw [u.recode (fun z => (e z.1, f z.2)) (fun z => (a z.1, b z.2)) _
    (i, j) (fun w => w.1 + w.2) (by intros; rfl), Fintype.sum_prod_type]
  apply sum_congr rfl
  intro y _
  simp only [product_cond s t u ind e f a b, ← eq_sub_iff_add_eq']
  simp

/-- The expected strengths multiply for independent samples. -/
theorem strength_product :
    u.strength (fun z => (e z.1, f z.2)) (fun z => a z.1 + b z.2) =
      s.strength e a * t.strength f b := by
  apply (u.strength_sum _ _).unique
  -- Independence turns the average over pairs of histories into two successive averages.
  apply StationaryWords.sum_rows _ _ ((s.strength_sum e a).mul_right (t.strength f b))
  · intro z; exact (u.signal_cell _ _ z).1
  intro i
  apply ((t.strength_sum f b).mul_left (s.weight e i * signal (s.cond e a i))).congr_fun
  intro j
  rw [product_weight s t u ind e f]
  rcases (s.weight_pos e i).eq_or_lt with z | p
  · simp [← z]
  rcases (t.weight_pos f j).eq_or_lt with z | q
  · simp [← z]
  rw [funext (sum_cond s t u ind e f a b i j),
    convolution _ _ (s.cond_sum e a p) (t.cond_sum f b q)]
  ring

end Information.Sample
