module

public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Entropy of finite joint distributions

Finite entropy in natural units, including zero masses. A joint law
is an array with rows indexed by x and columns by y. We use the entropy
difference for information so continuity also holds at the boundary.
-/

@[expose] public section
noncomputable section
namespace FiniteEntropy
open Real Finset

variable {X Y : Type*} [Fintype X] [Fintype Y]

/-- Row and column sums are the two marginal probabilities. -/
def row (p : X → Y → ℝ) (x : X) := ∑ y, p x y

/-- Mass of a fixed second coordinate after summing out the first. -/
def col (p : X → Y → ℝ) (y : Y) := ∑ x, p x y

/-- Normalization is imposed only where it is used. -/
def Law (p : X → Y → ℝ) : Prop := (∀ x y, 0 ≤ p x y) ∧ ∑ x, row p x = 1

/-- Shannon entropy, with zero contributing zero. -/
def H (p : X → ℝ) := ∑ x, negMulLog (p x)

/-- Mutual information in nats. -/
def info (p : X → Y → ℝ) := H (row p) + H (col p) - ∑ x, H (p x)

variable {p : X → Y → ℝ}

/-- Every row mass is a sum of nonnegative cell masses. -/
theorem Law.rows (h : Law p) (x : X) : 0 ≤ row p x :=
  sum_nonneg fun y _ => h.1 x y

/-- Every column mass is a sum of nonnegative cell masses. -/
theorem Law.cols (h : Law p) (y : Y) : 0 ≤ col p y :=
  sum_nonneg fun x _ => h.1 x y

/-- Summing by columns counts the entire joint mass exactly once. -/
theorem Law.sum_col (h : Law p) : ∑ y, col p y = 1 := by
  unfold col
  rw [sum_comm]
  exact h.2

/-- A single cell's relative entropy after subtracting the linear term.
Its comparison mass is the product of its marginal masses. -/
def loss (a b : ℝ) := b - a - negMulLog a - a * log b

/-- Strictness also holds at a zero observed mass if the product is positive. -/
theorem strict_loss {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (hne : a ≠ b) :
    0 < loss a b := by
  by_cases az : a = 0
  · simpa [loss, az, negMulLog_def] using hb
  have h := self_sub_one_lt_mul_log (div_nonneg ha hb.le) (mt (div_eq_one_iff_eq hb.ne').mp hne)
  rw [log_div az hb.ne'] at h
  have e := mul_lt_mul_of_pos_left h hb
  rw [mul_sub, ← mul_assoc, mul_div_cancel₀ _ hb.ne'] at e
  simp only [loss, negMulLog_def]
  linarith

/-- Compare each cell with the product law, keeping the equality case. -/
theorem cell (h : Law p) (x : X) (y : Y) :
    0 ≤ loss (p x y) (row p x * col p y) ∧
    (loss (p x y) (row p x * col p y) = 0 ↔ p x y = row p x * col p y) := by
  have a := h.1 x y
  by_cases eq : p x y = row p x * col p y
  · rw [← eq]
    simp [loss, negMulLog_def]
  have pos : 0 < row p x * col p y := by
    have r : p x y ≤ row p x := single_le_sum (f := p x) (fun i _ => h.1 x i) (mem_univ y)
    have c : p x y ≤ col p y := single_le_sum (f := fun i => p i y) (fun i _ => h.1 i y) (mem_univ
        x)
    apply mul_pos
    · by_contra! hr
      rw [show row p x = 0 by linarith, zero_mul] at eq
      exact eq (by linarith)
    · by_contra! hc
      rw [show col p y = 0 by linarith, mul_zero] at eq
      exact eq (by linarith)
  have hl := strict_loss a pos eq
  exact ⟨hl.le, iff_of_false hl.ne' eq⟩

/-- Split the logarithm only on positive cells. A zero cell has weight zero. -/
private theorem splitLog (h : Law p) (x : X) (y : Y) :
    p x y * log (row p x * col p y) =
      p x y * log (row p x) + p x y * log (col p y) := by
  rcases (h.1 x y).eq_or_lt with hz | hp
  · simp [← hz]
  have r : p x y ≤ row p x := single_le_sum (f := p x) (fun i _ => h.1 x i) (mem_univ y)
  have c : p x y ≤ col p y := single_le_sum (f := fun i => p i y) (fun i _ => h.1 i y) (mem_univ x)
  rw [log_mul (hp.trans_le r).ne' (hp.trans_le c).ne', mul_add]

/-- Summing the linear correction gives zero because both laws have mass one. -/
theorem info_eq_sum (h : Law p) :
    info p = ∑ x, ∑ y, loss (p x y) (row p x * col p y) := by
  have R : ∑ x, ∑ y, p x y * log (row p x) = -H (row p) := by
    simp only [← sum_mul, H, negMulLog_def, neg_mul, sum_neg_distrib, neg_neg, row]
  have C : ∑ x, ∑ y, p x y * log (col p y) = -H (col p) := by
    rw [sum_comm]
    simp only [← sum_mul, H, negMulLog_def, neg_mul, sum_neg_distrib, neg_neg, col]
  have T : ∑ x, ∑ y, row p x * col p y = 1 := by
    simp only [← mul_sum, h.sum_col, mul_one, h.2]
  have U : ∑ x, ∑ y, p x y = 1 := h.2
  simp only [loss, splitLog h, sum_sub_distrib, sum_add_distrib, R, C, T, U]
  unfold info H
  ring

/-- Observing one coordinate cannot increase uncertainty about the other on average. -/
theorem info_nonneg (h : Law p) : 0 ≤ info p := by
  rw [info_eq_sum h]
  exact sum_nonneg fun x _ => sum_nonneg fun y _ => (cell h x y).1

/-- Equality in entropy subadditivity is precisely independence. -/
theorem info_zero (h : Law p) : info p = 0 ↔ ∀ x y, p x y = row p x * col p y := by
  rw [info_eq_sum h, sum_eq_zero_iff_of_nonneg
    (fun x _ => sum_nonneg fun y _ => (cell h x y).1)]
  simp only [mem_univ, forall_true_left]
  apply forall_congr'
  intro x
  rw [sum_eq_zero_iff_of_nonneg (fun y _ => (cell h x y).1)]
  simp only [mem_univ, forall_true_left, (cell h _ _).2]

end FiniteEntropy
