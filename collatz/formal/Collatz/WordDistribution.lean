module

public import Collatz.StationaryPressure
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Distributions on words of fixed length

Distributions of fixed-length blocks on the countable gap alphabet.
Use a nested product so summing over the head and the tail is explicit.
The mean total cost is exactly the length times the one-gap mean.
-/

@[expose] public section
noncomputable section
namespace StationaryWords
open Filter Topology Real

/-- A nonnegative double series can be evaluated from its row sums. -/
theorem sum_rows {X Y : Type*} {f : X × Y → ℝ} {g : X → ℝ} {s : ℝ}
    (pos : ∀ i, 0 ≤ f i) (rows : ∀ x, HasSum (fun y => f (x, y)) (g x))
    (total : HasSum g s) : HasSum f s := by
  have eq : (fun x => ∑' y, f (x, y)) = g := funext (fun x => (rows x).tsum_eq)
  have ok := (summable_prod_of_nonneg (f := f) pos).mpr
    ⟨fun x => (rows x).summable, by rw [eq]; exact total.summable⟩
  have e := ok.tsum_prod
  rw [show (∑' x, ∑' y, f (x, y)) = ∑' x, g x from congrArg tsum eq, total.tsum_eq] at e
  exact e ▸ ok.hasSum

/-- Reverse the order of summation when only column sums are known. -/
theorem sum_cols {X Y : Type*} {f : X × Y → ℝ} {g : Y → ℝ} {s : ℝ}
    (pos : ∀ i, 0 ≤ f i) (cols : ∀ y, HasSum (fun x => f (x, y)) (g y))
    (total : HasSum g s) : HasSum f s :=
  (Equiv.prodComm Y X).hasSum_iff.mp (sum_rows (fun i => pos (i.2, i.1)) cols total)

/-- A tuple of n nonnegative indices, representing gaps one greater. -/
def Word : ℕ → Type
  | 0 => Unit
  | n + 1 => ℕ × Word n

namespace Word

/-- Cylinder key in chronological inverse order. -/
def list : (n : ℕ) → Word n → List ℕ
  | 0, _ => []
  | n + 1, w => w.1 :: list n w.2

/-- Sum of the positive gaps. -/
def ticks : (n : ℕ) → Word n → ℝ
  | 0, _ => 0
  | n + 1, w => ((w.1 : ℝ) + 1) + ticks n w.2

/-- Elapsed tick costs are nonnegative for every word, including the empty one. -/
theorem ticks_nonneg (n : ℕ) (w : Word n) : 0 ≤ ticks n w := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [ticks]
    exact add_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) w.1]) (ih _)

/-- At fixed length the clock has the decay property needed for entropy control. -/
theorem light (n : ℕ) : GapEntropy.Light (ticks n) := by
  induction n with
  | zero =>
    intro d _
    exact (hasSum_fintype (fun w : Unit => exp (-d * ticks 0 w))).summable
  | succ n ih => exact GapEntropy.gapLight.prod ih

variable {p : Law}

/-- All extensions of a prefix by n more gaps exhaust its mass. -/
theorem extensions (h : Stationary p) (n : ℕ) (u : List ℕ) :
    HasSum (fun w => p (u ++ list n w)) (p u) := by
  induction n generalizing u with
  | zero =>
    change HasSum (fun _ : Unit => p (u ++ [])) (p u)
    simp
  | succ n ih =>
    apply sum_rows (f := fun w : ℕ × Word n => p (u ++ list (n + 1) w))
      (fun _ => (h.2.1 _).1) _ (h.2.2 u).2
    intro i
    simpa only [list, List.append_assoc, List.cons_append, List.nil_append] using ih (u ++ [i])

/-- Repeatedly summing over continuations accounts for every word of the given length. -/
theorem total (h : Stationary p) (n : ℕ) : HasSum (fun w => p (list n w)) 1 := by
  simpa only [List.nil_append, h.1] using extensions h n []

/-- The head contributes one mean by right consistency. The tail
contributes n means by left consistency. -/
theorem total_cost (h : p ∈ domain) (n : ℕ) :
    HasSum (fun w => p (list n w) * ticks n w) (n * mean p) := by
  have law := stationary h
  induction n with
  | zero => simp [ticks]
  | succ n ih =>
    have front : HasSum (fun w : ℕ × Word n =>
        p (w.1 :: list n w.2) * ((w.1 : ℝ) + 1)) (mean p) := by
      apply sum_rows _ _ (moment_sum h)
      · intro w
        exact mul_nonneg (law.2.1 _).1 (by linarith [Nat.cast_nonneg (α := ℝ) w.1])
      · intro i
        exact (extensions law n [i]).mul_right _
    have rest : HasSum (fun w : ℕ × Word n =>
        p (w.1 :: list n w.2) * ticks n w.2) (n * mean p) := by
      apply sum_cols _ _ ih
      · intro w
        exact mul_nonneg (law.2.1 _).1 (ticks_nonneg _ _)
      · intro w
        exact (law.2.2 (list n w)).1.mul_right _
    rw [Nat.cast_succ, add_mul, one_mul, add_comm ((n : ℝ) * mean p)]
    exact (front.add rest).congr_fun fun w => mul_add _ _ _

/-- Uniform moment control for a fixed number of coordinates. -/
theorem controlled {A : ℝ} (h : Bounded A p) (n : ℕ) :
    GapEntropy.Controlled (ticks n) (fun w => p (list n w)) (n * A) := by
  have hd : p ∈ domain := ⟨A, h⟩
  -- Bound finite partial sums first so no moment convergence is required.
  have small : mean p ≤ A := Real.tsum_le_of_sum_le (moment_nonneg hd) h.2.2
  refine ⟨fun _ => h.1.2.1 _, fun s => ?_⟩
  have cost := total_cost hd n
  exact ((cost.summable.sum_le_tsum s (fun w _ =>
    mul_nonneg (h.1.2.1 _).1 (ticks_nonneg n w))).trans_eq cost.tsum_eq).trans
      (mul_le_mul_of_nonneg_left small (Nat.cast_nonneg _))

/-- Entropy of the complete n-gap word. -/
def joint (p : Law) (n : ℕ) := ∑' w, negMulLog (p (list n w))

/-- A finite mean clock makes the word entropy series convergent at each fixed length. -/
theorem summable_entropy (h : p ∈ domain) (n : ℕ) :
    Summable fun w => negMulLog (p (list n w)) := by
  obtain ⟨A, hA⟩ := h
  exact (GapEntropy.truncate (light n) (controlled hA n) one_pos ∅).1

/-- Uniform mean control permits passage to the limit in fixed-length word entropy. -/
theorem joint_limit {A : ℝ} {f : ℕ → Law} (h : ∀ i, Bounded A (f i))
    (lim : Tendsto f atTop (𝓝 p)) (n : ℕ) :
    Tendsto (fun i => joint (f i) n) atTop (𝓝 (joint p n)) :=
  GapEntropy.entropy_limit (f := fun i w => f i (list n w)) (light n)
    (fun i => controlled (h i) n) (fun w => tendsto_pi_nhds.mp lim (list n w))

end Word
end StationaryWords
