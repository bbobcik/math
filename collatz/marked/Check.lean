import Marked

/-!
# The block estimate as an explicit sum over words

This file is a consumer of the theorem. It opens the word model and
reads the cumulative counts with List.take and List.count. A different
definition of history, a changed success probability or a shifted block
boundary would prevent check_target from following by these identities.

The examples at the end use short blocks to check the definitions.
They do not instantiate the asymptotic theorem at a smaller block size.
-/
set_option autoImplicit false
open Collatz.Marked MathFind.Bridge

open MathFind.Signed (words words_mem avg_words unitMass)

/-- Compare the upstream recursive success count with a literal
list count, independently of the trit and stopping definitions. -/
private theorem count_ones (w : Word) : ones w = w.count true := by
  induction w with
  | nil => rfl
  | cons b w ih => cases b <;> simp [ones,ih]

/-- The probability of an ordered word is a product over all bits.
There is no binomial factor until words of common weight are grouped. -/
private theorem product_measure (n : ℕ) (f : Word → ℝ) :
    avg n f = ∑ w ∈ words n,
      ((3/4:ℝ)^w.count false * (1/4:ℝ)^w.count true) * f w := by
  rw [avg_words]
  apply Finset.sum_congr rfl
  intro w hw
  -- Check a single word by removing its first bit. This checks
  -- the exponents on the success and failure weights separately.
  have weight (u : Word) : unitMass u.length (ones u) =
      (3/4:ℝ)^u.count false * (1/4:ℝ)^u.count true := by
    induction u with
    | nil => simp [unitMass, ones]
    | cons b u ih =>
      unfold unitMass at *
      cases b <;> simp only [ones,List.length_cons,List.count_cons] <;>
        simp <;> ring_nf at * <;> nlinarith
  exact congrArg (· * f w) ((words_mem.mp hw) ▸ weight w :
    unitMass n (ones w) = _)

/-- Expand the target as a sum over all length-t words. Entry i
records successes through i+1 complete blocks. The last increment
belongs to the block in which success j+1 first occurs. The constants
must still come before the root, trit, block and history test. -/
theorem check_target : let b := (2:ℕ)^60;
    ∃ K c : ℝ, 0 < K ∧ 0 < c ∧
    ∀ j h : ℕ, ∀ x : ℤ, ∀ Z : (Fin (h+1) → ℕ) → ℝ, (∀ v, |Z v| ≤ 1) →
      |∑ w ∈ words ((h+1)*b),
        ((3/4:ℝ)^w.count false * (1/4:ℝ)^w.count true) *
        (Z (fun i => (w.take ((i.val+1)*b)).count true) *
        (if (w.take (h*b)).count true ≤ j ∧ j < w.count true then
          density (j+1) x w - density j x w else 0))| ≤
      K * Real.exp (-c * (Real.log (4 + (j:ℝ) + (((h+1)*b:ℕ):ℝ)))^2) := by
  obtain ⟨K,c,hK,hc,hb⟩ := marked_estimate
  refine ⟨K,c,hK,hc,?_⟩
  intro j h x Z hz
  have bound := hb j h x Z hz
  -- Preserve the signed product within the sum. Taking its absolute
  -- value term by term would erase the cancellation being tested.
  rw [product_measure] at bound
  unfold history increment at bound
  simpa only [count_ones,errorBound] using bound

-- Moving the first success between blocks leaves the total unchanged.
example : ones [true,false] = ones [false,true] ∧
    history 1 1 [true,false] ≠ history 1 1 [false,true] := by
  refine ⟨rfl, fun he => ?_⟩
  have hh := congrFun he 0
  change 1 = 0 at hh
  contradiction

-- A hit on the block boundary belongs to the preceding block.
example : increment 1 0 1 (-1) [true,false] = 0 := by
  simp [increment, ones]
example : increment 1 0 1 1 [false,true] = 2 := by
  rw [increment_eq]
  norm_num [flag,score,ones,hit,numerator]
-- A first mismatch lowers the density from one to zero. At −1
-- the all-success path instead raises it from one to three to nine.
example : increment 1 0 0 0 [true] = -1 := by
  rw [increment_eq]
  norm_num [flag,score,ones,hit,numerator]
example : increment 1 0 0 (-1) [true] = 2 := by
  rw [increment_eq]
  norm_num [flag,score,ones,hit,numerator]
example : increment 1 1 1 (-1) [true,true] = 6 := by
  rw [increment_eq]
  norm_num [flag,score,ones,hit,numerator]

-- The histories contribute 0, 3/16 and −1/16 at totals 0, 1 and 2.
-- The two words of total one already cancel in part. Taking the
-- modulus after grouping therefore differs from doing it per word.
example : avg 2 (increment 2 0 0 1) = 1/8 ∧
    avg 2 (fun w => |increment 2 0 0 1 w|) = 5/8 := by
  norm_num [avg,increment_eq,flag,score,ones,hit,numerator]
example : avg 2 (fun w => (if history 2 0 w 0 = 2 then (-1:ℝ) else 1) *
    increment 2 0 0 1 w) = 1/4 := by
  norm_num [avg,history,increment_eq,flag,score,ones,hit,numerator]

-- Keep the exported types and the transitive assumptions visible
-- even when the caller uses this file without the full Profile audit.
#check Collatz.Marked.marked_estimate
#check Collatz.Marked.total_mass
#print axioms Collatz.Marked.marked_estimate
#print axioms Collatz.Marked.total_mass
#print axioms Collatz.Marked.increment_congr
#print axioms check_target
