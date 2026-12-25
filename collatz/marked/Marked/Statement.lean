import ResetVisible

/-!
The sampling space consists of all Boolean words, including those which
do not represent legal paths from x. In MathFind.Bridge.avg each false
bit has probability 3/4 and each true bit has probability 1/4.
-/
set_option autoImplicit false
noncomputable section
namespace Collatz.Marked
open MathFind.Bridge Finset Real

/-- The entry at index i is the cumulative number of successes through
block i+1. The last entry is the total, even for the one-block case h=0. -/
def history (d h : ℕ) (w : Word) : Fin (h+1) → ℕ :=
  fun i => ones (w.take ((i.val+1)*d))

/-- The upstream relation tests every multiple of the block length. Each
coordinate of the vector is one of those tests, including the final one. -/
theorem history_eq {d h : ℕ} {a b : Word} (hv : visible d ((h+1)*d) a b) :
    history d h a = history d h b := by
  funext i
  exact hv _ (Nat.mul_le_mul_right d (by omega : i.val+1 ≤ h+1)) (dvd_mul_left _ _)

/-- The finite ternary sum multiplied by 2 to the word length. At
zero-based position i, the exponent of 3 counts earlier successes only.
Clearing the denominator is valid at every precision since 2 is a unit. -/
def cleared (w : Word) : ℤ :=
  ∑ i ∈ range w.length, if w[i]? = some true then
    (3:ℤ)^(ones (w.take i)) * 2^(w.length - (i+1)) else 0

/-- Match the explicit position sum to the recursive upstream numerator. -/
theorem cleared_eq (w : Word) : cleared w = numerator w := by
  -- Peel off the first bit. If it is true it contributes 2 to the power of the
  -- tail length and shifts each later power of three up by one.
  induction w with
  | nil => simp [cleared,numerator]
  | cons b w ih =>
    unfold cleared at *
    rw [List.length_cons, sum_range_succ']
    cases b
    · simpa [ones,numerator] using ih
    · simp only [List.take_succ_cons, List.getElem?_cons_succ, Nat.succ_sub_succ_eq_sub,
        ones, pow_succ', mul_assoc, numerator]
      rw [← ih, mul_sum]
      simp [ones, mul_ite, add_comm]

/-- H_j is the density relative to uniform mass on all residues mod 3^j.
In particular H₀ = 1. -/
def density (j : ℕ) (x : ℤ) (w : Word) : ℝ :=
  if (3:ℤ)^j ∣ 2^w.length*x - cleared w then (3:ℝ)^j else 0

/-- The (j+1)-st success must occur strictly after h*d and no later
than the end of the word. Repeat counts across empty blocks are allowed. -/
def increment (d j h : ℕ) (x : ℤ) (w : Word) : ℝ :=
  if ones (w.take (h*d)) ≤ j ∧ j < ones w then
    density (j+1) x w - density j x w
  else 0

/-- The stopped signed difference uses exactly the two adjacent precisions. -/
theorem increment_eq (d j h : ℕ) (x : ℤ) (w : Word) :
    increment d j h x w = flag d j h x w := by
  unfold increment density flag score hit
  rw [cleared_eq]
  split_ifs <;> simp_all

/-- A root can be replaced by any representative at precision j+1.
This permits evaluating the same finite observable on ternary integers. -/
theorem increment_congr {x y : ℤ} {j : ℕ} (hxy : (3:ℤ)^(j+1) ∣ x-y)
    (d h : ℕ) (w : Word) : increment d j h x w = increment d j h y w := by
  -- Use the same divisibility statement twice, first at j and then at j+1. The
  -- factor 2^length does not require either root to be a unit.
  have eq (n : ℕ) (hn : n ≤ j+1) : density n x w = density n y w := by
    have hu := dvd_trans (pow_dvd_pow (3:ℤ) hn) hxy
    have hd : (3:ℤ)^n ∣ (2^w.length*x-cleared w) - (2^w.length*y-cleared w) := by
      rw [sub_sub_sub_cancel_right, ← mul_sub]
      exact dvd_mul_of_dvd_right hu _
    unfold density
    have he : (3:ℤ)^n ∣ 2^w.length*x-cleared w ↔ (3:ℤ)^n ∣ 2^w.length*y-cleared w :=
      ⟨fun h => by simpa using dvd_sub h hd, fun h => by simpa using dvd_add hd h⟩
    simp only [he]
  unfold increment
  rw [eq j (by omega),eq (j+1) le_rfl]

/-- The precise rate in the estimate, using the natural logarithm.
The additional 4 keeps the logarithm positive at the first trit. -/
def errorBound (d : ℕ) (K c : ℝ) (j h : ℕ) : ℝ :=
  K * exp (-c * (log (4 + (j:ℝ) + (((h+1)*d:ℕ):ℝ)))^2)

/-- The history and test are chosen after the constants. The absolute
value is outside the expectation, so cancellation within a history is kept. -/
def Estimate (d : ℕ) (K c : ℝ) : Prop :=
  ∀ j h : ℕ, ∀ x : ℤ, ∀ Z : (Fin (h+1) → ℕ) → ℝ, (∀ v, |Z v| ≤ 1) →
    |avg ((h+1)*d) (fun w => Z (history d h w) * increment d j h x w)| ≤
      errorBound d K c j h

end Collatz.Marked
