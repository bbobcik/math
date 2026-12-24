module

public import Collatz.DigitSums
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A transfer identity for periodic vectors extended by zero off
the units. The even term permutes residues. The odd term is supported
on bottom trit two and reads one fewer input digit, so its sum over
one higher precision is a single copy of the input sum. -/

@[expose] public section
noncomputable section
namespace Collatz.InverseTree
open Finset

/-- Pull a vector back along the odd inverse where division is exact.
A child divisible by three is handled by the zero extension of f. -/
def oddPull (f : ℕ → ℝ) (z : ℕ) := if z%3 = 2 then f (oddParent z) else 0

/-- One complete block of three inputs has just one nonzero candidate. -/
theorem oddPull_three (f : ℕ → ℝ) (i : ℕ) : oddPull f (3*i+2) = f (2*i+1) := by
  rw [oddPull,ite_eq_left (by omega),show oddParent (3*i+2) = 2*i+1 by unfold oddParent; omega]

/-- Enumerate each relevant odd inverse once, including the last input. -/
theorem sum_oddPull (f : ℕ → ℝ) (n : ℕ) :
    ∑ i ∈ range (3*n), oddPull f i = ∑ i ∈ range n, f (2*i+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ,sum_range_succ,sum_range_succ,sum_range_succ,ih,sum_range_succ]
    rw [oddPull_three,oddPull,ite_eq_right (by omega),oddPull,ite_eq_right (by omega)]
    ring

variable {k : ℕ} {f : ℕ → ℝ}

/-- The odd term uses just one extra digit even on nonunits. -/
theorem OnDigits.pull (h : OnDigits k f) : OnDigits (k+1) (oddPull f) := by
  intro x y he
  rw [pow_succ'] at he
  have e : x%3 = y%3 := he.of_mul_right _
  unfold oddPull
  by_cases hx : x%3 = 2
  · have hy := e.symm.trans hx
    rw [ite_eq_left hx,ite_eq_left hy,h (parent_congr he hx hy)]
  simp [hx,← e]

/-- At the endpoint the doubled value plus three odd contributions
has exactly twice the mass of f on a full set of representatives. -/
theorem OnDigits.balance (h : OnDigits k f) :
    ∑ z ∈ range (3^(k+1)), (f (2*z) + 3*oddPull f z) =
      ∑ z ∈ range (3^(k+1)), 2*f z := by
  have even := (h.raise (Nat.le_succ k)).affine_sum 0
  simp only [Nat.add_zero] at even
  rw [sum_add_distrib,even,← mul_sum,← mul_sum,h.triple_sum]
  rw [pow_succ',sum_oddPull,h.affine_sum 1]
  ring

/-- The pointwise inequalities must be equalities on the whole
period, hence on every representative. -/
theorem OnDigits.tight (h : OnDigits k f)
    (le : ∀ z, 2*f z ≤ f (2*z) + 3*oddPull f z) :
    ∀ z, 2*f z = f (2*z) + 3*oddPull f z := by
  have eq := (sum_eq_sum_iff_of_le (s := range (3^(k+1))) (fun z _ => le z)).mp h.balance.symm
  intro z
  have mod : z%3^(k+1) ≡ z [MOD 3^(k+1)] := by simp [Nat.ModEq]
  have e := eq (z%3^(k+1)) (mem_range.mpr (Nat.mod_lt _ (by positivity)))
  have g := h.raise (Nat.le_succ k)
  rwa [g mod,g (mod.mul_left 2),h.pull mod] at e

/-- A finite-period equality makes its own odd pullback periodic at
the same precision. Comparing two inputs separated by 3^(k+1) then
identifies values two steps apart in every three-element lift fiber. -/
theorem OnDigits.descend (h : OnDigits (k+1) f)
    (eq : ∀ z, 2*f z = f (2*z) + 3*oddPull f z) : OnDigits k f := by
  have pull : OnDigits (k+1) (oddPull f) := by
    intro x y he
    have a := eq x
    rw [h he,h (he.mul_left 2)] at a
    linarith [eq y]
  have step (y : ℕ) : f (y+2*3^k) = f y := by
    -- Every class modulo the odd modulus is represented by 2t+1.
    obtain ⟨t,ht⟩ := reach_affine (k+1) y
    rw [← h (ht.add_right (2*3^k)),← h ht,
      show 2*t+1+2*3^k = 2*(t+3^k)+1 by ring,← oddPull_three f (t+3^k),← oddPull_three f t]
    rw [show 3*(t+3^k)+2 = (3*t+2)+1*3^(k+1) by rw [pow_succ]; ring]
    exact pull.shift _ _
  have per : Function.Periodic f (3^k) := by
    intro y
    rw [← step (y+3^k),show y+3^k+2*3^k = y+1*3^(k+1) by rw [pow_succ]; ring]
    exact h.shift _ _
  intro x y he
  exact (per.map_mod_nat x).symm.trans ((congrArg f he).trans (per.map_mod_nat y))

/-- Descent to precision zero forces the vector to be constant. -/
theorem OnDigits.constant_of_balance (h : OnDigits k f)
    (le : ∀ z, 2*f z ≤ f (2*z) + 3*oddPull f z) (x y : ℕ) : f x = f y := by
  induction k with
  | zero => exact h (by simp [Nat.ModEq,Nat.mod_one])
  | succ k ih => exact ih (h.descend (h.tight le))

end Collatz.InverseTree
