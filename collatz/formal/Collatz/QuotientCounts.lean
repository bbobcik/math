module

public import Collatz.CylinderStep
public import Collatz.TritAverage
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Evolve the initially uniform unit distribution for k ticks, keeping
exactly n trits. The zero extension at multiples of three lets a single
recursion handle every precision, including the coarsest one. The
arithmetic mean over three lifts commutes with evolution. -/

@[expose] public section
noncomputable section
namespace Collatz.InverseTree

/-- At time zero all units have density one. The precision zero average
over all classes is always two thirds. -/
def quotient : ℕ → ℕ → ℕ → ℝ
  | _, 0, _ => 2/3
  | 0, _+1, z => if z%3 = 0 then 0 else 1
  | k+1, n+1, z => 3/4 * (quotient k (n+1) (2*z) + oddPull (quotient k n) z)

/-- The finite vector depends only on the indicated residue. -/
theorem quotient_digits (k n : ℕ) : OnDigits n (quotient k n) := by
  induction k generalizing n with
  | zero =>
    intro x y he
    cases n with
    | zero => rfl
    | succ n =>
      have e : x%3 = y%3 := he.of_dvd (dvd_pow_self _ (by omega))
      simp [quotient,e]
  | succ k ih =>
    intro x y he
    cases n with
    | zero => rfl
    | succ n =>
      rw [quotient,quotient,ih (n+1) (he.mul_left 2),(ih n).pull he]

/-- At positive precision all probability stays on the units. -/
theorem quotient_nonunit (k n z : ℕ) (hz : z%3 = 0) : quotient k (n+1) z = 0 := by
  induction k generalizing z with
  | zero => simp [quotient,hz]
  | succ k ih => simp [quotient,ih _ (by omega : (2*z)%3 = 0),oddPull,hz]

/-- At the first tick of the recursion the two alternatives share a
coefficient. The mean over the three lifts is linear. -/
theorem down_step (k n z : ℕ) :
    down n (quotient (k+1) (n+1)) z =
      3/4 * (down n (quotient k (n+1)) (2*z) + down n (oddPull (quotient k n)) z) := by
  rw [← down_double (quotient_digits k (n+1)) z]
  simp only [down,quotient]
  ring

/-- Projecting the distribution for k ticks to one fewer digit gives
exactly the vector constructed at the coarser precision. -/
theorem quotient_down (k n z : ℕ) :
    down n (quotient k (n+1)) z = quotient k n z := by
  induction k generalizing n z with
  | zero =>
    cases n with
    | zero =>
      rcases (show z%3=0 ∨ z%3=1 ∨ z%3=2 by omega) with hz|hz|hz <;>
        simp only [down,quotient,pow_zero] <;> split_ifs <;> first | omega | norm_num
    | succ n =>
      have dv : 3 ∣ 3^(n+1) := dvd_pow_self _ (by omega)
      have a : (z+3^(n+1))%3 = z%3 := by omega
      have b : (z+2*3^(n+1))%3 = z%3 := by omega
      simp only [down,quotient,a,b]
      ring
  | succ k ih =>
    rw [down_step,ih]
    cases n with
    | zero =>
      rw [down_pull_zero (quotient_digits _ _)]
      norm_num [quotient]
    | succ n =>
      rw [down_pull (quotient_digits _ _),show down n (quotient k (n+1)) =
        quotient k n from funext (ih n),quotient]

/-- As soon as one trit is available at the child, the zero extension
implements exactly the pruning rule used in the tree. -/
theorem pull_legal {f : ℕ → ℝ} (zero : ∀ y, y%3 = 0 → f y = 0) (z : ℕ) :
    oddPull f z = if legal z then f (oddParent z) else 0 := by
  by_cases h : oddParent z % 3 = 0
  · simp [legal,oddPull,h,zero _ h]
  simp [legal,oddPull,h]

/-- At precision at least k+1 there is no averaging left in the tree
through tick k. One extra digit checks the last unit condition. -/
theorem quotient_exact {k n : ℕ} (size : k+1 ≤ n) (z : ℕ) (hz : z%3 ≠ 0) :
    quotient k n z = normalized k z := by
  induction k generalizing n z with
  | zero =>
    cases n with
    | zero => omega
    | succ n => simp [quotient,normalized,leaves,hz]
  | succ k ih =>
    obtain ⟨i,rfl⟩ : ∃ i, n = i+2 := ⟨n-2,by omega⟩
    rw [quotient,pull_legal (quotient_nonunit k i),ih (by omega) _ (by omega)]
    by_cases h : legal z
    · rw [ite_eq_left h,ih (by omega) _ h.2]
      simp only [normalized,leaves,h,↓reduceIte,Nat.cast_add,pow_succ]
      ring
    simp only [normalized,leaves,h,↓reduceIte,add_zero,pow_succ]
    ring

/-- Two-sided bounds at a fine precision propagate to all coarser
positive precisions simply by averaging. -/
theorem down_between {n : ℕ} {a b : ℝ} {f : ℕ → ℝ} (hn : 1 ≤ n)
    (bounds : BetweenUnits a b f) : BetweenUnits a b (down n f) := by
  intro z hz
  have dv : 3 ∣ 3^n := dvd_pow_self _ (by omega)
  have x := bounds z hz
  have y := bounds (z+3^n) (by omega)
  have t := bounds (z+2*3^n) (by omega)
  unfold down
  constructor <;> linarith

/-- Project any one depth to a coarser residue partition. -/
theorem quotient_between {k : ℕ} {a b : ℝ} (h : BetweenUnits a b (normalized k))
    (n : ℕ) (hn : 1 ≤ n) : BetweenUnits a b (quotient k n) := by
  suffices ∀ d : ℕ, ∀ i ≥ 1, k+1 ≤ i+d → BetweenUnits a b (quotient k i) from
    this k n hn (by omega)
  intro d
  induction d with
  | zero =>
    intro i _ hi z hz
    rw [quotient_exact (by omega) z hz]
    exact h z hz
  | succ d ih =>
    intro i hi size
    rw [← show down i (quotient k (i+1)) = quotient k i from funext (quotient_down k i)]
    exact down_between hi (ih (i+1) (by omega) (by omega))

end Collatz.InverseTree
