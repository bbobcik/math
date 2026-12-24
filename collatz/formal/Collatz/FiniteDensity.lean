module

public import Collatz.QuotientLimit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The finite density criterion. At depth k it suffices to check a
single partition with k+1 trits. The converse follows by projecting
arbitrarily deep counts and taking a limit at fixed precision. -/

@[expose] public section
noncomputable section
namespace Collatz.InverseTree
open StationaryWords

/-- At each positive precision the stationary density stays between
a and b times the k-step evolution of the initial uniform density.
The precision can drop by one whenever an odd tick is taken. -/
theorem density_sandwich {a b : ℝ} {k n : ℕ} (size : k+1 ≤ n)
    (bounds : BetweenUnits a b (residueDensity n)) (z : ℕ) :
    a * quotient k n z ≤ residueDensity n z ∧ residueDensity n z ≤ b * quotient k n z := by
  induction k generalizing n z with
  | zero =>
    cases n with
    | zero => omega
    | succ n =>
      by_cases hz : z%3 = 0
      · simp [quotient,hz,density_nonunit n z hz]
      simpa [quotient,hz] using bounds z hz
  | succ k ih =>
    obtain ⟨i,rfl⟩ : ∃ i, n = i+2 := ⟨n-2,by omega⟩
    have low : BetweenUnits a b (residueDensity (i+1)) := by
      rw [← show down (i+1) (residueDensity (i+2)) = residueDensity (i+1) from
        funext (density_down (i+1))]
      exact down_between (by omega) bounds
    have even := ih (by omega) bounds (2*z)
    have odd := ih (by omega) low (oddParent z)
    rw [quotient,density_step]
    unfold oddPull
    split <;> constructor <;> linarith

/-- Uniform two-sided bounds at precision k+1 control the depth-k tree
with constants a/b and b/a. This includes depth zero. -/
theorem finite_density_test : FiniteDensityTest := by
  intro k a b pos le h z hz
  have bounds : BetweenUnits a b (residueDensity (k+1)) := by
    intro y hy
    rw [density_succ]
    exact h y hy
  have e := density_sandwich (k := k) le_rfl bounds z
  rw [quotient_exact le_rfl z hz] at e
  constructor
  · rw [div_le_iff₀ (pos.trans_le le)]
    linarith [bounds z hz]
  rw [le_div_iff₀ pos]
  linarith [bounds z hz]

/-- Passing from uniform count bounds to cylinder bounds keeps the
constants exactly, including their common normalization. -/
theorem mass_of_counts {a b : ℝ} (h : ∀ k, BetweenUnits a b (normalized k))
    (n : ℕ) (hn : 1 ≤ n) (z : ℕ) (hz : z%3 ≠ 0) :
    a ≤ 2*(3:ℝ)^(n-1)*cylinderMass n z ∧ 2*(3:ℝ)^(n-1)*cylinderMass n z ≤ b := by
  have e := density_of_counts h n hn z hz
  cases n with
  | zero => omega
  | succ n => rwa [density_succ] at e

/-- Conjecture C′ is equivalent to two-sided control of all the
normalized finite cylinder masses. Existence of either pair of
constants remains a separate question. -/
theorem sharp_iff_mass : ConjectureCSharp ↔ BoundedResidueMass := by
  constructor
  · rintro ⟨a,b,pos,le,h⟩
    exact ⟨a,b,pos,le,mass_of_counts h⟩
  rintro ⟨a,b,pos,le,h⟩
  have hb := pos.trans_le le
  have cmp : a/b ≤ b/a :=
    (div_le_one_of_le₀ le hb.le).trans (one_le_div pos |>.mpr le)
  exact ⟨a/b,b/a,div_pos pos hb,cmp,fun k =>
    finite_density_test k a b pos le (h (k+1) (by omega))⟩

end Collatz.InverseTree
