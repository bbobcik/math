module

public import Collatz.GeometricWords
public import Collatz.InverseTree
public import Collatz.TernaryUnit

/-! Compare Conjecture C′ with the quarter-law masses on finite
ternary cylinders. Both clocks start at zero. Precision zero has one
class, while positive precision n has 2·3^(n−1) unit classes.
No existence of uniform constants is assumed or asserted. -/

@[expose] public section
noncomputable section
namespace Collatz.InverseTree
open StationaryWords

/-- Pruned counts divided by their arithmetic growth factor. -/
def normalized (k z : ℕ) : ℝ := (3/4:ℝ)^k * leaves k z

/-- Probability of the residue of the independent geometric inverse
series. The existing digit map uses exactly the n required gaps. -/
def cylinderMass (n z : ℕ) : ℝ := digitLaw Quarter.law n (z : ZMod (3^n))

/-- Density against the uniform unit law at every positive precision.
The value 2/3 at precision zero is the average of the zero extension
over *all* residues and simplifies the one-trit transfer identity. -/
def residueDensity (n z : ℕ) : ℝ := (2/3:ℝ)*3^n * cylinderMass n z

/-- Two-sided comparison at one level of one of the two clocks. -/
def BetweenUnits (a b : ℝ) (f : ℕ → ℝ) : Prop :=
  ∀ z : ℕ, z%3 ≠ 0 → a ≤ f z ∧ f z ≤ b

/-- The uniform multiplicative strengthening of Conjecture C.
The depth-zero value one automatically lies between the constants. -/
def ConjectureCSharp : Prop :=
  ∃ c C : ℝ, 0 < c ∧ c ≤ C ∧ ∀ k : ℕ, BetweenUnits c C (normalized k)

/-- The proposed constants are common to all nontrivial precisions
and all unit residues. -/
def BoundedResidueMass : Prop :=
  ∃ a b : ℝ, 0 < a ∧ a ≤ b ∧ ∀ n : ℕ, 1 ≤ n → ∀ z : ℕ, z%3 ≠ 0 →
    a ≤ 2*(3:ℝ)^(n-1)*cylinderMass n z ∧ 2*(3:ℝ)^(n-1)*cylinderMass n z ≤ b

/-- At one finite depth k, bounds at k+1 trits alone suffice. -/
def FiniteDensityTest : Prop :=
  ∀ k : ℕ, ∀ a b : ℝ, 0 < a → a ≤ b →
    (∀ z : ℕ, z%3 ≠ 0 → a ≤ 2*(3:ℝ)^k*cylinderMass (k+1) z ∧
      2*(3:ℝ)^k*cylinderMass (k+1) z ≤ b) →
    BetweenUnits (a/b) (b/a) (normalized k)

/-- At positive precision this is exactly the number of unit classes
times the mass of one class. -/
theorem density_succ (n z : ℕ) :
    residueDensity (n+1) z = 2*(3:ℝ)^n*cylinderMass (n+1) z := by
  unfold residueDensity
  rw [pow_succ]
  ring

end Collatz.InverseTree
