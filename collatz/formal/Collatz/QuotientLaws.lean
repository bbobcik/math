module

public import Collatz.TernaryProbability
public import Collatz.FiniteDensity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! The two laws in C#. The uniform unit law and each of its k-tick
evolutions use the finite transfer vectors. The stationary law is
specified directly by the geometric gap cylinders of parameter 1/4. -/

@[expose] public section
noncomputable section
namespace Collatz.InverseTree
open StationaryWords MeasureTheory
open scoped ENNReal

/-- At every positive trit depth this is the number of unit classes.
The value at zero is the convention for the zero extension. -/
def unitScale (n : ℕ) : ℝ := 2/3*(3:ℝ)^n

/-- Division by the number of unit classes is always legitimate. -/
theorem scale_pos (n : ℕ) : 0 < unitScale n := by unfold unitScale; positivity

/-- Each unit class has three unit lifts once the first trit is known. -/
theorem scale_succ (n : ℕ) : unitScale (n+1) = 2*(3:ℝ)^n := by
  rw [unitScale,pow_succ]
  ring

/-- Averaging densities is equivalent to adding the masses of children. -/
theorem split_of_down {n : ℕ} {f g : ℕ → ℝ} (z : ℕ) (h : down n f z = g z) :
    f z / unitScale (n+1) + f (z+3^n) / unitScale (n+1) +
      f (z+2*3^n) / unitScale (n+1) = g z / unitScale n := by
  have scale : unitScale (n+1) = 3 * unitScale n := by unfold unitScale; rw [pow_succ]; ring
  rw [scale,← h,down]
  ring

/-- All evolved densities remain nonnegative, including on nonunits. -/
theorem quotient_nonneg (k n z : ℕ) : 0 ≤ quotient k n z := by
  induction k generalizing n z with
  | zero =>
    cases n with
    | zero => norm_num [quotient]
    | succ n => rw [quotient]; split <;> norm_num
  | succ k ih =>
    cases n with
    | zero => norm_num [quotient]
    | succ n =>
      rw [quotient]
      apply mul_nonneg (by norm_num)
      apply add_nonneg (ih _ _)
      unfold oddPull
      split
      · exact ih _ _
      exact le_rfl

/-- The finite-dimensional laws of the tree evolution, for every k ≥ 0. -/
def treeMass (k : ℕ) : TernaryMass where
  mass n z := quotient k n z / unitScale n
  start := by norm_num [quotient,unitScale]
  nonneg n z _ := div_nonneg (quotient_nonneg _ _ _) (scale_pos _).le
  nonunit n z _ h := by rw [quotient_nonunit _ _ _ h,zero_div]
  split n z _ := split_of_down z (quotient_down k n z)

/-- The normalized density divided by the unit scale recovers the raw mass. -/
theorem unscale (n z : ℕ) : residueDensity n z / unitScale n = cylinderMass n z :=
  mul_div_cancel_left₀ _ (scale_pos n).ne'

/-- The infinite law is determined by the low n trits of the independent
quarter-gap series. The averaging identity verifies consistency. -/
def stationaryMass : TernaryMass where
  mass := cylinderMass
  start := residue_zero (stationary Quarter.member) 0
  nonneg n z _ := (residue_bounds (stationary Quarter.member) n z).1
  nonunit n z _ h := residue_nonunit Quarter.law n z h
  split n z _ := by
    simpa only [unscale] using split_of_down z (density_down n z)

/-- The reference probability on all ternary units. -/
def uniformUnits : Measure TernaryUnit := (treeMass 0).probability

/-- The limiting probability with the cylinder law of the inverse series. -/
def quarterMeasure : Measure TernaryUnit := stationaryMass.probability

instance : IsProbabilityMeasure uniformUnits := by unfold uniformUnits; infer_instance

instance : IsProbabilityMeasure quarterMeasure := by unfold quarterMeasure; infer_instance

/-- A unit cell has equal reference probability at every fixed precision. -/
theorem uniform_cell {n z : ℕ} (hn : 1 ≤ n) (hz : z < 3^n) (hu : z%3 ≠ 0) :
    uniformUnits (cell n z) = ENNReal.ofReal (1 / unitScale n) := by
  rw [uniformUnits,TernaryMass.probability_cell _ _ _ hz]
  cases n with
  | zero => omega
  | succ n => simp [treeMass,quotient,hu]

/-- Every stationary cylinder is the distribution of the corresponding
finite arithmetic expression in the first n gaps. -/
theorem quarter_cell {n z : ℕ} (hz : z < 3^n) :
    quarterMeasure (cell n z) = ENNReal.ofReal (cylinderMass n z) :=
  stationaryMass.probability_cell _ _ hz

/-- Verify the bottom trit distribution. The law is already nonuniform
on this smallest nontrivial partition. -/
theorem first_masses : cylinderMass 1 1 = 3/7 ∧ cylinderMass 1 2 = 4/7 := by
  have e := density_step 0 1
  have f := density_step 0 2
  have eq : cylinderMass 1 4 = cylinderMass 1 1 := mass_digits Quarter.law 1 (by decide)
  norm_num [oddPull,density_zero,density_succ,eq] at e f
  constructor <;> linarith

end Collatz.InverseTree
