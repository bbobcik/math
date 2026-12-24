module

public import Collatz.QuotientLaws
public import Collatz.DensityBounds
import Mathlib.Tactic.Linarith

/-! The finite mass and infinite density formulations use
identical constants. They imply the uniform tree bounds with constants
a/b and b/a. All three are propositions, and the theorem identifies
their truth values without asserting any of them. -/

@[expose] public section
noncomputable section
namespace Collatz.InverseTree
open StationaryWords MeasureTheory
open scoped ENNReal

/-- The probability specified by the quarter-gap cylinders has a
measurable density bounded above and bounded away from zero relative
to the uniform probability on ternary units. -/
def BoundedDensity : Prop :=
  ∃ a b : ℝ, 0 < a ∧ a ≤ b ∧ DensityBetween a b quarterMeasure uniformUnits

/-- On one canonical cell both measure comparisons are just the
corresponding real inequalities for its normalized mass. -/
theorem cell_bounds {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    {n z : ℕ} (hn : 1 ≤ n) (hz : z < 3^n) (hu : z%3 ≠ 0) :
    ((ENNReal.ofReal a • uniformUnits : Measure TernaryUnit) (cell n z) ≤
        quarterMeasure (cell n z) ∧
      quarterMeasure (cell n z) ≤
        (ENNReal.ofReal b • uniformUnits : Measure TernaryUnit) (cell n z)) ↔
      a ≤ residueDensity n z ∧ residueDensity n z ≤ b := by
  have pos := scale_pos n
  have low : 0 ≤ cylinderMass n z := (residue_bounds (stationary Quarter.member) n z).1
  rw [smul_apply,smul_apply,smul_eq_mul,smul_eq_mul,quarter_cell hz,
    uniform_cell hn hz hu,← ENNReal.ofReal_mul ha,← ENNReal.ofReal_mul hb,
    ENNReal.ofReal_le_ofReal_iff low,ENNReal.ofReal_le_ofReal_iff (by positivity),
    ← mul_div_assoc,← mul_div_assoc,mul_one,mul_one,div_le_iff₀ pos,le_div_iff₀ pos,
    mul_comm (cylinderMass n z)]
  rfl

/-- Cylinder comparisons extend to the full σ-algebra with no loss.
Conversely reduce any integer representative to its canonical residue
before testing its cylinder. -/
theorem density_iff_residues {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    DensityBetween a b quarterMeasure uniformUnits ↔
      ∀ n : ℕ, 1 ≤ n → BetweenUnits a b (residueDensity n) := by
  have hb := ha.trans_le hab
  have : IsFiniteMeasure (ENNReal.ofReal a • uniformUnits) :=
    Measure.smul_finite _ ENNReal.ofReal_ne_top
  have : IsFiniteMeasure (ENNReal.ofReal b • uniformUnits) :=
    Measure.smul_finite _ ENNReal.ofReal_ne_top
  rw [densityBetween_iff,measure_le_cells,measure_le_cells]
  constructor
  · rintro ⟨lo,hi⟩ n hn z hz
    let y := z%3^n
    have hy : y < 3^n := Nat.mod_lt _ (by positivity)
    have hu : y%3 ≠ 0 := by
      unfold y
      rwa [Nat.mod_mod_of_dvd _ (dvd_pow_self _ (by omega))]
    have e : y ≡ z [MOD 3^n] := by simp [Nat.ModEq,y]
    have eq : residueDensity n y = residueDensity n z :=
      congrArg (fun r => unitScale n * r) (mass_digits Quarter.law n e)
    rw [← eq]
    exact (cell_bounds ha.le hb.le hn hy hu).mp ⟨lo n hn y hy hu,hi n hn y hy hu⟩
  intro h
  constructor
  · exact fun n hn z hz hu => ((cell_bounds ha.le hb.le hn hz hu).mpr (h n hn z hu)).1
  exact fun n hn z hz hu => ((cell_bounds ha.le hb.le hn hz hu).mpr (h n hn z hu)).2

/-- The finite and infinite characterizations are equivalent. -/
theorem mass_iff_density : BoundedResidueMass ↔ BoundedDensity := by
  constructor
  · rintro ⟨a,b,ha,hab,h⟩
    refine ⟨a,b,ha,hab,(density_iff_residues ha hab).mpr ?_⟩
    rintro (_|n) hn z hz
    · omega
    rw [density_succ]
    exact h (n+1) hn z hz
  rintro ⟨a,b,ha,hab,h⟩
  refine ⟨a,b,ha,hab,?_⟩
  intro n hn z hz
  have e := (density_iff_residues ha hab).mp h n hn z hz
  cases n with
  | zero => omega
  | succ n => rwa [density_succ] at e

/-- Applegate–Lagarias C# is equivalent both to uniform two-sided mass
bounds at finite precision and to the infinite bounded-density criterion. -/
theorem sharp_equivalences :
    (ConjectureCSharp ↔ BoundedResidueMass) ∧ (BoundedResidueMass ↔ BoundedDensity) ∧
      (ConjectureCSharp ↔ BoundedDensity) :=
  ⟨sharp_iff_mass,mass_iff_density,sharp_iff_mass.trans mass_iff_density⟩

end Collatz.InverseTree
