module

public import Collatz.SharpRoots
public import Collatz.CellIntegral

/-! The ordinary pruned tree has uniform leaf weights.
The reference measure is uniform on the inverse limit of ternary
units. A full-measure conclusion does not identify a single integer
root. Every tick includes one halving. -/

@[expose] public section
noncomputable section
namespace Collatz.InverseTree
open MeasureTheory Filter Real
open scoped ENNReal

/-- A real-valued density of the probability of the quarter-gap series,
specified by equality of measures on the entire generated σ-algebra. -/
def QuarterProfile (f : TernaryUnit → ℝ) : Prop :=
  Measurable f ∧ Integrable f uniformUnits ∧ (∀ᵐ x ∂uniformUnits, 0 ≤ f x) ∧
    quarterMeasure = uniformUnits.withDensity (fun x => ENNReal.ofReal (f x))

/-- Quantitative convergence in mean of normalized counts, with one
constant for all sufficiently large depths and no averaging over k. -/
def DepthMean (f : TernaryUnit → ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ k : ℕ in atTop,
    (∫ x, |treeProfile k x - f x| ∂uniformUnits) ≤ C * (k:ℝ)^(-(1/189:ℝ))

/-- The asserted rate at almost every fixed root. Here both the constant
and the threshold may depend on the entire ternary unit. -/
def DepthAlmost (f : TernaryUnit → ℝ) : Prop :=
  ∀ᵐ x ∂uniformUnits, 0 < f x ∧ ∃ C : ℝ, 0 < C ∧ ∀ᶠ k : ℕ in atTop,
    |treeProfile k x - f x| ≤ C * (k:ℝ)^(-(1/189:ℝ)) * (log (2+k))^2

/-- The binomial reference distribution for k ticks, extended by
zero for m > k by the convention on the binomial coefficient. -/
def binomialQuarter (k m : ℕ) : ℝ :=
  (k.choose m:ℝ) * (1/4:ℝ)^m * (3/4:ℝ)^(k-m)

-- Marked counts retain the total number of odd ticks in addition to
-- the endpoint. The binomial coefficient is positive on the range m ≤ k.
/-- Normalized density of the layer with exactly m odd inverse steps. -/
def markedProfile (k m : ℕ) (x : TernaryUnit) : ℝ :=
  (3:ℝ)^m * gaps k m (x.val (k+1)) / k.choose m

/-- The binomially weighted mean error of the separate marked layers.
The rate 1/191 lies below (κ−1)/(2κ) at κ = 1.0106. -/
def MarkedMean (f : TernaryUnit → ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ k : ℕ in atTop,
    (∑ m ∈ Finset.range (k+1), binomialQuarter k m *
      ∫ x, |markedProfile k m x - f x| ∂uniformUnits) ≤ C * (k:ℝ)^(-(1/191:ℝ))

/-- Total sum distance, with no factor 1/2, between the empirical
distribution of odd counts and the binomial law. -/
def oddDistance (k : ℕ) (x : TernaryUnit) : ℝ :=
  ∑ m ∈ Finset.range (k+1),
    |(gaps k m (x.val (k+1)):ℝ) / leaves k (x.val (k+1)) - binomialQuarter k m|

/-- Binomial approximation along every sufficiently large depth for
almost every fixed root. -/
def BinomialAlmost : Prop :=
  ∀ᵐ x ∂uniformUnits, ∃ C : ℝ, 0 < C ∧ ∀ᶠ k : ℕ in atTop,
    oddDistance k x ≤ C * (k:ℝ)^(-(1/191:ℝ)) * (log (2+k))^6

end Collatz.InverseTree
