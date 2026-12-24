module

public import Collatz.ParityPaths
public import Collatz.Overlap
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! A path is read in inverse order starting at the specified
root. The event below is a union over all long intervals of a *single*
path. Counting each bad path once gives the probability that some
interval has atypical overlap frequency. -/

@[expose] public section
noncomputable section
namespace Collatz.InverseTree
open Finset Filter Real
open scoped Classical

/-- Bernoulli cylinder probability. In applications the odd proportion p
is one quarter, or w/(3+w) when odd branches carry weight w. -/
def patternProb (p : ℝ) (u : List Bool) :=
  p ^ (u.count true) * (1-p) ^ (u.length - u.count true)

/-- The last complete occurrence is allowed. A text too short for the
pattern has no possible starts and its frequency is set to zero.
For positive interval proportion this case eventually disappears. -/
def frequency (u b : List Bool) : ℝ :=
  (hits u b : ℝ) / ↑(b.length + 1 - u.length)

/-- Some half-open interval [i,i+n) in the k ticks has length at least
δk and gives a strict error above ε. Both integer bounds are explicit. -/
def badInterval (u : List Bool) (p ε δ : ℝ) (k : ℕ) (b : List Bool) : Prop :=
  ∃ i n : ℕ, i+n ≤ k ∧ δ*k ≤ n ∧
    ε < |frequency u ((b.drop i).take n) - patternProb p u|

/-- Exceptional leaves of a specified root and depth, with no multiplicity
for either the number or the placement of offending intervals. -/
def exceptions (u : List Bool) (p ε δ : ℝ) (k z : ℕ) :=
  (paths k z).filter (badInterval u p ε δ k)

/-- Uniform leaf sampling, with one decay rate and one threshold for all
positive roots prime to three, including roots moving with k. -/
def PatternConcentration : Prop :=
  ∀ u : List Bool, 0 < u.length → ∀ ε δ : ℝ, 0 < ε → 0 < δ →
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ k : ℕ in atTop, ∀ z : ℕ, z%3 ≠ 0 →
      ((exceptions u (1/4) ε δ k z).card : ℝ) / (leaves k z : ℝ) ≤ exp (-c*k)

/-- In the weighted experiment the probability of one path is proportional
to w raised to its number of odd ticks. The denominator sums these weights. -/
def WeightedPatterns (w : ℝ) : Prop :=
  ∀ u : List Bool, 0 < u.length → ∀ ε δ : ℝ, 0 < ε → 0 < δ →
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ k : ℕ in atTop, ∀ z : ℕ, z%3 ≠ 0 →
      (∑ b ∈ exceptions u (w/(3+w)) ε δ k z, w ^ (b.count true)) /
        weighted w k z ≤ exp (-c*k)

-- Two of the three possible starts match, including the overlapping one.
example : frequency [true,true] [true,true,true,false] = 2/3 := by
  norm_num [frequency,hits,List.cons_prefix_cons]

end Collatz.InverseTree
