import Triples

/-!
# Reading the results as a client of the library

Expand the table and both constants here. In particular a single onset
must work for *all* larger widths. No external estimate or computational
hypothesis is supplied by this file. The two lower bounds apply even
when only the endpoint is compared with the start.
-/

open Filter Topology Collatz.Triples

-- Overlap, padding and the exclusion of the endpoint in Figure 1.
example : copies 15 4 = 2 ∧ copies 23 4 = 1 ∧ copies 35 4 = 0 ∧
    copies 7 12 = 1 ∧ cost (fun i => [15,23,35,53][i]?.getD 0) 4 3 = 3 := by decide

-- This uniform bound gives the lower limit for every growing width.
example {δ : ℝ} (h : 0 < δ) :
    ∃ M : ℕ, ∀ N K : ℕ, M ≤ N → M ≤ K → ∀ x, Segment x N →
      (25/3 - 12*(Real.log 3 / Real.log 2 - 1) - δ)*N ≤ cost x K N :=
  growing_lower (tests_of_graphs graphs_checked) h

example (K : ℕ → ℕ) (g : Tendsto K atTop atTop)
    (t : Tendsto (fun n => (K n : ℝ)/√(n : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun n => (minimum n (K n) : ℝ)/n) atTop
      (𝓝 (25/3 - 12*(Real.log 3 / Real.log 2 - 1))) :=
  narrow_limit K g t

-- A change to any entry, to the division by twelve or to the
-- quantifier order would break this check.
example : ∀ ε : ℝ, 0 < ε → ∃ M : ℕ, ∀ N K : ℕ, M ≤ N →
    (N : ℝ)^(1/2+ε) ≤ K → minimum N K =
      16*(N/12)+[0,0,0,3,5,9,12,13,13,14,16,16][N%12]?.getD 0 :=
  wide_exact

example {ε : ℝ} (h : 0 < ε) (K : ℕ → ℕ)
    (w : ∀ᶠ n : ℕ in atTop, (n : ℝ)^(1/2+ε) ≤ K n) :
    Tendsto (fun n => (minimum n (K n) : ℝ)/n) atTop (𝓝 (4/3 : ℝ)) :=
  wide_limit h K w

-- Eventual existence matters because threshold is defined for all n.
example {u : ℝ} (lo : 25/3 - 12*(Real.log 3 / Real.log 2 - 1) < u)
    (hi : u < 4/3) :
    (∀ᶠ n : ℕ in atTop, ∃ K, u ≤ (minimum n K : ℝ)/n) ∧
    Tendsto (fun n : ℕ => Real.log (threshold u n)/Real.log n) atTop (𝓝 (1/2 : ℝ)) :=
  threshold_exponent lo hi

-- The correction fails even when the final comparison is strict.
example {ε δ : ℝ} (h : 0 < ε) (d : 0 < δ) :
    ∃ M : ℕ, ∀ N K : ℕ, M ≤ N → (N : ℝ)^(1/2+ε) ≤ K →
      ∀ x, Segment x N → (4/3-δ)*N ≤ cost x K N :=
  endpoint_lower h d

example {r K : ℕ} (a : 85 ≤ r) (b : 24 ≤ K) :
    ∃ x, Segment x (12*r+4) ∧ x 0 < x (12*r+4) ∧
      cost x K (12*r+4) = 16*r ∧ target (12*r+4) = 16*r+5 :=
  endpoint_counterexample a b
