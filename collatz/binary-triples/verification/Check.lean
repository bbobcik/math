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

-- Truncating a template preserves upper bounds at every width.
-- Width 24 suffices for equality with the full table charge
-- in the lifting theorem. In particular the switch loss uses K itself.
example (N K : ℕ) (h : 0 < N) :
    ∃ x, Excursion x N ∧ x 0%12 = 3 ∧
      (cost x K N : ℝ) ≤ lowerMean*N + (K : ℝ)^2 + 9 :=
  switch_lift N K h

example (N K : ℕ) (h : 0 < N) : minimum N K ≤ target N :=
  table_upper N K h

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

-- Section 4.1 only needs room above the source. Diagram.vertical uses
-- room above both rows, which the witness rectangle always provides.
-- Cancel the source power of two first. The remainder of x i is at most
-- the divisor minus one, so even after adding one the carry is below 3.
example {x s : ℕ → ℕ} {T i b : ℕ} (p : Diagram x s T)
    (time : i < T) (room : s i < b) :
    Sieve.Edge 3 (cell (aligned x s i) b) (cell (aligned x s (i+1)) b) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le room.le
  unfold cell
  rw [p.step i time, aligned, pow_add,
    show 3*(2^s i*x i)+2^s i = 2^s i*(3*x i+1) by ring,
    Nat.mul_div_mul_left _ _ (by positivity), Nat.mul_div_mul_left _ _ (by positivity)]
  let d := 2^k
  have pos : 0 < d := by unfold d; positivity
  have low := Nat.div_mul_le_self (x i) d
  have high := (Nat.div_lt_iff_lt_mul pos).mp (Nat.lt_succ_self (x i/d))
  rw [Nat.succ_mul] at high
  have a : 3*(x i/d) ≤ (3*x i+1)/d := by
    rw [Nat.le_div_iff_mul_le pos, Nat.mul_assoc]
    omega
  have b : (3*x i+1)/d < 3*(x i/d)+3 := by
    rw [Nat.div_lt_iff_lt_mul pos, Nat.add_mul, Nat.mul_assoc]
    omega
  change Sieve.Edge 3 (x i/d%1024) ((3*x i+1)/d%1024)
  exact ⟨by omega, (3*x i+1)/d-3*(x i/d), by omega, by omega⟩
