module

public import Hits.Conclusions
public import Hits.Joint

/-! # Theorems 1.1 and 1.2

In the two existence statements the lower bound on the start is
chosen after both the length and the width. The universal estimates
require only the endpoint comparison in Path.
-/

@[expose] public section
namespace Collatz.Hits
open Triples

/-- Theorem 1.1. The adjacent failures are length_cutoff and width_cutoff. -/
theorem minimum (N K : ℕ) (len : 19 ≤ N) (wide : 49 ≤ K) :
    IsLeast {f | ∃ x, Path x N ∧ count x K N = f} (target N) ∧
    ∀ M : ℕ, ∃ x, Excursion x N ∧ M < x 0 ∧ x 0 % 12 = 3 ∧ count x K N = target N :=
  ⟨least_of_tree Joint.checked N K len wide,
    fun M => attainment N K M (by omega) (by omega)⟩

/-- Theorem 1.2. The same cut works for every path at equality.
The witness in the second clause first falls at precisely this cut.
See deadline_table for the four disjoint alternatives. -/
theorem descent (N K : ℕ) (len : 500 ≤ N) (wide : 49 ≤ K) :
    (∀ x, Path x N → count x K N = target N →
      ∃ y s : ℕ → ℕ, (∀ i ≤ N, y i = x i) ∧ s 0 = 0 ∧ s N = clock N ∧
        (∀ i < N+deadline N, s i < s (i+1) ∧ y (i+1)%2 = 1 ∧
          3*y i+1 = 2^(s (i+1)-s i)*y (i+1)) ∧
        (∀ i ≤ N+deadline N, 1 < y i) ∧ y (N+deadline N) < x 0) ∧
    ∀ M : ℕ, Realizes N K M (deadline N) :=
  ⟨fun _ => descent_of_tree Joint.checked len wide,fun M => sharp N K M len (by omega)⟩

end Collatz.Hits
