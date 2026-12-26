module

public import Triples.Lock
public import Triples.Graph.Pos1
public import Triples.Graph.Pos5
public import Triples.Graph.Neg5
public import Triples.Graph.Pos7
public import Triples.Graph.Neg7
public import Triples.Graph.Pos23
public import Triples.Graph.Neg23

/-!
# The narrow-window limit (Theorem 1.1)

All seven graph checks are supplied here. The limiting argument
itself only uses the bounded-return consequence of these checks.
-/

@[expose] public section
noncomputable section
namespace Collatz.Triples
open Grid Filter Topology

/-- Assemble the separate finite verifications for all seven signed denominator grids.
-/
theorem graphs_checked : Graphs := by
  intro d
  cases d
  · exact ⟨_, pos1Verified⟩
  · exact ⟨_, pos5Verified⟩
  · exact ⟨_, neg5Verified⟩
  · exact ⟨_, pos7Verified⟩
  · exact ⟨_, neg7Verified⟩
  · exact ⟨_, pos23Verified⟩
  · exact ⟨_, neg23Verified⟩

/-- Growing width strictly below the square-root scale. -/
theorem narrow_limit (K : ℕ → ℕ) (grow : Tendsto K atTop atTop)
    (thin : Tendsto (fun n => (K n : ℝ)/√(n : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun n => mean n (K n)) atTop (𝓝 lowerMean) :=
  narrow_of_tests (tests_of_graphs graphs_checked) K grow thin

end Collatz.Triples
