module

public import Collatz.TernaryUnit
public import Mathlib.Basic.Real.Basic

/-! A probability specification for an infinite ternary unit. Each node
splits among three possible next digits. Normalization is imposed only
at the root of the tree and zero is excluded as the bottom trit. -/

@[expose] public section
noncomputable section
namespace Collatz.InverseTree

/-- At precision n only arguments z < 3^n index different cells.
All weights outside that range are unused by the construction. -/
structure TernaryMass where
  mass : ℕ → ℕ → ℝ
  start : mass 0 0 = 1
  nonneg (n z : ℕ) (hz : z < 3^n) : 0 ≤ mass n z
  nonunit (n z : ℕ) (hz : z < 3^(n+1)) (h : z%3 = 0) : mass (n+1) z = 0
  split (n z : ℕ) (hz : z < 3^n) :
    mass (n+1) z + mass (n+1) (z+3^n) + mass (n+1) (z+2*3^n) = mass n z

/-- A cylinder of the inverse limit. This definition uses a canonical
representative, so noncanonical arguments define the empty set. -/
def cell (n z : ℕ) := {x : TernaryUnit | x.val n = z}

end Collatz.InverseTree
