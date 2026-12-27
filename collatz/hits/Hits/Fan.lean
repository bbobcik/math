module

public import Hits.JoinTest

@[expose] public section
namespace Collatz.Hits.Joint

theorem fan {w : List ℕ} {x h k : ℕ} (a : refinement w x (h+1) k = true)
    (b : refinement w (x+2^h) (h+1) k = true) : refinement w x h (k+1) = true := by
  rw [refinement,a,b]
  simp

theorem refined {w : List ℕ} {r : ℕ} (a : refinement w 1 1 25 = true) :
    joinsOK w r = true := by simp [joinsOK,a]

end Collatz.Hits.Joint
