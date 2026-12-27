module

public import Hits.Paths

/-! # Bounding a small orbit by descent to a previously checked start -/

@[expose] public section
namespace Collatz.Hits
open Triples

/-- Single divisions make this test independent of a valuation routine. -/
def dropTest (b M : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | k+1, x =>
    if x < b then true
    else if x%2 = 0 then dropTest b M k (x/2)
    else decide (x ≤ M) && dropTest b M k ((3*x+1)/2)

def peaks (M : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | k+1, i => dropTest (2*i+3) M 400 (2*i+3) && peaks M k (i+1)

def blocks (M : ℕ) : ℕ → Bool
  | 0 => true
  | k+1 => peaks M 1024 (k*1024) && blocks M k

set_option maxHeartbeats 8000000 in
theorem peak7 : peaks 2717873 3499 0 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
theorem peak17 : blocks 827370449 64 = true := by decide +kernel

end Collatz.Hits
