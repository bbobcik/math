module

public import Triples.OrbitData
public import Triples.Period
import Mathlib.Tactic.Linarith

/-!
# Small returns, including transient candidates (Appendix A)

Check a closed set of rows. A lookup is used on both ends of each
edge so that telescoping needs no uniqueness assumption on the data.
A negative cycle with a row outside the distinguished twelve pays
a strict surcharge there.
-/

@[expose] public section
namespace Collatz.Triples.Grid

/-- Membership in the distinguished cycle is tested on signed numerators, so opposite
signs remain distinct. -/
def optimal (z : ℤ) := (List.range 12).any fun i => (negRow i).z == z

/-- Find the potential at a source. The default makes lookup total and the closure
check ensures it is never needed on a certified edge. -/
def lookup (z : ℤ) :=
  (labels.find? fun l => l.src == z).getD ⟨0,0,0,0,0⟩

/-- Check the exact step and its destination together with both potential
inequalities, including the extra charge away from the distinguished cycle. -/
def rowOK (l : Label) : Bool :=
  let a := lookup l.src
  let b := lookup l.dst
  let c : ℤ := score 805 l.src 24
  decide (l.dst%2 = 1 ∧ 0 < l.gap ∧ 3*l.src+805 = 2^l.gap*l.dst ∧
    labels.any (fun r => r.src == l.dst) = true ∧
    b.support + 61 ≤ a.support + 3*c + 36*l.gap ∧
    (l.src < 0 → b.strict + 4000 + (if optimal l.src then 0 else 1) ≤ a.strict + 3000*c))

set_option maxHeartbeats 8000000 in
/-- Evaluate the local conditions on every stored edge in the kernel. -/
theorem rows_checked : labels.all rowOK = true := by decide +kernel

/-- All 23 exceptions are covered. This includes nine candidates
which need not return to themselves. -/
theorem seed {d : Grid} {z : ℤ} (h : d.Fits z) (mem : d.mag z ∈ d.candidates) :
    ∃ r ∈ labels, r.src = z := by
  have check : d.candidates.all (fun a =>
      labels.any (fun l => l.src == (d.cofactor : ℤ)*d.signed a)) = true := by
    cases d <;> decide +kernel
  have ok := List.all_eq_true.mp check _ mem
  simpa [h.recover,List.any_eq_true] using ok

/-- Determinism identifies the actual signed step with the stored edge and transfers
both potential inequalities. -/
theorem charge {z w : ℤ} {g : ℕ} (h : ∃ r ∈ labels, r.src = z)
    (step : SignedStep z w g) :
    (∃ r ∈ labels, r.src = w) ∧
    (lookup w).support + 61 ≤ (lookup z).support + 3*(score 805 z 24 : ℤ) + 36*g ∧
    (z < 0 → (lookup w).strict + 4000 + (if optimal z then 0 else 1) ≤
      (lookup z).strict + 3000*(score 805 z 24 : ℤ)) := by
  obtain ⟨r,mem,rfl⟩ := h
  have check := List.all_eq_true.mp rows_checked _ mem
  unfold rowOK at check
  obtain ⟨odd,pos,eq,ready,bounds⟩ := of_decide_eq_true check
  obtain ⟨rfl,rfl⟩ := step.unique ⟨odd,pos,eq⟩
  exact ⟨by simpa [List.any_eq_true] using ready,bounds⟩

end Collatz.Triples.Grid
