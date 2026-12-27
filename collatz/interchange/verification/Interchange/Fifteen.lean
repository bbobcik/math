module

public import Interchange.Clock
public import Mathlib.Tactic.IntervalCases

/-! The example in O. J. Said Duran, *The first meeting with a smaller
Collatz orbit at each sufficiently large time*, v1, pp. 1–2
(doi:10.5281/zenodo.25501036).
For exclusion we use a closed set, so there is no bound to guess
on the number of visitor steps. Zero is harmless in this set. -/
@[expose] public section
namespace Collatz.Interchange

private def low := List.range 15 ++ [17,20,26]

private theorem closed : low.all (fun n => low.contains (tick n)) = true := by decide

private theorem stays {x : ℕ} (h : x < 15) (s : ℕ) : height x s ∈ low := by
  induction s with
  | zero => exact List.mem_append_left _ (List.mem_range.mpr h)
  | succ s ih =>
    rw [height_succ]
    exact List.contains_iff_mem.mp (List.all_eq_true.mp closed _ ih)

/-- The first eligible meeting is at 20. The visitor from 13 uses one
odd tick. The original uses four odd ticks and two even ones. The first
strict descent is the following tick. -/
theorem fifteen : firstAt 15 6 ∧ height 15 6 = 20 ∧ odds 15 6 = 4 ∧
    visit 15 6 13 1 ∧ odds 13 1 = 1 ∧ observed 15 7 ∧ height 15 7 = 10 ∧
    InverseTree.forwardBits 7 15 = [true,true,true,true,false,false,false] := by
  have h : observed 15 7 := by
    refine ⟨by decide,fun i hi => ?_⟩
    interval_cases i <;> decide
  have v : visit 15 6 13 1 := ⟨by decide,by decide,by decide,by decide⟩
  refine ⟨first_of_previous (t := 5) ⟨h.earlier (by decide),13,1,v⟩ ?_,
    by decide, by decide, v, by decide, h, by decide, by decide⟩
  rintro ⟨_,x,s,_,hx,he,_⟩
  exact (by decide : height 15 5 ∉ low) (he.symm ▸ stays hx s)

end Collatz.Interchange
