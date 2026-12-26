module

public import Triples.Observation
public import Mathlib.Data.Nat.Find

/-!
# Attainment and monotonicity (Sections 1 and 2)

The search has no upper bound on the starting integer. We exhibit a path
for every length and use well ordering on its possible costs. This also
makes the minimum meaningful for widths below three and for length zero.
-/

@[expose] public section
namespace Collatz.Triples

/-- Starting two powers higher than the length keeps even the final
quotient odd and greater than one. The formula is used only through N. -/
def rising (N i : Nat) : Nat := 4 * (2 ^ (N-i) * 3 ^ i) - 1

/-- Every term of the explicit witness is odd and exceeds one, including the last term. -/
private theorem rising_bound (N i : Nat) :
    1 < rising N i ∧ rising N i % 2 = 1 := by
  have hp := Nat.mul_pos (Nat.two_pow_pos (N-i)) (Nat.pow_pos (n := i) (by decide : 0 < 3))
  unfold rising
  omega

/-- One step replaces one factor of two by a factor of three before
subtracting one. This proves both the equation and strict growth. -/
private theorem rising_next {N i : Nat} (hi : i < N) :
    Step (rising N i) (rising N (i+1)) ∧ rising N i < rising N (i+1) := by
  refine ⟨⟨(rising_bound _ _).2, 1, by decide, ?_⟩, ?_⟩ <;>
    unfold rising <;>
    rw [show N-i = (N-(i+1))+1 by omega, Nat.pow_succ 2, Nat.pow_succ 3,
      Nat.mul_right_comm _ 2 (3 ^ i), ← Nat.mul_assoc _ (3 ^ i) 3] <;>
    have hp := Nat.mul_pos (Nat.two_pow_pos (N-(i+1))) (Nat.pow_pos (n := i) (by decide : 0 < 3)) <;>
    omega

/-- Use the strict rise at every positive time through the horizon, including the
endpoint. -/
private theorem rising_lt {N i j : Nat} (h : i < j) (hj : j ≤ N) :
    rising N i < rising N j := by
  induction j with
  | zero => omega
  | succ j ih =>
    have step := (rising_next (N := N) (i := j) hj).2
    by_cases e : i = j
    · exact e.symm ▸ step
    exact Nat.lt_trans (ih (by omega) (by omega)) step

/-- For every observation length the set of allowable starts is nonempty. -/
theorem rising_excursion (N : Nat) : Excursion (rising N) N where
  odd := (rising_bound _ _).2
  start := (rising_bound _ _).1
  before _ _ := (rising_bound _ _).1
  step _ hi := (rising_next hi).1
  distinct _ _ hij hj := Nat.ne_of_lt (rising_lt hij (Nat.le_of_lt hj))
  endpoint := by
    cases N with
    | zero => exact Nat.le_refl _
    | succ k => exact Nat.le_of_lt (rising_lt (Nat.succ_pos k) (Nat.le_refl _))
  above _ hj hN := rising_lt hj hN

/-- The witness may depend on both length and width. -/
theorem feasible (N K : Nat) :
    ∃ c, ∃ x, Excursion x N ∧ cost x K N = c :=
  ⟨_, _, rising_excursion N, rfl⟩

open scoped Classical in
/-- The least total over all eligible starts, with no bound on bit length. -/
noncomputable def minimum (N K : Nat) : Nat := Nat.find (feasible N K)

/-- Every minimum comes from an actual finite trajectory. -/
theorem attained (N K : Nat) :
    ∃ x, Excursion x N ∧ cost x K N = minimum N K := by
  classical
  exact Nat.find_spec (feasible N K)

/-- Any admissible construction gives an upper bound. -/
theorem minimum_le {x : Nat → Nat} {N : Nat} (h : Excursion x N) (K : Nat) :
    minimum N K ≤ cost x K N := by
  classical
  exact Nat.find_min' (feasible N K) ⟨x, h, rfl⟩

/-- Compare both widths on a minimizer for the larger width. The two
minimizers need not agree. -/
theorem minimum_mono (N : Nat) {k l : Nat} (h : k ≤ l) :
    minimum N k ≤ minimum N l := by
  obtain ⟨x, hx, e⟩ := attained N l
  rw [← e]
  exact Nat.le_trans (minimum_le hx k) (cost_mono x N h)

end Collatz.Triples
